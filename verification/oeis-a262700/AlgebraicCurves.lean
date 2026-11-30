import PrimeRatio

/-! Effective finiteness of quartic square hits on each integer algebraic curve. -/

namespace QuarticAlgebraicCurves
open Finset QuarticPrimeRatio

private def weight (p : ℕ × ℕ) : ℕ := p.1 + 2*p.2

private theorem leading_term {s : Finset (ℕ × ℕ)} (hs : s.Nonempty) :
    ∃ t ∈ s, ∀ p ∈ s.erase t, weight p < weight t ∨
      (weight p = weight t ∧ t.2 < p.2) := by
  obtain ⟨u, hu, top⟩ := s.exists_max_image weight hs
  let ties := s.filter fun p => weight p = weight u
  have hu' : u ∈ ties := mem_filter.mpr ⟨hu, rfl⟩
  obtain ⟨t, ht, low⟩ := ties.exists_min_image Prod.snd ⟨u, hu'⟩
  obtain ⟨hts, htw⟩ := mem_filter.mp ht
  refine ⟨t, hts, ?_⟩
  intro p hp
  obtain ⟨hne, hps⟩ := mem_erase.mp hp
  have hle := top p hps
  by_cases eq : weight p = weight u
  · have hpt : p ∈ ties := mem_filter.mpr ⟨hps, eq⟩
    have hmin := low p hpt
    refine Or.inr ⟨eq.trans htw.symm, lt_of_le_of_ne hmin ?_⟩
    intro he
    apply hne
    apply Prod.ext _ he.symm
    dsimp [weight] at htw eq
    omega
  · exact Or.inl (htw ▸ lt_of_le_of_ne hle eq)

/-- Clear the common denominator by multiplying every monomial by q^d. -/
private theorem scale_monomial (x m q : ℝ) (hmq : m*q = x^2)
    {d : ℕ} (p : ℕ × ℕ) (hp : p.2 ≤ d) :
    (x^p.1*m^p.2)*q^d = x^(weight p)*q^(d-p.2) := by
  calc
    _ = x^p.1 * (m*q)^p.2 * q^(d-p.2) := by
      conv_lhs => rw [show d = p.2+(d-p.2) by omega, pow_add]
      rw [mul_pow]
      ring
    _ = _ := by rw [hmq, ← pow_mul, weight, pow_add]

private theorem smaller_monomial {x q : ℝ} {d : ℕ} {p t : ℕ × ℕ}
    (hx : 1 ≤ x) (hq : 1 ≤ q) (hpow : q^(d+1) ≤ x)
    (ht : t.2 ≤ d) (hp : p.2 ≤ d)
    (h : weight p < weight t ∨ (weight p = weight t ∧ t.2 < p.2)) :
    x^(weight p)*q^(d-p.2)*q ≤ x^(weight t)*q^(d-t.2) := by
  have hx0 := le_trans zero_le_one hx
  rcases h with hw | ⟨hw, hj⟩
  · calc
      _ = x^(weight p)*q^(d-p.2+1) := by rw [pow_succ]; ring
      _ ≤ x^(weight p)*x := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx0 _)
        exact (pow_le_pow_right₀ hq (by omega : d-p.2+1 ≤ d+1)).trans hpow
      _ = x^(weight p+1) := (pow_succ _ _).symm
      _ ≤ x^(weight t) := pow_le_pow_right₀ hx hw
      _ ≤ _ := le_mul_of_one_le_right (pow_nonneg hx0 _) (one_le_pow₀ hq)
  · rw [hw]
    calc
      _ = x^(weight t)*q^(d-p.2+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hq (by omega)) (pow_nonneg hx0 _)

private theorem separate_terms {s : Finset (ℕ × ℕ)} {c : (ℕ × ℕ) → ℤ}
    {v : (ℕ × ℕ) → ℝ} {t : ℕ × ℕ} {q : ℝ} (ht : t ∈ s)
    (hc : c t ≠ 0) (hv : ∀ p, 0 < v p) (hq : 0 < q)
    (hsize : (∑ p ∈ s, |(c p : ℝ)|) < q)
    (hsmall : ∀ p ∈ s.erase t, v p*q ≤ v t) :
    (∑ p ∈ s, (c p : ℝ)*v p) ≠ 0 := by
  intro heq
  have hh := s.sum_erase_add (fun p => (c p : ℝ)*v p) ht
  rw [heq] at hh
  have hrest : (∑ p ∈ s.erase t, (c p : ℝ)*v p) = -((c t : ℝ)*v t) := by linarith
  have hc' : (1 : ℝ) ≤ |(c t : ℝ)| := by
    have hn : 1 ≤ (c t).natAbs := Int.natAbs_pos.mpr hc
    have hr : (1:ℝ) ≤ ((c t).natAbs : ℝ) := by exact_mod_cast hn
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hr
  have habs : |(c t : ℝ)| * v t ≤ ∑ p ∈ s.erase t, |(c p : ℝ)| * v p := by
    have h := Finset.abs_sum_le_sum_abs (fun p => (c p : ℝ)*v p) (s.erase t)
    rw [hrest, abs_neg, abs_mul, abs_of_pos (hv t)] at h
    simpa only [abs_mul, abs_of_pos (hv _)] using h
  have hmass : (∑ p ∈ s.erase t, |(c p : ℝ)|) ≤ ∑ p ∈ s, |(c p : ℝ)| :=
    sum_le_sum_of_subset_of_nonneg (erase_subset t s) (by intros; positivity)
  have hcontra : v t * q < v t * q := calc
    _ ≤ (|(c t : ℝ)| * v t)*q := by gcongr; exact le_mul_of_one_le_left (hv t).le hc'
    _ ≤ (∑ p ∈ s.erase t, |(c p : ℝ)| * v p)*q := mul_le_mul_of_nonneg_right habs hq.le
    _ = ∑ p ∈ s.erase t, |(c p : ℝ)| * (v p*q) := by rw [sum_mul]; simp only [mul_assoc]
    _ ≤ ∑ p ∈ s.erase t, |(c p : ℝ)| * v t := sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (hsmall p hp) (abs_nonneg _)
    _ = (∑ p ∈ s.erase t, |(c p : ℝ)|)*v t := (sum_mul ..).symm
    _ < q*v t := mul_lt_mul_of_pos_right (lt_of_le_of_lt hmass hsize) (hv t)
    _ = _ := mul_comm _ _
  exact hcontra.false

/-- K bounds the sum of absolute coefficients strictly and is at least eight times
one plus the degree in M. Every quartic hit on the curve then has x < 3^(K^2). -/
theorem curve_input_cutoff {s : Finset (ℕ × ℕ)} (c : (ℕ × ℕ) → ℤ) (hs : s.Nonempty)
    (hc : ∀ p ∈ s, c p ≠ 0) {d K x m : ℕ} (hd : ∀ p ∈ s, p.2 ≤ d)
    (hsize : (∑ p ∈ s, (c p).natAbs) < K) (hdeg : 8*(d+1) ≤ K) (hx : 2 ≤ x)
    (hm : (x^4).primeCounting = m^2)
    (hcurve : (∑ p ∈ s, c p*(x : ℤ)^p.1*(m : ℤ)^p.2) = 0) : x < 3^(K^2) := by
  apply input_lt_of_bounded_ratio hx hm
  by_contra! hbig
  have hx' : 1 < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hx0 : 0 < (x : ℝ) := by linarith
  obtain ⟨_, hlarge⟩ := log_bounds_at_hit hx hm
  have hm0 : 0 < (m : ℝ) := by
    by_contra! h
    have hz : (m : ℝ) = 0 := le_antisymm h (by positivity)
    rw [hz] at hlarge
    nlinarith only [hlarge, sq_nonneg ((x : ℝ)^2)]
  let q := (x : ℝ)^2/m
  have hmq : (m : ℝ)*q = (x : ℝ)^2 := by dsimp [q]; field_simp
  have hqK : (K : ℝ) < q := (lt_div_iff₀ hm0).mpr (by exact_mod_cast hbig)
  have hq1 : 1 ≤ q := by
    have hK : 1 ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
    linarith
  have hq2 : q^2 < 8*Real.log x := by
    apply lt_of_mul_lt_mul_left (a := (m : ℝ)^2)
    · calc
        _ = (x : ℝ)^4 := by rw [← mul_pow, hmq]; ring
        _ < _ := by linarith only [hlarge]
    · positivity
  have hK' : (8 : ℝ)*((d : ℝ)+1) ≤ K := by exact_mod_cast hdeg
  have hlog : ((d : ℝ)+1)*Real.log q < Real.log x := by
    have hq0 : 0 < q := by linarith
    have hgd : 8*((d : ℝ)+1) ≤ q := by linarith
    nlinarith only [hq2, mul_le_mul_of_nonneg_right hgd hq0.le,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq0)
        (show 0 ≤ (d : ℝ)+1 by positivity)]
  have hpow : q^(d+1) ≤ (x : ℝ) := by
    apply le_of_lt
    apply (Real.log_lt_log_iff (by positivity : 0 < q^(d+1)) hx0).mp
    rw [Real.log_pow]
    push_cast
    exact hlog
  obtain ⟨t, ht, hdom⟩ := leading_term hs
  let v (p : ℕ × ℕ) := (x : ℝ)^(weight p)*q^(d-p.2)
  have hmass : (∑ p ∈ s, |(c p : ℝ)|) < q := by
    apply lt_trans _ hqK
    have hr : ((∑ p ∈ s, (c p).natAbs : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast hsize
    simpa only [Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs] using hr
  have hnon := separate_terms (c := c) (v := v) ht (hc t ht)
    (fun p => by dsimp [v]; positivity) (lt_of_lt_of_le zero_lt_one hq1) hmass
    (fun p hp => smaller_monomial hx'.le hq1 hpow (hd t ht)
      (hd p (mem_erase.mp hp).2) (hdom p hp))
  apply hnon
  have heq : (∑ p ∈ s, (c p : ℝ)*(x : ℝ)^p.1*(m : ℝ)^p.2) = 0 := by exact_mod_cast hcurve
  calc
    _ = (∑ p ∈ s, (c p : ℝ)*(x : ℝ)^p.1*(m : ℝ)^p.2)*q^d := by
      rw [sum_mul]
      apply sum_congr rfl
      intro p hp
      dsimp [v]
      rw [← scale_monomial (x : ℝ) (m : ℝ) q hmq p (hd p hp)]
      ring
    _ = _ := by rw [heq, zero_mul]

/-- All bivariate integer polynomials can be represented by their finite nonzero support. -/
def integerValue (s : Finset (ℕ × ℕ)) (c : (ℕ × ℕ) → ℤ) (x m : ℕ) : ℤ :=
  ∑ p ∈ s, c p*(x : ℤ)^p.1*(m : ℤ)^p.2

def ratioCutoff (s : Finset (ℕ × ℕ)) (c : (ℕ × ℕ) → ℤ) : ℕ :=
  max ((∑ p ∈ s, (c p).natAbs) + 1) (8*(s.sup Prod.snd + 1))

/-- The unbounded question on the curve is equivalent to one finite prime-count test. -/
theorem curve_exists_iff (s : Finset (ℕ × ℕ)) (c : (ℕ × ℕ) → ℤ)
    (hs : s.Nonempty) (hc : ∀ p ∈ s, c p ≠ 0) :
    (∃ x m : ℕ, 2 ≤ x ∧ (x^4).primeCounting = m^2 ∧ integerValue s c x m = 0) ↔
      ∃ x ∈ range (3^((ratioCutoff s c)^2)), 2 ≤ x ∧
        (x^4).primeCounting = (x^4).primeCounting.sqrt^2 ∧
        integerValue s c x (x^4).primeCounting.sqrt = 0 := by
  constructor
  · rintro ⟨x, m, hx, hm, hv⟩
    have hbound := curve_input_cutoff c hs hc (d := s.sup Prod.snd) (K := ratioCutoff s c)
      (fun p hp => Finset.le_sup hp) (Nat.lt_of_succ_le (le_max_left ..)) (le_max_right ..)
      hx hm hv
    refine ⟨x, mem_range.mpr hbound, hx, ?_, ?_⟩
    · rw [hm, Nat.sqrt_eq']
    · simpa only [hm, Nat.sqrt_eq'] using hv
  · rintro ⟨x, _, hx, hm, hv⟩
    exact ⟨x, _, hx, hm, hv⟩

def decideCurve (s : Finset (ℕ × ℕ)) (c : (ℕ × ℕ) → ℤ)
    (hs : s.Nonempty) (hc : ∀ p ∈ s, c p ≠ 0) :
    Decidable (∃ x m : ℕ, 2 ≤ x ∧ (x^4).primeCounting = m^2 ∧ integerValue s c x m = 0) :=
  decidable_of_iff _ (curve_exists_iff s c hs hc).symm

/-- At every large input the prime count exceeds the stated translate of the cube. -/
theorem translated_cube_large {x : ℕ} (hx : 32768 ≤ x) :
    x^3 + 6032804317381363 < (x^4).primeCounting := by
  have hx' : (32768 : ℝ) ≤ x := by exact_mod_cast hx
  have xpos : 0 < (x : ℝ) := by linarith
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (x : ℝ)/32768)
  rw [Real.log_div xpos.ne' (by norm_num)] at hlog
  have hbase : Real.log 32768 < 12 := by
    rw [show (32768:ℝ) = 2^15 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have hstep : 8*Real.log x ≤ (x : ℝ)/256 := by linarith
  have hlow := quartic_log_lower (show 2 ≤ x by omega)
  have hc : (256 : ℝ)*(x : ℝ)^3 < ((x^4).primeCounting : ℝ) := by
    apply lt_of_mul_lt_mul_right (a := (x : ℝ))
    · nlinarith only [hlow,
        mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ ((x^4).primeCounting : ℝ))]
    · positivity
  have hn : 256*x^3 < (x^4).primeCounting := by exact_mod_cast hc
  have hb : 32768^3 ≤ x^3 := Nat.pow_le_pow_left hx 3
  omega

/-- Three directed count bounds and the finite prefix give the stated exclusion everywhere. -/
theorem translated_cube_at_hit
    (small_inputs : ∀ y n : ℕ, 2 ≤ y → y < 22030 → (y^4).primeCounting ≠ n^2)
    (h₀ : 6043495936808364 ≤ (22030^4 : ℕ).primeCounting)
    (h₁ : 6044565151968045 ≤ (22031^4 : ℕ).primeCounting)
    (h₂ : 6282135348863584 ≤ (22250^4 : ℕ).primeCounting)
    {x m : ℕ} (hx : 2 ≤ x) (hm : (x^4).primeCounting = m^2) :
    x^3 + 6032804317381363 < m^2 := by
  have hP : 22030 ≤ x := by
    by_contra! h
    exact small_inputs x m hx h hm
  rw [← hm]
  by_cases h : x = 22030
  · subst x
    omega
  by_cases h' : x < 22250
  · have hn := Nat.monotone_primeCounting (Nat.pow_le_pow_left (by omega : 22031 ≤ x) 4)
    have hcube := Nat.pow_le_pow_left (by omega : x ≤ 22249) 3
    omega
  by_cases h'' : x < 32768
  · have hn := Nat.monotone_primeCounting (Nat.pow_le_pow_left (by omega : 22250 ≤ x) 4)
    have hcube := Nat.pow_le_pow_left (by omega : x ≤ 32767) 3
    omega
  exact translated_cube_large (by omega)

#print axioms translated_cube_at_hit
#print axioms translated_cube_large
#print axioms curve_input_cutoff
#print axioms curve_exists_iff
#print axioms decideCurve

end QuarticAlgebraicCurves
