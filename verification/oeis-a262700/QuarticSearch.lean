import Mathlib

/-! A finite test for bounded fourth roots of products of prime counts at fourth powers. -/
namespace QuarticSearch

/-- The count at an integer input. -/
def countAt (x : ℕ) : ℕ := (x ^ 4).primeCounting

/-- The least positive divisor required of the product root for a positive count. -/
def rootDivisor (x : ℕ) : ℕ := Nat.ceilRoot 4 (countAt x)

/-- The partner count forced by the smaller input and the quotient of the product root. -/
def partnerCount (x t : ℕ) : ℕ := (rootDivisor x * t) ^ 4 / countAt x

/-- A fourth power occurs between the v-th and the next prime, in one-based notation. -/
def primeGap (v : ℕ) : Prop :=
  (Nat.nth Nat.Prime (v - 1) - 1).sqrt.sqrt < (Nat.nth Nat.Prime v - 1).sqrt.sqrt

private theorem countAt_mono : Monotone countAt :=
  fun _ _ h => Nat.monotone_primeCounting (Nat.pow_le_pow_left h 4)

private theorem countAt_pos {x : ℕ} (hx : 2 ≤ x) : 0 < countAt x :=
  lt_of_lt_of_le (by decide : 0 < countAt 2) (countAt_mono hx)

private theorem rootDivisor_pos {x : ℕ} (hx : 2 ≤ x) : 0 < rootDivisor x :=
  Nat.pos_of_ne_zero (Nat.ceilRoot_ne_zero.mpr ⟨by decide, (countAt_pos hx).ne'⟩)

private theorem le_fourth_root (x n : ℕ) : x ≤ n.sqrt.sqrt ↔ x ^ 4 ≤ n := by
  rw [Nat.le_sqrt', Nat.le_sqrt', ← pow_mul]

private theorem count_eq_iff_between (y v : ℕ) (hv : 0 < v) :
    countAt y = v ↔ Nat.nth Nat.Prime (v - 1) ≤ y ^ 4 ∧ y ^ 4 < Nat.nth Nat.Prime v := by
  change Nat.count Nat.Prime (y ^ 4 + 1) = v ↔ _
  have hl : v - 1 < Nat.count Nat.Prime (y ^ 4 + 1) ↔ Nat.nth Nat.Prime (v - 1) < y ^ 4 + 1 :=
    Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime
  have hu : Nat.count Nat.Prime (y ^ 4 + 1) ≤ v ↔ y ^ 4 + 1 ≤ Nat.nth Nat.Prime v :=
    Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime
  omega

/-- The prime-gap predicate detects exactly the positive counts attained at fourth powers. -/
theorem primeGap_iff {v : ℕ} (hv : 0 < v) : primeGap v ↔ ∃ y : ℕ, 2 ≤ y ∧ countAt y = v := by
  let a := Nat.nth Nat.Prime (v - 1)
  let b := Nat.nth Nat.Prime v
  have ha : 2 ≤ a := (Nat.prime_nth_prime _).two_le
  have hb : 2 ≤ b := (Nat.prime_nth_prime _).two_le
  change (a - 1).sqrt.sqrt < (b - 1).sqrt.sqrt ↔ _
  constructor
  · intro h
    let y := (a - 1).sqrt.sqrt + 1
    have hlow : ¬ y ≤ (a - 1).sqrt.sqrt := Nat.not_succ_le_self _
    have hupp : y ≤ (b - 1).sqrt.sqrt := h
    rw [le_fourth_root] at hlow hupp
    have hone : 1 ≤ (a - 1).sqrt.sqrt :=
      (le_fourth_root 1 _).mpr (by simpa using (show 1 ≤ a - 1 by omega))
    exact ⟨y, Nat.succ_le_succ hone, (count_eq_iff_between y v hv).mpr ⟨by omega, by omega⟩⟩
  · rintro ⟨y, _, hy⟩
    obtain ⟨hl, hu⟩ : a ≤ y ^ 4 ∧ y ^ 4 < b := (count_eq_iff_between y v hv).mp hy
    have hlow : ¬ y ≤ (a - 1).sqrt.sqrt := by rw [le_fourth_root]; omega
    have hupp : y ≤ (b - 1).sqrt.sqrt := (le_fourth_root _ _).mpr (by omega)
    omega

private theorem mul_partner (x t : ℕ) :
    countAt x * partnerCount x t = (rootDivisor x * t) ^ 4 := by
  apply Nat.mul_div_cancel'
  exact (Nat.dvd_pow_iff_ceilRoot_dvd (by decide : 4 ≠ 0)).mpr ⟨t, rfl⟩

/-- Only inputs below X and multipliers of the required divisor up to Z need be visited. -/
def candidates (X Z : ℕ) : Prop :=
  ∃ x ∈ Finset.Ico 2 X, countAt x ≤ Z ^ 2 ∧
    ∃ t ∈ Finset.Icc 1 (Z / rootDivisor x), countAt x ≤ partnerCount x t ∧
      primeGap (partnerCount x t)

private theorem ordered_candidate {X Z x y z : ℕ} (hcut : Z ^ 2 < countAt X)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 0 < z) (hzZ : z ≤ Z) (horder : countAt x ≤ countAt y)
    (he : countAt x * countAt y = z ^ 4) : candidates X Z := by
  have hsmall : countAt x ≤ z ^ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    calc
      countAt x ^ 2 ≤ countAt x * countAt y := by rw [pow_two]; exact Nat.mul_le_mul_left _ horder
      _ = z ^ 4 := he
      _ = (z ^ 2) ^ 2 := by rw [← pow_mul]
  have hxZ := hsmall.trans (Nat.pow_le_pow_left hzZ 2)
  have hxX : x < X := by
    by_contra! hge
    exact (not_lt_of_ge (countAt_mono hge)) (hxZ.trans_lt hcut)
  have hdiv : countAt x ∣ z ^ 4 := ⟨countAt y, he.symm⟩
  obtain ⟨t, ht⟩ : rootDivisor x ∣ z := (Nat.dvd_pow_iff_ceilRoot_dvd (by decide : 4 ≠ 0)).mp hdiv
  have htpos : 1 ≤ t := by
    by_contra! h
    have hzero : t = 0 := by omega
    have hz0 : z = 0 := by simpa [hzero] using ht
    omega
  have htZ : t ≤ Z / rootDivisor x := by
    apply (Nat.le_div_iff_mul_le (rootDivisor_pos hx)).mpr
    simpa only [Nat.mul_comm t, ← ht] using hzZ
  have hpartner : partnerCount x t = countAt y := by
    apply Nat.eq_of_mul_eq_mul_left (countAt_pos hx)
    rw [mul_partner, ← ht, he]
  refine ⟨x, Finset.mem_Ico.mpr ⟨hx,hxX⟩, hxZ, t, Finset.mem_Icc.mpr ⟨htpos,htZ⟩, ?_, ?_⟩
  · simpa [hpartner] using horder
  · rw [hpartner]
    exact (primeGap_iff (countAt_pos hy)).mpr ⟨y, hy, rfl⟩

/-- Equivalence of the unrestricted-input problem for bounded z with the finite search. -/
theorem bounded_product_iff {X Z : ℕ} (hcut : Z ^ 2 < countAt X) :
    (∃ x y z : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ 0 < z ∧ z ≤ Z ∧ countAt x * countAt y = z ^ 4) ↔
      candidates X Z := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hzZ,he⟩
    rcases le_total (countAt x) (countAt y) with h | h
    · exact ordered_candidate hcut hx hy hz hzZ h he
    · exact ordered_candidate hcut hy hx hz hzZ h ((Nat.mul_comm _ _).trans he)
  · rintro ⟨x,hx,_,t,ht,hle,hgap⟩
    obtain ⟨hx2, _⟩ := Finset.mem_Ico.mp hx
    obtain ⟨htpos, htZ⟩ := Finset.mem_Icc.mp ht
    obtain ⟨y,hy,he⟩ := (primeGap_iff ((countAt_pos hx2).trans_le hle)).mp hgap
    refine ⟨x, y, rootDivisor x * t, hx2, hy, Nat.mul_pos (rootDivisor_pos hx2) htpos, ?_, ?_⟩
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (rootDivisor_pos hx2)).mp htZ
    · rw [he, mul_partner]

/-- Checking all y below an exact or certified count cutoff tests a specified partner. -/
theorem gap_iff_below_cutoff {Y v : ℕ} (hv : 0 < v) (hstop : v < countAt Y) :
    primeGap v ↔ ∃ y ∈ Finset.Ico 2 Y, countAt y = v := by
  rw [primeGap_iff hv]
  constructor
  · rintro ⟨y,hy,he⟩
    refine ⟨y, Finset.mem_Ico.mpr ⟨hy, ?_⟩, he⟩
    by_contra! hge
    exact (not_lt_of_ge ((countAt_mono hge).trans_eq he)) hstop
  · rintro ⟨y,hy,he⟩
    exact ⟨y, (Finset.mem_Ico.mp hy).1, he⟩

private theorem ordered_primePower_counts {p k x y : ℕ} (hp : p.Prime) (hx : 2 ≤ x)
    (horder : countAt x ≤ countAt y) (h : countAt x * countAt y = (p ^ k) ^ 4) :
    ∃ a ∈ Finset.Icc 1 (2 * k), countAt x = p ^ a ∧ countAt y = p ^ (4 * k - a) := by
  have prod : countAt x * countAt y = p ^ (4 * k) := by
    simpa only [← pow_mul, Nat.mul_comm k 4] using h
  have divides : countAt x ∣ p ^ (4 * k) := ⟨countAt y, prod.symm⟩
  obtain ⟨a, ha, hfirst⟩ := (Nat.dvd_prime_pow hp).mp divides
  have hsecond : countAt y = p ^ (4 * k - a) := by
    apply Nat.eq_of_mul_eq_mul_left (countAt_pos hx)
    rw [prod, hfirst, ← pow_add, Nat.add_sub_of_le ha]
  have hle : a ≤ 4 * k - a := (Nat.pow_le_pow_iff_right hp.one_lt).mp (by
    simpa only [← hfirst, ← hsecond] using horder)
  have hcount : 1 < countAt x :=
    lt_of_lt_of_le (by decide : 1 < countAt 2) (countAt_mono hx)
  have hpos : a ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hfirst
    omega
  exact ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hfirst, hsecond⟩

private theorem primePower_witnesses {p k a : ℕ} (hp : p.Prime) (ha : a ≤ 2 * k)
    (first : primeGap (p ^ a)) (second : primeGap (p ^ (4 * k - a))) :
    ∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ countAt x = p ^ a ∧ countAt y = p ^ (4*k-a) ∧
      countAt x * countAt y = (p ^ k) ^ 4 := by
  obtain ⟨x, hx, hfirst⟩ := (primeGap_iff (pow_pos hp.pos a)).mp first
  obtain ⟨y, hy, hsecond⟩ := (primeGap_iff (pow_pos hp.pos _)).mp second
  refine ⟨x, y, hx, hy, hfirst, hsecond, ?_⟩
  rw [hfirst, hsecond, ← pow_add, ← pow_mul]
  congr 1
  omega

/-- For a prime-power output, exactly two gaps with complementary exponents have to hit
fourth powers. The smaller exponent ranges from one to twice the output exponent. -/
theorem primePower_root_iff {p k : ℕ} (hp : p.Prime) :
    (∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ countAt x * countAt y = (p ^ k) ^ 4) ↔
      ∃ a ∈ Finset.Icc 1 (2 * k), primeGap (p ^ a) ∧ primeGap (p ^ (4 * k - a)) := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    have ordered {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) (huv : countAt u ≤ countAt v)
        (he : countAt u * countAt v = (p ^ k) ^ 4) :
        ∃ a ∈ Finset.Icc 1 (2*k), primeGap (p^a) ∧ primeGap (p^(4*k-a)) := by
      obtain ⟨a, ha, first, second⟩ := ordered_primePower_counts hp hu huv he
      exact ⟨a, ha, (primeGap_iff (pow_pos hp.pos a)).mpr ⟨u, hu, first⟩,
        (primeGap_iff (pow_pos hp.pos _)).mpr ⟨v, hv, second⟩⟩
    rcases le_total (countAt x) (countAt y) with hxy | hyx
    · exact ordered hx hy hxy h
    · exact ordered hy hx hyx ((Nat.mul_comm _ _).trans h)
  · rintro ⟨a, ha, first, second⟩
    obtain ⟨x, y, hx, hy, _, _, he⟩ :=
      primePower_witnesses hp (Finset.mem_Icc.mp ha).2 first second
    exact ⟨x, y, hx, hy, he⟩

/-- With strictly ordered counts, the central exponent is omitted. Swapping the inputs
puts any unequal-count solution in this order. -/
theorem unequal_primePower_root_iff {p k : ℕ} (hp : p.Prime) :
    (∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ countAt x < countAt y ∧
      countAt x * countAt y = (p ^ k) ^ 4) ↔
      ∃ a ∈ Finset.Ico 1 (2*k), primeGap (p^a) ∧ primeGap (p^(4*k-a)) := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy, he⟩
    obtain ⟨a, ha, first, second⟩ := ordered_primePower_counts hp hx hxy.le he
    have hlt : a < 4*k-a := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by
      simpa only [← first, ← second] using hxy)
    exact ⟨a, Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp ha).1, by omega⟩,
      (primeGap_iff (pow_pos hp.pos a)).mpr ⟨x, hx, first⟩,
      (primeGap_iff (pow_pos hp.pos _)).mpr ⟨y, hy, second⟩⟩
  · rintro ⟨a, ha, first, second⟩
    have hlt := (Finset.mem_Ico.mp ha).2
    obtain ⟨x, y, hx, hy, hfirst, hsecond, he⟩ :=
      primePower_witnesses hp hlt.le first second
    refine ⟨x, y, hx, hy, ?_, he⟩
    rw [hfirst, hsecond, Nat.pow_lt_pow_iff_right hp.one_lt]
    omega

/-- An equal-input solution is exactly a fourth power in the prime gap of square index. -/
theorem diagonal_gap_iff {m : ℕ} (hm : 0 < m) :
    (∃ x : ℕ, 2 ≤ x ∧ countAt x * countAt x = m^4) ↔ primeGap (m^2) := by
  rw [primeGap_iff (pow_pos hm 2)]
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨x,hx,Nat.pow_left_injective (by decide : 2 ≠ 0) (by
      calc countAt x ^ 2 = m^4 := by simpa only [pow_two] using he
           _ = (m^2)^2 := by ring)⟩
  · rintro ⟨x,hx,he⟩
    exact ⟨x,hx,by rw [he]; ring⟩

section Spacing
open Filter Real
open scoped Topology

/-- Specialization of Guth and Maynard, Corollary 1.3, at X = x^4 and
H = (x+1)^4 - x^4. The paper gives an asymptotic with main term x^3 / log x. -/
def shortIntervalLower : Prop :=
  ∀ᶠ x : ℕ in atTop, (x:ℝ)^3 ≤
    2 * log (x:ℝ) * ((countAt (x+1):ℝ) - (countAt x:ℝ))

private theorem many_primes_per_step (h : shortIntervalLower) (k : ℕ) :
    ∀ᶠ x : ℕ in atTop, countAt x + k*x^2 < countAt (x+1) := by
  have hc : 0 < (1:ℝ)/(4*((k:ℝ)+1)) := by positivity
  have hlog := tendsto_natCast_atTop_atTop.eventually (isLittleO_log_id_atTop.bound hc)
  filter_upwards [h,hlog,eventually_ge_atTop 2] with x hΔ hl hx
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hx0 : (0:ℝ) < x := by linarith
  have hln := Real.log_nonneg hx'
  have hlog' : log (x:ℝ) ≤ (x:ℝ)/(4*((k:ℝ)+1)) := by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg hln, abs_of_nonneg hx0.le,
      one_div, div_eq_mul_inv, mul_comm, one_mul] using hl
  have hlm := (le_div_iff₀ (by positivity : 0 < 4*((k:ℝ)+1))).mp hlog'
  have hstrict : 2*log (x:ℝ)*(k:ℝ) < x := by
    nlinarith [mul_nonneg hln (Nat.cast_nonneg k)]
  by_contra! hbad
  have hbad' : (countAt (x+1):ℝ) ≤ (countAt x:ℝ) + (k:ℝ)*(x:ℝ)^2 := by exact_mod_cast hbad
  have hu := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hbad') (show 0 ≤ 2*log (x:ℝ) by positivity)
  nlinarith only [hΔ,hu,mul_lt_mul_of_pos_right hstrict (show 0 < (x:ℝ)^2 by positivity)]

private theorem sqrt_count_le (x : ℕ) (hx : 1 ≤ x) : (countAt x).sqrt ≤ 2*x^2 := by
  have h : countAt x ≤ x^4+1 := Nat.count_le Nat.Prime
  have h1 : 1 ≤ x^4 := Nat.one_le_pow _ _ hx
  have hu : countAt x ≤ (2*x^2)^2 := by nlinarith only [h,h1]
  simpa only [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt hu

/-- The integer parts of the square roots of successive quartic counts eventually
differ by more than every fixed distance. -/
theorem sqrt_steps_separated (h : shortIntervalLower) (K : ℕ) :
    ∀ᶠ x : ℕ in atTop, (countAt x).sqrt + K < (countAt (x+1)).sqrt := by
  filter_upwards [many_primes_per_step h (5*(K+1)), eventually_ge_atTop (K+1)]
    with x hstep hx
  have hx1 : 1 ≤ x := by omega
  have hx2 : x ≤ x^2 := by simpa [pow_two] using Nat.mul_le_mul_left x hx1
  have hk2 : K+1 ≤ x^2 := hx.trans hx2
  have hf := sqrt_count_le x hx1
  by_contra! hsmall
  have htop := (Nat.lt_succ_sqrt' (countAt (x+1))).trans_le
    (Nat.pow_le_pow_left (Nat.succ_le_succ hsmall) 2)
  have hbase := Nat.sqrt_le' (countAt x)
  have hcross := Nat.mul_le_mul_right (K+1) hf
  have hsq := Nat.mul_le_mul_left (K+1) hk2
  nlinarith only [hstep,htop,hbase,hcross,hsq]

/-- Beyond a cutoff depending on K, at most one of any K+1 consecutive square-indexed
prime gaps can contain a fourth power. -/
theorem square_index_gaps_separated (h : shortIntervalLower) (K : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m < n → n ≤ m+K →
      ¬(primeGap (m^2) ∧ primeGap (n^2)) := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (sqrt_steps_separated h K)
  filter_upwards [eventually_ge_atTop ((countAt A).sqrt+1)] with m hm
  intro n hmn hnK both
  obtain ⟨x,_,hx⟩ := (primeGap_iff (pow_pos (by omega : 0 < m) 2)).mp both.1
  obtain ⟨y,_,hy⟩ := (primeGap_iff (pow_pos (by omega : 0 < n) 2)).mp both.2
  have fx : (countAt x).sqrt = m := by rw [hx,Nat.sqrt_eq']
  have fy : (countAt y).sqrt = n := by rw [hy,Nat.sqrt_eq']
  have hmono : Monotone (fun t => (countAt t).sqrt) :=
    fun _ _ hab => Nat.sqrt_le_sqrt (countAt_mono hab)
  have hxA : A ≤ x := by
    by_contra! hlt
    have H := hmono hlt.le
    change (countAt x).sqrt ≤ (countAt A).sqrt at H
    omega
  have hxy : x < y := by
    by_contra! hle
    have H := hmono hle
    change (countAt y).sqrt ≤ (countAt x).sqrt at H
    omega
  have next := hmono (show x+1 ≤ y by omega)
  change (countAt (x+1)).sqrt ≤ (countAt y).sqrt at next
  have gap := hA x hxA
  omega

/-- The half-main-term consequence of Guth–Maynard, Corollary 1.3, restricted to
the range X^(3/4) ≤ H ≤ X^(7/8). This is the external analytic theorem used below. -/
def shortIntervalPrimeBound : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, (X:ℝ)^(3/4:ℝ) ≤ H → (H:ℝ) ≤ (X:ℝ)^(7/8:ℝ) →
    (H:ℝ) ≤ 2*log (X:ℝ)*(((X+H).primeCounting:ℝ)-(X.primeCounting:ℝ))

theorem shortIntervalLower_of_primeBound (h : shortIntervalPrimeBound) : shortIntervalLower := by
  have hpow : Tendsto (fun x : ℕ => x^4) atTop atTop := tendsto_pow_atTop (by decide)
  have hs := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually h, hs.eventually (eventually_ge_atTop (15:ℝ)), eventually_ge_atTop 1]
    with x hX hsqrt hx
  let H := 4*x^3+6*x^2+4*x+1
  have he : x^4+H = (x+1)^4 := by dsimp [H]; ring
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0:ℝ) < x := by linarith
  have hH : (H:ℝ) = 4*(x:ℝ)^3+6*(x:ℝ)^2+4*x+1 := by dsimp [H]; push_cast; ring
  have hlow : (((x^4:ℕ):ℝ))^(3/4:ℝ) ≤ H := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul hx0.le, show ((4:ℕ):ℝ)*(3/4)=3 by norm_num,
      show (x:ℝ)^(3:ℝ) = (x:ℝ)^3 from Real.rpow_natCast _ 3, hH]
    nlinarith only [pow_nonneg hx0.le 3, sq_nonneg (x:ℝ), hx0.le]
  have hupp : (H:ℝ) ≤ ((x^4:ℕ):ℝ)^(7/8:ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul hx0.le, show ((4:ℕ):ℝ)*(7/8)=3+1/2 by norm_num,
      Real.rpow_add hx0, show (x:ℝ)^(3:ℝ) = (x:ℝ)^3 from Real.rpow_natCast _ 3]
    change 15 ≤ (x:ℝ)^(1/2:ℝ) at hsqrt
    have hstep : (x:ℝ) ≤ (x:ℝ)^2 := by nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx1)]
    have hnext : (x:ℝ)^2 ≤ (x:ℝ)^3 := by nlinarith [mul_nonneg (sq_nonneg (x:ℝ)) (sub_nonneg.mpr hx1)]
    nlinarith only [hH,hx1,hstep,hnext,mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ (x:ℝ)^3 by positivity)]
  have Hbound := hX H hlow hupp
  rw [he,Nat.cast_pow,Real.log_pow] at Hbound
  norm_num only [Nat.cast_ofNat] at Hbound
  change (x:ℝ)^3 ≤ 2*log (x:ℝ)*((((x+1)^4).primeCounting:ℝ)-((x^4).primeCounting:ℝ))
  nlinarith only [hH,Hbound,sq_nonneg (x:ℝ),hx0.le]

private theorem step_beats_power (h : shortIntervalLower) {g : ℝ} (hg : g < 1/2) :
    ∀ᶠ x : ℕ in atTop, 12*(x:ℝ)^(2+2*g) < (countAt (x+1):ℝ) - (countAt x:ℝ) := by
  have hlog := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (show 0 < 1-2*g by linarith)).bound (by norm_num : (0:ℝ) < 1/48))
  filter_upwards [h,hlog,eventually_ge_atTop 2] with x hcount hl hx
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hx0 : (0:ℝ) < x := by linarith
  have hln := Real.log_nonneg hx1
  have hlog' : log (x:ℝ) ≤ (1/48)*(x:ℝ)^(1-2*g) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hln, abs_of_nonneg (Real.rpow_nonneg hx0.le _)] using hl
  by_contra! hfail
  have hδ : 0 ≤ (countAt (x+1):ℝ) - (countAt x:ℝ) := sub_nonneg.mpr
    (by exact_mod_cast countAt_mono (Nat.le_succ x))
  have hprod := mul_le_mul hlog' hfail hδ (by positivity)
  have he : (x:ℝ)^(1-2*g)*(x:ℝ)^(2+2*g) = (x:ℝ)^3 := by
    rw [← Real.rpow_add hx0, show 1-2*g+(2+2*g)=3 by ring]
    exact Real.rpow_natCast _ 3
  nlinarith only [hprod,hcount,he,pow_pos hx0 3]

/-- If two large distinct square-indexed prime gaps contain fourth powers, the difference
of their square roots exceeds m^g for each fixed nonnegative g < 1/2. -/
theorem square_index_power_spacing (shortPrimes : shortIntervalPrimeBound) {g : ℝ}
    (hg0 : 0 ≤ g) (hg : g < 1/2) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m < n → primeGap (m^2) → primeGap (n^2) →
      (m:ℝ)^g < (n:ℝ)-m := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (step_beats_power (shortIntervalLower_of_primeBound shortPrimes) hg)
  filter_upwards [eventually_ge_atTop ((countAt A).sqrt+1)] with m hm
  intro n hmn hitsM hitsN
  obtain ⟨x,hx2,hx⟩ := (primeGap_iff (pow_pos (by omega : 0 < m) 2)).mp hitsM
  obtain ⟨y,_,hy⟩ := (primeGap_iff (pow_pos (by omega : 0 < n) 2)).mp hitsN
  have fx : (countAt x).sqrt = m := by rw [hx,Nat.sqrt_eq']
  have hmono : Monotone (fun t => (countAt t).sqrt) := fun _ _ hab => Nat.sqrt_le_sqrt (countAt_mono hab)
  have hxA : A ≤ x := by
    by_contra! hlt
    have H := hmono hlt.le
    change (countAt x).sqrt ≤ (countAt A).sqrt at H
    omega
  have hxy : x < y := by
    by_contra! hle
    have H := countAt_mono hle
    rw [hx,hy] at H
    exact H.not_gt (Nat.pow_lt_pow_left hmn (by decide))
  have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hmX : (m:ℝ) ≤ 2*(x:ℝ)^2 := by exact_mod_cast fx ▸ sqrt_count_le x (by omega)
  have hroot : (m:ℝ)^g ≤ 2*(x:ℝ)^(2*g) := calc
    _ ≤ (2*(x:ℝ)^2)^g := Real.rpow_le_rpow (Nat.cast_nonneg m) hmX hg0
    _ = (2:ℝ)^g*(x:ℝ)^(2*g) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul hx0.le]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by linarith))
      (Real.rpow_nonneg hx0.le _)
  by_contra! hdiff
  have hsum : (n:ℝ)+m ≤ 6*(x:ℝ)^2 := by
    linarith [Real.rpow_le_self_of_one_le hm1 (show g ≤ 1 by linarith)]
  have hcross := mul_le_mul (hdiff.trans hroot) hsum (by positivity : 0 ≤ (n:ℝ)+m) (by positivity)
  have hnext := countAt_mono (show x+1 ≤ y by omega)
  have hdif : (countAt (x+1):ℝ) - (countAt x:ℝ) ≤ (n:ℝ)^2 - (m:ℝ)^2 := by
    rw [hx, Nat.cast_pow]
    rw [hy] at hnext
    exact sub_le_sub_right (by exact_mod_cast hnext : (countAt (x+1):ℝ) ≤ (n:ℝ)^2) _
  have hgrowth := hA x hxA
  rw [Real.rpow_add hx0, show (x:ℝ)^(2:ℝ) = (x:ℝ)^2 from Real.rpow_natCast _ 2] at hgrowth
  nlinarith only [hcross,hdif,hgrowth]

end Spacing

#print axioms diagonal_gap_iff
#print axioms shortIntervalLower_of_primeBound
#print axioms sqrt_steps_separated
#print axioms square_index_gaps_separated
#print axioms square_index_power_spacing
#print axioms unequal_primePower_root_iff
#print axioms primePower_root_iff
#print axioms bounded_product_iff
#print axioms gap_iff_below_cutoff
end QuarticSearch
