import Mathlib

/-! Density of the ordered input pairs in the perfect-power-product part of Sun's A262700 conjecture. -/
namespace SunPowerProduct

open Filter Real
open scoped Topology

def countAt (d y : ℕ) : ℕ := (y ^ d).primeCounting

noncomputable def inputsThrough (d u N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 N).filter fun y => ∃ z : ℕ, u * countAt d y = z ^ d

private theorem prime_ratio_zero {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun N : ℕ => (countAt d N : ℝ) / (N : ℝ)^d) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^d) atTop atTop :=
    (tendsto_pow_atTop hd).comp tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp ht
  have hup := ht.eventually (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  have hr : Tendsto (fun N : ℕ => (Real.log 4 + 1) / Real.log ((N : ℝ)^d)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hr
  filter_upwards [hup, eventually_ge_atTop 2] with N hn hN
  have hpos : 0 < (N : ℝ)^d := by positivity
  have hfloor : ⌊(N : ℝ)^d⌋₊ = N^d := by rw [← Nat.cast_pow, Nat.floor_natCast]
  have hd : (countAt d N : ℝ) ≤ (Real.log 4 + 1) * (N : ℝ)^d / Real.log ((N : ℝ)^d) := by
    simpa only [hfloor, countAt] using hn
  calc
    _ ≤ ((Real.log 4 + 1) * (N : ℝ)^d / Real.log ((N : ℝ)^d)) / (N : ℝ)^d :=
      div_le_div_of_nonneg_right hd hpos.le
    _ = _ := by field_simp

/-- The short intervals of Baker, Harman and Pintz fit between successive dth powers for d ≥ 3. -/
theorem eventually_strict_of_short_intervals {d : ℕ} (hd : 3 ≤ d)
    (hprimes : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧
      x - x^(21/40 : ℝ) ≤ p ∧ (p : ℝ) ≤ x) :
    ∃ A : ℕ, StrictMonoOn (countAt d) (Set.Ici A) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k+1 := ⟨d-1, by omega⟩
  have hk : 2 ≤ k := by omega
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^(k+1)) atTop atTop :=
    (tendsto_pow_atTop (Nat.succ_ne_zero k)).comp tendsto_natCast_atTop_atTop
  obtain ⟨A, hA⟩ := eventually_atTop.1 (ht.eventually hprimes)
  refine ⟨max A 1, ?_⟩
  apply strictMonoOn_of_lt_succ Set.ordConnected_Ici
  intro y _ hy _
  change countAt (k+1) y < countAt (k+1) (y+1)
  have hyA : max A 1 ≤ y := hy
  have hypos : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  obtain ⟨p, hp, hlo, hhi⟩ := hA (y+1) (by omega)
  push_cast at hlo hhi
  have he : (((y : ℝ)+1)^(k+1))^(21/40 : ℝ) ≤ ((y : ℝ)+1)^k := by
    rw [← Real.rpow_natCast _ (k+1), ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ k]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    linarith
  have hm := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (by linarith : (y : ℝ) < y+1) hypos.le (show k ≠ 0 by omega)) hypos
  have hgap : (y : ℝ)^(k+1) < ((y : ℝ)+1)^(k+1) - ((y : ℝ)+1)^k := by
    rw [pow_succ, pow_succ]
    nlinarith only [hm]
  have hl : y^(k+1) < p := by
    exact_mod_cast (by linarith only [hlo, he, hgap] : (y : ℝ)^(k+1) < p)
  have hh : p ≤ (y+1)^(k+1) := by exact_mod_cast hhi
  exact (Nat.count_monotone Nat.Prime (show y^(k+1)+1 ≤ p by omega)).trans_lt
    (Nat.count_strict_mono hp (show p < (y+1)^(k+1)+1 by omega))

private def complement (d u : ℕ) := (Nat.ceilRoot d u)^d / u

private theorem complement_pos {d u : ℕ} (hd : d ≠ 0) (hu : 0 < u) : 0 < complement d u := by
  have hb := Nat.pos_of_ne_zero (Nat.ceilRoot_ne_zero.mpr ⟨hd, hu.ne'⟩)
  exact Nat.div_pos (Nat.le_of_dvd (pow_pos hb d) (Nat.dvd_ceilRoot_pow hd)) hu

private theorem decode {d u v : ℕ} (hd : d ≠ 0) (hu : 0 < u) (h : ∃ z : ℕ, u * v = z^d) :
    v = complement d u * (Nat.nthRoot d (v / complement d u))^d := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨t, ht⟩ := (Nat.dvd_pow_iff_ceilRoot_dvd hd).mp
    (show u ∣ z^d from ⟨v, hz.symm⟩)
  have hc : u * complement d u = (Nat.ceilRoot d u)^d :=
    Nat.mul_div_cancel' (Nat.dvd_ceilRoot_pow hd)
  have hv : v = complement d u * t^d := by
    apply Nat.eq_of_mul_eq_mul_left hu
    rw [← mul_assoc, hc, hz, ht, mul_pow]
  have hquot : v / complement d u = t^d := by rw [hv, Nat.mul_div_cancel_left _ (complement_pos hd hu)]
  rwa [hquot, Nat.nthRoot_pow hd]

/-- The bound on the number of partner inputs is uniform in the positive multiplier. -/
theorem uniform_card_bound {d u A : ℕ} (hd : d ≠ 0) (hu : 0 < u) (hg : StrictMonoOn (countAt d) (Set.Ici A)) (N : ℕ) :
    (inputsThrough d u N).card ≤ A + Nat.nthRoot d (countAt d N) + 1 := by
  classical
  let S := inputsThrough d u N
  let T := S.filter (A ≤ ·)
  let f := fun y => Nat.nthRoot d (countAt d y / complement d u)
  have hsub : S ⊆ Finset.range A ∪ T := by
    intro y hy
    by_cases h : A ≤ y
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  have hcard : T.card ≤ (Finset.range (Nat.nthRoot d (countAt d N) + 1)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro y hy
      obtain ⟨hyS, _⟩ := Finset.mem_filter.mp (show y ∈ T from hy)
      obtain ⟨hyI, _⟩ := Finset.mem_filter.mp (show y ∈ inputsThrough d u N from hyS)
      have hcount : countAt d y ≤ countAt d N :=
        Nat.monotone_primeCounting (Nat.pow_le_pow_left (Finset.mem_Icc.mp hyI).2 d)
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      apply (Nat.le_nthRoot_iff hd).mpr
      exact (Nat.pow_nthRoot_le (.inl hd)).trans ((Nat.div_le_self _ _).trans hcount)
    · intro a ha b hb he
      obtain ⟨haS, haA⟩ := Finset.mem_filter.mp (show a ∈ T from ha)
      obtain ⟨hbS, hbA⟩ := Finset.mem_filter.mp (show b ∈ T from hb)
      obtain ⟨_, za⟩ := Finset.mem_filter.mp (show a ∈ inputsThrough d u N from haS)
      obtain ⟨_, zb⟩ := Finset.mem_filter.mp (show b ∈ inputsThrough d u N from hbS)
      exact hg.injOn haA hbA ((decode hd hu za).trans
        ((congrArg (fun t => complement d u * t^d) he).trans (decode hd hu zb).symm))
  have h := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left hcard _))
  simpa [Nat.add_assoc] using h

/-- All ordered pairs with both original inputs bounded. -/
noncomputable def pairsThrough (d M N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 N)).filter
    fun p => ∃ z : ℕ, countAt d p.1 * countAt d p.2 = z^d

/-- The rectangular bound is uniform in the length of the first side. -/
theorem rectangle_bound {d A : ℕ} (hd : d ≠ 0) (hg : StrictMonoOn (countAt d) (Set.Ici A)) (M N : ℕ) :
    (pairsThrough d M N).card ≤ M * (A + Nat.nthRoot d (countAt d N) + 1) := by
  classical
  have hf : (pairsThrough d M N).card =
      ∑ x ∈ Finset.Icc 2 M, (inputsThrough d (countAt d x) N).card := by
    simp only [pairsThrough, inputsThrough, Finset.card_eq_sum_ones, Finset.sum_filter,
      Finset.sum_product]
  rw [hf]
  calc
    _ ≤ ∑ _x ∈ Finset.Icc 2 M, (A + Nat.nthRoot d (countAt d N) + 1) := by
      apply Finset.sum_le_sum
      intro x hx
      have htwo := (Finset.mem_Icc.mp hx).1
      have hpos : 0 < countAt d x := (by decide : 0 < Nat.primeCounting 2).trans_le
        (Nat.monotone_primeCounting (htwo.trans (Nat.le_self_pow hd x)))
      exact uniform_card_bound hd hpos hg N
    _ ≤ _ := by
      have hM : (Finset.Icc 2 M).card ≤ M := by rw [Nat.card_Icc]; omega
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      exact Nat.mul_le_mul_right _ hM

/-- For each fixed exponent at least three, the fraction tends to zero, even when the
first side of the rectangle varies arbitrarily. -/
theorem rectangle_density_zero {d : ℕ} (hd : 3 ≤ d) (M : ℕ → ℕ)
    (hM : ∀ᶠ N in atTop, 0 < M N)
    (hprimes : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧
      x - x^(21/40 : ℝ) ≤ p ∧ (p : ℝ) ≤ x) :
    Tendsto (fun N : ℕ => ((pairsThrough d (M N) N).card : ℝ) / ((M N : ℝ) * N))
      atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := eventually_strict_of_short_intervals hd hprimes
  have hd0 : d ≠ 0 := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have hc : Tendsto (fun N : ℕ => ((A : ℝ)+1) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hr := (prime_ratio_zero hd0).rpow_const_nhds_zero (inv_pos.mpr hdpos)
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _
    (by simpa only [add_zero] using hc.add hr)
  filter_upwards [eventually_ge_atTop 1, hM] with N hN hm
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmpos : (0 : ℝ) < M N := by exact_mod_cast hm
  have hb := (Nat.cast_le (α := ℝ)).mpr (rectangle_bound hd0 hA (M N) N)
  push_cast at hb
  have hroot : (Nat.nthRoot d (countAt d N) : ℝ) ≤ (countAt d N : ℝ)^((d : ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hdpos).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.pow_nthRoot_le (.inl hd0) : (Nat.nthRoot d (countAt d N))^d ≤ _)
  change _ ≤ ((A : ℝ)+1)/N + ((countAt d N : ℝ)/(N : ℝ)^d)^((d : ℝ)⁻¹)
  rw [Real.div_rpow (by positivity) (by positivity), Real.pow_rpow_inv_natCast hn.le hd0, ← add_div]
  apply (div_le_div_iff₀ (by positivity) hn).mpr
  nlinarith [mul_nonneg (show 0 ≤ (M N : ℝ) * (N : ℝ) by positivity) (sub_nonneg.mpr hroot),
    mul_nonneg hn.le (sub_nonneg.mpr hb)]

/-- Ordered solution pairs in the square [2,N]² have density zero for each fixed d ≥ 3. -/
theorem pair_density_zero {d : ℕ} (hd : 3 ≤ d)
    (hprimes : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧
      x - x^(21/40 : ℝ) ≤ p ∧ (p : ℝ) ≤ x) :
    Tendsto (fun N : ℕ => ((pairsThrough d N N).card : ℝ) / (N : ℝ)^2) atTop (𝓝 0) := by
  simpa only [id_eq, pow_two] using rectangle_density_zero hd id (eventually_ge_atTop 1) hprimes

#print axioms eventually_strict_of_short_intervals
#print axioms uniform_card_bound
#print axioms rectangle_bound
#print axioms rectangle_density_zero
#print axioms pair_density_zero
end SunPowerProduct
