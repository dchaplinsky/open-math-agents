import Mathlib

/-! Sparsity of fourth-power products when one prime count is fixed. -/
namespace QuarticFixedInput

open Filter Real
open scoped Topology

def countAt (y : ℕ) : ℕ := (y ^ 4).primeCounting

noncomputable def inputsThrough (u N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 N).filter fun y => ∃ z : ℕ, u * countAt y = z ^ 4

private theorem fourth_root_pow (z : ℕ) : (z ^ 4).sqrt.sqrt = z := by
  rw [show z^4 = (z^2)^2 by ring, Nat.sqrt_eq', Nat.sqrt_eq']

/-- Eventual strict increase makes the product root encode the partner input injectively. -/
theorem card_bound {u A : ℕ} (hu : 0 < u) (hg : StrictMonoOn countAt (Set.Ici A)) (N : ℕ) :
    (inputsThrough u N).card ≤ A + (u * countAt N).sqrt.sqrt + 1 := by
  classical
  let S := inputsThrough u N
  let T := S.filter (A ≤ ·)
  let root := fun y => (u * countAt y).sqrt.sqrt
  have hsub : S ⊆ Finset.range A ∪ T := by
    intro y hy
    by_cases h : A ≤ y
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  have hcard : T.card ≤ (Finset.range (root N + 1)).card := by
    apply Finset.card_le_card_of_injOn root
    · intro y hy
      obtain ⟨hyS, _⟩ := Finset.mem_filter.mp (show y ∈ T from hy)
      obtain ⟨hyI, _⟩ := Finset.mem_filter.mp (show y ∈ inputsThrough u N from hyS)
      have h := (Finset.mem_Icc.mp hyI).2
      have hcount := Nat.monotone_primeCounting (Nat.pow_le_pow_left h 4)
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left u hcount)))
    · intro a ha b hb he
      obtain ⟨haS, haA⟩ := Finset.mem_filter.mp (show a ∈ T from ha)
      obtain ⟨hbS, hbA⟩ := Finset.mem_filter.mp (show b ∈ T from hb)
      obtain ⟨_, z, hz⟩ := Finset.mem_filter.mp (show a ∈ inputsThrough u N from haS)
      obtain ⟨_, w, hw⟩ := Finset.mem_filter.mp (show b ∈ inputsThrough u N from hbS)
      have heq : z = w := by simpa only [root, hz, hw, fourth_root_pow] using he
      apply hg.injOn haA hbA
      exact Nat.eq_of_mul_eq_mul_left hu (by rw [hz, hw, heq])
  calc
    S.card ≤ (Finset.range A ∪ T).card := Finset.card_le_card hsub
    _ ≤ (Finset.range A).card + T.card := Finset.card_union_le _ _
    _ ≤ (Finset.range A).card + (Finset.range (root N + 1)).card := Nat.add_le_add_left hcard _
    _ = _ := by simp [root, Nat.add_assoc]

private theorem prime_ratio_zero :
    Tendsto (fun N : ℕ => (countAt N : ℝ) / (N : ℝ)^4) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp ht
  have hup := ht.eventually (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  have hr : Tendsto (fun N : ℕ => (Real.log 4 + 1) / Real.log ((N : ℝ)^4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hr
  filter_upwards [hup, eventually_ge_atTop 2] with N hn hN
  have hpos : 0 < (N : ℝ)^4 := by positivity
  have hfloor : ⌊(N : ℝ)^4⌋₊ = N^4 := by rw [← Nat.cast_pow, Nat.floor_natCast]
  have hd : (countAt N : ℝ) ≤ (Real.log 4 + 1) * (N : ℝ)^4 / Real.log ((N : ℝ)^4) := by
    simpa only [hfloor, countAt] using hn
  calc
    _ ≤ ((Real.log 4 + 1) * (N : ℝ)^4 / Real.log ((N : ℝ)^4)) / (N : ℝ)^4 :=
      div_le_div_of_nonneg_right hd hpos.le
    _ = _ := by field_simp

private theorem nat_fourth_root_le (n : ℕ) :
    (n.sqrt.sqrt : ℝ) ≤ Real.sqrt (Real.sqrt n) := by
  have hroot (k : ℕ) : (k.sqrt : ℝ) ≤ Real.sqrt k := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast (by simpa [pow_two] using Nat.sqrt_le k : k.sqrt ^ 2 ≤ k)
  exact (hroot n.sqrt).trans (Real.sqrt_le_sqrt (hroot n))

/-- If the counts at successive fourth powers eventually increase strictly, for each fixed
    positive multiplier the proportion of partner inputs up to N tends to zero. -/
theorem fixed_input_density_zero {u A : ℕ} (hu : 0 < u) (hg : StrictMonoOn countAt (Set.Ici A)) :
    Tendsto (fun N : ℕ => ((inputsThrough u N).card : ℝ) / N) atTop (𝓝 0) := by
  have hrat : Tendsto (fun N : ℕ => (u : ℝ) * ((countAt N : ℝ) / (N : ℝ)^4)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (u : ℝ))).mul prime_ratio_zero
  have hrs : Tendsto (fun N : ℕ => Real.sqrt (Real.sqrt ((u : ℝ) * ((countAt N : ℝ) /
      (N : ℝ)^4)))) atTop (𝓝 0) := by simpa using hrat.sqrt.sqrt
  have hconst : Tendsto (fun N : ℕ => ((A : ℝ) + 1) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _
    (by simpa only [add_zero] using hconst.add hrs)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc := (Nat.cast_le (α := ℝ)).mpr (card_bound hu hg N)
  push_cast at hc
  have hb := nat_fourth_root_le (u * countAt N)
  push_cast at hb
  have hroot : Real.sqrt (Real.sqrt ((u : ℝ) * ((countAt N : ℝ) / (N : ℝ)^4))) =
      Real.sqrt (Real.sqrt ((u : ℝ) * countAt N)) / N := by
    rw [← mul_div_assoc, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      show (N : ℝ)^4 = ((N : ℝ)^2)^2 by ring, Real.sqrt_sq (by positivity), Real.sqrt_sq hn.le]
  change _ ≤ ((A : ℝ) + 1) / N + _
  rw [hroot, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hn.le

/-- Baker, Harman and Pintz, Theorem 1, is the displayed prime-interval premise. -/
theorem density_zero_of_short_intervals {u : ℕ} (hu : 0 < u)
    (hprimes : ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧
      x - x^(21/40 : ℝ) ≤ p ∧ (p : ℝ) ≤ x) :
    Tendsto (fun N : ℕ => ((inputsThrough u N).card : ℝ) / N) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  obtain ⟨A, hA⟩ := eventually_atTop.1 (ht.eventually hprimes)
  apply fixed_input_density_zero (A := max A 1) hu
  apply strictMonoOn_of_lt_succ Set.ordConnected_Ici
  intro y _ hy _
  change countAt y < countAt (y+1)
  have hyA : max A 1 ≤ y := hy
  have hypos : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  obtain ⟨p, hp, hlo, hhi⟩ := hA (y+1) (by omega)
  push_cast at hlo hhi
  have he : (((y : ℝ)+1)^4)^(21/40 : ℝ) ≤ ((y : ℝ)+1)^3 := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ 3]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hd : 0 < (y : ℝ) * (3*(y : ℝ)^2 + 3*(y : ℝ) + 1) := by positivity
  have hl : y^4 < p := by exact_mod_cast (by nlinarith only [hlo, he, hd] : (y : ℝ)^4 < p)
  have hh : p ≤ (y+1)^4 := by exact_mod_cast hhi
  exact (Nat.count_monotone Nat.Prime (show y^4+1 ≤ p by omega)).trans_lt
    (Nat.count_strict_mono hp (show p < (y+1)^4+1 by omega))

#print axioms card_bound
#print axioms fixed_input_density_zero
#print axioms density_zero_of_short_intervals
end QuarticFixedInput
