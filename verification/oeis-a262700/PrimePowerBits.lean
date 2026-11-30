import Mathlib

/-! Recover the number of prime powers up to N from a polynomial in 2^(ω(n)-1). -/

namespace PrimePowerBits

open Finset

def triangular (d : ℕ) : ℕ := ∑ j ∈ range d, (j + 1)

def powerFilter (d : ℕ) (w : ℤ) : ℤ := ∏ j ∈ range d, (w - 2 ^ (j + 1))

theorem odd_filter_at_one (d : ℕ) : Odd (powerFilter d 1) := by
  induction d with
  | zero => simp [powerFilter]
  | succ d ih =>
    rw [powerFilter, prod_range_succ, ← powerFilter]
    exact ih.mul (Odd.sub_even odd_one (Even.pow_of_ne_zero (show Even (2 : ℤ) by decide) (by omega)))

theorem high_power_divides (d e : ℕ) (h : d ≤ e) :
    (2 : ℤ) ^ triangular d ∣ powerFilter d (2 ^ e) := by
  induction d with
  | zero => simp [powerFilter, triangular]
  | succ d ih =>
    rw [powerFilter, prod_range_succ, ← powerFilter, triangular, sum_range_succ,
      ← triangular, pow_add]
    apply mul_dvd_mul (ih (by omega))
    exact dvd_sub (pow_dvd_pow _ h) (dvd_refl _)

theorem primePower_filter_divisibility (d e : ℕ) (he : 0 < e) :
    (2 : ℤ) ^ triangular d ∣ powerFilter d (2 ^ e) := by
  by_cases h : d ≤ e
  · exact high_power_divides d e h
  · have zero : powerFilter d (2 ^ e) = 0 := by
      apply prod_eq_zero (mem_range.mpr (by omega : e-1 < d))
      simp [show e - 1 + 1 = e by omega]
    rw [zero]
    exact dvd_zero _

/-- Weight supplied by the unordered coprime factor pairs for each n ≥ 2. -/
def weight (n : ℕ) : ℤ := 2 ^ (n.primeFactors.card - 1)

theorem primePower_count_bits (d k N : ℕ) (h : k ≤ triangular d) :
    (∑ n ∈ Icc 2 N, (powerFilter d (weight n) : ZMod (2 ^ k))) =
      (powerFilter d 1 : ZMod (2 ^ k)) * (((Icc 2 N).filter IsPrimePow).card : ZMod (2 ^ k)) := by
  rw [← Finset.sum_boole IsPrimePow (Icc 2 N), Finset.mul_sum]
  apply sum_congr rfl
  intro n hn
  by_cases hp : IsPrimePow n
  · simp [hp, weight, isPrimePow_iff_card_primeFactors_eq_one.mp hp]
  · have hc := Finset.one_lt_card_iff_nontrivial.mpr
        ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (mem_Icc.mp hn).1).mp hp)
    rw [if_neg hp, mul_zero]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    push_cast
    exact (pow_dvd_pow (2 : ℤ) h).trans (primePower_filter_divisibility d _ (by omega))

theorem four_term_filter (w : ℤ) :
    192 * (w : ZMod 256) + 200 * w ^ 2 + 134 * w ^ 3 + 243 * w ^ 4 =
      243 * (powerFilter 4 w : ZMod 256) := by
  simp [powerFilter, prod_range_succ]
  have h : (256 : ZMod 256) = 0 := by decide
  linear_combination (-972 + 912 * (w : ZMod 256) - 265 * (w : ZMod 256)^2 +
    29 * (w : ZMod 256)^3) * h

theorem primePower_mod256 (N : ℕ) :
    (∑ n ∈ Icc 2 N, (192 * (weight n : ZMod 256) + 200 * weight n ^ 2 +
      134 * weight n ^ 3 + 243 * weight n ^ 4)) =
      (((Icc 2 N).filter IsPrimePow).card : ZMod 256) := by
  have h := primePower_count_bits 4 8 N (by decide)
  change (∑ n ∈ Icc 2 N, (powerFilter 4 (weight n) : ZMod 256)) =
      (powerFilter 4 1 : ZMod 256) * _ at h
  simp_rw [four_term_filter]
  rw [← Finset.mul_sum, h, ← mul_assoc, show (243 : ZMod 256) * (powerFilter 4 1 : ZMod 256) = 1 by decide,
    one_mul]

/-- Every square in the published 224-bit enclosure has one of sixteen residues. -/
theorem ten_billion_square_residue {n m : ℕ}
    (hl : 109778913489828302543747043369093853212 ≤ n)
    (hu : n ≤ 109778913489828303110573353482359918563) (hn : n = m ^ 2) :
    n % 256 ∈ (range 16).image (fun r : ℕ => r*r) := by
  subst n
  have hm : 10477543294581430769 ≤ m := by
    by_contra! h
    have h' := Nat.pow_le_pow_left (by omega : m ≤ 10477543294581430768) 2
    norm_num at h'
    omega
  have hm' : m ≤ 10477543294581430795 := by
    by_contra! h
    have h' := Nat.pow_le_pow_left (by omega : 10477543294581430796 ≤ m) 2
    norm_num at h'
    omega
  interval_cases m <;> decide

end PrimePowerBits

#print axioms PrimePowerBits.odd_filter_at_one
#print axioms PrimePowerBits.primePower_count_bits
#print axioms PrimePowerBits.primePower_mod256
#print axioms PrimePowerBits.ten_billion_square_residue
