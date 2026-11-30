import Mathlib

/-! Finite inequalities used by the prime-count window estimates in `triangular-window.md`. -/

open Finset

namespace FourthPowerWindow

/-- Charging the low and high terms against the same main-term increment leaves
the unsmoothed total on the high terms whenever the increment covers both costs. -/
theorem absolute_tail_floor (low high : Finset ℕ) (weight radius cost : ℕ → ℝ)
    (q A drift : ℝ) (hA : 0 ≤ A)
    (hd : drift ≤ (∑ i ∈ low, cost i) * A + A)
    (hr : ∀ i ∈ high, weight i - cost i * A ≤ radius i)
    (hq : 1 + (∑ i ∈ low, cost i) + (∑ i ∈ high, cost i) ≤ q) :
    ∑ i ∈ high, weight i ≤ q * A - drift + ∑ i ∈ high, radius i := by
  have hs := Finset.sum_le_sum hr
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hs
  nlinarith only [mul_le_mul_of_nonneg_right hq hA, hd, hs]

/-- Integrating the exponential shift and bounding its two endpoints together
give a cost independent of the width of a nonnegative one-sided window. -/
theorem real_shift_cost (r a : ℝ) (hr : 0 < r) (ha : 0 ≤ a) (ha' : a < 1) :
    min (2 / (1 + a)) (1 / (r * (1-a))) ≤ (2*r+1)/(2*r) := by
  by_cases h : 2*r*(1-a) ≤ 1+a
  · apply (min_le_left _ _).trans
    exact (div_le_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith only [h])
  · apply (min_le_right _ _).trans
    apply (div_le_div_iff₀ (mul_pos hr (by linarith)) (by linarith)).2
    have h' : 2 ≤ (2*r+1)*(1-a) := by nlinarith [lt_of_not_ge h]
    nlinarith only [mul_le_mul_of_nonneg_left h' hr.le]

/-- Every open interval longer than the worst square gap at its upper endpoint
contains a square, provided its lower endpoint is nonnegative. -/
theorem square_in_interval {a b : ℝ} (ha : 0 ≤ a) (hgap : 2 * Real.sqrt b + 1 < b-a) :
    ∃ m : ℕ, a < (m : ℝ)^2 ∧ (m : ℝ)^2 < b := by
  have hab : a ≤ b := by linarith [Real.sqrt_nonneg b]
  let m := ⌊Real.sqrt a⌋₊ + 1
  have hl : Real.sqrt a < (m : ℝ) := by
    simpa [m] using Nat.lt_floor_add_one (Real.sqrt a)
  have hu : (m : ℝ) ≤ Real.sqrt a + 1 := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (Real.sqrt_nonneg a)]
  refine ⟨m, ?_, ?_⟩
  · have h := mul_self_lt_mul_self (Real.sqrt_nonneg a) hl
    nlinarith only [h, Real.sq_sqrt ha]
  · have h := mul_self_le_mul_self (by positivity : 0 ≤ (m : ℝ)) hu
    have hs := Real.sqrt_le_sqrt hab
    nlinarith only [h, hs, Real.sq_sqrt ha, hgap]

/-- The newer enclosure restricts the count modulo 256 to fifteen residues. -/
theorem square_residue {n m : ℕ}
    (hl : 109778913489828302545709278640696281791 ≤ n)
    (hu : n ≤ 109778913489828303108569779011469129287) (hn : n = m^2) :
    n % 256 ∈ (range 15).image (fun r : ℕ => r*r) := by
  subst n
  have hm : 10477543294581430770 ≤ m := by
    by_contra! h
    have hb := Nat.pow_le_pow_left (by omega : m ≤ 10477543294581430769) 2
    norm_num at hb
    omega
  have hm' : m ≤ 10477543294581430795 := by
    by_contra! h
    have hb := Nat.pow_le_pow_left (by omega : 10477543294581430796 ≤ m) 2
    norm_num at hb
    omega
  interval_cases m <;> decide

end FourthPowerWindow

#print axioms FourthPowerWindow.absolute_tail_floor
#print axioms FourthPowerWindow.real_shift_cost
#print axioms FourthPowerWindow.square_in_interval
#print axioms FourthPowerWindow.square_residue
