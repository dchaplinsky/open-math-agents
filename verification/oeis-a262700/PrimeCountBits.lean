import Mathlib

/-! Recover finitely many bits of a sum of parity indicators from the sizes of its fibers. -/

namespace PrimeCountBits

open Finset

/-- The first k nonconstant terms of the Newton expansion of the oddness indicator. -/
def paritySum (R : Type*) [CommRing R] (k n : ℕ) : R :=
  ∑ j ∈ range k, (-2 : R) ^ j * (n.choose (j + 1) : R)

theorem paritySum_adjacent (R : Type*) [CommRing R] (k n : ℕ) :
    paritySum R k (n + 1) + paritySum R k n = 1 - (-2 : R) ^ k * (n.choose k : R) := by
  induction k with
  | zero => simp [paritySum]
  | succ k ih =>
    have expand (t : ℕ) : paritySum R (k + 1) t =
        paritySum R k t + (-2 : R) ^ k * (t.choose (k + 1) : R) := by
      simp [paritySum, sum_range_succ]
    rw [expand, expand, Nat.choose_succ_succ]
    push_cast
    linear_combination ih

theorem paritySum_eq_mod_two (k n : ℕ) :
    paritySum (ZMod (2 ^ k)) k n = (↑(n % 2) : ZMod (2 ^ k)) := by
  have zeroPower : (-2 : ZMod (2 ^ k)) ^ k = 0 := by
    rw [show (-2 : ZMod (2 ^ k)) = -1 * 2 by ring, mul_pow]
    have h : (2 : ZMod (2 ^ k)) ^ k = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ k)
    rw [h, mul_zero]
  induction n with
  | zero => simp [paritySum]
  | succ n ih =>
    have a := paritySum_adjacent (ZMod (2 ^ k)) k n
    rw [zeroPower, zero_mul, sub_zero, ih] at a
    have b : (n + 1) % 2 + n % 2 = 1 := by omega
    have c : (↑((n + 1) % 2) : ZMod (2 ^ k)) + ↑(n % 2) = 1 := by
      rw [← Nat.cast_add, b, Nat.cast_one]
    exact add_right_cancel (a.trans c.symm)

/-- Sum a pointwise witness for membership in a finite set modulo any power of two. -/
theorem count_from_fibers {α : Type*} (s : Finset α) (w : α → ℕ)
    (p : α → Prop) [DecidablePred p] (k : ℕ)
    (hw : ∀ x ∈ s, w x % 2 = if p x then 1 else 0) :
    (∑ x ∈ s, paritySum (ZMod (2 ^ k)) k (w x)) = ((s.filter p).card : ZMod (2 ^ k)) := by
  calc
    _ = ∑ x ∈ s, if p x then (1 : ZMod (2 ^ k)) else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [paritySum_eq_mod_two, hw x hx]
      split <;> simp
    _ = _ := Finset.sum_boole p s

/-- A degree-d integer polynomial whose values at even arguments share a large power of two. -/
def evenProduct (d w : ℕ) : ℕ := ∏ j ∈ range d, (w + 2 * j)

theorem evenProduct_double (d z : ℕ) :
    evenProduct d (2 * z) = 2 ^ d * z.ascFactorial d := by
  induction d with
  | zero => simp [evenProduct]
  | succ d ih =>
    rw [evenProduct, prod_range_succ, ← evenProduct, ih, Nat.ascFactorial_succ, pow_succ]
    ring

theorem odd_evenProduct_one (d : ℕ) : Odd (evenProduct d 1) := by
  induction d with
  | zero => simp [evenProduct]
  | succ d ih =>
    rw [evenProduct, prod_range_succ, ← evenProduct]
    exact ih.mul ⟨d, by omega⟩

theorem evenProduct_vanishes {d k w : ℕ} (h : 2 ^ k ∣ 2 ^ d * d.factorial)
    (hw : Even w) : (evenProduct d w : ZMod (2 ^ k)) = 0 := by
  obtain ⟨z, hz⟩ := hw
  rw [show w = 2 * z by omega, evenProduct_double]
  apply (ZMod.natCast_eq_zero_iff _ _).2
  exact h.trans (Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_ascFactorial z d))

/-- The multiplier on the right is odd, so this sum determines the count modulo 2^k. -/
theorem count_from_one_or_even {α : Type*} (s : Finset α) (w : α → ℕ)
    (p : α → Prop) [DecidablePred p] {d k : ℕ} (hdk : 2 ^ k ∣ 2 ^ d * d.factorial)
    (hw : ∀ x ∈ s, if p x then w x = 1 else Even (w x)) :
    (∑ x ∈ s, (evenProduct d (w x) : ZMod (2 ^ k))) =
      (evenProduct d 1 : ZMod (2 ^ k)) * ((s.filter p).card : ZMod (2 ^ k)) := by
  rw [← Finset.sum_boole p s, Finset.mul_sum]
  apply sum_congr rfl
  intro x hx
  have h := hw x hx
  by_cases hp : p x
  · simp [hp] at h
    simp [hp, h]
  · simp [hp] at h
    simp [hp, evenProduct_vanishes hdk h]

end PrimeCountBits

#print axioms PrimeCountBits.count_from_fibers
#print axioms PrimeCountBits.count_from_one_or_even
