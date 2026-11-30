import PrimeRatio
import LocalPrimePowers

/-! The number of primes through `x^4` lies strictly between adjacent powers of `x`. -/

namespace QuarticInputPowers

open QuarticPrimeRatio QuarticPrimeSieve

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

private theorem below_fourth {x : ℕ} (hx : 2 ≤ x) : (x^4).primeCounting < x^4 := by
  have hN : 16 ≤ x^4 := le_trans (by decide : 16 ≤ 2^4) (Nat.pow_le_pow_left hx 4)
  have h := Nat.primeCounting_add_le (a := 2) (k := 2) (by decide) le_rfl (x^4-2)
  rw [show 2+(x^4-2) = x^4 by omega, show Nat.primeCounting 2 = 1 by decide +kernel,
      show Nat.totient 2 = 1 by decide +kernel, one_mul] at h
  omega

private theorem cube_block {u x v : ℕ} (hu : u ≤ x) (hv : x ≤ v)
    (hc : v^3 < (u^4).primeCounting) : x^3 < (x^4).primeCounting :=
  (Nat.pow_le_pow_left hv 3).trans_lt (hc.trans_le
    (Nat.monotone_primeCounting (Nat.pow_le_pow_left hu 4)))

private theorem cube_from_32 {x : ℕ} (hx : 32 ≤ x) : x^3 < (x^4).primeCounting := by
  have hx' : (32 : ℝ) ≤ x := by exact_mod_cast hx
  have xpos : 0 < (x : ℝ) := by linarith
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (x : ℝ)/32)
  rw [Real.log_div xpos.ne' (by norm_num)] at hlog
  have hb : Real.log 32 < (7 : ℝ)/2 := by
    rw [show (32 : ℝ) = 2^5 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have hs : 8*Real.log x ≤ (x : ℝ) := by linarith
  have hc : (x : ℝ)^3 < ((x^4).primeCounting : ℝ) := by
    apply lt_of_mul_lt_mul_right (a := (x : ℝ))
    · nlinarith only [quartic_log_lower (show 2 ≤ x by omega),
        mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ((x^4).primeCounting : ℝ))]
    · positivity
  exact_mod_cast hc

/-- The cube and the prime count cross between inputs six and seven. -/
theorem cube_lt_count {x : ℕ} (hx : 7 ≤ x) : x^3 < (x^4).primeCounting := by
  by_cases h : x ≤ 11
  · interval_cases x <;> rw [← count_eq _ (by decide)] <;> decide +kernel
  by_cases h₁ : x ≤ 13
  · exact cube_block (u := 12) (v := 13) (by omega) h₁
      (by rw [← count_eq _ (by decide)]; decide +kernel)
  by_cases h₂ : x ≤ 15
  · exact cube_block (u := 14) (v := 15) (by omega) h₂
      (by rw [← count_eq _ (by decide)]; decide +kernel)
  by_cases h₃ : x ≤ 18
  · exact cube_block (u := 16) (v := 18) (by omega) h₃
      (by rw [← count_eq _ (by decide)]; decide +kernel)
  by_cases h₄ : x ≤ 23
  · exact cube_block (u := 19) (v := 23) (by omega) h₄
      (by rw [← count_eq _ (by decide)]; decide +kernel)
  by_cases h₅ : x ≤ 28
  · exact cube_block (u := 24) (v := 28) (by omega) h₅
      (by rw [← count_eq _ (by decide)]; decide +kernel)
  by_cases h₆ : x ≤ 31
  · exact cube_block (u := 29) (v := 31) (by omega) h₆ (by rw [count_29]; decide)
  exact cube_from_32 (by omega)

theorem small_interval {x : ℕ} (hx : 2 ≤ x) (hu : x ≤ 6) :
    x^2 < (x^4).primeCounting ∧ (x^4).primeCounting < x^3 := by
  interval_cases x <;> rw [← count_eq _ (by decide)] <;> decide +kernel

private theorem ne_power_of_between {x C k : ℕ} (hx : 2 ≤ x)
    (lo : x^k < C) (hi : C < x^(k+1)) (j : ℕ) : C ≠ x^j := by
  by_cases hj : j ≤ k
  · exact ne_of_gt ((Nat.pow_le_pow_right (by omega : 0 < x) hj).trans_lt lo)
  · exact ne_of_lt (hi.trans_le (Nat.pow_le_pow_right (by omega : 0 < x) (by omega : k+1 ≤ j)))

/-- No nonnegative integer power of the input equals the prime count. -/
theorem count_ne_input_power {x : ℕ} (hx : 2 ≤ x) (j : ℕ) : (x^4).primeCounting ≠ x^j := by
  by_cases hu : x ≤ 6
  · obtain ⟨lo, hi⟩ := small_interval hx hu
    exact ne_power_of_between hx lo hi j
  · exact ne_power_of_between hx (cube_lt_count (by omega)) (below_fourth hx) j

/-- In particular, no candidate square root can be any power of its input. -/
theorem hit_root_ne_input_power {x m : ℕ} (hx : 2 ≤ x) (hm : (x^4).primeCounting = m^2)
    (k : ℕ) : m ≠ x^k := by
  rintro rfl
  exact count_ne_input_power hx (k*2) (by simpa only [pow_mul] using hm)

/-- A common-base hit gives a finite range for the base when the input exponent is fixed. -/
theorem common_base_cutoff {a r s : ℕ} (ha : 2 ≤ a) (hr : 1 ≤ r)
    (hit : ((a^r)^4).primeCounting = (a^s)^2) : s < 2*r ∧ a < 8*r := by
  have hx : 2 ≤ a^r := ha.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < a) hr)
  have he : a^(s*2) < a^(r*4) := by simpa only [pow_mul, hit] using below_fourth hx
  have hs : s < 2*r := by
    by_contra! h
    exact (not_le_of_gt he) (Nat.pow_le_pow_right (by omega) (by omega : r*4 ≤ s*2))
  refine ⟨hs, ?_⟩
  have hnum : (a^s)^2*a^2 ≤ (a^r)^4 := by
    simpa only [pow_add, pow_mul] using
      (Nat.pow_le_pow_right (n := a) (by omega) (by omega : s*2+2 ≤ r*4))
  have hc := quartic_log_lower hx
  rw [hit] at hc
  push_cast at hc
  rw [Real.log_pow] at hc
  have hnum' : ((a : ℝ)^s)^2*(a : ℝ)^2 ≤ ((a : ℝ)^r)^4 := by exact_mod_cast hnum
  have hab : (a : ℝ)^2 < 8*(r : ℝ)*Real.log a := by
    apply lt_of_mul_lt_mul_left (a := ((a : ℝ)^s)^2)
    · nlinarith only [hnum', hc]
    · positivity
  have hpos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have rr : 0 ≤ 8*(r : ℝ) := by positivity
  have hb : (a : ℝ) < 8*(r : ℝ) := by
    apply lt_of_mul_lt_mul_right (a := (a : ℝ))
    · nlinarith only [hab, mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) rr, rr]
    · exact hpos.le
  exact_mod_cast hb

#print axioms common_base_cutoff
#print axioms count_ne_input_power
#print axioms hit_root_ne_input_power

end QuarticInputPowers
