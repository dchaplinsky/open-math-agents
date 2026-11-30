import Mathlib

/-! An effective upper bound on the exponent in Sun's perfect-power-product equation. -/
namespace SunExponentCutoff

open Real

private theorem log_two_half : (1:ℝ)/2 ≤ log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h ⊢
  linarith

private theorem log_saving {m : ℕ} (hm : 7 ≤ m) :
    log ((m : ℝ)+1) ≤ (m : ℝ)/2 * log 2 := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num only [Nat.cast_ofNat]
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num at *
    linarith [log_two_half]
  | succ m hm ih =>
    have hm' : (7:ℝ) ≤ m := by exact_mod_cast hm
    have hl : log ((m:ℝ)+1+1) ≤ log (((m:ℝ)+1)*(5/4)) := by
      apply Real.log_le_log (by positivity)
      linarith
    rw [Real.log_mul (by positivity) (by norm_num)] at hl
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)
    push_cast
    nlinarith [log_two_half]

private theorem count_lower {x d : ℕ} (hx : 2 ≤ x) (hd : 3 ≤ d) :
    (x : ℝ)^d / 4 ≤ ((x^d).primeCounting : ℝ) * ((d : ℝ) * log x) := by
  have h7 : 7 ≤ x^d := calc
    7 ≤ 2^3 := by decide
    _ ≤ x^3 := Nat.pow_le_pow_left hx _
    _ ≤ x^d := Nat.pow_le_pow_right (by omega) hd
  have hlog := Real.log_pos (show (1:ℝ) < (x^d : ℕ) by exact_mod_cast (show 1 < x^d by omega))
  have h := (div_le_iff₀ hlog).mp (Chebyshev.pi_ge (x^d))
  have hs := log_saving h7
  push_cast at h hs
  rw [Real.log_pow] at h
  nlinarith only [h, hs, mul_nonneg (show 0 ≤ (x:ℝ)^d by positivity)
    (sub_nonneg.mpr log_two_half)]

private theorem log_quarter {t : ℝ} (ht : 16 ≤ t) : log t ≤ t/4 := by
  have ht0 : 0 < t := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < t/8 by positivity)
  rw [Real.log_div ht0.ne' (by norm_num), show (8:ℝ) = 2^3 by norm_num, Real.log_pow] at h
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h
  linarith

/-- The exponential gap between consecutive possible bases beats the polynomial loss from
Chebyshev's lower estimate. -/
private theorem real_gap {a d : ℝ} (ha : 4 ≤ a) (hd : 16*a*log (2*a) ≤ d) :
    16*d^2*a < (a/(a-1))^d := by
  have ha0 : 0 < a := by linarith
  have hprev : 0 < a-1 := by linarith
  have h4 : (1:ℝ) ≤ log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [log_two_half]
  have hlog : 1 ≤ log (2*a) :=
    h4.trans (Real.log_le_log (by norm_num) (by linarith))
  have ht : 16*log (2*a) ≤ d/a := (le_div_iff₀ ha0).mpr (by linarith)
  have ht16 : 16 ≤ d/a := by linarith
  have hd0 : 0 < d := by nlinarith [mul_pos ha0 (show 0 < log (2*a) by linarith)]
  have hdlog : log d = log (d/a) + log a := by rw [Real.log_div hd0.ne' ha0.ne']; ring
  have hl16 : log 16 = 4*log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
  have hlhs : log (16*d^2*a) < d/a := by
    rw [Real.log_mul (by positivity) ha0.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, hdlog, hl16]
    have he := Real.log_mul (by norm_num : (2:ℝ) ≠ 0) ha0.ne'
    have hla := Real.log_nonneg (show 1 ≤ a by linarith)
    linarith [log_quarter ht16]
  have hbase : 1/a ≤ log (a/(a-1)) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos ha0 hprev)
    convert h using 1
    field_simp
    ring
  apply (Real.log_lt_log_iff (by positivity) (Real.rpow_pos_of_pos (div_pos ha0 hprev) _)).mp
  rw [Real.log_rpow (div_pos ha0 hprev)]
  exact hlhs.trans_le (by simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hbase hd0.le)

private theorem count_lt {m : ℕ} (hm : 0 < m) : m.primeCounting < m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m =>
      have h := ih (Nat.zero_lt_succ _)
      change Nat.count Nat.Prime ((m+1)+1) < m+1 at h
      change Nat.count Nat.Prime (((m+1)+1)+1) < (m+1)+1
      rw [Nat.count_succ]
      change Nat.count Nat.Prime (m+2) < m+1 at h
      split <;> omega

/-- Above this explicit threshold the product lies strictly between consecutive dth powers. -/
theorem between_consecutive_powers {x y d : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hd : 3 ≤ d)
    (hcut : 16 * (x*y : ℝ) * log (2*(x*y : ℝ)) ≤ d) :
    (x*y-1)^d < (x^d).primeCounting * (y^d).primeCounting ∧
      (x^d).primeCounting * (y^d).primeCounting < (x*y)^d := by
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := by omega
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ha : (4:ℝ) ≤ (x:ℝ)*y := by exact_mod_cast (show 4 ≤ x*y by nlinarith [Nat.mul_le_mul hx hy])
  have ha1 : 1 ≤ x*y := by nlinarith [Nat.mul_le_mul hx hy]
  have hprev : 0 < (x*y : ℝ)-1 := by linarith
  have hgap := real_gap ha hcut
  rw [Real.rpow_natCast, div_pow] at hgap
  have hsmall := (lt_div_iff₀ (pow_pos hprev d)).mp hgap
  have hlogs : log (x:ℝ) * log y ≤ (x : ℝ)*y :=
    mul_le_mul (Real.log_le_self (by positivity)) (Real.log_le_self (by positivity))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))) (by positivity)
  have hxL := count_lower hx hd
  have hyL := count_lower hy hd
  have hlx : 0 ≤ log (x:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  have hprod := mul_le_mul hxL hyL (by positivity) (by positivity)
  have hh : ((x:ℝ)*y)^d ≤ 16*(d:ℝ)^2*((x:ℝ)*y) *
      (((x^d).primeCounting : ℝ) * (y^d).primeCounting) := calc
    _ ≤ 16*(d:ℝ)^2*(log x * log y) * (((x^d).primeCounting : ℝ) * (y^d).primeCounting) := by
      rw [mul_pow]
      nlinarith only [hprod]
    _ ≤ _ := by gcongr
  constructor
  · have hr : (((x:ℝ)*y)-1)^d < ((x^d).primeCounting : ℝ) * (y^d).primeCounting := by
      apply lt_of_mul_lt_mul_left (a := 16*(d:ℝ)^2*((x:ℝ)*y)) _ (by positivity)
      exact hsmall.trans_le hh
    exact_mod_cast (by simpa [Nat.cast_sub ha1] using hr :
      ((x*y-1 : ℕ):ℝ)^d < ((x^d).primeCounting : ℝ) * (y^d).primeCounting)
  · rw [mul_pow]
    exact (Nat.mul_le_mul_right _ (count_lt (pow_pos hx0 d)).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (count_lt (pow_pos hy0 d)) (pow_pos hx0 d))

theorem no_root_above_cutoff {x y d : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hd : 3 ≤ d)
    (hcut : 16 * (x*y : ℝ) * log (2*(x*y : ℝ)) ≤ d) (z : ℕ) :
    (x^d).primeCounting * (y^d).primeCounting ≠ z^d := by
  obtain ⟨hl, hu⟩ := between_consecutive_powers hx hy hd hcut
  rcases le_or_gt z (x*y-1) with hz | hz
  · exact ne_of_gt ((Nat.pow_le_pow_left hz d).trans_lt hl)
  · exact ne_of_lt (hu.trans_le (Nat.pow_le_pow_left (by omega : x*y ≤ z) d))

#print axioms between_consecutive_powers
#print axioms no_root_above_cutoff
end SunExponentCutoff
