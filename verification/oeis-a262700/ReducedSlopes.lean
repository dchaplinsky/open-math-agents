import PrimeRatio

/-! Finite bounds for the reduced slope of an input and a possible square root. -/
namespace QuarticReducedSlopes
open QuarticPrimeRatio

/-- This inequality applies to any representation of the slope, including its reduced one. -/
theorem square_slope_bound {x m p q : ℕ} (hx : 2 ≤ x) (hq : 0 < q)
    (hit : (x^4).primeCounting = m^2) (slope : q*m = p*x) :
    ((q : ℝ)*x)^2 < 8*(p : ℝ)^2*Real.log x := by
  have hc := quartic_log_lower hx
  rw [hit, Nat.cast_pow] at hc
  have he : (q : ℝ)*m = (p : ℝ)*x := by exact_mod_cast slope
  have hsq : (q : ℝ)^2*(m : ℝ)^2 = (p : ℝ)^2*(x : ℝ)^2 := by
    calc
      _ = ((q : ℝ)*m)^2 := (mul_pow ..).symm
      _ = ((p : ℝ)*x)^2 := by rw [he]
      _ = _ := mul_pow ..
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  apply lt_of_mul_lt_mul_right (a := (x : ℝ)^2)
  · calc
      ((q : ℝ)*x)^2 * (x : ℝ)^2 = (q : ℝ)^2 * (x : ℝ)^4 := by ring
      _ < (q : ℝ)^2 * (8*(m : ℝ)^2*Real.log x) :=
        mul_lt_mul_of_pos_left hc (sq_pos_of_pos hq')
      _ = 8*(p : ℝ)^2*Real.log x*(x : ℝ)^2 := by
        linear_combination 8 * Real.log x * hsq
  · positivity

/-- To bound the input on a slope, it suffices to check a logarithm at one endpoint. -/
theorem cutoff {x m p q : ℕ} (hx : 2 ≤ x) (hq : 0 < q)
    (hit : (x^4).primeCounting = m^2) (slope : q*m = p*x)
    {B M : ℝ} (hB : 0 < B) (hM : 1 ≤ M) (hlog : Real.log B ≤ M)
    (hsize : 8*(p : ℝ)^2*M ≤ B^2) : (x : ℝ) < B := by
  by_contra! h
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hx' : (0 : ℝ) < x := hB.trans_le h
  have hr : 1 ≤ (x : ℝ)/B := (one_le_div hB).2 h
  have hu := Real.log_le_sub_one_of_pos (div_pos hx' hB)
  rw [Real.log_div hx'.ne' hB.ne'] at hu
  have hl : Real.log x ≤ M*((x : ℝ)/B) := by
    nlinarith only [hu, hlog, mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hr)]
  have hs := square_slope_bound hx hq hit slope
  have hl' : 8*(p : ℝ)^2*Real.log x ≤ B^2*((x : ℝ)/B) := calc
    _ ≤ 8*(p : ℝ)^2*(M*((x : ℝ)/B)) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = (8*(p : ℝ)^2*M)*((x : ℝ)/B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsize (by positivity)
  have ha : B^2*((x : ℝ)/B) = B*x := by field_simp
  have hb : (x : ℝ)^2 ≤ ((q : ℝ)*x)^2 := by
    gcongr
    simpa using mul_le_mul_of_nonneg_right hq' hx'.le
  nlinarith only [hs, hl', ha, hb, mul_nonneg (sub_nonneg.mpr h) hx'.le]

/-- Every solution of numerator at most 150,000 occurs in this finite triangle. -/
theorem finite_triangle {x m p q : ℕ} (hx : 2 ≤ x) (hq : 0 < q) (hp : p ≤ 150000)
    (hit : (x^4).primeCounting = m^2) (slope : q*m = p*x) : q*x < 11*p := by
  have hp' : (p : ℝ) ≤ 150000 := by exact_mod_cast hp
  have hp2 : (p : ℝ)^2 ≤ 150000^2 := by gcongr
  have hb : Real.log (2097152 : ℝ) < 15 := by
    rw [show (2097152 : ℝ) = 2^21 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have hc : (x : ℝ) < 2097152 :=
    cutoff hx hq hit slope (by norm_num) (by norm_num : (1 : ℝ) ≤ 15) hb.le (by nlinarith only [hp2])
  have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hl := (Real.log_lt_log hx' hc).trans hb
  have hs := square_slope_bound hx hq hit slope
  have hu : ((q : ℝ)*x)^2 < (11*(p : ℝ))^2 := by
    nlinarith only [hs, mul_le_mul_of_nonneg_left hl.le (sq_nonneg (p : ℝ)), sq_nonneg (p : ℝ)]
  have ht : (q : ℝ)*x < 11*(p : ℝ) := by
    by_contra! he
    exact (not_le_of_gt hu) (by gcongr)
  exact_mod_cast ht


/-- Clearing a multiple of the slope denominator gives an integer ordinate. -/
theorem clear_slope {x m p q D : ℕ} (hx : 0 < x) (hdiv : q ∣ D)
    (slope : q*m = p*x) : ∃ k : ℤ, (D : ℝ)*((m : ℝ)/x) = k := by
  obtain ⟨c, rfl⟩ := hdiv
  refine ⟨(c*p : ℕ), ?_⟩
  have he : (q : ℝ)*m = (p : ℝ)*x := by exact_mod_cast slope
  push_cast
  field_simp
  linear_combination (c : ℝ) * he

/-- A nonzero three-point determinant has absolute value at least the reciprocal
of a common denominator of its three ordinates. -/
theorem determinant_spacing {a b D : ℕ} {r s t : ℝ} (hr : ∃ k : ℤ, (D : ℝ)*r = k)
    (hs : ∃ k : ℤ, (D : ℝ)*s = k) (ht : ∃ k : ℤ, (D : ℝ)*t = k)
    (hD : 0 < D) (hne : (b : ℝ)*r-(a+b)*s+a*t ≠ 0) :
    1 ≤ (D : ℝ)*|(b : ℝ)*r-(a+b)*s+a*t| := by
  obtain ⟨i, hi⟩ := hr
  obtain ⟨j, hj⟩ := hs
  obtain ⟨k, hk⟩ := ht
  let z : ℤ := (b : ℤ)*i-(a+b)*j+a*k
  have hz : (D : ℝ)*((b : ℝ)*r-(a+b)*s+a*t) = z := by
    dsimp [z]
    push_cast
    linear_combination (b : ℝ)*hi - ((a : ℝ)+b)*hj + (a : ℝ)*hk
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hz' : z ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hz
    exact hne ((mul_eq_zero.mp hz).resolve_left hd.ne')
  have hab : (1 : ℤ) ≤ |z| := by
    rcases lt_or_gt_of_ne hz' with h|h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  rw [← abs_of_pos hd, ← abs_mul, hz, ← Int.cast_abs]
  exact_mod_cast hab

#print axioms clear_slope
#print axioms determinant_spacing

#print axioms square_slope_bound
#print axioms cutoff
#print axioms finite_triangle
end QuarticReducedSlopes
