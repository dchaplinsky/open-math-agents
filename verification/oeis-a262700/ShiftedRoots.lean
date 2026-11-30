import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

namespace QuarticShiftedRoots

/-- Two distinct natural counts have an integral difference of square roots
exactly when both counts are perfect squares. -/
theorem integral_root_difference {a b : ℕ} (hab : a < b) :
    (∃ k : ℤ, Real.sqrt b - Real.sqrt a = (k : ℝ)) ↔ IsSquare a ∧ IsSquare b := by
  constructor
  · rintro ⟨k, hk⟩
    have ha : 0 ≤ (a : ℝ) := by positivity
    have hb : 0 ≤ (b : ℝ) := by positivity
    have hpos : 0 < (k : ℝ) := by
      rw [← hk]
      exact sub_pos.mpr (Real.sqrt_lt_sqrt ha (by exact_mod_cast hab))
    let r : ℚ := ((b : ℚ) - a - k^2)/(2*k)
    have hroot : Real.sqrt b = Real.sqrt a + k := by linarith
    have hr : (r : ℝ) = Real.sqrt a := by
      dsimp [r]
      push_cast
      apply (div_eq_iff (by positivity)).mpr
      have hh := congrArg (fun t : ℝ => t^2) hroot
      nlinarith only [hh, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have rational_root (n : ℕ) (u : ℚ) (hu : (u : ℝ) = Real.sqrt n) : IsSquare n := by
      by_contra h
      exact (irrational_sqrt_natCast_iff.mpr h) ⟨u, hu⟩
    refine ⟨rational_root a r hr, rational_root b (r+k) ?_⟩
    push_cast
    rw [hr, hroot]
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨(v : ℤ) - u, ?_⟩
    simp [hu, hv, ← sq, Real.sqrt_sq]

/-- Polynomial antiderivative of the pieces in the discrete area calculation. -/
private theorem parabolic_sum (r : ℚ) (n : ℕ) :
    12 * (∑ j ∈ Finset.range n, (j : ℚ)*(r-j)^2) =
      6*r^2*n*(n-1) - 4*r*n*(n-1)*(2*n-1) + 3*(n : ℚ)^2*(n-1)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- At the transition parameter 1/2, the allowed polygon area on the mesh of R
steps is 23/24 plus its exact finite-mesh correction. -/
theorem critical_grid_area (R : ℕ) (h : 0 < R) :
    1 - (∑ j ∈ Finset.range R, (j : ℚ)*((R : ℚ)-j)^2)/(2*(R : ℚ)^4) =
      23/24 + 1/(24*(R : ℚ)^2) := by
  have hh : (∑ j ∈ Finset.range R, (j : ℚ)*((R : ℚ)-j)^2) =
      (R : ℚ)^2*((R : ℚ)^2-1)/12 := by
    linear_combination (1/12 : ℚ) * parabolic_sum (R : ℚ) R
  rw [hh]
  have hr : (R : ℚ) ≠ 0 := by positivity
  field_simp
  ring

end QuarticShiftedRoots

#print axioms QuarticShiftedRoots.integral_root_difference
#print axioms QuarticShiftedRoots.critical_grid_area
