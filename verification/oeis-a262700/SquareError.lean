import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace QuarticSquareError

noncomputable def countRoot (n : ℕ) : ℝ := Real.sqrt ((n^4).primeCounting : ℝ)

noncomputable def hits (s : Finset ℕ) : Finset ℕ := by
  classical
  exact s.filter fun n => ∃ m : ℕ, (n^4).primeCounting = m^2

noncomputable def near (s : Finset ℕ) (f : ℕ → ℝ) (ε : ℝ) : Finset ℕ := by
  classical
  exact s.filter fun n => ∃ k : ℤ, |f n - (k : ℝ)| ≤ ε

/-- A square hit outside the comparison function's integer neighborhoods costs at
least ε² in the squared approximation error. -/
theorem square_hits_error (s : Finset ℕ) (f : ℕ → ℝ) {ε : ℝ} (he : 0 < ε) :
    (((hits s).card : ℝ) - ((near s f ε).card : ℝ)) * ε^2 ≤
      ∑ n ∈ s, (countRoot n - f n)^2 := by
  classical
  let H := hits s
  let N := near s f ε
  have hcard : (H.card : ℝ) ≤ ((H \ N).card : ℝ) + (N.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := H) (t := N))
  have hsub : H \ N ⊆ s := fun n hn => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).1
  have hfar (n) (hn : n ∈ H \ N) : ε^2 ≤ (countRoot n - f n)^2 := by
    obtain ⟨inH, outN⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨ins, m, hm⟩ := Finset.mem_filter.mp inH
    have hv : countRoot n = (m : ℝ) := by
      simp [countRoot, hm, Real.sqrt_sq]
    have dist : ε < |f n - (m : ℝ)| := by
      by_contra! h
      apply outN
      exact Finset.mem_filter.mpr ⟨ins, (show ∃ k : ℤ, |f n - (k : ℝ)| ≤ ε from
        ⟨(m : ℤ), by simpa using h⟩)⟩
    calc
      ε^2 ≤ |f n - (m : ℝ)|^2 := pow_le_pow_left₀ he.le dist.le _
      _ = (countRoot n - f n)^2 := by rw [sq_abs, hv]; ring
  calc
    _ ≤ ((H \ N).card : ℝ) * ε^2 :=
      mul_le_mul_of_nonneg_right (by dsimp [H, N] at hcard ⊢; linarith) (sq_nonneg ε)
    _ = ∑ _n ∈ H \ N, ε^2 := by simp
    _ ≤ ∑ n ∈ H \ N, (countRoot n - f n)^2 := Finset.sum_le_sum hfar
    _ ≤ ∑ n ∈ s, (countRoot n - f n)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sq_nonneg _)

#print axioms square_hits_error

private theorem integer_distance {v : ℝ} (z : ℤ) (hv : 0 ≤ v) (hh : v ≤ 1/2) :
    v ≤ |(z : ℝ) - v| := by
  by_cases hz : z ≤ 0
  · have h : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    rw [abs_of_nonpos (by linarith : (z : ℝ) - v ≤ 0)]
    linarith
  · have hone : (1 : ℤ) ≤ z := by omega
    have h : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hone
    rw [abs_of_nonneg (by linarith : 0 ≤ (z : ℝ) - v)]
    linarith

/-- If three integers approximate the values at three abscissae, an integer
linear combination of the values between zero and one half forces an error. -/
theorem three_integer_errors (a b : ℕ) (i j k : ℤ) (u v w e : ℝ)
    (hu : |(i : ℝ) - u| ≤ e) (hv : |(j : ℝ) - v| ≤ e) (hw : |(k : ℝ) - w| ≤ e)
    (hlo : 0 ≤ b*u - ((a : ℝ)+b)*v + a*w)
    (hhi : b*u - ((a : ℝ)+b)*v + a*w ≤ 1/2) :
    b*u - ((a : ℝ)+b)*v + a*w ≤ 2*((a : ℝ)+b)*e := by
  let z : ℤ := b*i - ((a : ℤ)+b)*j + a*k
  have H := integer_distance z hlo hhi
  apply H.trans
  obtain ⟨il, ir⟩ := abs_le.mp hu
  obtain ⟨jl, jr⟩ := abs_le.mp hv
  obtain ⟨kl, kr⟩ := abs_le.mp hw
  have ha : 0 ≤ (a : ℝ) := by positivity
  have hb : 0 ≤ (b : ℝ) := by positivity
  have hab := add_nonneg ha hb
  dsimp [z]
  push_cast
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left il hb, mul_le_mul_of_nonneg_left jr hab,
      mul_le_mul_of_nonneg_left kl ha]
  · nlinarith only [mul_le_mul_of_nonneg_left ir hb, mul_le_mul_of_nonneg_left jl hab,
      mul_le_mul_of_nonneg_left kr ha]

#print axioms three_integer_errors

/-- An integer linear combination of several root values forces a total
approximation error whenever the same combination of the centers lies in [0, 1/2]. -/
theorem weighted_integer_errors {ι : Type*} (t : Finset ι) (w z : ι → ℤ) (f : ι → ℝ)
    (hlo : 0 ≤ ∑ i ∈ t, (w i : ℝ) * f i)
    (hhi : (∑ i ∈ t, (w i : ℝ) * f i) ≤ 1/2) :
    (∑ i ∈ t, (w i : ℝ) * f i) ≤ ∑ i ∈ t, |(w i : ℝ)| * |(z i : ℝ) - f i| := by
  let Z : ℤ := ∑ i ∈ t, w i * z i
  have hz : (Z : ℝ) = ∑ i ∈ t, (w i : ℝ) * (z i : ℝ) := by simp [Z]
  calc
    _ ≤ |(Z : ℝ) - ∑ i ∈ t, (w i : ℝ) * f i| := integer_distance Z hlo hhi
    _ = |∑ i ∈ t, (w i : ℝ) * ((z i : ℝ) - f i)| := by
      simp only [hz, mul_sub, Finset.sum_sub_distrib]
    _ ≤ _ := by simpa only [abs_mul] using
        (Finset.abs_sum_le_sum_abs (fun i => (w i : ℝ) * ((z i : ℝ) - f i)) t)

#print axioms weighted_integer_errors

end QuarticSquareError
