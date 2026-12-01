import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace QuarticShortWindows

/-- The number of starts of rightward intervals with high average weight is
bounded by the total mass divided by the threshold, simultaneously at all lengths. -/
theorem right_window_mass (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (t : ℝ) (ht : 0 ≤ t)
    (s : Finset ℕ) : ∀ A B : ℕ, s ⊆ Finset.Ico A B →
    (∀ n ∈ s, ∃ b : ℕ, n < b ∧ b ≤ B ∧
      t * ((b - n : ℕ) : ℝ) ≤ ∑ i ∈ Finset.Ico n b, w i) →
    t * (s.card : ℝ) ≤ ∑ i ∈ Finset.Ico A B, w i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro A B hs hgood
    by_cases nonempty : s.Nonempty
    · let n := s.min' nonempty
      have hn : n ∈ s := s.min'_mem nonempty
      obtain ⟨b, hnb, hbB, hcost⟩ := hgood n hn
      let rest := s.filter (b ≤ ·)
      have hsub : rest ⊆ s := Finset.filter_subset _ _
      have hstrict : rest ⊂ s := (Finset.ssubset_iff_of_subset hsub).2
        ⟨n, hn, by simp [rest, Nat.not_le.mpr hnb]⟩
      have hrest := ih rest hstrict b B (by
        intro i hi
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2,
          (Finset.mem_Ico.mp (hs (hsub hi))).2⟩) (fun i hi => hgood i (hsub hi))
      have hfront : s \ rest ⊆ Finset.Ico n b := by
        intro i hi
        obtain ⟨his, hir⟩ := Finset.mem_sdiff.mp hi
        exact Finset.mem_Ico.mpr ⟨s.min'_le i his, lt_of_not_ge (fun h =>
          hir (Finset.mem_filter.mpr ⟨his, h⟩))⟩
      have hcard := Finset.card_le_card hfront
      rw [Nat.card_Ico] at hcard
      have mass : t * (((s \ rest).card : ℕ) : ℝ) ≤ t * ((b - n : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) ht
      have split := Finset.card_sdiff_add_card_eq_card hsub
      have hspl : ((s \ rest).card : ℝ) + (rest.card : ℝ) = (s.card : ℝ) := by
        exact_mod_cast split
      have hrange : Finset.Ico n B ⊆ Finset.Ico A B := fun i hi =>
        Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (hs hn)).1.trans (Finset.mem_Ico.mp hi).1,
          (Finset.mem_Ico.mp hi).2⟩
      calc
        t * (s.card : ℝ) = t * ((s \ rest).card : ℝ) + t * (rest.card : ℝ) := by
          rw [← hspl, mul_add]
        _ ≤ (∑ i ∈ Finset.Ico n b, w i) + ∑ i ∈ Finset.Ico b B, w i :=
          add_le_add (mass.trans hcost) hrest
        _ = ∑ i ∈ Finset.Ico n B, w i := Finset.sum_Ico_consecutive w hnb.le hbB
        _ ≤ ∑ i ∈ Finset.Ico A B, w i :=
          Finset.sum_le_sum_of_subset_of_nonneg hrange (fun i _ _ => hw i)
    · have hzero : s = ∅ := by simpa using nonempty
      simp only [hzero, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact Finset.sum_nonneg (fun i _ => hw i)

/-- A second difference strictly between consecutive integers precludes a triple
of perfect-square prime counts. The three input integers can have any spacing. -/
theorem second_difference_obstruction (x y z : ℕ) (k : ℤ)
    (hlo : (k : ℝ) < Real.sqrt ((z^4).primeCounting : ℝ) -
      2 * Real.sqrt ((y^4).primeCounting : ℝ) + Real.sqrt ((x^4).primeCounting : ℝ))
    (hhi : Real.sqrt ((z^4).primeCounting : ℝ) -
      2 * Real.sqrt ((y^4).primeCounting : ℝ) + Real.sqrt ((x^4).primeCounting : ℝ) < k + 1) :
    ¬ ∃ a b c : ℕ, (x^4).primeCounting = a^2 ∧
      (y^4).primeCounting = b^2 ∧ (z^4).primeCounting = c^2 := by
  rintro ⟨a, b, c, ha, hb, hc⟩
  simp [ha, hb, hc, Real.sqrt_sq] at hlo hhi
  have h₁ : k < (c : ℤ) - 2 * b + a := by exact_mod_cast hlo
  have h₂ : (c : ℤ) - 2 * b + a < k + 1 := by exact_mod_cast hhi
  omega

#print axioms right_window_mass
#print axioms second_difference_obstruction


/-- Small errors at each of three samples bound the error in their second difference. -/
theorem second_difference_error (a b c u v w e : ℝ)
    (ha : |a-u| ≤ e) (hb : |b-v| ≤ e) (hc : |c-w| ≤ e) :
    |(a-2*b+c)-(u-2*v+w)| ≤ 4*e := by
  obtain ⟨al, ar⟩ := abs_le.mp ha
  obtain ⟨bl, br⟩ := abs_le.mp hb
  obtain ⟨cl, cr⟩ := abs_le.mp hc
  apply abs_le.mpr
  constructor <;> linarith

/-- A root at least d away from an integer gives a prime count at least
2 s d - d² away from that integer's square. -/
theorem square_distance (s d : ℝ) (m : ℕ) (hd : 0 ≤ d) (hs : d ≤ s)
    (hfar : d ≤ |s-(m : ℝ)|) : 2*s*d-d^2 ≤ |s^2-(m : ℝ)^2| := by
  have hm : 0 ≤ (m : ℝ) := by positivity
  have hnon := hd.trans hs
  by_cases hl : (m : ℝ) ≤ s
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hfar
    have hsq := pow_le_pow_left₀ hm (show (m : ℝ) ≤ s-d by linarith) 2
    exact le_trans (by linarith [hsq, sq_nonneg (s-d),
      (show (s-d)^2 = s^2-2*s*d+d^2 by ring)] : 2*s*d-d^2 ≤ s^2-(m : ℝ)^2)
      (le_abs_self _)
  · rw [abs_of_nonpos (by linarith : s-(m : ℝ) ≤ 0)] at hfar
    have hsq := pow_le_pow_left₀ (add_nonneg hnon hd)
      (show s+d ≤ (m : ℝ) by linarith) 2
    calc
      _ ≤ - (s^2-(m : ℝ)^2) := by nlinarith [sq_nonneg d]
      _ ≤ _ := neg_le_abs _

#print axioms second_difference_error
#print axioms square_distance

end QuarticShortWindows
