import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

namespace QuarticFourthLattice

/-- Every positive square count belongs to a class with a squarefree coefficient. -/
theorem square_count_iff (x : ℕ) :
    (∃ m : ℕ, 0 < m ∧ Nat.primeCounting (x ^ 4) = m ^ 2) ↔
    ∃ d a : ℕ, 0 < d ∧ 0 < a ∧ Squarefree d ∧
      Nat.primeCounting (x ^ 4) = d ^ 2 * a ^ 4 := by
  constructor
  · rintro ⟨m, hm, hit⟩
    obtain ⟨d, a, hd, ha, hda, hfree⟩ := Nat.sq_mul_squarefree_of_pos hm
    refine ⟨d, a, hd, ha, hfree, ?_⟩
    rw [hit, ← hda]
    ring
  · rintro ⟨d, a, hd, ha, _, hit⟩
    refine ⟨d * a ^ 2, by positivity, ?_⟩
    rw [hit]
    ring

/-- A tangent enclosure bounds the integer level q*a-p*h throughout a block. -/
theorem tangent_levels (b t p q Q e r h H a : ℤ) (hq : 0 ≤ q)
    (h0 : 0 ≤ h) (hH : h ≤ H)
    (hlo : b - r - e + t * h ≤ Q * a)
    (hhi : Q * a ≤ b + 2 + e + (t + 2) * h) :
    q * (b-r-e) + min 0 (q*t-p*Q) * H ≤ Q * (q*a-p*h) ∧
    Q * (q*a-p*h) ≤ q * (b+2+e) + max 0 (q*(t+2)-p*Q) * H := by
  have lower : min 0 (q*t-p*Q) * H ≤ (q*t-p*Q) * h :=
    (mul_le_mul_of_nonpos_left hH (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) h0)
  have upper : (q*(t+2)-p*Q) * h ≤ max 0 (q*(t+2)-p*Q) * H :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) h0).trans
      (mul_le_mul_of_nonneg_left hH (le_max_left _ _))
  constructor
  · calc
      _ ≤ q * (b-r-e) + (q*t-p*Q) * h := add_le_add_right lower _
      _ = q * (b-r-e+t*h) - p*h*Q := by ring
      _ ≤ q * (Q*a) - p*h*Q := sub_le_sub_right (mul_le_mul_of_nonneg_left hlo hq) _
      _ = _ := by ring
  · calc
      _ = q * (Q*a) - p*h*Q := by ring
      _ ≤ q * (b+2+e+(t+2)*h) - p*h*Q :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hhi hq) _
      _ = q * (b+2+e) + (q*(t+2)-p*Q) * h := by ring
      _ ≤ _ := add_le_add_right upper _

/-- On a fixed level the input offset solves one linear congruence. -/
theorem level_divides (p q h a : ℤ) : q ∣ (q*a-p*h) + p*h := by
  simpa only [sub_add_cancel] using (dvd_mul_right q a)

/-- Every power with exponent at least three has exponent divisible by four
or by an odd prime. -/
theorem higher_exponent (e : ℕ) (he : 3 ≤ e) :
    ∃ k : ℕ, (k = 4 ∨ (k.Prime ∧ 3 ≤ k)) ∧ k ∣ e := by
  obtain ⟨p, hp, hpe⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  by_cases hp2 : p = 2
  · subst p
    obtain ⟨v, hv⟩ := hpe
    have hv1 : v ≠ 1 := by omega
    obtain ⟨q, hq, hqv⟩ := Nat.exists_prime_and_dvd hv1
    by_cases hq2 : q = 2
    · subst q
      obtain ⟨s, hs⟩ := hqv
      exact ⟨4, Or.inl rfl, ⟨s, by omega⟩⟩
    · exact ⟨q, Or.inr ⟨hq, by have := hq.two_le; omega⟩,
        dvd_trans hqv ⟨2, by omega⟩⟩
  · exact ⟨p, Or.inr ⟨hp, by have := hp.two_le; omega⟩, hpe⟩

/-- Two strict inequalities at adjacent inputs exclude the target everywhere. -/
theorem adjacent_exclusion (u target : ℕ)
    (before : Nat.primeCounting (u^4) < target)
    (after : target < Nat.primeCounting ((u+1)^4)) (x : ℕ) :
    Nat.primeCounting (x^4) ≠ target := by
  rcases le_or_gt x u with h | h
  · exact ne_of_lt (lt_of_le_of_lt (Nat.monotone_primeCounting (Nat.pow_le_pow_left h 4)) before)
  · exact ne_of_gt (lt_of_lt_of_le after
      (Nat.monotone_primeCounting (Nat.pow_le_pow_left (by omega : u+1 ≤ x) 4)))

end QuarticFourthLattice

#print axioms QuarticFourthLattice.square_count_iff
#print axioms QuarticFourthLattice.tangent_levels
#print axioms QuarticFourthLattice.level_divides
#print axioms QuarticFourthLattice.higher_exponent
#print axioms QuarticFourthLattice.adjacent_exclusion
