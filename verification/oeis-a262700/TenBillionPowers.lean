import Mathlib

/-! Arithmetic consequences of the two analytic enclosures of the count at 10^40. -/

namespace TenBillionPowers

abbrev finiteLow : ℕ := 109778913488900000000000000000000000000
abbrev finiteHigh : ℕ := 109778913490800000000000000000000000000
abbrev low : ℕ := 109778913489828302460000000000000000000
abbrev high : ℕ := 109778913489828303200000000000000000000
abbrev first : ℕ := 10477543294581430765

/-- Candidate bases immediately below the interval for exponents four through 126. -/
private def bases : List ℕ := [
    3236903349, 40560545, 2188197, 271869, 56893, 16854, 6368, 2872, 1479, 843, 521, 343,
    238, 172, 129, 100, 79, 64, 53, 45, 38, 33, 29, 25,
    22, 20, 18, 16, 15, 14, 13, 12, 11, 10, 10, 9,
    8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 5,
    5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4,
    3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2]

/-- A proper divisor for every possible square root in the wider Schoenfeld enclosure. -/
private def divisors : List ℕ := [
    5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2,
    48677, 2, 3, 2, 7, 2, 257, 2, 3, 2, 59, 2,
    41, 2, 3, 2, 11, 2, 5, 2, 3, 2, 31, 2]

set_option maxRecDepth 8192 in
private theorem compare_powers : ∀ i : Fin 123,
    let b := bases.getD i.val 0
    b^(i.val+4) < finiteLow ∧ finiteHigh < (b+1)^(i.val+4) := by decide +kernel

private theorem compare_divisors : ∀ i : Fin 36,
    let b := first+i.val
    let d := divisors.getD i.val 0
    1 < d ∧ d < b ∧ b % d = 0 := by decide +kernel

private theorem gap {n b k r : ℕ} (h : n=b^k) (below : r^k<n) (above : n<(r+1)^k) : False := by
  rcases le_or_gt b r with hbr|hrb
  · have := Nat.pow_le_pow_left hbr k
    omega
  · have := Nat.pow_le_pow_left (by omega : r+1≤b) k
    omega

/-- The finite verified zero height suffices to exclude every exponent at least four. -/
theorem finite_no_high_power {n b k : ℕ} (hl : finiteLow≤n) (hu : n≤finiteHigh)
    (hb : 2≤b) (hk : 4≤k) : n≠b^k := by
  intro hn
  have less : k<127 := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_right (by decide : 0<2) h
    have h₂ := Nat.pow_le_pow_left hb k
    have h₃ : finiteHigh < 2^127 := by decide
    omega
  let i : Fin 123 := ⟨k-4,by omega⟩
  have cert := compare_powers i
  dsimp only at cert
  rw [show i.val+4=k by change k-4+4=k; omega] at cert
  exact gap hn (cert.1.trans_le hl) (hu.trans_lt cert.2)

/-- In the Schoenfeld enclosure no square has a prime root. -/
theorem square_root_composite {n b : ℕ} (hl : low≤n) (hu : n≤high) (hn : n=b^2) :
    ¬ b.Prime := by
  have hb : first ≤ b := by
    by_contra! h
    change b < 10477543294581430765 at h
    have h₁ := Nat.pow_le_pow_left (by omega : b≤10477543294581430764) 2
    have h₂ : (10477543294581430764 : ℕ)^2 < low := by decide
    omega
  have hc : b < first+36 := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_left h 2
    have h₂ : high < (first+36)^2 := by decide
    omega
  let i : Fin 36 := ⟨b-first,by omega⟩
  have cert := compare_divisors i
  dsimp only at cert
  rw [show first + i.val = b by change first+(b-first)=b; omega] at cert
  intro prime
  have hdiv := prime.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero cert.2.2)
  omega

/-- Any nontrivial perfect-power representation here is a square with composite base. -/
theorem classify {n b k : ℕ} (hl : low≤n) (hu : n≤high)
    (hb : 2≤b) (hk : 2≤k) (hn : n=b^k) : k=2 ∧ ¬b.Prime := by
  have hf : finiteLow≤n := (by decide : finiteLow≤low).trans hl
  have hg : n≤finiteHigh := hu.trans (by decide : high≤finiteHigh)
  have small : k<4 := by
    by_contra! h
    exact finite_no_high_power hf hg hb h hn
  have two : k=2 := by
    by_contra h
    have k3 : k=3 := by omega
    subst k
    have a : (4788207648612 : ℕ)^3 < low := by decide
    have b' : high < (4788207648612+1 : ℕ)^3 := by decide
    exact gap hn (a.trans_le hl) (hu.trans_lt b')
  exact ⟨two,square_root_composite hl hu (two ▸ hn)⟩

#print axioms finite_no_high_power
#print axioms square_root_composite
#print axioms classify

end TenBillionPowers
