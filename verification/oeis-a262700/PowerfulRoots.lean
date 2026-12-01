import Mathlib

/-! The two possible types of square root of the ordinary prime count at a fourth power. -/

namespace QuarticPowerfulRoots

/-- Every prime divisor of a powerful number occurs to at least the second power. -/
def Powerful (m : ℕ) : Prop := 0 < m ∧ ∀ p, m.factorization p ≠ 1

private theorem split_exponent {e : ℕ} (h : e ≠ 1) :
    2 * ((e - 3 * (e % 2)) / 2) + 3 * (e % 2) = e := by omega

private theorem assemble {m : ℕ} (hm : m ≠ 0) (f : ℕ →₀ ℕ) (h : f ≤ m.factorization) :
    f.prod (· ^ ·) ≠ 0 ∧ (f.prod (· ^ ·)).factorization = f := by
  have hd := Nat.prod_pow_dvd_of_le_factorization h
  exact ⟨fun hz => hm (zero_dvd_iff.mp (hz ▸ hd)),
    Nat.factorization_prod_pow_eq_self_of_le_factorization h⟩

private theorem valuation {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (a ^ 2 * b ^ 3).factorization p = 2 * a.factorization p + 3 * b.factorization p := by
  simp [Nat.factorization_mul (pow_ne_zero 2 ha) (pow_ne_zero 3 hb), Nat.factorization_pow]

private theorem unique_parts {a b u v : ℕ} (ha : a ≠ 0) (hu : u ≠ 0)
    (hb : Squarefree b) (hv : Squarefree v) (h : a^2*b^3=u^2*v^3) :
    a = u ∧ b = v := by
  have eqs (p : ℕ) : a.factorization p = u.factorization p ∧ b.factorization p = v.factorization p := by
    have hh := congrArg (fun n : ℕ => n.factorization p) h
    change (a^2*b^3).factorization p = (u^2*v^3).factorization p at hh
    rw [valuation ha hb.ne_zero, valuation hu hv.ne_zero] at hh
    have := hb.natFactorization_le_one p
    have := hv.natFactorization_le_one p
    omega
  exact ⟨Nat.eq_of_factorization_eq ha hu fun p => (eqs p).1,
    Nat.eq_of_factorization_eq hb.ne_zero hv.ne_zero fun p => (eqs p).2⟩

/-- The square part and squarefree cube part give a bijective enumeration. -/
theorem powerful_iff_unique_parts (m : ℕ) :
    Powerful m ↔ ∃! ab : ℕ × ℕ, 0 < ab.1 ∧ Squarefree ab.2 ∧ m = ab.1^2 * ab.2^3 := by
  constructor
  · intro ⟨hm, hpow⟩
    let f := m.factorization.mapRange (fun e => (e - 3*(e%2))/2) (by decide)
    let g := m.factorization.mapRange (fun e => e%2) (by decide)
    have hf : f ≤ m.factorization := by intro p; change (_ - _)/2 ≤ _; omega
    have hg : g ≤ m.factorization := by intro p; exact Nat.mod_le _ _
    obtain ⟨ha, he⟩ := assemble hm.ne' f hf
    obtain ⟨hb, hi⟩ := assemble hm.ne' g hg
    let a := f.prod (· ^ ·)
    let b := g.prod (· ^ ·)
    have sq : Squarefree b := Nat.squarefree_of_factorization_le_one hb fun p => by
      change (g.prod (· ^ ·)).factorization p ≤ 1
      rw [hi]
      change m.factorization p % 2 ≤ 1
      omega
    have eq : m = a^2*b^3 := by
      apply Nat.eq_of_factorization_eq hm.ne' (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
      intro p
      rw [valuation ha hb]
      change m.factorization p = 2*(f.prod (· ^ ·)).factorization p + 3*(g.prod (· ^ ·)).factorization p
      rw [he,hi]
      exact (split_exponent (hpow p)).symm
    refine ⟨(a,b), ⟨Nat.pos_of_ne_zero ha, sq, eq⟩, ?_⟩
    rintro ⟨u,v⟩ ⟨hu,hv,heq⟩
    obtain ⟨rfl,rfl⟩ := unique_parts (a := u) (b := v) (u := a) (v := b)
      hu.ne' ha hv sq (heq.symm.trans eq)
    rfl
  · rintro ⟨⟨a,b⟩, ⟨ha,hb,rfl⟩,_⟩
    refine ⟨mul_pos (pow_pos ha _) (pow_pos (Nat.pos_of_ne_zero hb.ne_zero) _), fun p => ?_⟩
    rw [valuation ha.ne' hb.ne_zero]
    omega

/-- Every perfect power with a positive base and exponent at least two is powerful. -/
theorem powerful_pow {u k : ℕ} (hu : 0 < u) (hk : 2 ≤ k) : Powerful (u^k) := by
  refine ⟨pow_pos hu _,fun p => ?_⟩
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases h : u.factorization p = 0
  · simp [h]
  · have := Nat.mul_le_mul_right (u.factorization p) hk
    omega

/-- A square prime count either has a prime of exponent exactly two, or has
    the unique squarefree-cube representation in its root. -/
theorem quartic_square_alternatives {x m : ℕ} (hm : 0 < m)
    (h : (x^4).primeCounting = m^2) :
    (∃ p : ℕ, p.Prime ∧ (x^4).primeCounting.factorization p = 2) ∨
    (∃! ab : ℕ × ℕ, 0 < ab.1 ∧ Squarefree ab.2 ∧ m = ab.1^2*ab.2^3) := by
  by_cases hh : ∀ p, m.factorization p ≠ 1
  · exact Or.inr ((powerful_iff_unique_parts m).mp ⟨hm,hh⟩)
  · push Not at hh
    obtain ⟨p,hp⟩ := hh
    have prime : p.Prime := by
      by_contra hn
      rw [Nat.factorization_eq_zero_of_not_prime m hn] at hp
      omega
    exact Or.inl ⟨p,prime,by simp [h,Nat.factorization_pow,hp]⟩

#print axioms powerful_iff_unique_parts
#print axioms powerful_pow
#print axioms quartic_square_alternatives

end QuarticPowerfulRoots
