import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

namespace QuarticPrimeSigns

private def sign (negative : Bool) : ℤ := if negative then -1 else 1

private def modulus (p : ℕ) : ℕ := p ^ (if p = 2 then 3 else 1 : ℕ)

private def residue (p a : ℕ) (negative : Bool) : Prop :=
  a.Coprime (modulus p) ∧
    if p = 2 then a % 8 = (if negative then 5 else 1 : ℕ)
    else jacobiSym (a : ℤ) p = sign negative

private theorem choose_residue {p : ℕ} (hp : p.Prime) (b : Bool) :
    ∃ a : ℕ, residue p a b := by
  by_cases h : p = 2
  · subst p
    cases b
    · exact ⟨1, by norm_num [residue, modulus, Nat.Coprime]⟩
    · exact ⟨5, by norm_num [residue, modulus, Nat.Coprime]⟩
  let : Fact p.Prime := ⟨hp⟩
  cases b
  · refine ⟨1, ?_⟩
    simp [residue, modulus, h, sign, ← jacobiSym.legendreSym.to_jacobiSym]
  · obtain ⟨v, hv⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
    have hn : v ≠ 0 := by intro e; rw [e, MulChar.map_zero] at hv; contradiction
    have hc : v.val.Coprime p := by
      apply Nat.coprime_comm.mpr ∘ hp.coprime_iff_not_dvd.mpr
      intro hd
      have he := (ZMod.natCast_eq_natCast_iff v.val 0 p).2 (Nat.modEq_zero_iff_dvd.mpr hd)
      exact hn (by simpa using he)
    refine ⟨v.val, ?_⟩
    simpa [residue, modulus, sign, h, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym] using And.intro hc hv

/-- Any prescribed list of quadratic signs on finitely many prime factors occurs
at arbitrarily large prime denominators congruent to one modulo four. -/
theorem realize_signs (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (negative : ℕ → Bool) (bound : ℕ) :
    ∃ q > bound, q.Prime ∧ q % 4 = 1 ∧ ∀ p ∈ s,
      jacobiSym (p : ℤ) q = if negative p then -1 else 1 := by
  classical
  let t := insert 2 s
  have ht (p) (hp : p ∈ t) : p.Prime := by
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact Nat.prime_two
    · exact hs p h
  have h2 : 2 ∈ t := Finset.mem_insert_self _ _
  let a (p : ℕ) := if hp : p.Prime then (choose_residue hp (negative p)).choose else 1
  have ha (p) (hp : p ∈ t) : residue p (a p) (negative p) := by
    simpa only [a, dif_pos (ht p hp)] using (choose_residue (ht p hp) (negative p)).choose_spec
  have hmod (p) (hp : p ∈ t) : modulus p ≠ 0 := pow_ne_zero _ (ht p hp).ne_zero
  have hcop : (↑t : Set ℕ).Pairwise (Function.onFun Nat.Coprime modulus) := by
    intro p hp r hr hd
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (ht p hp) (ht r hr)).mpr hd)
  let crt := Nat.chineseRemainderOfFinset a modulus t hmod hcop
  let M := ∏ p ∈ t, modulus p
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr hmod
  have hu : (crt : ℕ).Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact (crt.prop p hp).gcd_eq.trans (ha p hp).1
  obtain ⟨q, hq, prime, congr⟩ := Nat.forall_exists_prime_gt_and_modEq bound hM hu
  have congr_at (p) (hp : p ∈ t) : q ≡ a p [MOD modulus p] :=
    (congr.of_dvd (Finset.dvd_prod_of_mem _ hp)).trans (crt.prop p hp)
  have h8 : q % 8 = if negative 2 then 5 else 1 := by
    have ha2 := (ha 2 h2).2
    have hh := congr_at 2 h2
    change q % 8 = a 2 % 8 at hh
    exact hh.trans ha2
  have h4 : q % 4 = 1 := by cases b : negative 2 <;> simp [b] at h8 <;> omega
  let : Fact q.Prime := ⟨prime⟩
  refine ⟨q, hq, prime, h4, ?_⟩
  intro p hps
  have hp := hs p hps
  have hpt : p ∈ t := Finset.mem_insert_of_mem hps
  let : Fact p.Prime := ⟨hp⟩
  by_cases he : p = 2
  · subst p
    have q2 : q ≠ 2 := by omega
    rw [← jacobiSym.legendreSym.to_jacobiSym, Nat.cast_ofNat, legendreSym.at_two q2,
      ZMod.χ₈_nat_eq_if_mod_eight]
    cases b : negative 2 <;> simp_all <;> omega
  · have hh : q ≡ a p [MOD p] := by simpa [modulus, he] using congr_at p hpt
    have hc := (ZMod.natCast_eq_natCast_iff q (a p) p).2 hh
    have goal := (ha p hpt).2
    simp only [if_neg he] at goal
    rw [← jacobiSym.legendreSym.to_jacobiSym] at goal ⊢
    rw [← legendreSym.quadratic_reciprocity_one_mod_four h4 he]
    simpa [legendreSym, hc, sign] using goal

/-- The sign of a count as determined by prescribed signs on its prime factors. -/
def factorSign (negative : ℕ → Bool) (n : ℕ) : ℤ :=
  ∏ p ∈ n.primeFactors, (if negative p then (-1 : ℤ) else 1) ^ n.factorization p

private theorem jacobi_prod (q : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) :
    jacobiSym ((∏ p ∈ s, f p : ℕ) : ℤ) q = ∏ p ∈ s, jacobiSym (f p : ℤ) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jacobiSym.one_left]
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.cast_mul, jacobiSym.mul_left, ih]

private theorem jacobi_from_signs (q n : ℕ) (hn : n ≠ 0) (negative : ℕ → Bool)
    (H : ∀ p ∈ n.primeFactors, jacobiSym (p : ℤ) q = if negative p then -1 else 1) :
    jacobiSym (n : ℤ) q = factorSign negative n := by
  calc
    jacobiSym (n : ℤ) q = jacobiSym ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℤ) q :=
      congrArg (fun a : ℕ => jacobiSym (a : ℤ) q) (Nat.prod_primeFactors_pow_factorization hn)
    _ = _ := by
      rw [jacobi_prod]
      apply Finset.prod_congr rfl
      intro p hp
      simp only [Nat.cast_pow, jacobiSym.pow_left, H p hp]

/-- A certificate assigning two signs per prime factor yields two actual prime
moduli excluding every square in the finite set. Both primes can be chosen
beyond any specified bound. -/
theorem two_primes_of_signs (s : Finset ℕ) (positive : ∀ n ∈ s, n ≠ 0)
    (f g : ℕ → Bool) (certificate : ∀ n ∈ s, factorSign f n = -1 ∨ factorSign g n = -1)
    (bound : ℕ) :
    ∃ p > bound, ∃ q > p, p.Prime ∧ q.Prime ∧ ∀ n ∈ s,
      ¬ IsSquare (n : ZMod p) ∨ ¬ IsSquare (n : ZMod q) := by
  classical
  let t := s.biUnion Nat.primeFactors
  have ht (r) (hr : r ∈ t) : r.Prime := by
    obtain ⟨n, _, hd⟩ := Finset.mem_biUnion.mp hr
    exact Nat.prime_of_mem_primeFactors hd
  obtain ⟨p, hp, pp, _, H⟩ := realize_signs t ht f bound
  obtain ⟨q, hq, pq, _, K⟩ := realize_signs t ht g p
  let : Fact p.Prime := ⟨pp⟩
  let : Fact q.Prime := ⟨pq⟩
  refine ⟨p, hp, q, hq, pp, pq, ?_⟩
  intro n hn
  have sub (r) (hr : r ∈ n.primeFactors) : r ∈ t := Finset.mem_biUnion.mpr ⟨n, hn, hr⟩
  rcases certificate n hn with left | right
  · left
    apply (legendreSym.eq_neg_one_iff' p).mp
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobi_from_signs p n (positive n hn) f
      (fun r hr => H r (sub r hr)), left]
  · right
    apply (legendreSym.eq_neg_one_iff' q).mp
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobi_from_signs q n (positive n hn) g
      (fun r hr => K r (sub r hr)), right]

#print axioms realize_signs
#print axioms two_primes_of_signs

end QuarticPrimeSigns
