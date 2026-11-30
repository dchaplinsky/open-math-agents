import Mathlib

/-! The boundary exponent triples and the residue of their cyclic orbit weights. -/

namespace QuarticPrimitiveTriples
open Finset

/-- Exponents assigned to three factors, with a zero ensuring a primitive triple at this prime. -/
def Boundary (e : ℕ) := {v : ℕ × ℕ × ℕ //
  v.1 + v.2.1 + v.2.2 = e ∧ (v.1 = 0 ∨ v.2.1 = 0 ∨ v.2.2 = 0)}

def encode {e : ℕ} (u : Fin 3 × Fin e) : Boundary e :=
  if u.1 = 0 then ⟨(0, e-u.2, u.2), by have := u.2.isLt; simp⟩
  else if u.1 = 1 then ⟨(u.2, 0, e-u.2), by have := u.2.isLt; simp⟩
  else ⟨(e-u.2, u.2, 0), by have := u.2.isLt; simp⟩

def decode {e : ℕ} (he : 0 < e) (u : Boundary e) : Fin 3 × Fin e :=
  if h : u.val.1 = 0 ∧ 0 < u.val.2.1 then
    (0, ⟨u.val.2.2, by have := u.property.1; omega⟩)
  else if h' : u.val.2.1 = 0 ∧ 0 < u.val.2.2 then
    (1, ⟨u.val.1, by have := u.property.1; omega⟩)
  else (2, ⟨u.val.2.1, by have := u.property; omega⟩)

theorem boundary_card {e : ℕ} (he : 0 < e) : Nat.card (Boundary e) = 3*e := by
  let equiv : Fin 3 × Fin e ≃ Boundary e := {
    toFun := encode
    invFun := decode he
    left_inv := by
      rintro ⟨i,k⟩
      have hk := k.isLt
      have hs : 0 < e-k.val := by omega
      fin_cases i <;> simp [encode, decode, hs]
      omega
    right_inv := by
      rintro ⟨⟨a,b,c⟩,h⟩
      change a+b+c=e ∧ (a=0 ∨ b=0 ∨ c=0) at h
      apply Subtype.ext
      by_cases h0 : a=0 ∧ 0<b
      · simp [decode, encode, h0, show e-c=b by omega]
      · by_cases h1 : b=0 ∧ 0<c
        · simp [decode, encode, h1, show e-a=c by omega]
        · simp [decode, encode, h0, show c=0 by omega, show e-b=a by omega]
  }
  simpa [Nat.card_prod] using (Nat.card_congr equiv).symm

/-- For each prime dividing n, distribute its exponent among the three factors. -/
def Profiles (n : ℕ) := (p : n.primeFactors) → Boundary (n.factorization p)

def Triples (n : ℕ) := {v : ℕ × ℕ × ℕ //
  v.1*v.2.1*v.2.2 = n ∧
  ∀ p : ℕ, p.Prime → p ∣ v.1 → p ∣ v.2.1 → p ∣ v.2.2 → False}

private theorem prime_mem {n : ℕ} (p : n.primeFactors) : p.val.Prime :=
  Nat.prime_of_mem_primeFactors p.property

private def assemble {n : ℕ} (f : n.primeFactors → ℕ) : ℕ := ∏ p, p.val^(f p)

private theorem assemble_ne {n : ℕ} (f : n.primeFactors → ℕ) : assemble f ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (prime_mem p).ne_zero

private theorem factor_assemble {n : ℕ} (f : n.primeFactors → ℕ) (p : n.primeFactors) :
    (assemble f).factorization p = f p := by
  classical
  rw [assemble, Nat.factorization_prod_apply
    (fun q _ => pow_ne_zero _ (prime_mem q).ne_zero)]
  rw [Finset.sum_eq_single p]
  · exact Nat.factorization_pow_self (prime_mem p)
  · intro q _ hq
    have pq : ¬ p.val ∣ q.val := by
      intro d
      have hh := (Nat.dvd_prime (prime_mem q)).1 d
      exact hh.elim (prime_mem p).ne_one (fun eq => hq (Subtype.ext eq.symm))
    simp [Nat.factorization_eq_zero_of_not_dvd pq]
  · simp

private theorem reconstruct {n a : ℕ} (hn : n ≠ 0) (ha : a ∣ n) :
    assemble (n := n) (fun p => a.factorization p) = a := by
  have ha0 : a ≠ 0 := by rintro rfl; exact hn (by simpa using ha)
  calc
    assemble (n := n) (fun p => a.factorization p) =
        ∏ p ∈ n.primeFactors, p^a.factorization p :=
      Finset.prod_coe_sort (s := n.primeFactors) (f := fun p : ℕ => p^a.factorization p)
    _ = ∏ p ∈ a.primeFactors, p^a.factorization p := by
      symm
      apply Finset.prod_subset (Nat.primeFactors_mono ha hn)
      intro p hp hx
      have h : ¬ p ∣ a := fun hd => hx (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp,hd,ha0⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd h]
    _ = a := (Nat.prod_primeFactors_pow_factorization ha0).symm

private def profilesOf {n : ℕ} (hn : n ≠ 0) (t : Triples n) : Profiles n := fun p =>
  let a := t.val.1
  let b := t.val.2.1
  let c := t.val.2.2
  have prod : a*b*c=n := t.property.1
  have h0 : a*b*c≠0 := prod ▸ hn
  have h₁ : a*b≠0 := left_ne_zero_of_mul h0
  have h₂ : c≠0 := right_ne_zero_of_mul h0
  have h₃ : a≠0 := left_ne_zero_of_mul h₁
  have h₄ : b≠0 := right_ne_zero_of_mul h₁
  ⟨(a.factorization p,b.factorization p,c.factorization p),by
    constructor
    · simp [← prod,Nat.factorization_mul h₁ h₂,Nat.factorization_mul h₃ h₄]
    · by_contra! h
      apply t.property.2 p (prime_mem p)
      · by_contra nd; exact h.1 (Nat.factorization_eq_zero_of_not_dvd nd)
      · by_contra nd; exact h.2.1 (Nat.factorization_eq_zero_of_not_dvd nd)
      · by_contra nd; exact h.2.2 (Nat.factorization_eq_zero_of_not_dvd nd)⟩

private def tripleOf {n : ℕ} (hn : n ≠ 0) (f : Profiles n) : Triples n :=
  let a := assemble (fun p => (f p).val.1)
  let b := assemble (fun p => (f p).val.2.1)
  let c := assemble (fun p => (f p).val.2.2)
  have prod : a*b*c=n := by
    change (∏ p : n.primeFactors, _) * (∏ p : n.primeFactors, _) * (∏ p : n.primeFactors, _) = _
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    calc
      _ = ∏ p : n.primeFactors, p.val ^ n.factorization p := by
        apply prod_congr rfl
        intro p _
        rw [← pow_add, ← pow_add, (f p).property.1]
      _ = n := (Nat.prod_primeFactors_coe_pow_factorization hn).symm
  ⟨(a,b,c),prod,by
    intro p hp da db dc
    have dn : p ∣ n := prod ▸ (da.trans ((dvd_mul_right a b).trans (dvd_mul_right (a*b) c)))
    let v : n.primeFactors := ⟨p, Nat.mem_primeFactors.mpr ⟨hp,dn,hn⟩⟩
    have ha := hp.factorization_pos_of_dvd (assemble_ne (fun q => (f q).val.1)) da
    have hb := hp.factorization_pos_of_dvd (assemble_ne (fun q => (f q).val.2.1)) db
    have hc := hp.factorization_pos_of_dvd (assemble_ne (fun q => (f q).val.2.2)) dc
    change 0 < (assemble (fun q => (f q).val.1)).factorization v at ha
    change 0 < (assemble (fun q => (f q).val.2.1)).factorization v at hb
    change 0 < (assemble (fun q => (f q).val.2.2)).factorization v at hc
    rw [factor_assemble] at ha hb hc
    rcases (f v).property.2 with h|h|h <;> omega⟩

theorem primitive_triple_count {n : ℕ} (hn : n ≠ 0) :
    Nat.card (Triples n) = ∏ p ∈ n.primeFactors, (3*n.factorization p) := by
  classical
  let link : Triples n ≃ Profiles n := {
    toFun := profilesOf hn
    invFun := tripleOf hn
    left_inv := by
      rintro ⟨⟨a,b,c⟩,h⟩
      change a*b*c=n ∧ _ at h
      have da : a ∣ n := h.1 ▸ (dvd_mul_right a b).trans (dvd_mul_right (a*b) c)
      have db : b ∣ n := h.1 ▸ (dvd_mul_left b a).trans (dvd_mul_right (a*b) c)
      have dc : c ∣ n := h.1 ▸ dvd_mul_left c (a*b)
      apply Subtype.ext
      change (assemble (n:=n) (fun p => a.factorization p),
        assemble (n:=n) (fun p => b.factorization p),
        assemble (n:=n) (fun p => c.factorization p)) = (a,b,c)
      rw [reconstruct hn da,reconstruct hn db,reconstruct hn dc]
    right_inv := by
      intro f
      funext p
      apply Subtype.ext
      change ((assemble (fun q => (f q).val.1)).factorization p,
        (assemble (fun q => (f q).val.2.1)).factorization p,
        (assemble (fun q => (f q).val.2.2)).factorization p) = (f p).val
      simp only [factor_assemble]
  }
  rw [Nat.card_congr link]
  unfold Profiles
  rw [Nat.card_pi]
  calc
    _ = ∏ p : n.primeFactors, 3*n.factorization p := by
      apply prod_congr rfl
      intro p _
      exact boundary_card ((prime_mem p).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors p.property))
    _ = _ := Finset.prod_coe_sort (s := n.primeFactors) (f := fun p : ℕ => 3*n.factorization p)

/-- Number of cyclic orbits at n ≥ 2, obtained by distributing factors prime by prime. -/
def orbitWeight (n : ℕ) : ℕ :=
  3 ^ (n.primeFactors.card-1) * ∏ p ∈ n.primeFactors, n.factorization p

def higherWeight (n : ℕ) : ℕ :=
  if IsPrimePow n ∧ ¬n.Prime then ∏ p ∈ n.primeFactors, n.factorization p else 0

theorem at_prime_power {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    orbitWeight (p^e) = e := by
  simp [orbitWeight, Nat.primeFactors_prime_pow he.ne' hp, hp.factorization_self]

theorem orbit_weight_mod (n : ℕ) (hn : 2 ≤ n) :
    (orbitWeight n : ZMod 3) = (if n.Prime then 1 else 0) + (higherWeight n : ZMod 3) := by
  classical
  by_cases hp : n.Prime
  · have one := at_prime_power hp (e := 1) (by decide)
    simpa [higherWeight, hp] using congrArg (fun k : ℕ => (k : ZMod 3)) one
  · by_cases pp : IsPrimePow n
    · simp [orbitWeight, higherWeight, hp, pp, isPrimePow_iff_card_primeFactors_eq_one.mp pp]
    · have hcard := Finset.one_lt_card_iff_nontrivial.mpr
          ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp pp)
      have hd : 3 ∣ 3^(n.primeFactors.card-1) :=
        dvd_pow_self 3 (by omega)
      have hzero : (orbitWeight n : ZMod 3) = 0 := by
        apply (ZMod.natCast_eq_zero_iff _ _).2
        exact hd.trans (dvd_mul_right _ _)
      simp [hp, pp, higherWeight, hzero]

theorem primeCounting_mod_three (N : ℕ) :
    (∑ n ∈ Icc 2 N, (orbitWeight n : ZMod 3)) =
      (N.primeCounting : ZMod 3) + ∑ n ∈ Icc 2 N, (higherWeight n : ZMod 3) := by
  classical
  have filtered : (Icc 2 N).filter Nat.Prime = N.primesLE := by
    ext n
    simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩⟩
  have counts : (∑ n ∈ Icc 2 N, (if n.Prime then (1:ZMod 3) else 0)) = N.primeCounting := by
    rw [Finset.sum_boole, filtered, Nat.primesLE_card_eq_primeCounting]
  rw [← counts, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun n hn => orbit_weight_mod n (mem_Icc.mp hn).1

theorem ordered_eq_three_orbits {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (Triples n) = 3*orbitWeight n := by
  have hc : 0 < n.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  rw [primitive_triple_count (by omega), Finset.prod_mul_distrib, Finset.prod_const, orbitWeight]
  have h : n.primeFactors.card = (n.primeFactors.card-1)+1 := by omega
  calc
    _ = 3^((n.primeFactors.card-1)+1) * (∏ p ∈ n.primeFactors, n.factorization p) := by
      rw [← h]
    _ = _ := by rw [pow_succ']; ac_rfl

theorem primitive_orbits_mod_three (N : ℕ) :
    (∑ n ∈ Icc 2 N, ((Nat.card (Triples n) / 3 : ℕ) : ZMod 3)) =
      (N.primeCounting : ZMod 3) + ∑ n ∈ Icc 2 N, (higherWeight n : ZMod 3) := by
  rw [← primeCounting_mod_three]
  apply sum_congr rfl
  intro n hn
  rw [ordered_eq_three_orbits (mem_Icc.mp hn).1, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

/-- Regroup the higher prime powers by exponent, using Mathlib's integer root and prime count. -/
theorem sum_higher_prime_counts (N : ℕ) :
    (∑ n ∈ Icc 2 N, higherWeight n) =
      ∑ e ∈ Icc 2 (Nat.log 2 N), e * (Nat.nthRoot e N).primeCounting := by
  classical
  let pairs := (Icc 2 (Nat.log 2 N)).sigma (fun e => (Nat.nthRoot e N).primesLE)
  let powers := (Icc 2 N).filter (fun n => IsPrimePow n ∧ ¬n.Prime)
  have pair_mem {v : (e : ℕ) × ℕ} : v ∈ pairs ↔
      (2 ≤ v.1 ∧ v.1 ≤ Nat.log 2 N) ∧ v.2 ≤ Nat.nthRoot v.1 N ∧ v.2.Prime := by
    simp [pairs, Nat.mem_primesLE]
  have weights : (∑ v ∈ pairs, v.1) = ∑ n ∈ powers, ∏ p ∈ n.primeFactors, n.factorization p := by
    refine Finset.sum_bij (fun v _ => v.2^v.1) ?_ ?_ ?_ ?_
    · intro v hv
      obtain ⟨⟨he,_⟩,hr,hp⟩ := pair_mem.mp hv
      have positive : 0 < v.1 := by omega
      have lower : 2 ≤ v.2^v.1 := hp.two_le.trans
        (by simpa using Nat.pow_le_pow_right hp.one_lt.le positive : v.2 ≤ v.2^v.1)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lower,(Nat.le_nthRoot_iff positive.ne').mp hr⟩,
        (isPrimePow_nat_iff _).mpr ⟨v.2,v.1,hp,positive,rfl⟩, Nat.Prime.not_prime_pow he⟩
    · rintro ⟨e,p⟩ hv ⟨f,q⟩ hw h
      obtain ⟨⟨he,_⟩,_,hp⟩ := pair_mem.mp hv
      obtain ⟨⟨hf,_⟩,_,hq⟩ := pair_mem.mp hw
      obtain ⟨rfl,rfl⟩ := hp.pow_inj' hq (by change e ≠ 0; change 2 ≤ e at he; omega)
        (by change f ≠ 0; change 2 ≤ f at hf; omega) h
      rfl
    · intro n hn
      obtain ⟨hI,hh,hnp⟩ := mem_filter.mp hn
      obtain ⟨k,hk,hpos,p,_,rfl,hp⟩ := (isPrimePow_nat_iff_bounded_log _).mp hh
      have hk1 : k ≠ 1 := by rintro rfl; exact hnp (by simpa using hp)
      refine ⟨⟨k,p⟩, pair_mem.mpr ⟨⟨by change 2 ≤ k; omega, hk.trans (Nat.log_mono_right (mem_Icc.mp hI).2)⟩,
        (Nat.le_nthRoot_iff hpos.ne').mpr (mem_Icc.mp hI).2, hp⟩, rfl⟩
    · intro v hv
      obtain ⟨⟨he,_⟩,_,hp⟩ := pair_mem.mp hv
      simp [Nat.primeFactors_prime_pow (by omega : v.1 ≠ 0) hp, hp.factorization_self]
  have by_exponent : (∑ v ∈ pairs, v.1) =
      ∑ e ∈ Icc 2 (Nat.log 2 N), e*(Nat.nthRoot e N).primeCounting := by
    unfold pairs
    rw [Finset.sum_sigma]
    simp [Nat.primesLE_card_eq_primeCounting, Nat.mul_comm]
  rw [← by_exponent, weights]
  unfold powers
  rw [Finset.sum_filter]
  rfl

theorem primitive_orbits_prime_counting (N : ℕ) :
    (∑ n ∈ Icc 2 N, ((Nat.card (Triples n) / 3 : ℕ) : ZMod 3)) =
      (N.primeCounting : ZMod 3) +
        ((∑ e ∈ Icc 2 (Nat.log 2 N), e*(Nat.nthRoot e N).primeCounting : ℕ) : ZMod 3) := by
  rw [← sum_higher_prime_counts]
  simpa using primitive_orbits_mod_three N

/-- For N ≥ 1 the initial 1 counts (1,1,1). -/
noncomputable def primitiveTotal (N : ℕ) : ℕ := 1 + ∑ n ∈ Icc 2 N, Nat.card (Triples n)

def correction (N : ℕ) : ℕ :=
  ∑ e ∈ Icc 2 (Nat.log 2 N), e*(Nat.nthRoot e N).primeCounting

theorem total_from_orbits (N : ℕ) :
    primitiveTotal N = 1 + 3 * ∑ n ∈ Icc 2 N, (Nat.card (Triples n)/3) := by
  unfold primitiveTotal
  rw [Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro n hn
  rw [ordered_eq_three_orbits (mem_Icc.mp hn).1, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

theorem square_exclusion (N : ℕ) (h : primitiveTotal N % 9 = 4) (hc : correction N % 3 = 2) :
    ∀ m : ℕ, N.primeCounting ≠ m^2 := by
  let s := ∑ n ∈ Icc 2 N, Nat.card (Triples n)/3
  have total : primitiveTotal N = 1+3*s := total_from_orbits N
  have congruence : s ≡ N.primeCounting + correction N [MOD 3] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      push_cast [s, correction]
      simpa only [Nat.cast_sum, Nat.cast_mul] using primitive_orbits_prime_counting N)
  change s%3 = (N.primeCounting + correction N)%3 at congruence
  have residue : N.primeCounting % 3 = 2 := by omega
  intro m hm
  rw [hm, pow_two, Nat.mul_mod] at residue
  have hsmall := Nat.mod_lt m (by decide : 0<3)
  interval_cases value : m%3 <;> simp at residue

end QuarticPrimitiveTriples

#print axioms QuarticPrimitiveTriples.primitive_triple_count
#print axioms QuarticPrimitiveTriples.boundary_card
#print axioms QuarticPrimitiveTriples.at_prime_power
#print axioms QuarticPrimitiveTriples.primeCounting_mod_three

#print axioms QuarticPrimitiveTriples.primitive_orbits_mod_three

#print axioms QuarticPrimitiveTriples.primitive_orbits_prime_counting

#print axioms QuarticPrimitiveTriples.square_exclusion
