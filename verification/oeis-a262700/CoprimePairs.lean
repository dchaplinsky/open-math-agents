import PrimePowerBits

/-! Count strict coprime factorizations by assigning each prime's full power to one factor. -/

namespace QuarticCoprimePairs

open Finset

def block (n : ℕ) (s : Finset ℕ) : ℕ := ∏ p ∈ s, p ^ n.factorization p

theorem block_ne_zero {n : ℕ} {s : Finset ℕ} (h : s ⊆ n.primeFactors) : block n s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (h hp)).ne_zero

theorem block_support {n : ℕ} (s : Finset ℕ) (h : s ⊆ n.primeFactors) :
    (block n s).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp [block]
  | @insert p s hp ih =>
    have hs := Finset.insert_subset_iff.mp h
    have hprime := Nat.prime_of_mem_primeFactors hs.1
    have hexp := hprime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hs.1).2.2
        (Nat.dvd_of_mem_primeFactors hs.1)
    rw [block, prod_insert hp, ← block, Nat.primeFactors_mul (pow_ne_zero _ hprime.ne_zero)
      (block_ne_zero hs.2), Nat.primeFactors_prime_pow hexp.ne' hprime, ih hs.2]
    simp

theorem recover_block {a b : ℕ} (ha : a ≠ 0) (hc : a.Coprime b) :
    block (a*b) a.primeFactors = a := by
  calc
    _ = ∏ p ∈ a.primeFactors, p ^ a.factorization p := by
      apply prod_congr rfl
      intro p hp
      rw [Nat.factorization_eq_of_coprime_left hc (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)]
    _ = a := (Nat.prod_primeFactors_pow_factorization ha).symm

def pairs (n : ℕ) := n.divisorsAntidiagonal.filter (fun t => t.1.Coprime t.2)

theorem mem_pairs {a b n : ℕ} : (a,b) ∈ pairs n ↔ (a*b = n ∧ n ≠ 0) ∧ a.Coprime b := by
  simp [pairs]

theorem ordered_count {n : ℕ} (hn : n ≠ 0) : (pairs n).card = 2 ^ n.primeFactors.card := by
  rw [← card_powerset]
  apply card_bij (fun t _ => t.1.primeFactors)
  · rintro ⟨a,b⟩ h
    obtain ⟨⟨hab,_⟩,_⟩ := mem_pairs.mp h
    apply mem_powerset.mpr
    exact Nat.primeFactors_mono (hab ▸ dvd_mul_right a b) hn
  · rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ h
    obtain ⟨⟨hab,_⟩,hc₁⟩ := mem_pairs.mp h₁
    obtain ⟨⟨hcd,_⟩,hc₂⟩ := mem_pairs.mp h₂
    have ha : a ≠ 0 := fun h => hn (by simpa [h] using hab.symm)
    have hc : c ≠ 0 := fun h => hn (by simpa [h] using hcd.symm)
    have h₃ := recover_block ha hc₁
    have h₄ := recover_block hc hc₂
    change a.primeFactors = c.primeFactors at h
    rw [hab, h] at h₃
    rw [hcd] at h₄
    have ac : a = c := h₃.symm.trans h₄
    subst c
    have bd := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) (hab.trans hcd.symm)
    exact Prod.ext rfl bd
  · intro s hs
    have h := mem_powerset.mp hs
    let c := n.primeFactors \ s
    have hc : c ⊆ n.primeFactors := sdiff_subset
    have hm : block n s * block n c = n := by
      rw [mul_comm, block, block, Finset.prod_sdiff h, ← Nat.prod_primeFactors_pow_factorization hn]
    have cop : (block n s).Coprime (block n c) := by
      apply (Nat.disjoint_primeFactors (block_ne_zero h) (block_ne_zero hc)).mp
      rw [block_support s h, block_support c hc]
      exact Finset.sdiff_disjoint.symm
    exact ⟨(block n s, block n c), mem_pairs.mpr ⟨⟨hm,hn⟩,cop⟩, block_support s h⟩

def strictPairs (n : ℕ) := (pairs n).filter (fun t => t.1 < t.2)

theorem strict_count {n : ℕ} (hn : 2 ≤ n) :
    (strictPairs n).card = 2 ^ (n.primeFactors.card - 1) := by
  have zero : n ≠ 0 := by omega
  have swap_mem {a b : ℕ} (h : (a,b) ∈ pairs n) : (b,a) ∈ pairs n := by
    obtain ⟨⟨h,_⟩,hc⟩ := mem_pairs.mp h
    exact mem_pairs.mpr ⟨⟨(Nat.mul_comm b a).trans h,zero⟩,hc.symm⟩
  have different {a b : ℕ} (h : (a,b) ∈ pairs n) : a ≠ b := by
    rintro rfl
    obtain ⟨⟨h,_⟩,hc⟩ := mem_pairs.mp h
    have ha : a = 1 := by simpa [Nat.Coprime] using hc
    simp [ha] at h
    omega
  have halves : ((pairs n).filter (fun t => ¬ t.1 < t.2)).card = (strictPairs n).card := by
    apply card_bij (fun t _ => t.swap)
    · rintro ⟨a,b⟩ h
      obtain ⟨hw,hlt⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨swap_mem hw, lt_of_le_of_ne (Nat.le_of_not_gt hlt) (different hw).symm⟩
    · intro a _ b _ heq
      exact Prod.swap_injective heq
    · rintro ⟨a,b⟩ h
      obtain ⟨hw,hlt⟩ := mem_filter.mp h
      exact ⟨(b,a), mem_filter.mpr ⟨swap_mem hw, Nat.not_lt_of_ge hlt.le⟩,rfl⟩
  have total := Finset.card_filter_add_card_filter_not (s := pairs n) (fun t => t.1 < t.2)
  change (strictPairs n).card + _ = _ at total
  rw [halves, ordered_count zero] at total
  have hpos : n.primeFactors.card ≠ 0 := by
    simpa [Nat.primeFactors_eq_empty, zero] using (show n ≠ 1 by omega)
  have hk : n.primeFactors.card = n.primeFactors.card-1+1 := by omega
  nth_rw 1 [hk, pow_succ] at total
  omega

theorem squarefree_divisor_count {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.filter Squarefree).card = 2 ^ n.primeFactors.card := by
  have h := Nat.sum_divisors_filter_squarefree hn (f := fun _ => (1 : ℕ))
  simpa [Nat.factors_eq] using h

theorem squarefree_common_divisor_parity (a b : ℕ) :
    (((a.gcd b).divisors.filter Squarefree).card : ZMod 2) = if a.Coprime b then 1 else 0 := by
  by_cases hz : a.gcd b = 0
  · simp [Nat.Coprime, hz]
  rw [squarefree_divisor_count hz, Nat.cast_pow]
  by_cases hc : a.Coprime b
  · simp [hc]
  · have hpos : (a.gcd b).primeFactors.card ≠ 0 := by
      simpa [Nat.primeFactors_eq_empty, hz] using (show a.gcd b ≠ 1 from hc)
    rw [if_neg hc, show (a.gcd b).primeFactors.card = ((a.gcd b).primeFactors.card-1)+1 by omega,
      pow_succ]
    exact mul_eq_zero_of_right _ (by decide)

theorem pair_count_parity (N : ℕ) :
    (∑ n ∈ Icc 2 N, ((strictPairs n).card : ZMod 2)) =
      (((Icc 2 N).filter IsPrimePow).card : ZMod 2) := by
  rw [← Finset.sum_boole IsPrimePow (Icc 2 N)]
  apply sum_congr rfl
  intro n hn
  rw [strict_count (mem_Icc.mp hn).1, Nat.cast_pow]
  by_cases hp : IsPrimePow n
  · simp [hp, isPrimePow_iff_card_primeFactors_eq_one.mp hp]
  · have hc := one_lt_card_iff_nontrivial.mpr
        ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (mem_Icc.mp hn).1).mp hp)
    rw [if_neg hp, show n.primeFactors.card - 1 = (n.primeFactors.card-2)+1 by omega, pow_succ]
    exact mul_eq_zero_of_right _ (by decide)

theorem squarefree_pair_sum (N : ℕ) :
    (∑ n ∈ Icc 2 N, ∑ t ∈ n.divisorsAntidiagonal.filter (fun t => t.1 < t.2),
      ((((t.1.gcd t.2).divisors.filter Squarefree).card) : ZMod 2)) =
        (((Icc 2 N).filter IsPrimePow).card : ZMod 2) := by
  rw [← pair_count_parity]
  apply sum_congr rfl
  intro n _
  simp_rw [squarefree_common_divisor_parity]
  rw [Finset.sum_boole]
  apply congrArg (fun s : Finset (ℕ × ℕ) => (s.card : ZMod 2))
  ext t
  simp [strictPairs, pairs, and_comm, and_left_comm, and_assoc]

theorem pair_count_mod256 (N : ℕ) :
    (∑ n ∈ Icc 2 N, let w : ZMod 256 := (strictPairs n).card
      192*w + 200*w^2 + 134*w^3 + 243*w^4) =
      (((Icc 2 N).filter IsPrimePow).card : ZMod 256) := by
  rw [← PrimePowerBits.primePower_mod256 N]
  apply sum_congr rfl
  intro n hn
  simp [strict_count (mem_Icc.mp hn).1, PrimePowerBits.weight]

end QuarticCoprimePairs

#print axioms QuarticCoprimePairs.strict_count
#print axioms QuarticCoprimePairs.pair_count_parity
#print axioms QuarticCoprimePairs.pair_count_mod256

#print axioms QuarticCoprimePairs.squarefree_pair_sum
