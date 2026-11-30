import PrimeCountBits
import EthFollowup.Primes.ChainParity

namespace PrimeCountBits

open Finset EthFollowup.Primes

/-- Count primes modulo 2^k from strict factor pairs and square-divisor chains. -/
theorem primeCounting_bits (L k N : ℕ) (hN : N < 2 ^ 2 ^ L) :
    (∑ n ∈ Icc 1 N, paritySum (ZMod (2 ^ k)) k (tauLt n * chainCount L n)) =
      (Nat.primeCounting N : ZMod (2 ^ k)) := by
  rw [primeCounting_eq_card]
  apply count_from_fibers
  intro n hn
  exact zmod_two_to_mod (term_zmod (lt_of_le_of_lt (mem_Icc.mp hn).2 hN))

theorem chains_at_one (L : ℕ) : chainCount L 1 = 1 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [chainCount, Nat.divisors_one, Finset.filter_singleton, if_pos (by decide),
      Finset.sum_singleton, ih]

theorem chains_at_prime (L p : ℕ) (hp : p.Prime) : chainCount L p = 1 := by
  cases L with
  | zero => rfl
  | succ L =>
    have hpp : ¬ p * p ∣ p := by
      intro h
      have := Nat.le_of_dvd hp.pos h
      nlinarith [hp.two_le]
    have factors : (p.divisors.filter (fun d => d * d ∣ p)) = {1} := by
      ext d
      simp only [mem_filter, hp.divisors, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h, hd⟩
        rcases h with rfl | rfl
        · rfl
        · exact (hpp hd).elim
      · rintro rfl
        simp
    simp [chainCount, factors, chains_at_one]

/-- Specialization of the lower-degree polynomial to prime counts. -/
theorem primeCounting_evenProduct (L d k N : ℕ) (hN : N < 2 ^ 2 ^ L)
    (hdk : 2 ^ k ∣ 2 ^ d * d.factorial) :
    (∑ n ∈ Icc 1 N, (evenProduct d (tauLt n * chainCount L n) : ZMod (2 ^ k))) =
      (evenProduct d 1 : ZMod (2 ^ k)) * (Nat.primeCounting N : ZMod (2 ^ k)) := by
  rw [primeCounting_eq_card]
  apply count_from_one_or_even _ _ _ hdk
  intro n hn
  by_cases hp : n.Prime
  · simp [hp, tauLt_prime hp, chains_at_prime L n hp]
  · have hn' := zmod_two_to_mod (term_zmod (L := L) (lt_of_le_of_lt (mem_Icc.mp hn).2 hN))
    simpa [hp, Nat.even_iff] using hn'

end PrimeCountBits

#print axioms PrimeCountBits.primeCounting_bits
#print axioms PrimeCountBits.primeCounting_evenProduct
