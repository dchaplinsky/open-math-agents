import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! A fixed prime power cannot exclude every square prime count at a fourth power. -/

namespace QuarticPrimeSieve

open Finset

private def trial (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt+1)).all fun d => decide (d < 2 ∨ ¬d ∣ n)

private theorem trial_iff (n : ℕ) : trial n = true ↔ n.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h, H⟩
    exact ⟨h, fun d hd hu => (H d (by omega)).resolve_left (by omega)⟩
  · rintro ⟨h, H⟩
    refine ⟨h, fun d hd => ?_⟩
    by_cases e : d < 2
    · exact Or.inl e
    · exact Or.inr (H d (by omega) (by omega))

private def primes (n : ℕ) := (List.range (n+1)).filter trial

private theorem mem_primes {p n : ℕ} : p ∈ primes n ↔ p ≤ n ∧ p.Prime := by
  simp [primes, trial_iff]

/-- Count positive integers up to n by removing multiples of each prime in order. -/
private def phi : List ℕ → ℕ → ℕ
  | [], n => n
  | p::ps, n => if n < p then n else phi ps n - phi ps (n / p)

private noncomputable def survivors (ps : List ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter fun k => ∀ q ∈ ps, ¬q ∣ k

private theorem mem_survivors {ps : List ℕ} {k n : ℕ} :
    k ∈ survivors ps n ↔ (1 ≤ k ∧ k ≤ n) ∧ ∀ q ∈ ps, ¬q ∣ k := by
  classical
  simp [survivors]

private theorem phi_eq (ps : List ℕ) (ordered : ps.Pairwise (· < ·))
    (prime : ∀ p ∈ ps, p.Prime) (n : ℕ) : phi ps n = (survivors ps n).card := by
  classical
  induction ps generalizing n with
  | nil => simp [phi, survivors]
  | cons p ps ih =>
    obtain ⟨before, rest⟩ := List.pairwise_cons.mp ordered
    have hp := prime p (by simp)
    have hps : ∀ q ∈ ps, Nat.Prime q := fun q h => prime q (by simp [h])
    by_cases h : n < p
    · have eq : survivors (p::ps) n = Icc 1 n := by
        ext x
        simp only [mem_survivors, mem_Icc, and_iff_left_iff_imp]
        rintro ⟨hx, hn⟩ q hq hd
        have le := Nat.le_of_dvd (by omega : 0 < x) hd
        rcases List.mem_cons.mp hq with rfl | hm
        · omega
        · have := before q hm; omega
      simp [phi, h, eq]
    · have good : (survivors ps n).filter (fun x => ¬p ∣ x) = survivors (p::ps) n := by
        ext x
        simp only [Finset.mem_filter, mem_survivors, List.forall_mem_cons]
        tauto
      have bad : (survivors ps n).filter (p ∣ ·) =
          (survivors ps (n/p)).image (p * ·) := by
        ext x
        simp only [Finset.mem_filter, mem_survivors, Finset.mem_image]
        constructor
        · rintro ⟨⟨⟨hx, hn⟩, ha⟩, k, rfl⟩
          refine ⟨k, ⟨⟨?_, (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [Nat.mul_comm] using hn)⟩,
            fun q hq hd => ha q hq (dvd_mul_of_dvd_right hd p)⟩, rfl⟩
          by_contra! he
          have : k = 0 := by omega
          simp [this] at hx
        · rintro ⟨k, ⟨⟨hk, hn⟩, ha⟩, rfl⟩
          refine ⟨⟨⟨Nat.mul_pos hp.pos hk, ?_⟩, ?_⟩, dvd_mul_right p k⟩
          · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hn
          · intro q hq hd
            rcases (hps q hq).dvd_mul.mp hd with d | d
            · have e := (Nat.prime_dvd_prime_iff_eq (hps q hq) hp).mp d
              exact (Nat.ne_of_gt (before q hq)) e
            · exact ha q hq d
      have total := Finset.card_filter_add_card_filter_not (s := survivors ps n) (p ∣ ·)
      rw [good, bad, Finset.card_image_of_injective _ (fun _ _ e => Nat.mul_left_cancel hp.pos e)] at total
      rw [phi, if_neg h, ih rest hps, ih rest hps]
      omega

/-- Legendre's sieve with the complete list of primes through the square root. -/
def count (n : ℕ) := phi (primes n.sqrt) n + (primes n.sqrt).length - 1

theorem count_eq (n : ℕ) (hn : 0 < n) : count n = n.primeCounting := by
  classical
  let ps := primes n.sqrt
  have ord : ps.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hps : ∀ p ∈ ps, Nat.Prime p := fun p h => (mem_primes.mp h).2
  have sub : ps.toFinset ⊆ n.primesLE := by
    intro p h
    obtain ⟨hl, hp⟩ := mem_primes.mp (List.mem_toFinset.mp h)
    exact Nat.mem_primesLE.mpr ⟨hl.trans (Nat.sqrt_le_self _), hp⟩
  have eq : survivors ps n = insert 1 (n.primesLE \ ps.toFinset) := by
    ext x
    simp only [mem_survivors, Finset.mem_insert, Finset.mem_sdiff, Nat.mem_primesLE, List.mem_toFinset]
    constructor
    · rintro ⟨⟨hx, hn'⟩, ha⟩
      by_cases he : x = 1
      · exact Or.inl he
      refine Or.inr ⟨⟨hn', ?_⟩, fun H => ha x H (dvd_refl x)⟩
      by_contra h
      have hm : x.minFac ≤ n.sqrt := Nat.le_sqrt.mpr (by
        simpa [← pow_two] using (Nat.minFac_sq_le_self (by omega) h).trans hn')
      exact ha _ (mem_primes.mpr ⟨hm, Nat.minFac_prime he⟩) (Nat.minFac_dvd _)
    · rintro (rfl | ⟨⟨le, hp⟩, hx⟩)
      · exact ⟨⟨le_rfl, hn⟩, fun q h => (hps q h).not_dvd_one⟩
      · refine ⟨⟨hp.pos, le⟩, fun q hq hd => ?_⟩
        have e := (Nat.prime_dvd_prime_iff_eq (hps q hq) hp).mp hd
        exact hx (e ▸ hq)
  have one : 1 ∉ (n.primesLE \ ps.toFinset) := by simp [Nat.mem_primesLE, Nat.not_prime_one]
  have le := Finset.card_le_card sub
  have len := List.toFinset_card_of_nodup ord.nodup
  change phi ps n + ps.length - 1 = n.primeCounting
  rw [phi_eq ps ord hps, eq, Finset.card_insert_of_notMem one, Finset.card_sdiff_of_subset sub,
    ← Nat.primesLE_card_eq_primeCounting]
  omega

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem count_2 : (2^4 : ℕ).primeCounting = 6 := by
  rw [← count_eq _ (by decide)]
  decide +kernel

theorem count_3 : (3^4 : ℕ).primeCounting = 22 := by
  rw [← count_eq _ (by decide)]
  decide +kernel

theorem count_6 : (6^4 : ℕ).primeCounting = 210 := by
  rw [← count_eq _ (by decide)]
  decide +kernel

theorem count_11 : (11^4 : ℕ).primeCounting = 1715 := by
  rw [← count_eq _ (by decide)]
  decide +kernel

theorem count_29 : (29^4 : ℕ).primeCounting = 57097 := by
  rw [← count_eq _ (by decide)]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
/-- Sieve by the primes 2, 3, 5 and 7. Beyond 7^4 fewer than a
quarter of the integers can be prime. -/
private theorem quarter_sieve {N : ℕ} (hN : 2401 ≤ N) : 4*N.primeCounting < N := by
  have h := Nat.primeCounting_add_le (a := 210) (k := 210) (by decide) le_rfl (N-210)
  rw [show 210+(N-210) = N by omega, show Nat.primeCounting 210 = 46 by
      rw [← count_eq _ (by decide)]
      decide +kernel,
    show Nat.totient 210 = 48 by decide +kernel] at h
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2400000 in
/-- An unconditional exclusion of the entire region x²/m ≤ 2. -/
theorem twice_root_lt_input_sq {x m : ℕ} (hx : 2 ≤ x) (hm : (x^4).primeCounting = m^2) :
    2*m < x^2 := by
  by_cases hx7 : 7 ≤ x
  · have hN : 7^4 ≤ x^4 := Nat.pow_le_pow_left hx7 4
    have h := quarter_sieve (N := x^4) (by norm_num at hN; exact hN)
    rw [hm] at h
    by_contra! hle
    have hs := Nat.pow_le_pow_left hle 2
    nlinarith only [h, hs]
  · have hx6 : x ≤ 6 := by omega
    have hn : ((x^4).primeCounting).sqrt^2 ≠ (x^4).primeCounting := by
      interval_cases x <;> rw [← count_eq _ (by decide)] <;> decide +kernel
    exact (hn (by rw [hm, Nat.sqrt_eq'])).elim

#print axioms twice_root_lt_input_sq

end QuarticPrimeSieve

namespace QuarticLocalSquares

/-- This includes the Jacobi symbol at any fixed positive odd denominator. -/
theorem not_all_negative (χ : ℕ →* ℤ) : ¬(χ 6 < 0 ∧ χ 210 < 0 ∧ χ 1715 < 0) := by
  rintro ⟨a, b, c⟩
  have h := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg a b) c
  have eq := congrArg χ (show (6*210*1715 : ℕ) = 1470^2 by decide)
  simp only [map_mul, map_pow] at eq
  rw [eq] at h
  exact (sq_nonneg (χ 1470)).not_gt h

private def quad (a b c r : ℤ) : ℤ := a * r^2 + b * r + c

/-- Lift a simple root of an integral quadratic through every power of a prime. -/
private theorem lift_quad (p : ℕ) [Fact p.Prime] (a b c : ℤ) (s : ZMod p)
    (hs : (a : ZMod p) * s^2 + (b : ZMod p) * s + (c : ZMod p) = 0)
    (hd : 2 * (a : ZMod p) * s + (b : ZMod p) ≠ 0) (k : ℕ) :
    ∃ r : ℤ, (p : ℤ) ^ (k+1) ∣ quad a b c r ∧ (r : ZMod p) = s := by
  obtain ⟨u, hu⟩ := ZMod.intCast_surjective ((2 * (a : ZMod p) * s + (b : ZMod p))⁻¹)
  induction k with
  | zero =>
    obtain ⟨r, hr⟩ := ZMod.intCast_surjective s
    refine ⟨r, ?_, hr⟩
    simpa only [zero_add, pow_one] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (quad a b c r) p).mp (by simpa [quad, hr] using hs)
  | succ k ih =>
    obtain ⟨r, hv, hr⟩ := ih
    let v := quad a b c r
    have hv0 : (v : ZMod p) = 0 := by simpa [v, quad, hr] using hs
    have hstep : (p : ℤ) ∣ 1 - (2*a*r+b)*u + a*v*u^2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      simp [hv0, hr, hu, hd]
    refine ⟨r-v*u, ?_, by push_cast; simp [hv0, hr]⟩
    rw [show quad a b c (r-v*u) = v*(1-(2*a*r+b)*u+a*v*u^2) by dsimp [v, quad]; ring,
        pow_succ]
    exact mul_dvd_mul hv hstep

private theorem square_of_dvd (p k : ℕ) (v r : ℤ) (h : (p : ℤ)^k ∣ r^2-v) :
    IsSquare (v : ZMod (p^k)) := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (r^2-v) (p^k)).mpr (by exact_mod_cast h)
  push_cast at hz
  exact ⟨(r : ZMod (p^k)), by linear_combination -hz⟩

private theorem lift_odd_square (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (v : ℤ) (hv : (v : ZMod p) ≠ 0) (hs : IsSquare (v : ZMod p)) (k : ℕ) :
    IsSquare (v : ZMod (p^(k+1))) := by
  obtain ⟨s, hs⟩ := hs
  have sn : s ≠ 0 := by intro he; simp [he] at hs; exact hv hs
  obtain ⟨r, hr, -⟩ := lift_quad p 1 0 (-v) s
    (by push_cast; linear_combination -hs) (by simpa using mul_ne_zero h2 sn) k
  exact square_of_dvd p _ v r (by simpa [quad, sub_eq_add_neg] using hr)

/-- Three negative quadratic characters are incompatible with their square product. -/
theorem triangle (p : ℕ) [Fact p.Prime] :
    IsSquare (6 : ZMod p) ∨ IsSquare (210 : ZMod p) ∨ IsSquare (1715 : ZMod p) := by
  by_contra! h
  obtain ⟨h₁, h₂, h₃⟩ := h
  have a : legendreSym p 6 = -1 := (legendreSym.eq_neg_one_iff p).2 (by simpa using h₁)
  have b : legendreSym p 210 = -1 := (legendreSym.eq_neg_one_iff p).2 (by simpa using h₂)
  have c : legendreSym p 1715 = -1 := (legendreSym.eq_neg_one_iff p).2 (by simpa using h₃)
  have e : legendreSym p ((6*210 : ℤ)*1715) = -1 := by
    rw [legendreSym.mul, legendreSym.mul, a, b, c]; norm_num
  exact (legendreSym.eq_neg_one_iff p).mp e ⟨1470, by norm_num⟩

private theorem two_power (k : ℕ) : IsSquare (57097 : ZMod (2^(k+1))) := by
  obtain ⟨r, hr, -⟩ := lift_quad 2 2 1 (-7137) 1 (by decide) (by decide) k
  have h : (2 : ℤ)^(k+1) ∣ (1+4*r)^2-57097 := by
    rw [show (1+4*r)^2-57097 = (quad 2 1 (-7137) r)*8 by dsimp [quad]; ring]
    exact dvd_mul_of_dvd_left hr _
  simpa using square_of_dvd 2 _ 57097 _ h

private theorem small_cast_ne (p a : ℕ) (ha : 0 < a) (hap : a < p) : (a : ZMod p) ≠ 0 := by
  exact fun h => (Nat.not_dvd_of_pos_of_lt ha hap) ((ZMod.natCast_eq_zero_iff a p).mp h)

/-- One member of this list is a square at every level of the fixed prime.
The chosen member can depend on the prime. -/
theorem local_witness (p : ℕ) [hp : Fact p.Prime] :
    ∃ v ∈ ([6, 22, 210, 1715, 57097] : List ℤ),
      ∀ k : ℕ, IsSquare (v : ZMod (p^(k+1))) := by
  rcases le_or_gt p 7 with h | h
  · have prime := hp.out
    interval_cases p <;> norm_num at prime
    all_goals clear hp
    · exact ⟨57097, by decide, fun k => by simpa using two_power k⟩
    · exact ⟨22, by decide, lift_odd_square 3 (by decide) 22 (by decide) ⟨1, by decide⟩⟩
    · let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      exact ⟨6, by decide, lift_odd_square 5 (by decide) 6 (by decide) ⟨1, by decide⟩⟩
    · let _ : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
      exact ⟨22, by decide, lift_odd_square 7 (by decide) 22 (by decide) ⟨1, by decide⟩⟩
  · have h₂ : (2 : ZMod p) ≠ 0 := small_cast_ne p 2 (by decide) (by omega)
    have h₃ : (3 : ZMod p) ≠ 0 := small_cast_ne p 3 (by decide) (by omega)
    have h₅ : (5 : ZMod p) ≠ 0 := small_cast_ne p 5 (by decide) (by omega)
    have h₇ : (7 : ZMod p) ≠ 0 := small_cast_ne p 7 (by decide) h
    rcases triangle p with a | b | c
    · refine ⟨6, by decide, lift_odd_square p h₂ _ ?_ (by simpa using a)⟩
      push_cast
      rw [show (6 : ZMod p) = 2*3 by norm_num]
      exact mul_ne_zero h₂ h₃
    · refine ⟨210, by decide, lift_odd_square p h₂ _ ?_ (by simpa using b)⟩
      push_cast
      rw [show (210 : ZMod p) = 2*3*5*7 by norm_num]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ h₃) h₅) h₇
    · refine ⟨1715, by decide, lift_odd_square p h₂ _ ?_ (by simpa using c)⟩
      push_cast
      rw [show (1715 : ZMod p) = 5*7^3 by norm_num]
      exact mul_ne_zero h₅ (pow_ne_zero _ h₇)

open QuarticPrimeSieve

/-- For any fixed prime, one of the five inputs gives a square modulo every positive
power of that prime. All five prime counts are evaluated inside the kernel. -/
theorem quartic_local_square (p : ℕ) [Fact p.Prime] :
    ∃ x ∈ ([2, 3, 6, 11, 29] : List ℕ), ∀ k : ℕ,
      IsSquare (((x^4).primeCounting : ℕ) : ZMod (p^(k+1))) := by
  obtain ⟨v, hv, H⟩ := local_witness p
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, by decide, fun k => by rw [count_2]; simpa using H k⟩
  · exact ⟨3, by decide, fun k => by rw [count_3]; simpa using H k⟩
  · exact ⟨6, by decide, fun k => by rw [count_6]; simpa using H k⟩
  · exact ⟨11, by decide, fun k => by rw [count_11]; simpa using H k⟩
  · exact ⟨29, by decide, fun k => by rw [count_29]; simpa using H k⟩

#print axioms quartic_local_square
#print axioms not_all_negative

end QuarticLocalSquares
