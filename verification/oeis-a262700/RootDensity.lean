import Mathlib

/-! Counting the possible output roots in Sun's prime-counting equation (OEIS A262700).
The estimates use Chebyshev's lower bound in Mathlib. -/
namespace SunRootDensity

open Filter Real
open scoped Topology

private theorem eventual_log_bound {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, log (n : ℝ) ≤ c * (n : ℝ) ^ r := by
  have h := tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop hr).bound hc)
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn'),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)] using hn

/-- A weak consequence of the elementary lower bound on the number of primes. -/
theorem eventually_rpow_le_primeCounting {s : ℝ} (hs : s < 1) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ s ≤ (n.primeCounting : ℝ) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (eventual_log_bound (r := 1) (c := 1/8)
    (by norm_num) (by norm_num))
  filter_upwards [eventual_log_bound (r := 1-s) (c := 1/4) (by linarith) (by norm_num),
    eventually_ge_atTop K, eventually_ge_atTop 2] with n hlog hnK hn2
  have hn : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hnext := hK (n+1) (by omega)
  push_cast at hnext
  rw [Real.rpow_one] at hnext
  have hcheb := (div_le_iff₀ (Real.log_pos hn)).mp (Chebyshev.pi_ge n)
  have htwo : (1:ℝ)/2 ≤ log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h ⊢
    linarith
  have hmain : (n:ℝ)^s * log n ≤ (n:ℝ)/4 := calc
    _ ≤ (n:ℝ)^s * ((1/4) * (n:ℝ)^(1-s)) :=
      mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hn0.le _)
    _ = ((n:ℝ)^s * (n:ℝ)^(1-s))/4 := by ring
    _ = (n:ℝ)/4 := by rw [← Real.rpow_add hn0, show s+(1-s)=1 by ring, Real.rpow_one]
  apply (mul_le_mul_iff_left₀ (Real.log_pos hn)).mp
  nlinarith [mul_le_mul_of_nonneg_left htwo hn0.le]

/-- Number of primes at most the d-th power of x. -/
def countAt (x d : ℕ) := (x ^ d).primeCounting

/-- Ordered inputs in either problem have a smaller count whose square is at most the target. -/
private theorem input_bound {b : ℝ} (hb : 1/2 < b) :
    ∃ A : ℕ, ∀ {x d P : ℕ}, 2 ≤ x → 3 ≤ d → countAt x d ^ 2 ≤ P ^ d →
      x ≤ A + ⌊(P : ℝ)^b⌋₊ := by
  have hb0 : 0 < b := by linarith
  have hs : 1 / (2*b) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨A, hA⟩ := eventually_atTop.1 (eventually_rpow_le_primeCounting hs)
  refine ⟨A, ?_⟩
  intro x d P hx hd hprod
  by_cases hlarge : A ≤ x^d
  · have hlo := hA (x^d) hlarge
    have hhi : ((countAt x d : ℕ) : ℝ)^2 ≤ (P : ℝ)^d := by exact_mod_cast hprod
    have hxreal : (x : ℝ)^d ≤ ((P : ℝ)^b)^d := calc
      (x : ℝ)^d = ((((x^d : ℕ) : ℝ)^(1/(2*b)))^(2*b)) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), div_mul_cancel₀ _ (by positivity : 2*b ≠ 0), Real.rpow_one, Nat.cast_pow]
      _ ≤ (countAt x d : ℝ)^(2*b) := Real.rpow_le_rpow (by positivity) hlo (by positivity)
      _ = ((countAt x d : ℝ)^2)^b := Real.rpow_natCast_mul (Nat.cast_nonneg _) 2 b
      _ ≤ ((P : ℝ)^d)^b := Real.rpow_le_rpow (by positivity) hhi hb0.le
      _ = ((P : ℝ)^b)^d := by
        rw [← Real.rpow_natCast_mul (Nat.cast_nonneg P),
          ← Real.rpow_mul_natCast (Nat.cast_nonneg P), mul_comm]
    have hxroot := le_of_pow_le_pow_left₀ (by omega : d ≠ 0)
      (Real.rpow_nonneg (Nat.cast_nonneg P) b) hxreal
    exact (Nat.le_floor hxroot).trans (Nat.le_add_left _ _)
  · have hxpow : x ≤ x^d := calc
      x = x^1 := by simp
      _ ≤ x^d := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- Prime roots up to P, allowing any two inputs and exponents from three through D. -/
noncomputable def primeRoots (P D : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 P).filter fun p => p.Prime ∧ ∃ d x y : ℕ,
    3 ≤ d ∧ d ≤ D ∧ 2 ≤ x ∧ 2 ≤ y ∧ countAt x d * countAt y d = p^d

/-- Positive integer roots up to P obtained from two equal inputs. -/
noncomputable def diagonalRoots (P D : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 P).filter fun z => ∃ d x : ℕ,
    3 ≤ d ∧ d ≤ D ∧ 2 ≤ x ∧ countAt x d ^ 2 = z^d

/-- Recover the prime from either factor of a product that is a power of that prime. -/
private theorem prime_label {x y d p : ℕ} (hp : p.Prime) (hx : 2 ≤ x) (hd : 3 ≤ d)
    (h : countAt x d * countAt y d = p^d) : (countAt x d).minFac = p := by
  have harg : 8 ≤ x^d := calc
    2^3 ≤ x^3 := Nat.pow_le_pow_left hx _
    _ ≤ x^d := Nat.pow_le_pow_right (by omega) hd
  have hn : 1 < countAt x d := lt_of_lt_of_le (by decide : 1 < Nat.primeCounting 8)
    (Nat.monotone_primeCounting harg)
  exact Nat.prime_eq_prime_of_dvd_pow (Nat.minFac_prime (by omega)) hp
    ((Nat.minFac_dvd _).trans ⟨countAt y d,h.symm⟩)

private noncomputable def diagonalLabel (w : ℕ × ℕ) : ℕ := by
  classical
  exact if h : ∃ z : ℕ, z^w.2 = countAt w.1 w.2 ^ 2 then h.choose else 0

private theorem diagonal_label {d x z : ℕ} (hd : 3 ≤ d) (he : countAt x d ^ 2 = z^d) :
    diagonalLabel (x,d) = z := by
  classical
  have h : ∃ k : ℕ, k^d = countAt x d ^ 2 := ⟨z,he.symm⟩
  simp only [diagonalLabel, dif_pos h]
  exact Nat.pow_left_injective (by omega : d ≠ 0) (h.choose_spec.trans he)

private noncomputable def box (A P D : ℕ) (b : ℝ) :=
  Finset.Icc 1 (A + ⌊(P:ℝ)^b⌋₊) ×ˢ Finset.Icc 1 D

private theorem box_card (A P D : ℕ) (b : ℝ) :
    (box A P D b).card = (A + ⌊(P:ℝ)^b⌋₊)*D := by
  simp [box]

/-- Both exceptional sets fit in the same box of smaller inputs and exponents. -/
theorem root_counts_le {b : ℝ} (hb : 1/2 < b) :
    ∃ A : ℕ, ∀ P D : ℕ, (primeRoots P D).card ≤ (A + ⌊(P:ℝ)^b⌋₊)*D ∧
      (diagonalRoots P D).card ≤ (A + ⌊(P:ℝ)^b⌋₊)*D := by
  classical
  obtain ⟨A, bound⟩ := input_bound hb
  refine ⟨A, fun P D => ?_⟩
  let B := box A P D b
  have hB : B.card = (A + ⌊(P:ℝ)^b⌋₊)*D := box_card _ _ _ _
  constructor
  · let label := fun w : ℕ × ℕ => (countAt w.1 w.2).minFac
    suffices h : primeRoots P D ⊆ B.image label from
      ((Finset.card_le_card h).trans Finset.card_image_le).trans_eq hB
    intro p hp
    obtain ⟨hpI, hprime, d, x, y, hd, hdD, hx, hy, he⟩ := Finset.mem_filter.mp hp
    have hP := (Finset.mem_Icc.mp hpI).2
    have ordered {s t : ℕ} (hs : 2 ≤ s) (hle : countAt s d ≤ countAt t d)
        (h : countAt s d * countAt t d = p^d) : p ∈ B.image label := by
      have hsq : countAt s d ^ 2 ≤ P^d := calc
        _ ≤ countAt s d * countAt t d := by simpa [pow_two] using Nat.mul_le_mul_left (countAt s d) hle
        _ = p^d := h
        _ ≤ P^d := Nat.pow_le_pow_left hP _
      apply Finset.mem_image.mpr
      exact ⟨(s,d), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, bound hs hd hsq⟩,
        Finset.mem_Icc.mpr ⟨by omega,hdD⟩⟩, prime_label hprime hs hd h⟩
    rcases le_total (countAt x d) (countAt y d) with h | h
    · exact ordered hx h he
    · exact ordered hy h ((Nat.mul_comm _ _).trans he)
  · suffices h : diagonalRoots P D ⊆ B.image diagonalLabel from
      ((Finset.card_le_card h).trans Finset.card_image_le).trans_eq hB
    intro z hz
    obtain ⟨hzI, d, x, hd, hdD, hx, he⟩ := Finset.mem_filter.mp hz
    have hsq := he.le.trans (Nat.pow_le_pow_left (Finset.mem_Icc.mp hzI).2 d)
    exact Finset.mem_image.mpr ⟨(x,d), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, bound hx hd hsq⟩, Finset.mem_Icc.mpr ⟨by omega,hdD⟩⟩,
      diagonal_label hd he⟩

private theorem density_of_power_bound (F : ℕ → ℕ) {s K : ℝ} (hs : s < 1) (hK : 0 ≤ K)
    (hF : ∀ᶠ P : ℕ in atTop, (F P : ℝ) ≤ K*(P:ℝ)^s) :
    Tendsto (fun P : ℕ => (F P : ℝ) / P.primeCounting) atTop (𝓝 0) := by
  obtain ⟨t,ht,ht1⟩ := exists_between hs
  have hlimit : Tendsto (fun P : ℕ => K*(P:ℝ)^(s-t)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < t-s by linarith)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, neg_sub, mul_zero] using (tendsto_const_nhds (x := K)).mul h
  apply squeeze_zero' (Eventually.of_forall fun P => by positivity) _ hlimit
  filter_upwards [hF, eventually_rpow_le_primeCounting ht1, eventually_ge_atTop 1] with P hsize hπ hP
  have hP0 : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  calc
    _ ≤ (K*(P:ℝ)^s) / (P:ℝ)^t :=
      div_le_div₀ (by positivity) hsize (Real.rpow_pos_of_pos hP0 t) hπ
    _ = _ := by rw [Real.rpow_sub hP0]; ring

/-- Counts in these boxes are negligible even relative to the number of primes. -/
private theorem box_density (F : ℕ → ℕ → ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1/2)
    (hF : ∀ b : ℝ, 1/2 < b → ∃ A : ℕ, ∀ P D : ℕ,
      F P D ≤ (A + ⌊(P:ℝ)^b⌋₊)*D) (D : ℕ → ℕ) {C : ℝ} (hC : 0 < C)
    (hD : ∀ᶠ P : ℕ in atTop, (D P : ℝ) ≤ C*(P:ℝ)^a) :
    Tendsto (fun P : ℕ => (F P (D P) : ℝ) / P.primeCounting) atTop (𝓝 0) := by
  obtain ⟨b, hb, hba⟩ := exists_between (show (1/2:ℝ) < 1-a by linarith)
  obtain ⟨A, hA⟩ := hF b hb
  apply density_of_power_bound (fun P => F P (D P)) (s := a+b) (K := (A+1)*C)
    (by linarith) (by positivity)
  filter_upwards [hD, eventually_ge_atTop 1] with P hDP hP
  have hP1 : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hP0 : (0:ℝ) < P := by linarith
  have hb1 : (1:ℝ) ≤ (P:ℝ)^b := Real.one_le_rpow hP1 (by linarith)
  have hAb : (A:ℝ) + ⌊(P:ℝ)^b⌋₊ ≤ (A+1)*(P:ℝ)^b := by
    have hfloor := Nat.floor_le (Real.rpow_nonneg hP0.le b)
    nlinarith [mul_nonneg (Nat.cast_nonneg A) (sub_nonneg.mpr hb1)]
  calc
    _ ≤ ((A:ℝ) + ⌊(P:ℝ)^b⌋₊) * (D P:ℝ) := by exact_mod_cast hA P (D P)
    _ ≤ ((A+1)*(P:ℝ)^b) * (C*(P:ℝ)^a) := mul_le_mul hAb hDP (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_add hP0]; ring

/-- The exceptional prime roots have relative density zero for any exponent budget
of order P^a with a strictly below one half. -/
theorem prime_root_density {a C : ℝ} (ha : 0 ≤ a) (ha' : a < 1/2) (hC : 0 < C)
    (D : ℕ → ℕ) (hD : ∀ᶠ P : ℕ in atTop, (D P : ℝ) ≤ C*(P:ℝ)^a) :
    Tendsto (fun P : ℕ => ((primeRoots P (D P)).card : ℝ) / P.primeCounting) atTop (𝓝 0) := by
  apply box_density (fun P d => (primeRoots P d).card) ha ha' _ D hC hD
  intro b hb
  obtain ⟨A,hA⟩ := root_counts_le hb
  exact ⟨A,fun P d => (hA P d).1⟩

/-- Even the number of all integer diagonal roots is negligible relative to the primes. -/
theorem diagonal_root_density {a C : ℝ} (ha : 0 ≤ a) (ha' : a < 1/2) (hC : 0 < C)
    (D : ℕ → ℕ) (hD : ∀ᶠ P : ℕ in atTop, (D P : ℝ) ≤ C*(P:ℝ)^a) :
    Tendsto (fun P : ℕ => ((diagonalRoots P (D P)).card : ℝ) / P.primeCounting) atTop (𝓝 0) := by
  apply box_density (fun P d => (diagonalRoots P d).card) ha ha' _ D hC hD
  intro b hb
  obtain ⟨A,hA⟩ := root_counts_le hb
  exact ⟨A,fun P d => (hA P d).2⟩

/-- Prime output roots for exactly the fourth-power equation. -/
noncomputable def quarticPrimeRoots (P : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 P).filter fun p => p.Prime ∧ ∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧
    countAt x 4 * countAt y 4 = p^4

/-- Integer roots of square prime counts at fourth powers. -/
noncomputable def quarticDiagonalRoots (P : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 P).filter fun m => ∃ x : ℕ, 2 ≤ x ∧ countAt x 4 = m^2

/-- The quartic prime roots have relative density zero among primes. Even the count
of all integer quartic diagonal roots is negligible relative to the number of primes. -/
theorem quartic_root_density :
    Tendsto (fun P : ℕ => ((quarticPrimeRoots P).card : ℝ) / P.primeCounting) atTop (𝓝 0) ∧
    Tendsto (fun P : ℕ => ((quarticDiagonalRoots P).card : ℝ) / P.primeCounting) atTop (𝓝 0) := by
  classical
  have hD : ∀ᶠ P : ℕ in atTop, ((4:ℕ):ℝ) ≤ 4*(P:ℝ)^(0:ℝ) := by simp
  have hp := prime_root_density (a := 0) (by norm_num) (by norm_num) (by norm_num) (fun _ => 4) hD
  have hd := diagonal_root_density (a := 0) (by norm_num) (by norm_num) (by norm_num) (fun _ => 4) hD
  constructor
  · apply squeeze_zero (fun P => by positivity) _ hp
    intro P
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro p hm
    obtain ⟨hI, hprime, x, y, hx, hy, he⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hI,hprime,4,x,y,by decide,le_rfl,hx,hy,he⟩
  · apply squeeze_zero (fun P => by positivity) _ hd
    intro P
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro m hm
    obtain ⟨hI,x,hx,he⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hI,4,x,by decide,le_rfl,hx,by rw [he]; ring⟩

private theorem empty_block (S : Finset ℕ) {M L B : ℕ} (hL : 0 < L) (h : S.card < B) :
    ∃ j < B, ∀ z ∈ Finset.Ico (M+j*L) (M+(j+1)*L), z ∉ S := by
  let label := fun z : ℕ => (z-M)/L
  have hex : ∃ j ∈ Finset.range B, j ∉ S.image label := by
    by_contra! H
    have := Finset.card_le_card (show Finset.range B ⊆ S.image label from H)
    simpa using (not_lt_of_ge (this.trans Finset.card_image_le)) (by simpa using h)
  obtain ⟨j,hj,hab⟩ := hex
  refine ⟨j,Finset.mem_range.mp hj,?_⟩
  intro z hz hzS
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hz
  apply hab
  refine Finset.mem_image.mpr ⟨z,hzS,le_antisymm ?_ ?_⟩
  · apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hL).mpr (by change z-M < (j+1)*L; omega)
  · exact (Nat.le_div_iff_mul_le hL).mpr (by omega)

/-- Every sufficiently large scale [n^8,2*n^8) contains n consecutive roots that avoid
all equal-input solutions and all prime-root solutions for every exponent from 3 through n. -/
theorem consecutive_exclusions :
    ∀ᶠ n : ℕ in atTop, ∃ l : ℕ, n^8 ≤ l ∧ l+n ≤ 2*n^8 ∧
      ∀ z ∈ Finset.Ico l (l+n), z ∉ diagonalRoots (2*n^8) n ∧ z ∉ primeRoots (2*n^8) n := by
  obtain ⟨A,hA⟩ := root_counts_le (b := 5/8) (by norm_num)
  filter_upwards [eventually_ge_atTop (2*A+6)] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn5 : 1 ≤ n^5 := Nat.one_le_pow _ _ hn1
  have hfloor : ⌊((2*n^8 : ℕ):ℝ)^(5/8:ℝ)⌋₊ ≤ 2*n^5 := by
    have hr : (((2*n^8:ℕ):ℝ))^(5/8:ℝ) ≤ (2:ℝ)*n^5 := by
      push_cast
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (by positivity),
        ← Real.rpow_natCast_mul (Nat.cast_nonneg n), show ((8:ℕ):ℝ)*(5/8)=5 by norm_num,
        show (n:ℝ)^(5:ℝ) = (n:ℝ)^5 from Real.rpow_natCast _ 5]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
    exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hr
  have hc := hA (2*n^8) n
  let S := diagonalRoots (2*n^8) n ∪ primeRoots (2*n^8) n
  have hcard : S.card < n^7 := calc
    _ ≤ (diagonalRoots (2*n^8) n).card + (primeRoots (2*n^8) n).card := Finset.card_union_le _ _
    _ ≤ (A+2*n^5)*n + (A+2*n^5)*n := by
      have H := Nat.mul_le_mul_right n (Nat.add_le_add_left hfloor A)
      exact Nat.add_le_add (hc.2.trans H) (hc.1.trans H)
    _ ≤ (2*A+4)*n^6 := by
      have h := Nat.mul_le_mul_left A hn5
      calc
        _ ≤ (A*n^5+2*n^5)*n+(A*n^5+2*n^5)*n := by gcongr <;> simpa using h
        _ = _ := by ring
    _ < n*n^6 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = _ := by ring
  obtain ⟨j,hj,hgap⟩ := empty_block (M := n^8) (L := n) S (by omega) hcard
  refine ⟨n^8+j*n, Nat.le_add_right _ _, ?_, ?_⟩
  · have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hj)
    nlinarith only [h]
  · intro z hz
    have eq : n^8+(j+1)*n = n^8+j*n+n := by ring
    exact Finset.notMem_union.mp (hgap z (eq ▸ hz))

/-- No prime count at a fourth power divides the fourth power of this coefficient. -/
def excludesDivisors (c : ℕ) : Prop := ∀ x : ℕ, 2 ≤ x → ¬ countAt x 4 ∣ c^4

/-- Prime parameters p up to P for which the output root c*p occurs. -/
noncomputable def multiplePrimeRoots (c P : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 P).filter fun p => p.Prime ∧ ∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧
    countAt x 4 * countAt y 4 = (c*p)^4

private theorem cofactor_unique {c u p q : ℕ} (hu : ¬ u ∣ c^4) (hp : p.Prime) (hq : q.Prime)
    (hup : u ∣ (c*p)^4) (huq : u ∣ (c*q)^4) : p = q := by
  by_contra hne
  have h1 : Nat.gcd (p^4) (q^4) = 1 := (((Nat.coprime_primes hp hq).mpr hne).pow_left 4).pow_right 4
  apply hu
  simpa only [mul_pow, Nat.gcd_mul_left, h1, mul_one] using Nat.dvd_gcd hup huq

private noncomputable def cofactorLabel (c u : ℕ) : ℕ := by
  classical
  exact if h : ∃ p : ℕ, p.Prime ∧ u ∣ (c*p)^4 then h.choose else 0

/-- A finite check of the divisors of c^4 transfers to an infinite family of output roots. -/
theorem multiple_prime_root_density (c : ℕ) (hc : excludesDivisors c) :
    Tendsto (fun P : ℕ => ((multiplePrimeRoots c P).card : ℝ) / P.primeCounting) atTop (𝓝 0) := by
  classical
  let b : ℝ := 2/3
  have hb : 1/2 < b := by norm_num [b]
  obtain ⟨A,bound⟩ := input_bound hb
  apply density_of_power_bound (fun P => (multiplePrimeRoots c P).card) (s := b)
    (K := (A:ℝ)+(c:ℝ)^b) (by norm_num [b]) (by positivity)
  filter_upwards [eventually_ge_atTop 1] with P hP
  let B := Finset.Icc 1 (A + ⌊((c*P:ℕ):ℝ)^b⌋₊)
  let label := fun x => cofactorLabel c (countAt x 4)
  have hs : multiplePrimeRoots c P ⊆ B.image label := by
    intro p hp
    obtain ⟨hpI,hprime,x,y,hx,hy,he⟩ := Finset.mem_filter.mp hp
    have hpP := (Finset.mem_Icc.mp hpI).2
    have ordered {s t : ℕ} (hs : 2 ≤ s) (hle : countAt s 4 ≤ countAt t 4)
        (h : countAt s 4 * countAt t 4 = (c*p)^4) : p ∈ B.image label := by
      have hdvd : countAt s 4 ∣ (c*p)^4 := ⟨countAt t 4,h.symm⟩
      have hsq : countAt s 4 ^ 2 ≤ (c*P)^4 := calc
        _ ≤ countAt s 4 * countAt t 4 := by simpa [pow_two] using Nat.mul_le_mul_left (countAt s 4) hle
        _ = _ := h
        _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_left c hpP) _
      have witness : ∃ q : ℕ, q.Prime ∧ countAt s 4 ∣ (c*q)^4 := ⟨p,hprime,hdvd⟩
      refine Finset.mem_image.mpr ⟨s,Finset.mem_Icc.mpr ⟨by omega,bound hs (by decide) hsq⟩,?_⟩
      change cofactorLabel c (countAt s 4) = p
      rw [cofactorLabel,dif_pos witness]
      exact cofactor_unique (hc s hs) witness.choose_spec.1 hprime witness.choose_spec.2 hdvd
    rcases le_total (countAt x 4) (countAt y 4) with h | h
    · exact ordered hx h he
    · exact ordered hy h ((Nat.mul_comm _ _).trans he)
  have hcard : (multiplePrimeRoots c P).card ≤ A + ⌊((c*P:ℕ):ℝ)^b⌋₊ := by
    simpa [B] using (Finset.card_le_card hs).trans Finset.card_image_le
  have hP1 : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hPb : (1:ℝ) ≤ (P:ℝ)^b := Real.one_le_rpow hP1 (by norm_num [b])
  calc
    _ ≤ (A:ℝ) + ⌊((c*P:ℕ):ℝ)^b⌋₊ := by exact_mod_cast hcard
    _ ≤ (A:ℝ) + ((c*P:ℕ):ℝ)^b := add_le_add (le_refl (A:ℝ)) (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg (c*P)) b))
    _ ≤ _ := by
      rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg c) (Nat.cast_nonneg P)]
      nlinarith [mul_nonneg (Nat.cast_nonneg A) (sub_nonneg.mpr hPb)]

/-- A certificate of consecutive inputs strictly bracketing every divisor proves
the premise of the cofactor theorem. -/
theorem excludesDivisors_of_gaps {c : ℕ} (h : ∀ u : ℕ, u ∣ c^4 →
    ∃ k : ℕ, countAt k 4 < u ∧ u < countAt (k+1) 4) : excludesDivisors c := by
  intro x _ hu
  obtain ⟨k,hl,hr⟩ := h (countAt x 4) hu
  rcases le_or_gt x k with hle | hgt
  · exact hl.not_ge (Nat.monotone_primeCounting (Nat.pow_le_pow_left hle 4))
  · exact hr.not_ge (Nat.monotone_primeCounting (Nat.pow_le_pow_left (show k+1 ≤ x by omega) 4))

theorem excludesDivisors_of_dvd {a c : ℕ} (hd : a ∣ c) (hc : excludesDivisors c) : excludesDivisors a :=
  fun x hx hu => hc x hx (hu.trans (pow_dvd_pow_of_dvd hd 4))

/-- The same primes avoid all coefficients in a fixed finite family, up to a set
of relative density zero. -/
theorem finite_cofactor_density (coefficients : Finset ℕ) :
    (∀ c ∈ coefficients, excludesDivisors c) →
    Tendsto (fun P : ℕ => ((coefficients.biUnion (fun c => multiplePrimeRoots c P)).card : ℝ) /
      P.primeCounting) atTop (𝓝 0) := by
  classical
  induction coefficients using Finset.induction_on with
  | empty => simp
  | @insert c cs hc ih =>
    intro hall
    have first := multiple_prime_root_density c (hall c (by simp))
    have rest := ih (fun k hk => hall k (Finset.mem_insert_of_mem hk))
    apply squeeze_zero (fun P => by positivity) _ (by simpa using first.add rest)
    intro P
    rw [Finset.biUnion_insert, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le _ _) (by positivity)

theorem divisor_family_density (c : ℕ) (hc : excludesDivisors c) :
    Tendsto (fun P : ℕ => ((c.divisors.biUnion (fun a => multiplePrimeRoots a P)).card : ℝ) /
      P.primeCounting) atTop (𝓝 0) :=
  finite_cofactor_density c.divisors fun _ hd => excludesDivisors_of_dvd (Nat.mem_divisors.mp hd).1 hc

/-- The first two positive quartic counts are 6 and 22, so no positive count divides 16. -/
theorem two_excludesDivisors : excludesDivisors 2 := by
  intro x hx
  by_cases h : x = 2
  · subst x; decide
  · have hl : 2^4 < countAt x 4 := lt_of_lt_of_le (by decide : 2^4 < countAt 3 4)
      (Nat.monotone_primeCounting (Nat.pow_le_pow_left (show 3 ≤ x by omega) 4))
    exact fun hdiv => hl.not_ge (Nat.le_of_dvd (by decide) hdiv)

theorem twice_prime_root_density :
    Tendsto (fun P : ℕ => ((multiplePrimeRoots 2 P).card : ℝ) / P.primeCounting) atTop (𝓝 0) :=
  multiple_prime_root_density 2 two_excludesDivisors

#print axioms multiple_prime_root_density
#print axioms excludesDivisors_of_gaps
#print axioms excludesDivisors_of_dvd
#print axioms divisor_family_density
#print axioms twice_prime_root_density
#print axioms root_counts_le
#print axioms prime_root_density
#print axioms diagonal_root_density
#print axioms quartic_root_density
#print axioms consecutive_exclusions

end SunRootDensity
