import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

namespace QuarticPrimeRatio

/-- Prime-count density along fourth powers, or its analogue for a supplied count. -/
def density (C : ℕ → ℕ) (x : ℕ) : ℚ := (C x : ℚ) / (x : ℚ)^4

theorem decrease_from_adjacent (C : ℕ → ℕ)
    (h : ∀ x, 2 ≤ x → density C (x + 1) < density C x) :
    StrictAntiOn (density C) (Set.Ici 2) :=
  strictAntiOn_of_add_one_lt Set.ordConnected_Ici (fun x _ hx _ => h x hx)

/-- A decreasing smooth center gives strict decrease once its drop exceeds both errors. -/
theorem decrease_of_center (C : ℕ → ℕ) (F E : ℕ → ℝ) (cutoff : ℕ)
    (small : ∀ x, 2 ≤ x → x < cutoff → density C (x+1) < density C x)
    (near : ∀ x, cutoff ≤ x → |(density C x : ℝ) - F x| ≤ E x)
    (gap : ∀ x, cutoff ≤ x → E x + E (x+1) < F x - F (x+1)) :
    StrictAntiOn (density C) (Set.Ici 2) := by
  apply decrease_from_adjacent
  intro x hx
  by_cases h : x < cutoff
  · exact small x hx h
  · have hc : cutoff ≤ x := by omega
    have h₁ := (abs_le.mp (near x hc)).1
    have h₂ := (abs_le.mp (near (x+1) (by omega))).2
    have h₃ := gap x hc
    exact_mod_cast (show (density C (x+1) : ℝ) < (density C x : ℝ) by linarith)

theorem density_of_ratio {C : ℕ → ℕ} {a b x m : ℕ}
    (hx : 0 < x) (ha : 0 < a) (hm : C x = m^2) (hr : a*m = b*x^2) :
    density C x = ((b : ℚ) / a)^2 := by
  have hr' : (a : ℚ)*m = (b : ℚ)*x^2 := by exact_mod_cast hr
  rw [density, hm, Nat.cast_pow, div_pow]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  calc
    (m : ℚ)^2 * a^2 = ((a : ℚ)*m)^2 := by ring
    _ = ((b : ℚ)*x^2)^2 := by rw [hr']
    _ = (b : ℚ)^2 * x^4 := by ring

theorem unique_input {C : ℕ → ℕ} {a b x y m n : ℕ}
    (h : StrictAntiOn (density C) (Set.Ici 2)) (ha : 0 < a)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hm : C x = m^2) (hn : C y = n^2)
    (hr : a*m = b*x^2) (hs : a*n = b*y^2) : x = y := by
  apply h.injOn hx hy
  exact (density_of_ratio (by omega) ha hm hr).trans
    (density_of_ratio (by omega) ha hn hs).symm

theorem admissible_input {a b m x : ℕ} (hab : a.Coprime b) (hr : a*m = b*x^2) :
    Nat.ceilRoot 2 a ∣ x := by
  apply (Nat.dvd_pow_iff_ceilRoot_dvd (by decide : 2 ≠ 0)).mp
  exact hab.dvd_of_dvd_mul_left ⟨m, hr.symm⟩

/-- Two strict signs at successive allowed inputs exclude every square on the ray. -/
theorem exclude_bracket {C : ℕ → ℕ} {a b k : ℕ}
    (h : StrictAntiOn (density C) (Set.Ici 2)) (ha : 0 < a) (hab : a.Coprime b)
    (hk : 2 ≤ Nat.ceilRoot 2 a * k)
    (hlo : ((b : ℚ) / a)^2 < density C (Nat.ceilRoot 2 a * k))
    (hhi : density C (Nat.ceilRoot 2 a * (k+1)) < ((b : ℚ) / a)^2) :
    ∀ x m, 2 ≤ x → C x = m^2 → a*m ≠ b*x^2 := by
  intro x m hx hm hr
  have he := density_of_ratio (by omega : 0 < x) ha hm hr
  obtain ⟨j, hj⟩ := admissible_input hab hr
  by_cases hjk : j ≤ k
  · have hle : x ≤ Nat.ceilRoot 2 a * k := hj ▸ Nat.mul_le_mul_left _ hjk
    exact (not_lt_of_ge (h.antitoneOn hx hk hle)) (he ▸ hlo)
  · have hmle : Nat.ceilRoot 2 a * (k+1) ≤ x := hj ▸ Nat.mul_le_mul_left _ (by omega)
    have hnext : 2 ≤ Nat.ceilRoot 2 a * (k+1) :=
      hk.trans (Nat.mul_le_mul_left _ (Nat.le_succ k))
    exact (not_lt_of_ge (h.antitoneOn hnext hx hmle)) (he ▸ hhi)

/-- When a square is strictly between the neighboring counts, it can occur only at x. -/
theorem isolated_root {C : ℕ → ℕ} (h : Monotone C) {x y m : ℕ} (hy : C y = m^2)
    (lo : C (x-1) < m^2) (hi : m^2 < C (x+1)) : y = x := by
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have hle := h (show y ≤ x-1 by omega)
    omega
  · exact heq
  · have hle := h (show x+1 ≤ y by omega)
    omega

theorem exclude_root_between {C : ℕ → ℕ} (h : Monotone C) {x m : ℕ}
    (lo : C x < m^2) (hi : m^2 < C (x+1)) (y : ℕ) : C y ≠ m^2 := by
  intro heq
  by_cases hy : y ≤ x
  · have hle := h hy
    omega
  · have hle := h (show x+1 ≤ y by omega)
    omega

/-- An explicit bound along fourth powers, using Chebyshev's estimate in Mathlib. -/
theorem quartic_log_bound {x : ℕ} (hx : 2 ≤ x) :
    ((x^4).primeCounting : ℝ) * Real.log x < (x : ℝ)^4 := by
  have hx' : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have xpos : 0 < (x : ℝ) := by linarith
  have logpos : 0 < Real.log x := Real.log_pos hx'
  have hsqrt : Real.sqrt ((x : ℝ)^4) = (x : ℝ)^2 := by
    rw [show (x : ℝ)^4 = ((x : ℝ)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hfloor : ⌊(x : ℝ)^4⌋₊ = x^4 := by rw [← Nat.cast_pow, Nat.floor_natCast]
  have hc := Chebyshev.pi_le_log4_mul_div (one_lt_pow₀ hx' (by decide : 4 ≠ 0))
  rw [hfloor, hsqrt, Real.log_pow] at hc
  norm_num only [Nat.cast_ofNat] at hc
  have hh : (((x^4).primeCounting : ℝ) - (x : ℝ)^2) * (2*Real.log x)
      ≤ Real.log 4 * (x : ℝ)^4 :=
    (le_div_iff₀ (by positivity)).mp (by linarith only [hc])
  have hlog : Real.log 4 < (3 : ℝ)/2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have hs : 4*Real.log x ≤ (x : ℝ)^2 := by
    nlinarith only [Real.log_le_sub_one_of_pos xpos, sq_nonneg ((x : ℝ)-2)]
  nlinarith only [hh, mul_le_mul_of_nonneg_right hs (sq_nonneg (x : ℝ)),
    mul_lt_mul_of_pos_right hlog (show 0 < (x : ℝ)^4 by positivity)]

/-- An elementary lower bound for the prime count at every integer fourth power. -/
theorem quartic_log_lower {x : ℕ} (hx : 2 ≤ x) :
    (x : ℝ)^4 < 8 * ((x^4).primeCounting : ℝ) * Real.log x := by
  by_cases htwo : x = 2
  · subst x
    have hc : (2^4 : ℕ).primeCounting = 6 := by decide +kernel
    rw [hc]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [Real.log_two_gt_d9]
  have hx3 : 3 ≤ (x : ℝ) := by exact_mod_cast (show 3 ≤ x by omega)
  have he : 0 < (x : ℝ) := by linarith
  have hn : (1 : ℝ) < (x : ℝ)^4 := one_lt_pow₀ (by linarith) (by decide : 4 ≠ 0)
  have hp := Chebyshev.pi_ge (x^4)
  push_cast at hp
  have hp' := (div_le_iff₀ (Real.log_pos hn)).mp hp
  have hlog : Real.log ((x : ℝ)^4+1) ≤ Real.log 2 + 4*Real.log x := by
    calc
      _ ≤ Real.log (2*(x : ℝ)^4) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  have hxpow : (27 : ℝ) ≤ (x : ℝ)^3 := by
    exact le_trans (by norm_num : (27:ℝ) ≤ 3^3) (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hx3 3)
  have hv : 27*(x : ℝ) ≤ (x : ℝ)^4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hxpow he.le]
  have hmain := mul_lt_mul_of_pos_right Real.log_two_gt_d9 (by positivity : 0 < (x:ℝ)^4)
  rw [Real.log_pow] at hp'
  norm_num only [Nat.cast_ofNat] at hp'
  nlinarith only [hp', hmain, hlog, hv,
    Real.log_le_sub_one_of_pos he, Real.log_two_lt_d9, hx3]

theorem log_bounds_at_hit {x m : ℕ} (hx : 2 ≤ x) (hm : (x^4).primeCounting = m^2) :
    (m : ℝ)^2 * Real.log x < (x : ℝ)^4 ∧ (x : ℝ)^4 < 8 * (m : ℝ)^2 * Real.log x := by
  constructor
  · simpa only [hm, Nat.cast_pow] using quartic_log_bound hx
  · simpa only [hm, Nat.cast_pow] using quartic_log_lower hx

/-- Bounding the root relative to the input also gives a finite decision region. -/
theorem input_lt_of_root_le_mul {x m A : ℕ} (hx : 2 ≤ x)
    (hm : (x^4).primeCounting = m^2) (ha : m ≤ A*x) : x < 8*A^2 := by
  have he : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hr : (m : ℝ) ≤ (A : ℝ)*x := by exact_mod_cast ha
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (m : ℝ)) hr 2
  have hl : Real.log x ≤ (x : ℝ) := by linarith only [Real.log_le_sub_one_of_pos he]
  have h : (x : ℝ)*(x : ℝ)^3 < (8*(A : ℝ)^2)*(x : ℝ)^3 := calc
    _ = (x : ℝ)^4 := by ring
    _ < 8*(m : ℝ)^2*Real.log x := (log_bounds_at_hit hx hm).2
    _ ≤ 8*(m : ℝ)^2*x := mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ 8*((A : ℝ)*x)^2*x := by gcongr
    _ = _ := by ring
  exact_mod_cast (lt_of_mul_lt_mul_right h (by positivity : 0 ≤ (x : ℝ)^3))

/-- A bound on the ratio yields a finite integer search, for every ratio bound A. -/
theorem input_lt_of_bounded_ratio {x m A : ℕ} (hx : 2 ≤ x)
    (hm : (x^4).primeCounting = m^2) (ha : x^2 ≤ A*m) : x < 3^(A^2) := by
  have hv := quartic_log_bound hx
  rw [hm, Nat.cast_pow] at hv
  have hr : (x : ℝ)^2 ≤ (A : ℝ)*m := by exact_mod_cast ha
  have hs := pow_le_pow_left₀ (sq_nonneg _) hr 2
  have hl : Real.log x < (A : ℝ)^2 := by
    by_contra! h
    nlinarith only [hs, hv, mul_le_mul_of_nonneg_left h (sq_nonneg (m : ℝ))]
  have hthree : 1 ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).2 Real.exp_one_lt_three.le
  have hend : Real.log x < Real.log ((3 : ℝ)^(A^2)) := by
    rw [Real.log_pow, Nat.cast_pow]
    exact hl.trans_le (by nlinarith only [
      mul_le_mul_of_nonneg_left hthree (sq_nonneg (A : ℝ))])
  exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hend

#print axioms decrease_of_center
#print axioms unique_input
#print axioms admissible_input
#print axioms exclude_bracket
#print axioms isolated_root
#print axioms exclude_root_between
#print axioms quartic_log_lower
#print axioms log_bounds_at_hit
#print axioms input_lt_of_root_le_mul
#print axioms quartic_log_bound
#print axioms input_lt_of_bounded_ratio

end QuarticPrimeRatio
