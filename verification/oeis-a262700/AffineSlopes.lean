import PrimeRatio
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Finite bounds and uniqueness for a square root close to a given straight line. -/
namespace QuarticAffineSlopes

/-- Only the upper side of the allowed affine error is needed to bound the input. -/
theorem affine_bound {x m p q d : ℕ} (hx : 2 ≤ x) (hq : 0 < q) (hd : d ≤ x)
    (hit : (x^4).primeCounting = m^2) (hline : q*m ≤ p*x+d) :
    ((q : ℝ)*x)^2 < 8*((p : ℝ)+1)^2*Real.log x := by
  have hc := QuarticPrimeRatio.quartic_log_lower hx
  rw [hit, Nat.cast_pow] at hc
  have hlin : q*m ≤ (p+1)*x := by nlinarith only [hline,hd]
  have hr : (q : ℝ)*m ≤ ((p : ℝ)+1)*x := by exact_mod_cast hlin
  have hsq : ((q : ℝ)*m)^2 ≤ (((p : ℝ)+1)*x)^2 := by gcongr
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hx' : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hl := Real.log_pos hx'
  apply lt_of_mul_lt_mul_right (a := (x : ℝ)^2)
  · calc
      ((q : ℝ)*x)^2 * (x : ℝ)^2 = (q : ℝ)^2 * (x : ℝ)^4 := by ring
      _ < (q : ℝ)^2 * (8*(m : ℝ)^2*Real.log x) :=
        mul_lt_mul_of_pos_left hc (sq_pos_of_pos hq')
      _ = 8*(((q : ℝ)*m)^2*Real.log x) := by ring
      _ ≤ 8*((((p : ℝ)+1)*x)^2*Real.log x) := by gcongr
      _ = 8*((p : ℝ)+1)^2*Real.log x*(x : ℝ)^2 := by ring
  · positivity

/-- Every solution in the certified range of numerators lies in this triangle. -/
theorem finite_triangle {x m p q d : ℕ} (hx : 2 ≤ x) (hq : 0 < q) (hd : d ≤ x)
    (hp : p ≤ 50000) (hit : (x^4).primeCounting = m^2) (hline : q*m ≤ p*x+d) :
    q*x < 11*(p+1) := by
  have hs := affine_bound hx hq hd hit hline
  have hp' : (p : ℝ)+1 ≤ 50001 := by exact_mod_cast (show p+1 ≤ 50001 by omega)
  have hsq : ((p : ℝ)+1)^2 ≤ 50001^2 := by gcongr
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hx' : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hb : Real.log (1048576 : ℝ) < 14 := by
    rw [show (1048576 : ℝ) = 2^20 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have below : (x : ℝ) < 1048576 := by
    by_contra! h
    have hu := Real.log_le_sub_one_of_pos (by positivity : 0 < (x : ℝ)/1048576)
    rw [Real.log_div (by positivity) (by norm_num)] at hu
    have hl : Real.log x ≤ 14*((x : ℝ)/1048576) := by linarith
    have hsmall : (x : ℝ)^2 ≤ ((q : ℝ)*x)^2 := by
      gcongr
      simpa using mul_le_mul_of_nonneg_right hq' (by positivity : 0 ≤ (x : ℝ))
    have ht : 8*((p : ℝ)+1)^2*Real.log x ≤ 8*50001^2*(14*((x : ℝ)/1048576)) := by gcongr
    nlinarith only [hs,hsmall,ht,mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ (x : ℝ)),hx']
  have hl := (Real.log_lt_log (by positivity) below).trans hb
  have huv : ((q : ℝ)*x)^2 < (11*((p : ℝ)+1))^2 := by
    nlinarith only [hs, mul_le_mul_of_nonneg_right hl.le (sq_nonneg ((p : ℝ)+1)), sq_nonneg ((p : ℝ)+1)]
  have hu : (q : ℝ)*x < 11*((p : ℝ)+1) := by
    by_contra! ht
    exact (not_le_of_gt huv) (by gcongr)
  exact_mod_cast hu

/-- The derivative bound and the two error allowances bracket a slope at one input. -/
theorem center_bracket {G : ℝ → ℝ} {x z r s : ℝ} (hs : 0 < s)
    (hd : DifferentiableOn ℝ G (Set.Icc (x-1) (x+1)))
    (hder : ∀ t ∈ Set.Icc (x-1) (x+1), (92/100)*s ≤ deriv G t)
    (he : |z-G x| ≤ (3/1000)*s) (hr : |z-r| ≤ (45/100)*s) :
    G (x-493/1000) < r ∧ r < G (x+493/1000) := by
  have hh := (convex_Icc (x-1) (x+1)).mul_sub_le_image_sub_of_le_deriv
    hd.continuousOn (hd.mono interior_subset) (fun t ht => hder t (interior_subset ht))
  have hl := hh (x-493/1000) ⟨by linarith, by linarith⟩ x ⟨by linarith, by linarith⟩ (by linarith)
  have hu := hh x ⟨by linarith, by linarith⟩ (x+493/1000) ⟨by linarith, by linarith⟩ (by linarith)
  obtain ⟨ha,hb⟩ := abs_le.mp he
  obtain ⟨hc,hd'⟩ := abs_le.mp hr
  constructor <;> nlinarith only [hl,hu,ha,hb,hc,hd',hs]

/-- On the increasing tail two integer inputs cannot bracket the same slope. -/
theorem separate_inputs {G : ℝ → ℝ} {r : ℝ} {x y : ℕ}
    (hm : MonotoneOn G (Set.Ici 26280)) (hx : 26281 ≤ x) (hy : 26281 ≤ y)
    (ha : G ((x : ℝ)-493/1000) < r ∧ r < G ((x : ℝ)+493/1000))
    (hb : G ((y : ℝ)-493/1000) < r ∧ r < G ((y : ℝ)+493/1000)) : x=y := by
  have order (u v : ℕ) (hu : 26281 ≤ u) (hv : 26281 ≤ v)
      (a : r < G ((u : ℝ)+493/1000)) (b : G ((v : ℝ)-493/1000) < r) : ¬u<v := by
    intro huv
    have hu' : (26281 : ℝ) ≤ u := by exact_mod_cast hu
    have hv' : (26281 : ℝ) ≤ v := by exact_mod_cast hv
    have gap : (u : ℝ)+1 ≤ v := by exact_mod_cast (show u+1 ≤ v by omega)
    have h := hm (show (26280 : ℝ) ≤ u+493/1000 by linarith)
      (show (26280 : ℝ) ≤ v-493/1000 by linarith) (by linarith)
    linarith
  have h₁ := order x y hx hy ha.2 hb.1
  have h₂ := order y x hy hx hb.2 ha.1
  omega

/-- A certified inverse bracket of width at most 4/1024 admits at most one input. -/
theorem unique_input {x y : ℕ} {a b : ℝ} (hw : b-a ≤ 4/1024)
    (hx : a-493/1000 ≤ x ∧ (x : ℝ) ≤ b+493/1000)
    (hy : a-493/1000 ≤ y ∧ (y : ℝ) ≤ b+493/1000) : x=y := by
  have hxy : (x : ℝ) < y+1 := by linarith [hx.2,hy.1]
  have hyx : (y : ℝ) < x+1 := by linarith [hy.2,hx.1]
  have ha : x < y+1 := by exact_mod_cast hxy
  have hb : y < x+1 := by exact_mod_cast hyx
  omega

/-- The signed offsets in the certified prime-count interval at ten billion. -/
theorem ten_billion_offsets {m : ℕ}
    (hl : 109778913489828302547655589861732244918 ≤ m^2)
    (hu : m^2 ≤ 109778913489828303106618304070616439762) :
    ∃ j : Fin 26, 2*(m : ℤ)-2095508659*10000000000 = -837138460+2*(j.val : ℤ) := by
  have a : 10477543294581430770 ≤ m := by
    by_contra! h
    have hm := Nat.pow_le_pow_left (by omega : m ≤ 10477543294581430769) 2
    norm_num at hm
    omega
  have b : m ≤ 10477543294581430795 := by
    by_contra! h
    have hm := Nat.pow_le_pow_left (by omega : 10477543294581430796 ≤ m) 2
    norm_num at hm
    omega
  refine ⟨⟨m-10477543294581430770, by omega⟩, ?_⟩
  simp only [Int.ofNat_sub a]
  omega

/-- At small inputs even the trivial root bound excludes the entire large band. -/
theorem below_band {x m : ℕ} (hx : 2 ≤ x) (hu : x ≤ 100000000) (hm : m ≤ x^2) :
    2*(m : ℤ) - 2095508659*(x : ℤ) < -840000000 := by
  have ha : x^2 ≤ 100000000*x := by simpa [pow_two] using Nat.mul_le_mul_right x hu
  omega

#print axioms ten_billion_offsets
#print axioms below_band
#print axioms affine_bound
#print axioms finite_triangle
#print axioms center_bracket
#print axioms separate_inputs
#print axioms unique_input
end QuarticAffineSlopes
