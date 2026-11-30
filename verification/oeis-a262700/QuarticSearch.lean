import Mathlib

/-! A finite test for bounded fourth roots of products of prime counts at fourth powers. -/
namespace QuarticSearch

/-- The count at an integer input. -/
def countAt (x : ℕ) : ℕ := (x ^ 4).primeCounting

/-- The least positive divisor required of the product root for a positive count. -/
def rootDivisor (x : ℕ) : ℕ := Nat.ceilRoot 4 (countAt x)

/-- The partner count forced by the smaller input and the quotient of the product root. -/
def partnerCount (x t : ℕ) : ℕ := (rootDivisor x * t) ^ 4 / countAt x

/-- A fourth power occurs between the v-th and the next prime, in one-based notation. -/
def primeGap (v : ℕ) : Prop :=
  (Nat.nth Nat.Prime (v - 1) - 1).sqrt.sqrt < (Nat.nth Nat.Prime v - 1).sqrt.sqrt

private theorem countAt_mono : Monotone countAt :=
  fun _ _ h => Nat.monotone_primeCounting (Nat.pow_le_pow_left h 4)

private theorem countAt_pos {x : ℕ} (hx : 2 ≤ x) : 0 < countAt x :=
  lt_of_lt_of_le (by decide : 0 < countAt 2) (countAt_mono hx)

private theorem rootDivisor_pos {x : ℕ} (hx : 2 ≤ x) : 0 < rootDivisor x :=
  Nat.pos_of_ne_zero (Nat.ceilRoot_ne_zero.mpr ⟨by decide, (countAt_pos hx).ne'⟩)

private theorem le_fourth_root (x n : ℕ) : x ≤ n.sqrt.sqrt ↔ x ^ 4 ≤ n := by
  rw [Nat.le_sqrt', Nat.le_sqrt', ← pow_mul]

private theorem count_eq_iff_between (y v : ℕ) (hv : 0 < v) :
    countAt y = v ↔ Nat.nth Nat.Prime (v - 1) ≤ y ^ 4 ∧ y ^ 4 < Nat.nth Nat.Prime v := by
  change Nat.count Nat.Prime (y ^ 4 + 1) = v ↔ _
  have hl : v - 1 < Nat.count Nat.Prime (y ^ 4 + 1) ↔ Nat.nth Nat.Prime (v - 1) < y ^ 4 + 1 :=
    Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime
  have hu : Nat.count Nat.Prime (y ^ 4 + 1) ≤ v ↔ y ^ 4 + 1 ≤ Nat.nth Nat.Prime v :=
    Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime
  omega

/-- The prime-gap predicate detects exactly the positive counts attained at fourth powers. -/
theorem primeGap_iff {v : ℕ} (hv : 0 < v) : primeGap v ↔ ∃ y : ℕ, 2 ≤ y ∧ countAt y = v := by
  let a := Nat.nth Nat.Prime (v - 1)
  let b := Nat.nth Nat.Prime v
  have ha : 2 ≤ a := (Nat.prime_nth_prime _).two_le
  have hb : 2 ≤ b := (Nat.prime_nth_prime _).two_le
  change (a - 1).sqrt.sqrt < (b - 1).sqrt.sqrt ↔ _
  constructor
  · intro h
    let y := (a - 1).sqrt.sqrt + 1
    have hlow : ¬ y ≤ (a - 1).sqrt.sqrt := Nat.not_succ_le_self _
    have hupp : y ≤ (b - 1).sqrt.sqrt := h
    rw [le_fourth_root] at hlow hupp
    have hone : 1 ≤ (a - 1).sqrt.sqrt :=
      (le_fourth_root 1 _).mpr (by simpa using (show 1 ≤ a - 1 by omega))
    exact ⟨y, Nat.succ_le_succ hone, (count_eq_iff_between y v hv).mpr ⟨by omega, by omega⟩⟩
  · rintro ⟨y, _, hy⟩
    obtain ⟨hl, hu⟩ : a ≤ y ^ 4 ∧ y ^ 4 < b := (count_eq_iff_between y v hv).mp hy
    have hlow : ¬ y ≤ (a - 1).sqrt.sqrt := by rw [le_fourth_root]; omega
    have hupp : y ≤ (b - 1).sqrt.sqrt := (le_fourth_root _ _).mpr (by omega)
    omega

private theorem mul_partner (x t : ℕ) :
    countAt x * partnerCount x t = (rootDivisor x * t) ^ 4 := by
  apply Nat.mul_div_cancel'
  exact (Nat.dvd_pow_iff_ceilRoot_dvd (by decide : 4 ≠ 0)).mpr ⟨t, rfl⟩

/-- Only inputs below X and multipliers of the required divisor up to Z need be visited. -/
def candidates (X Z : ℕ) : Prop :=
  ∃ x ∈ Finset.Ico 2 X, countAt x ≤ Z ^ 2 ∧
    ∃ t ∈ Finset.Icc 1 (Z / rootDivisor x), countAt x ≤ partnerCount x t ∧
      primeGap (partnerCount x t)

private theorem ordered_candidate {X Z x y z : ℕ} (hcut : Z ^ 2 < countAt X)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 0 < z) (hzZ : z ≤ Z) (horder : countAt x ≤ countAt y)
    (he : countAt x * countAt y = z ^ 4) : candidates X Z := by
  have hsmall : countAt x ≤ z ^ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    calc
      countAt x ^ 2 ≤ countAt x * countAt y := by rw [pow_two]; exact Nat.mul_le_mul_left _ horder
      _ = z ^ 4 := he
      _ = (z ^ 2) ^ 2 := by rw [← pow_mul]
  have hxZ := hsmall.trans (Nat.pow_le_pow_left hzZ 2)
  have hxX : x < X := by
    by_contra! hge
    exact (not_lt_of_ge (countAt_mono hge)) (hxZ.trans_lt hcut)
  have hdiv : countAt x ∣ z ^ 4 := ⟨countAt y, he.symm⟩
  obtain ⟨t, ht⟩ : rootDivisor x ∣ z := (Nat.dvd_pow_iff_ceilRoot_dvd (by decide : 4 ≠ 0)).mp hdiv
  have htpos : 1 ≤ t := by
    by_contra! h
    have hzero : t = 0 := by omega
    have hz0 : z = 0 := by simpa [hzero] using ht
    omega
  have htZ : t ≤ Z / rootDivisor x := by
    apply (Nat.le_div_iff_mul_le (rootDivisor_pos hx)).mpr
    simpa only [Nat.mul_comm t, ← ht] using hzZ
  have hpartner : partnerCount x t = countAt y := by
    apply Nat.eq_of_mul_eq_mul_left (countAt_pos hx)
    rw [mul_partner, ← ht, he]
  refine ⟨x, Finset.mem_Ico.mpr ⟨hx,hxX⟩, hxZ, t, Finset.mem_Icc.mpr ⟨htpos,htZ⟩, ?_, ?_⟩
  · simpa [hpartner] using horder
  · rw [hpartner]
    exact (primeGap_iff (countAt_pos hy)).mpr ⟨y, hy, rfl⟩

/-- Equivalence of the unrestricted-input problem for bounded z with the finite search. -/
theorem bounded_product_iff {X Z : ℕ} (hcut : Z ^ 2 < countAt X) :
    (∃ x y z : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ 0 < z ∧ z ≤ Z ∧ countAt x * countAt y = z ^ 4) ↔
      candidates X Z := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hzZ,he⟩
    rcases le_total (countAt x) (countAt y) with h | h
    · exact ordered_candidate hcut hx hy hz hzZ h he
    · exact ordered_candidate hcut hy hx hz hzZ h ((Nat.mul_comm _ _).trans he)
  · rintro ⟨x,hx,_,t,ht,hle,hgap⟩
    obtain ⟨hx2, _⟩ := Finset.mem_Ico.mp hx
    obtain ⟨htpos, htZ⟩ := Finset.mem_Icc.mp ht
    obtain ⟨y,hy,he⟩ := (primeGap_iff ((countAt_pos hx2).trans_le hle)).mp hgap
    refine ⟨x, y, rootDivisor x * t, hx2, hy, Nat.mul_pos (rootDivisor_pos hx2) htpos, ?_, ?_⟩
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (rootDivisor_pos hx2)).mp htZ
    · rw [he, mul_partner]

/-- Checking all y below an exact or certified count cutoff tests a specified partner. -/
theorem gap_iff_below_cutoff {Y v : ℕ} (hv : 0 < v) (hstop : v < countAt Y) :
    primeGap v ↔ ∃ y ∈ Finset.Ico 2 Y, countAt y = v := by
  rw [primeGap_iff hv]
  constructor
  · rintro ⟨y,hy,he⟩
    refine ⟨y, Finset.mem_Ico.mpr ⟨hy, ?_⟩, he⟩
    by_contra! hge
    exact (not_lt_of_ge ((countAt_mono hge).trans_eq he)) hstop
  · rintro ⟨y,hy,he⟩
    exact ⟨y, (Finset.mem_Ico.mp hy).1, he⟩

private theorem ordered_primePower_counts {p k x y : ℕ} (hp : p.Prime) (hx : 2 ≤ x)
    (horder : countAt x ≤ countAt y) (h : countAt x * countAt y = (p ^ k) ^ 4) :
    ∃ a ∈ Finset.Icc 1 (2 * k), countAt x = p ^ a ∧ countAt y = p ^ (4 * k - a) := by
  have prod : countAt x * countAt y = p ^ (4 * k) := by
    simpa only [← pow_mul, Nat.mul_comm k 4] using h
  have divides : countAt x ∣ p ^ (4 * k) := ⟨countAt y, prod.symm⟩
  obtain ⟨a, ha, hfirst⟩ := (Nat.dvd_prime_pow hp).mp divides
  have hsecond : countAt y = p ^ (4 * k - a) := by
    apply Nat.eq_of_mul_eq_mul_left (countAt_pos hx)
    rw [prod, hfirst, ← pow_add, Nat.add_sub_of_le ha]
  have hle : a ≤ 4 * k - a := (Nat.pow_le_pow_iff_right hp.one_lt).mp (by
    simpa only [← hfirst, ← hsecond] using horder)
  have hcount : 1 < countAt x :=
    lt_of_lt_of_le (by decide : 1 < countAt 2) (countAt_mono hx)
  have hpos : a ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hfirst
    omega
  exact ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hfirst, hsecond⟩

private theorem primePower_witnesses {p k a : ℕ} (hp : p.Prime) (ha : a ≤ 2 * k)
    (first : primeGap (p ^ a)) (second : primeGap (p ^ (4 * k - a))) :
    ∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ countAt x = p ^ a ∧ countAt y = p ^ (4*k-a) ∧
      countAt x * countAt y = (p ^ k) ^ 4 := by
  obtain ⟨x, hx, hfirst⟩ := (primeGap_iff (pow_pos hp.pos a)).mp first
  obtain ⟨y, hy, hsecond⟩ := (primeGap_iff (pow_pos hp.pos _)).mp second
  refine ⟨x, y, hx, hy, hfirst, hsecond, ?_⟩
  rw [hfirst, hsecond, ← pow_add, ← pow_mul]
  congr 1
  omega

/-- For a prime-power output, exactly two gaps with complementary exponents have to hit
fourth powers. The smaller exponent ranges from one to twice the output exponent. -/
theorem primePower_root_iff {p k : ℕ} (hp : p.Prime) :
    (∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ countAt x * countAt y = (p ^ k) ^ 4) ↔
      ∃ a ∈ Finset.Icc 1 (2 * k), primeGap (p ^ a) ∧ primeGap (p ^ (4 * k - a)) := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    have ordered {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) (huv : countAt u ≤ countAt v)
        (he : countAt u * countAt v = (p ^ k) ^ 4) :
        ∃ a ∈ Finset.Icc 1 (2*k), primeGap (p^a) ∧ primeGap (p^(4*k-a)) := by
      obtain ⟨a, ha, first, second⟩ := ordered_primePower_counts hp hu huv he
      exact ⟨a, ha, (primeGap_iff (pow_pos hp.pos a)).mpr ⟨u, hu, first⟩,
        (primeGap_iff (pow_pos hp.pos _)).mpr ⟨v, hv, second⟩⟩
    rcases le_total (countAt x) (countAt y) with hxy | hyx
    · exact ordered hx hy hxy h
    · exact ordered hy hx hyx ((Nat.mul_comm _ _).trans h)
  · rintro ⟨a, ha, first, second⟩
    obtain ⟨x, y, hx, hy, _, _, he⟩ :=
      primePower_witnesses hp (Finset.mem_Icc.mp ha).2 first second
    exact ⟨x, y, hx, hy, he⟩

/-- With strictly ordered counts, the central exponent is omitted. Swapping the inputs
puts any unequal-count solution in this order. -/
theorem unequal_primePower_root_iff {p k : ℕ} (hp : p.Prime) :
    (∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ countAt x < countAt y ∧
      countAt x * countAt y = (p ^ k) ^ 4) ↔
      ∃ a ∈ Finset.Ico 1 (2*k), primeGap (p^a) ∧ primeGap (p^(4*k-a)) := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy, he⟩
    obtain ⟨a, ha, first, second⟩ := ordered_primePower_counts hp hx hxy.le he
    have hlt : a < 4*k-a := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by
      simpa only [← first, ← second] using hxy)
    exact ⟨a, Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp ha).1, by omega⟩,
      (primeGap_iff (pow_pos hp.pos a)).mpr ⟨x, hx, first⟩,
      (primeGap_iff (pow_pos hp.pos _)).mpr ⟨y, hy, second⟩⟩
  · rintro ⟨a, ha, first, second⟩
    have hlt := (Finset.mem_Ico.mp ha).2
    obtain ⟨x, y, hx, hy, hfirst, hsecond, he⟩ :=
      primePower_witnesses hp hlt.le first second
    refine ⟨x, y, hx, hy, ?_, he⟩
    rw [hfirst, hsecond, Nat.pow_lt_pow_iff_right hp.one_lt]
    omega

#print axioms unequal_primePower_root_iff
#print axioms primePower_root_iff

#print axioms bounded_product_iff
#print axioms gap_iff_below_cutoff
end QuarticSearch
