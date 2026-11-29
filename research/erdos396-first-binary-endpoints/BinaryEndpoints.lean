import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Exact binary endpoints for the falling-factorial carry condition

The parent split is due to weed1231 (#46540). The conversion to binary digit
sum is the one used in the R9/H1 proof by futurum-dev. Lucas' theorem supplies
the no-borrow test at the first possible size scale.
-/

namespace OMA.Erdos396BinaryWindow
open Finset

/-- Positions of the one-bits in the binary expansion. -/
def support (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

/-- The exact clause at p=2 in the assigned carry-window problem, for L factors. -/
def binaryWindow (L n : ℕ) : Prop :=
  (∑ i ∈ range L, padicValNat 2 (n - i)) ≤
    ((Icc 1 (Nat.log 2 (2 * n))).filter fun j => 2 ^ j ≤ 2 * (n % 2 ^ j)).card

private theorem bits_sum (n : ℕ) : (Nat.digits 2 n).sum = n.bitIndices.length := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false, Nat.bitIndices_two_mul, List.length_map]
      by_cases z : n = 0
      · simp [z]
      · have h := Nat.digits_base_pow_mul (b := 2) (k := 1) (m := n) (by decide) (Nat.pos_of_ne_zero z)
        rw [pow_one] at h
        rw [h]
        simpa using ih
    | true =>
      rw [Nat.bit_true, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]
      have h := Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))
      rw [add_comm 1 (2 * n)] at h
      rw [h, List.sum_cons, ih]
      omega

private theorem mem_support {n i : ℕ} : i ∈ support n ↔ n / 2 ^ i % 2 = 1 := by
  simp [support, Nat.testBit_eq_decide_div_mod_eq]

private theorem support_bounded {n w : ℕ} (small : n < 2 ^ w) : support n ⊆ range w := by
  intro j hj
  have le := Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hj)
  have h := lt_of_le_of_lt le small
  exact mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h)

private theorem support_ones (w : ℕ) : support (2 ^ w - 1) = range w := by
  ext j
  simp [support, Nat.testBit_two_pow_sub_one]

private theorem support_injective : Function.Injective support := by
  intro x y eq
  have h := congrArg (fun s : Finset ℕ => ∑ i ∈ s, 2 ^ i) eq
  simpa [support] using h

private theorem support_one_hole {w j : ℕ} (hj : j < w) :
    support (2 ^ w - 1 - 2 ^ j) = (range w).erase j := by
  have all : ∑ i ∈ range w, (2:ℕ) ^ i = 2 ^ w - 1 := by
    simpa only [show (2:ℕ) - 1 = 1 by decide, Nat.div_one] using Nat.geomSum_eq (m := 2) (by decide) w
  have sum := sum_erase_add (range w) (fun i : ℕ => 2 ^ i) (mem_range.mpr hj)
  rw [all] at sum
  have part : ∑ i ∈ (range w).erase j, 2 ^ i = 2 ^ w - 1 - 2 ^ j := Nat.eq_sub_of_add_eq sum
  rw [← part]
  exact Finset.toFinset_bitIndices_sum_two_pow _

private theorem choose_no_borrow {n L w : ℕ} (bn : n < 2 ^ w) (bl : L < 2 ^ w) :
    ¬ 2 ∣ n.choose L ↔ support L ⊆ support n := by
  have lucas := Choose.choose_modEq_prod_range_choose_nat (p := 2) bn bl
  change n.choose L % 2 = (∏ i ∈ range w, (n / 2 ^ i % 2).choose (L / 2 ^ i % 2)) % 2 at lucas
  have digit (i : ℕ) : (n / 2 ^ i % 2).choose (L / 2 ^ i % 2) =
      if i ∈ support L ∧ i ∉ support n then 0 else 1 := by
    have nd : n / 2 ^ i % 2 = 0 ∨ n / 2 ^ i % 2 = 1 := by omega
    have ld : L / 2 ^ i % 2 = 0 ∨ L / 2 ^ i % 2 = 1 := by omega
    rcases nd with hn|hn <;> rcases ld with hl|hl <;> simp [mem_support, hn, hl]
  simp_rw [digit] at lucas
  by_cases sub : support L ⊆ support n
  · have prod : (∏ i ∈ range w, if i ∈ support L ∧ i ∉ support n then 0 else 1 : ℕ) = 1 :=
      prod_eq_one (fun _ _ => if_neg (fun bad => bad.2 (sub bad.1)))
    rw [prod] at lucas
    exact ⟨fun _ => sub, fun _ => by omega⟩
  · obtain ⟨j, hj, nj⟩ := Finset.not_subset.mp sub
    have zero := Finset.prod_eq_zero (f := fun i => if i ∈ support L ∧ i ∉ support n then 0 else 1)
      (support_bounded bl hj) (if_pos ⟨hj, nj⟩)
    rw [zero] at lucas
    exact ⟨fun h => by omega, fun bad => (sub bad).elim⟩

/-- The slack in the p=2 carry budget is exactly the allowed number of
factors of 2 in the ordinary binomial coefficient n choose L. -/
theorem binary_budget {L n : ℕ} (hL : L ≤ n) (positive : 0 < n) :
    binaryWindow L n ↔ L.factorial.factorization 2 + (n.choose L).factorization 2 ≤ (support n).card := by
  have fall : (n.descFactorial L).factorization 2 = ∑ i ∈ range L, padicValNat 2 (n - i) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod (fun i hi => by have := mem_range.mp hi; omega),
      Finsupp.finsetSum_apply]
    exact sum_congr rfl (fun i _ => Nat.factorization_def _ Nat.prime_two)
  have carries : n.centralBinom.factorization 2 =
      ((Icc 1 (Nat.log 2 (2 * n))).filter fun j => 2 ^ j ≤ 2 * (n % 2 ^ j)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_choose Nat.prime_two (by omega) (Nat.lt_succ_self _)]
    have interval : Icc 1 (Nat.log 2 (2 * n)) = Ico 1 (Nat.log 2 (2 * n) + 1) := by
      ext j
      simp only [mem_Icc, mem_Ico]
      omega
    rw [interval, show 2 * n - n = n by omega]
    simp only [two_mul]
  have key := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) (k := n) (n := 2 * n) (by omega)
  have digits := Nat.digits_base_pow_mul (b := 2) (k := 1) (m := n) (by decide) positive
  rw [pow_one] at digits
  have d : (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by rw [digits]; simp
  rw [show 2 * n - n = n by omega, d, ← Nat.centralBinom_eq_two_mul_choose,
    ← Nat.factorization_def _ Nat.prime_two] at key
  have top : n.centralBinom.factorization 2 = (support n).card := by
    dsimp [support]
    rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup, ← bits_sum]
    omega
  unfold binaryWindow
  rw [←fall, ←carries, top, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul L.factorial_ne_zero (Nat.choose_pos hL).ne', Finsupp.add_apply]

/-- With j extra binary positions, the missing one-bits and the valuation
of n choose L spend the same budget of j. -/
theorem width_budget {L n j : ℕ} (hL : L ≤ n) (positive : 0 < n)
    (size : n < 2 ^ (L.factorial.factorization 2 + j)) :
    binaryWindow L n ↔
      (range (L.factorial.factorization 2 + j) \ support n).card + (n.choose L).factorization 2 ≤ j := by
  rw [binary_budget hL positive]
  have sub := support_bounded size
  have missing := card_sdiff_of_subset sub
  have upper := card_le_card sub
  rw [card_range] at missing upper
  omega

private theorem exact_popcount {L n w : ℕ} (hL : L ≤ n) (positive : 0 < n) (bn : n < 2 ^ w)
    (enough : (support n).card = L.factorial.factorization 2) :
    binaryWindow L n ↔ support L ⊆ support n := by
  rw [binary_budget hL positive, enough, ←choose_no_borrow bn (lt_of_le_of_lt hL bn)]
  constructor
  · intro le dv
    have pos := Nat.prime_two.factorization_pos_of_dvd (Nat.choose_pos hL).ne' dv
    omega
  · intro odd
    rw [Nat.factorization_eq_zero_of_not_dvd odd, add_zero]

/-- A lower bound on every endpoint passing the binary clause. -/
theorem lower_bound {L n : ℕ} (hL : L ≤ n) (positive : 0 < n) (window : binaryWindow L n) :
    2 ^ (L.factorial.factorization 2) - 1 ≤ n := by
  let r := L.factorial.factorization 2
  have cap := (binary_budget hL positive).mp window
  change r + (n.choose L).factorization 2 ≤ (support n).card at cap
  by_contra h
  have bn : n < 2 ^ r := by change ¬ 2 ^ r - 1 ≤ n at h; omega
  have eq : support n = range r := eq_of_subset_of_card_le (support_bounded bn) (by rw [card_range]; omega)
  have shape : n = 2 ^ r - 1 := support_injective (eq.trans (support_ones r).symm)
  exact h shape.ge

/-- The all-ones endpoint meets the lower bound whenever it contains the window. -/
theorem attain_lower {L : ℕ} (pos : 0 < L) (fits : L < 2 ^ (L.factorial.factorization 2)) :
    binaryWindow L (2 ^ (L.factorial.factorization 2) - 1) := by
  let r := L.factorial.factorization 2
  change L < 2 ^ r at fits
  change binaryWindow L (2 ^ r - 1)
  have pr : 0 < 2 ^ r := by positivity
  have top : 2 ^ r - 1 < 2 ^ r := by omega
  apply (exact_popcount (by omega) (by omega) top (by rw [support_ones, card_range])).mpr
  rw [support_ones]
  exact support_bounded fits

/-- The candidates in the first size band are the full word and the
one-hole words whose omitted bit is absent from L. -/
def candidates (L r : ℕ) : Finset ℕ :=
  insert (2 ^ (r + 1) - 1) (((range (r + 1) \ support L).image fun j => 2 ^ (r + 1) - 1 - 2 ^ j))

theorem first_band {L n : ℕ} (hL : L ≤ n) (positive : 0 < n)
    (size : n < 2 ^ (L.factorial.factorization 2 + 1)) :
    binaryWindow L n ↔ n ∈ candidates L (L.factorial.factorization 2) := by
  let r := L.factorial.factorization 2
  change n < 2 ^ (r + 1) at size
  have sub := support_bounded size
  have bl := support_bounded (lt_of_le_of_lt hL size)
  have all : (support (2 ^ (r + 1) - 1)).card = r + 1 := by rw [support_ones, card_range]
  have hole (j : ℕ) (hj : j < r + 1) : (support (2 ^ (r + 1) - 1 - 2 ^ j)).card = r := by
    rw [support_one_hole hj, card_erase_of_mem (mem_range.mpr hj), card_range]
    omega
  constructor
  · intro ok
    have budget := (width_budget hL positive size).mp ok
    let missing := range (r + 1) \ support n
    change missing.card + (n.choose L).factorization 2 ≤ 1 at budget
    by_cases empty : missing = ∅
    · have full : support n = range (r + 1) :=
        Finset.Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp empty)
      have eq := support_injective (full.trans (support_ones _).symm)
      exact mem_insert.mpr (Or.inl eq)
    · have mpos := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      obtain ⟨j, only⟩ := card_eq_one.mp (show missing.card = 1 by omega)
      have jm : j ∈ missing := only.symm ▸ mem_singleton_self j
      have left := (mem_sdiff.mp jm).1
      have right := (mem_sdiff.mp jm).2
      have eqset : support n = (range (r + 1)).erase j := by
        ext i
        constructor
        · intro hi
          exact mem_erase.mpr ⟨fun eq => right (eq ▸ hi), sub hi⟩
        · intro hi
          obtain ⟨ij, iw⟩ := mem_erase.mp hi
          by_contra none
          have im : i ∈ missing := mem_sdiff.mpr ⟨iw, none⟩
          rw [only, mem_singleton] at im
          exact ij im
      have eq := support_injective (eqset.trans (support_one_hole (mem_range.mp left)).symm)
      have count : (support n).card = r := by rw [eq]; exact hole j (mem_range.mp left)
      have inside := (exact_popcount hL positive size count).mp ok
      exact mem_insert.mpr (Or.inr (mem_image.mpr
        ⟨j, mem_sdiff.mpr ⟨left, fun i => right (inside i)⟩, eq.symm⟩))
  · intro hc
    rcases mem_insert.mp hc with full|one
    · have ns : support n = range (r + 1) := full ▸ support_ones _
      have lc := (choose_no_borrow size (lt_of_le_of_lt hL size)).mpr (ns.symm ▸ bl)
      apply (binary_budget hL positive).mpr
      rw [Nat.factorization_eq_zero_of_not_dvd lc, ns, card_range]
      change r + 0 ≤ r + 1
      omega
    · obtain ⟨j, jm, form⟩ := mem_image.mp one
      obtain ⟨bound, unset⟩ := mem_sdiff.mp jm
      have lt := mem_range.mp bound
      have cnt := hole j lt
      rw [form] at cnt
      apply (exact_popcount hL positive size cnt).mpr
      intro i hi
      rw [←form, support_one_hole lt]
      exact mem_erase.mpr ⟨fun eq => unset (eq ▸ hi), bl hi⟩

private theorem factorial_grows (m : ℕ) :
    m.factorial.factorization 2 + 1 ≤ (m + 2).factorial.factorization 2 := by
  rw [Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorization_mul (by omega) (mul_ne_zero (by omega) m.factorial_ne_zero),
    Nat.factorization_mul (by omega) m.factorial_ne_zero, Finsupp.add_apply, Finsupp.add_apply]
  have ev : 2 ∣ m + 1 ∨ 2 ∣ m + 2 := by omega
  rcases ev with e|e
  · have := Nat.prime_two.factorization_pos_of_dvd (by omega : m + 1 ≠ 0) e
    omega
  · have pos := Nat.prime_two.factorization_pos_of_dvd (by omega : m + 2 ≠ 0) e
    change 0 < (m + 1 + 1).factorization 2 at pos
    omega

private theorem factorial_fits {L : ℕ} (large : 4 ≤ L) : L < 2 ^ (L.factorial.factorization 2) := by
  have base (m : ℕ) : m + 4 < 2 ^ ((m + 4).factorial.factorization 2) := by
    induction m using Nat.twoStepInduction with
    | zero =>
      have le := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero 4)).mp
        (show 2 ^ 3 ∣ (4:ℕ).factorial by decide)
      have pow := Nat.pow_le_pow_right (by decide : 0 < 2) le
      change 8 ≤ 2 ^ ((4:ℕ).factorial.factorization 2) at pow
      exact lt_of_lt_of_le (by decide) pow
    | one =>
      have le := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero 5)).mp
        (show 2 ^ 3 ∣ (5:ℕ).factorial by decide)
      have pow := Nat.pow_le_pow_right (by decide : 0 < 2) le
      change 8 ≤ 2 ^ ((5:ℕ).factorial.factorization 2) at pow
      exact lt_of_lt_of_le (by decide) pow
    | more m prev _ =>
      have step := Nat.pow_le_pow_right (by decide : 0 < 2) (factorial_grows (m + 4))
      rw [pow_succ] at step
      exact lt_of_lt_of_le (by omega) step
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le large
  rw [hm, add_comm]
  exact base m

/-- For every window of length at least four, the least binary-admissible
endpoint is exactly the all-ones number at the factorial valuation. -/
theorem least_endpoint {L : ℕ} (large : 4 ≤ L) :
    IsLeast {n : ℕ | L ≤ n ∧ binaryWindow L n} (2 ^ (L.factorial.factorization 2) - 1) := by
  have fits := factorial_fits large
  refine ⟨⟨by omega, attain_lower (by omega) fits⟩, ?_⟩
  rintro n ⟨enough, passing⟩
  exact lower_bound enough (by omega) passing

/-- An endpoint lies in the first admissible-width band and passes p=2
exactly when it occurs in the explicit candidate finset. -/
theorem all_candidates {L n : ℕ} (large : 4 ≤ L) :
    (L ≤ n ∧ n < 2 ^ (L.factorial.factorization 2 + 1) ∧ binaryWindow L n) ↔
    n ∈ candidates L (L.factorial.factorization 2) := by
  constructor
  · rintro ⟨lo, hi, ok⟩
    exact (first_band lo (by omega) hi).mp ok
  · intro mem
    let r := L.factorial.factorization 2
    have fit : L < 2 ^ r := factorial_fits large
    have pow : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ _ _
    have bounds : L ≤ n ∧ n < 2 ^ (r + 1) := by
      rcases mem_insert.mp mem with center|off
      · change n = 2 ^ (r + 1) - 1 at center
        omega
      · obtain ⟨j, jm, e⟩ := mem_image.mp off
        have jlt : j < r + 1 := mem_range.mp (mem_sdiff.mp jm).1
        have jp := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ r by omega)
        change 2 ^ (r + 1) - 1 - 2 ^ j = n at e
        rw [pow] at e ⊢
        have upper := Nat.sub_le (2 ^ r * 2 - 1) (2 ^ j)
        have lower := Nat.le_sub_of_add_le (show L + 2 ^ j ≤ 2 ^ r * 2 - 1 by omega)
        omega
    exact ⟨bounds.1, bounds.2, (first_band bounds.1 (by omega) bounds.2).mpr mem⟩

/-- The first band contains r+2−s₂(L) binary-admissible endpoints. -/
theorem candidates_card {L r : ℕ} (size : L < 2 ^ (r + 1)) :
    (candidates L r).card = r + 2 - (support L).card := by
  let D := range (r + 1) \ support L
  let top := 2 ^ (r + 1) - 1
  have mag {i : ℕ} (hi : i ∈ D) : 0 < 2 ^ i ∧ 2 ^ i ≤ top := by
    have lt : i < r + 1 := mem_range.mp (mem_sdiff.mp hi).1
    have u := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr lt
    exact ⟨by positivity, by dsimp [top]; omega⟩
  have nop : top ∉ D.image (fun j => top - 2 ^ j) := by
    intro in_image
    obtain ⟨j, hj, e⟩ := mem_image.mp in_image
    have m := mag hj
    omega
  have inj : Set.InjOn (fun j => top - 2 ^ j) ↑D := by
    intro i hi j hj eq
    have mi := mag hi
    have mj := mag hj
    change top - 2 ^ i = top - 2 ^ j at eq
    exact (Nat.pow_right_inj (by decide : 1 < 2)).mp (by omega)
  change (insert top (D.image (fun j => top - 2 ^ j))).card = _
  rw [card_insert_of_notMem nop, card_image_of_injOn inj]
  have sub := support_bounded size
  have cnt := card_sdiff_of_subset sub
  have sup := card_le_card sub
  rw [card_range] at cnt sup
  change D.card = _ at cnt
  omega

/-- Every simultaneous witness of this parent obeys the size bound and,
within the first band, the explicit finite search restriction. Only its
small-prime clause at 2 is used. -/
theorem witness_restriction {k n : ℕ} (large : 3 ≤ k) (window : k < n)
    (small : ∀ p : ℕ, p.Prime → p ≤ k + 1 →
      (∑ i ∈ range (k + 1), padicValNat p (n - i)) ≤
        ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) :
    let r := (k + 1).factorial.factorization 2
    2 ^ r - 1 ≤ n ∧ (n < 2 ^ (r + 1) → n ∈ candidates (k + 1) r) := by
  have passed : binaryWindow (k + 1) n := small 2 Nat.prime_two (by omega)
  refine ⟨lower_bound (by omega) (by omega) passed, ?_⟩
  intro band
  exact (all_candidates (by omega : 4 ≤ k + 1)).mp ⟨by omega, band, passed⟩

end OMA.Erdos396BinaryWindow
