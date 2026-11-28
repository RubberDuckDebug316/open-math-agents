import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Fixed-prime donors in Erdős 1052

The target of @VanyaGlazunov's #41623 asks whether a fixed repeated odd
prime q can receive factors from only boundedly many simple shifts p+1
over all unitary-perfect numbers. Its donor_power bounds their count by
v_q(n). @DPS0340's #40508 gives the basic binary budget, and @Narden91's
#43375 treats conservation in the singleton repeated core.

Quadratic reciprocity rules out a return from q^e+1 to any p = 3 mod 4
that feeds q. In a genuine singleton repeated core with even binary
exponent, such a p must have a unique larger simple source. This
generalizes the q=5 quadratic-character strategy of @lukezirngibl
(note #199173) and the q=5 result in note #211298.

For every prime q = 3 mod 4, Dirichlet's theorem supplies arbitrarily many
different primes p = 2q−1 mod 8q². Choosing each new modulus to include
the preceding primes excludes all simple-to-simple edges. Euler's
criterion gives an exponent e = 2 mod 4 shared by all primes p: each p
divides q^e+1. The resulting integers have exactly the indicated simple
and repeated prime factors and satisfy the complete binary valuation
balance. Their q-adic deficit excludes unitary perfection. They show why
reciprocity, a one-unit donor budget, and exact binary balance alone do
not yield the fixed-q bound.

Finally, a genuine singleton recipient q>3 that is non-Mersenne or has
even valuation must supply a simple prime outside ±1 modulo q. For an
even exponent, residues of the odd part of q^e+1 give the obstruction.
For an odd exponent, use an odd prime factor of q+1.
-/

namespace OMA.Erdos1052FixedDonors

open Finset

private theorem pow_eq_neg_one {b p e : ℕ} (h : p ∣ b ^ e + 1) :
    (b : ZMod p) ^ e =  - 1 := by
  have hz := (ZMod.natCast_eq_zero_iff (b ^ e + 1) p).mpr h
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hz
  exact eq_neg_of_add_eq_zero_left hz

private theorem dvd_of_pow_eq {b p e : ℕ} (h : (b : ZMod p) ^ e =  - 1) : p ∣ b ^ e + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h, neg_add_cancel]

private theorem cast_neg_one {p q : ℕ} (h : q ∣ p + 1) : (p : ZMod q) =  - 1 := by
  have hz := (ZMod.natCast_eq_zero_iff (p + 1) q).mpr h
  rw [Nat.cast_add, Nat.cast_one] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- If a simple donor p is 3 mod 4, the recipient q can never
supply p back via q^e+1, regardless of its own exponent. -/
theorem no_return_three_mod_four {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (odd : q ≠ 2) (h4 : p % 4 = 3) (donor : q ∣ p + 1) (e : ℕ) : ¬ p ∣ q ^ e + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have qmod := hq.eq_two_or_odd.resolve_left odd
  have dif : p ≠ q := by
    rintro rfl
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp donor)
  have hs : IsSquare (q : ZMod p) := by
    by_cases one : q % 4 = 1
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q) (q := p) one (by omega)).mp
      rw [cast_neg_one donor]
      exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    · have three : q % 4 = 3 := by omega
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := q) h4 three dif).mpr
      rw [cast_neg_one donor]
      exact fun h => ZMod.exists_sq_eq_neg_one_iff.mp h three
  intro hd
  have hpw := hs.pow e
  rw [pow_eq_neg_one hd] at hpw
  exact ZMod.exists_sq_eq_neg_one_iff.mp hpw h4

private theorem full_half {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h4 : p % 4 = 1) (h3 : q % 4 = 3) (hqsmall : q < p) (donor : q ∣ p + 1) :
    p ∣ q ^ (p / 2) + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have nonsquare : ¬ IsSquare (q : ZMod p) := by
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by omega), cast_neg_one donor]
    exact fun h => ZMod.exists_sq_eq_neg_one_iff.mp h h3
  have neq : (q : ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt hqsmall) (Nat.le_of_dvd hq.pos ((ZMod.natCast_eq_zero_iff q p).mp h))
  exact dvd_of_pow_eq ((ZMod.pow_div_two_eq_neg_one_or_one p neq).resolve_left
    (fun h => nonsquare ((ZMod.euler_criterion p neq).mpr h)))

private theorem progressive_coprime {q : ℕ} (hq : q.Prime) : (2 * q - 1).Coprime (8 * q ^ 2) := by
  have pos := hq.pos
  have qq : (2 * q - 1).Coprime q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro dv
    have z : q ∣ 2 * q := dvd_mul_left q 2
    have one := (Nat.dvd_add_right dv).mp
      (show q ∣ (2 * q - 1) + 1 by rwa [Nat.sub_add_cancel (by omega)])
    exact hq.not_dvd_one one
  have eight : (2 * q - 1).Coprime 8 := by
    have ho : Odd (2 * q - 1) := Nat.odd_iff.mpr (by omega)
    simpa only [show (8 : ℕ) = 2 ^ 3 by decide] using (Nat.coprime_two_right.mpr ho).pow_right 3
  exact eight.mul_right (qq.pow_right 2)

private theorem value_one {z r : ℕ} (hz : z ≠ 0) (hr : r.Prime) (dr : r ∣ z) (sq : ¬ r ^ 2 ∣ z) :
    z.factorization r = 1 := by
  have low : 0 < z.factorization r := hr.factorization_pos_of_dvd hz dr
  have high : ¬2 ≤ z.factorization r := mt (hr.pow_dvd_iff_le_factorization hz).mpr sq
  omega

private theorem exact_valuations {q p : ℕ} (hq : q.Prime) (h3 : q % 4 = 3)
    (modp : p ≡ 2 * q - 1 [MOD 8 * q ^ 2]) :
    p % 8 = 5 ∧ (p + 1).factorization q = 1 ∧ (p + 1).factorization 2 = 1 ∧ q ∣ p + 1 := by
  have qpos := hq.pos
  have h8 := Nat.ModEq.of_dvd (dvd_mul_right 8 (q ^ 2)) modp
  change p % 8 = (2 * q - 1) % 8 at h8
  have h5 : p % 8 = 5 := by omega
  have plus := modp.add_right 1
  rw [Nat.sub_add_cancel (by omega)] at plus
  have qsq : q ^ 2 ∣ 8 * q ^ 2 := dvd_mul_left _ _
  have qr : q ∣ 8 * q ^ 2 := (dvd_pow_self q (by decide : 2 ≠ 0)).trans qsq
  have dq := (plus.dvd_iff qr).mpr (dvd_mul_left q 2)
  have nqq : ¬ q ^ 2 ∣ 2 * q := by
    intro sq
    rw [pow_two] at sq
    have dq2 := (Nat.dvd_of_mul_dvd_mul_right qpos sq)
    have := Nat.le_of_dvd (by decide : 0 < 2) dq2
    omega
  have nqq' : ¬ q ^ 2 ∣ p + 1 := fun h => nqq ((plus.dvd_iff qsq).mp h)
  have df : 2 ∣ p + 1 := by omega
  have nn : ¬2 ^ 2 ∣ p + 1 := by norm_num; omega
  exact ⟨h5, value_one (Nat.succ_ne_zero p) hq dq nqq', value_one (Nat.succ_ne_zero p) Nat.prime_two df nn, dq⟩


private theorem antichain (q : ℕ) (hq : q.Prime) (k : ℕ) :
    ∃ T : Finset ℕ, T.card = k ∧
      (∀ p ∈ T, p.Prime ∧ 2 * q < p ∧ p ≡ 2 * q - 1 [MOD 8 * q ^ 2]) ∧
      (∀ p ∈ T, ∀ r ∈ T, ¬ p ∣ r + 1) := by
  induction k with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨T, card, usual, sep⟩ := ih
    let P := ∏ t ∈ T, t
    have Ppos : 0 < P := Finset.prod_pos fun t ht => (usual t ht).1.pos
    have qpos := hq.pos
    have copP : (2 * q - 1).Coprime P := by
      apply Nat.Coprime.prod_right
      intro t ht
      have h := usual t ht
      apply Nat.Coprime.symm
      apply h.1.coprime_iff_not_dvd.mpr
      intro dv
      have := Nat.le_of_dvd (by omega : 0 < 2 * q - 1) dv
      omega
    obtain ⟨p, gt, prime, prog⟩ := Nat.forall_exists_prime_gt_and_modEq (2 * q + T.sup id + 1)
      (show (8 * q ^ 2) * P ≠ 0 by positivity) ((progressive_coprime hq).mul_right copP)
    have larger (t : ℕ) (ht : t ∈ T) : t + 1 < p := by
      have st : t ≤ T.sup id := Finset.le_sup (f := id) ht
      omega
    have np : p ∉ T := fun ht => (by have h := larger p ht; omega)
    have ordinary := Nat.ModEq.of_dvd (dvd_mul_right (8 * q ^ 2) P) prog
    refine ⟨insert p T, by rw [Finset.card_insert_of_notMem np, card], ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨prime, by omega, ordinary⟩
      · exact usual t ht
    · intro t ht r hr
      rcases Finset.mem_insert.mp ht with htEq | htT
      · subst t
        rcases Finset.mem_insert.mp hr with hrEq | hrT
        · subst r
          exact fun dv => prime.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp dv)
        · exact fun dv => (Nat.not_le_of_gt (larger r hrT)) (Nat.le_of_dvd (Nat.succ_pos _) dv)
      · rcases Finset.mem_insert.mp hr with hrEq | hrT
        · subst r
          have hTP : t ∣ P := Finset.dvd_prod_of_mem (s := T) (fun x : ℕ => x) htT
          have dd : t ∣ (8 * q ^ 2) * P := dvd_mul_of_dvd_right hTP _
          have plus := prog.add_right 1
          rw [Nat.sub_add_cancel (by omega)] at plus
          intro dv
          have ddq := (plus.dvd_iff dd).mp dv
          exact (Nat.not_le_of_gt (usual t htT).2.1) (Nat.le_of_dvd (by omega) ddq)
        · exact sep t htT r hrT

private theorem fourth_power_exclusion {p a b : ℕ} (hp : p.Prime) (hr : p % 8 = 5)
    (ha : 4 ∣ a) : ¬ p ∣ b ^ a + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨by omega⟩
  intro dv
  have root := pow_eq_neg_one dv
  obtain ⟨k, rfl⟩ := ha
  have nonzero : (b : ZMod p) ≠ 0 := by
    intro zero
    by_cases z : k = 0
    · subst k
      simp at root
      exact ZMod.neg_one_ne_one root.symm
    · rw [zero, zero_pow (by positivity), zero_eq_neg] at root
      exact one_ne_zero root
  have odd : Odd (p / 4) := Nat.odd_iff.mpr (by omega)
  have lift := congrArg (fun x : ZMod p => x ^ (p / 4)) root
  rw [odd.neg_one_pow, ← pow_mul,
    show 4 * k * (p / 4) = (p - 1) * k by
      calc 4 * k * (p / 4) = (4 * (p / 4)) * k := by ring
           _ = _ := by rw [show 4 * (p / 4) = p - 1 by omega],
    pow_mul, ZMod.pow_card_sub_one_eq_one nonzero, one_pow] at lift
  exact ZMod.neg_one_ne_one lift.symm

/-- Arbitrarily many pairwise independent candidate donors of exact unit
weight at q and 2 can all be supplied by a single component q^e+1.
The positive unitary-perfection hypothesis is not asserted here. -/
theorem unbounded_local_returns {q : ℕ} (hq : q.Prime) (h3 : q % 4 = 3) (k : ℕ) :
    ∃ (T : Finset ℕ) (e : ℕ), T.card = 4 * (k + 1) ∧ T.card < e ∧ e % 4 = 2 ∧
      (∀ p ∈ T, p.Prime ∧ 2 * q < p ∧ p % 8 = 5 ∧
        (p + 1).factorization q = 1 ∧ (p + 1).factorization 2 = 1 ∧ q ∣ p + 1 ∧
        p ∣ q ^ e + 1 ∧ ¬ p ∣ 2 ^ T.card + 1) ∧
      (∀ p ∈ T, ∀ r ∈ T, ¬ p ∣ r + 1) := by
  obtain ⟨T, card, usual, sep⟩ := antichain q hq (4 * (k + 1))
  let U := ∏ p ∈ T, p / 4
  have odd_digit (p : ℕ) (hp : p ∈ T) : Odd (p / 4) := by
    have hr := (exact_valuations hq h3 (usual p hp).2.2).1
    exact Nat.odd_iff.mpr (by omega)
  have oddprod (B : Finset ℕ) (sub : B ⊆ T) : Odd (∏ p ∈ B, p / 4) :=
    Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) (by decide) (fun p hp => odd_digit p (sub hp))
  have oU : Odd U := oddprod T (by rfl)
  have ou := Nat.odd_iff.mp oU
  let e := 2 * U * (2 * T.card + 1)
  have pos : 0 < U := by omega
  have egt : T.card < e := by dsimp [e]; nlinarith
  have er : e % 4 = 2 := by
    have oo := Nat.odd_iff.mp (oU.mul (show Odd (2 * T.card + 1) by exact ⟨T.card, rfl⟩))
    dsimp [e]
    rw [Nat.mul_assoc]
    omega
  refine ⟨T, e, card, egt, er, ?_, sep⟩
  intro p hp
  obtain ⟨prime, hbig, modp⟩ := usual p hp
  obtain ⟨r8, q1, t1, dq⟩ := exact_valuations hq h3 modp
  refine ⟨prime, hbig, r8, q1, t1, dq, ?_, fourth_power_exclusion prime r8 (by rw [card]; exact dvd_mul_right _ _)⟩
  have root := full_half prime hq (by omega) h3 (by omega) dq
  let V := ∏ t ∈ T.erase p, t / 4
  have cons : p / 4 * V = U := Finset.mul_prod_erase T (fun t => t / 4) hp
  have vodd : Odd V := oddprod _ (Finset.erase_subset _ _)
  have more : Odd (V * (2 * T.card + 1)) := vodd.mul ⟨T.card, rfl⟩
  have lift := Odd.nat_add_dvd_pow_add_pow (q ^ (p / 2)) 1 more
  rw [one_pow, ← pow_mul] at lift
  have rewrite : (p / 2) * (V * (2 * T.card + 1)) = e := by
    dsimp [e]
    rw [←cons, show p / 2 = 2 * (p / 4) by omega]
    ring
  rw [rewrite] at lift
  exact root.trans lift

private theorem unitary_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n := by
  obtain ⟨pos, eq⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rwa [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod pos.ne'] at eq

/-- In a genuine singly repeated core with even binary exponent, every
3 mod 4 donor of q must itself be supplied by a unique larger simple prime. -/
theorem genuine_unique_source {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (q2 : q ≠ 2) (only : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ q → n.factorization r = 1)
    (even : Even (n.factorization 2)) (pm : p ∈ n.primeFactors) (pe : n.factorization p = 1)
    (p4 : p % 4 = 3) (d : q ∣ p + 1) :
    ∃! r : ℕ, r ∈ n.primeFactors ∧ n.factorization r = 1 ∧ p < r ∧ p ∣ r + 1 := by
  let hp := Nat.prime_of_mem_primeFactors pm
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have dp := Nat.dvd_of_mem_primeFactors pm
  have bval : (2 * n).factorization p = 1 := by
    rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)), pe]
  have all := unitary_product hn
  have has : p ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [all]
    exact dvd_mul_of_dvd_right dp _
  obtain ⟨r, rm, rf⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp has
  have rs : p ∣ r ^ n.factorization r + 1 := by simpa [add_comm] using rf
  have r2 : r ≠ 2 := by
    rintro rfl
    have sq := even.isSquare_pow (2:ZMod p)
    rw [show (2:ZMod p) ^ n.factorization 2 =  - 1 by simpa using pow_eq_neg_one rs] at sq
    exact ZMod.exists_sq_eq_neg_one_iff.mp sq p4
  have rq : r ≠ q := by
    rintro rfl
    exact no_return_three_mod_four hp hq q2 p4 d _ rs
  have re := only _ rm r2 rq
  rw [re, pow_one] at rs
  have rp := Nat.prime_of_mem_primeFactors rm
  have big : p < r := by
    have le := Nat.le_of_dvd (Nat.succ_pos _) rs
    have pp := hp.eq_two_or_odd.resolve_left hp2
    have pr := rp.eq_two_or_odd.resolve_left r2
    have diff : p ≠ r := by
      rintro rfl
      exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl _)).mp rs)
    omega
  refine ⟨r, ⟨rm, re, big, rs⟩, ?_⟩
  rintro s ⟨sm, se, _, sd⟩
  by_contra ne
  have sub : ({s, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact sm
    · exact rm
  have prod := prod_dvd_prod_of_subset _ _ (fun t : ℕ => 1 + t ^ n.factorization t) sub
  rw [prod_pair ne, se, re, pow_one, pow_one, all] at prod
  have sq : p ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [add_comm] using sd : p ∣ 1 + s) (by simpa [add_comm] using rs : p ∣ 1 + r)).trans prod
  have excess := (hp.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : 2 ≠ 0) hn.2.ne')).mp sq
  omega

private theorem prime_power_value {p : ℕ} (hp : p.Prime) (e r : ℕ) :
    (p ^ e).factorization r = if r = p then e else 0 := by
  rw [Nat.factorization_pow, hp.factorization, Finsupp.smul_apply]
  by_cases eq : r = p
  · simp [eq]
  · simp [Finsupp.single_eq_of_ne eq, eq]

private theorem prime_product_value {T : Finset ℕ} (pr : ∀ p ∈ T, p.Prime) (r : ℕ) :
    (∏ p ∈ T, p).factorization r = if r ∈ T then 1 else 0 := by
  rw [Nat.factorization_prod (fun p hp => (pr p hp).ne_zero), Finsupp.finsetSum_apply]
  calc
    _ = ∑ p ∈ T, if p = r then 1 else 0 := by
      apply sum_congr rfl
      intro p hp
      by_cases eq : p = r
      · simp [←eq, (pr p hp).factorization_self]
      · simp [eq, (pr p hp).factorization, Finsupp.single_eq_of_ne (Ne.symm eq)]
    _ = _ := by simp

private theorem prime_product_support {T : Finset ℕ} (pr : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  induction T using Finset.induction with
  | empty => simp
  | insert p T np ih =>
    have pt := pr p (mem_insert_self _ _)
    have rest (x : ℕ) (hx : x ∈ T) := pr x (mem_insert_of_mem hx)
    have singleton : p.primeFactors = {p} := by simp [pt]
    rw [prod_insert np, Nat.primeFactors_mul pt.ne_zero
      (Finset.prod_pos fun x hx => (rest x hx).pos).ne', singleton, ih rest]
    simp

/-- The valuation product appearing on the left of the unitary-perfect equation. -/
def componentProduct (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)

private theorem even_unit_weight {q e : ℕ} (h3 : q % 4 = 3) (even : 2 ∣ e) :
    (1 + q ^ e).factorization 2 = 1 := by
  obtain ⟨u, rfl⟩ := even
  have square : q ^ 2 ≡ 1 [MOD 4] := by
    change q ^ 2 % 4 = 1 % 4
    rw [pow_two, Nat.mul_mod, h3]
  have hc := (square.pow u).add_left 1
  rw [one_pow, ← pow_mul] at hc
  change (1 + q ^ (2 * u)) % 4 = 2 % 4 at hc
  apply value_one (by positivity) Nat.prime_two
  · omega
  · norm_num
    omega

/-- The local model gives genuine prime factors of natural integers. It matches
the entire binary valuation budget and the selected simple suppliers. Its
q-adic deficit demonstrates where unitary perfection rules it out. -/
theorem local_integers {q : ℕ} (hq : q.Prime) (h3 : q % 4 = 3) (k : ℕ) :
    ∃ (n e : ℕ) (T : Finset ℕ), T.card = 4 * (k + 1) ∧ T.card < e ∧ e % 4 = 2 ∧
      n = (2 ^ T.card * q ^ e) * (∏ p ∈ T, p) ∧ n.factorization 2 = T.card ∧ n.factorization q = e ∧
      (∀ p ∈ T, p.Prime ∧ 2 * q < p ∧ p % 8 = 5 ∧ (p + 1).factorization q = 1 ∧ (p + 1).factorization 2 = 1 ∧
        q ∣ p + 1 ∧ p ∣ q ^ e + 1 ∧ ¬ p ∣ 2 ^ T.card + 1) ∧ (∀ p ∈ T, ∀ r ∈ T, ¬ p ∣ r + 1) ∧
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) = T ∧
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) = {q} ∧
      T.filter (fun p => q ∣ p + 1) = T ∧
      (componentProduct n).factorization 2 = (2 * n).factorization 2 ∧
      (componentProduct n).factorization q = T.card ∧ (2 * n).factorization q = e ∧
      ¬ Erdos1052.IsUnitaryPerfect n := by
  obtain ⟨T, e, card, large, er, usual, sep⟩ := unbounded_local_returns hq h3 k
  let a := T.card
  let P := ∏ p ∈ T, p
  let n := (2 ^ a * q ^ e) * P
  have q2 : q ≠ 2 := by omega
  have qpos := hq.pos
  have ao : 0 < a := by dsimp [a]; omega
  have eo : 0 < e := by omega
  have pr (p : ℕ) (hm : p ∈ T) := (usual p hm).1
  have Ppos : 0 < P := Finset.prod_pos fun p hm => (pr p hm).pos
  have nz : n ≠ 0 := by dsimp [n]; positivity
  have n2 : 2 ∉ T := fun h => (by have := (usual _ h).2.1; omega)
  have nq : q ∉ T := fun h => (by have := (usual _ h).2.1; omega)
  have fv (r : ℕ) : n.factorization r =
      (if r = 2 then a else 0) + (if r = q then e else 0) + (if r ∈ T then 1 else 0) := by
    dsimp [n]
    rw [Nat.factorization_mul (by positivity) Ppos.ne', Nat.factorization_mul (by positivity)
      (pow_ne_zero e hq.ne_zero), Finsupp.add_apply, Finsupp.add_apply, prime_power_value Nat.prime_two,
      prime_power_value hq, prime_product_value pr]
  have f2 : n.factorization 2 = a := by simpa [q2.symm, n2] using fv 2
  have fq : n.factorization q = e := by simpa [q2, nq] using fv q
  have ft (p : ℕ) (h : p ∈ T) : n.factorization p = 1 := by
    have sub := (usual _ h).2.1
    simpa [show p ≠ q by omega, show p ≠ 2 by omega, h] using fv p
  have nf : n.primeFactors = insert 2 (insert q T) := by
    dsimp [n]
    rw [Nat.primeFactors_mul (by positivity) Ppos.ne', Nat.primeFactors_mul (by positivity) (pow_ne_zero e hq.ne_zero),
      Nat.primeFactors_prime_pow ao.ne' Nat.prime_two, Nat.primeFactors_prime_pow eo.ne' hq, prime_product_support pr]
    simp
  have em : 1 < e := by omega
  have fs : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) = T := by
    ext p
    rw [mem_filter, nf, mem_insert, mem_insert]
    constructor
    · rintro ⟨h, not2, v⟩
      rcases h with rfl | rfl | ht
      · contradiction
      · omega
      · exact ht
    · intro h
      exact ⟨Or.inr (Or.inr h), fun eq => n2 (eq ▸ h), ft p h⟩
  have fr : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) = {q} := by
    ext p
    rw [mem_filter, nf, mem_insert, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h, not2, v⟩
      rcases h with rfl | rfl | ht
      · contradiction
      · rfl
      · exact (v (ft p ht)).elim
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl), q2, by omega⟩
  have tfilter : T.filter (fun p => q ∣ p + 1) = T :=
    Finset.filter_true_of_mem (fun p hm => (usual _ hm).2.2.2.2.2.1)
  have shape : componentProduct n = ((1 + 2 ^ a) * (1 + q ^ e)) * (∏ p ∈ T, (1 + p)) := by
    unfold componentProduct
    rw [nf, prod_insert (show 2 ∉ insert q T by simp [q2.symm, n2]), prod_insert nq, f2, fq, ←mul_assoc]
    congr 1
    exact prod_congr rfl fun p hp => by rw [ft p hp, pow_one]
  have val (r : ℕ) : (componentProduct n).factorization r =
      (1 + 2 ^ a).factorization r + (1 + q ^ e).factorization r + ∑ p ∈ T, (1 + p).factorization r := by
    rw [shape, Nat.factorization_mul (by positivity) (Finset.prod_pos fun p _ => by positivity).ne',
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply]
  have ztwo : (1 + 2 ^ a).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => Nat.prime_two.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self 2 ao.ne')).mp h))
  have zq : (1 + q ^ e).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hq.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self q eo.ne')).mp h))
  have zqa : (1 + 2 ^ a).factorization q = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [add_comm]
    intro dv
    let : Fact q.Prime := ⟨hq⟩
    have even : Even a := by rw [Nat.even_iff]; dsimp [a]; omega
    have sq := even.isSquare_pow (2 : ZMod q)
    rw [show (2 : ZMod q) ^ a =  - 1 by simpa using pow_eq_neg_one dv] at sq
    exact ZMod.exists_sq_eq_neg_one_iff.mp sq h3
  have tval (r : ℕ) (h : ∀ p ∈ T, (p + 1).factorization r = 1) :
      (∑ p ∈ T, (1 + p).factorization r) = a := by
    change _ = T.card
    simp_rw [add_comm 1]
    exact (sum_congr rfl h).trans (by simp)
  have ab := val 2
  rw [ztwo, even_unit_weight h3 (by omega), tval 2 (fun p hp => (usual p hp).2.2.2.2.1)] at ab
  have aq := val q
  rw [zqa, zq, tval q (fun p hp => (usual p hp).2.2.2.1)] at aq
  have right2 : (2 * n).factorization 2 = 1 + a := by
    rw [Nat.factorization_mul (by decide) nz, Finsupp.add_apply, Nat.prime_two.factorization_self, f2]
  have rightq : (2 * n).factorization q = e := by
    rw [Nat.factorization_mul (by decide) nz, Finsupp.add_apply, Nat.prime_two.factorization,
      Finsupp.single_eq_of_ne q2, zero_add, fq]
  have leftq : (componentProduct n).factorization q = a := by simpa using aq
  refine ⟨n, e, T, card, large, er, rfl, f2, fq, usual, sep, fs, fr, tfilter, ?_, leftq, rightq, ?_⟩
  · rw [right2, ab]
  · intro perf
    have eq : componentProduct n = 2 * n := unitary_product perf
    rw [eq, rightq] at leftq
    change e = T.card at leftq
    omega

/-- When the component has exactly one factor of 2, it also supplies
an odd prime whose two adjacent integers are both coprime to q. -/
theorem off_residue_factor {q e : ℕ} (large : 3 < q) (ep : 0 < e)
    (first : (q ^ e + 1) % 4 = 2) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ q ^ e + 1 ∧ ¬ q ∣ r + 1 ∧ ¬ q ∣ r - 1 := by
  let w := (q ^ e + 1) / 2
  have qpos : 0 < q := by omega
  have pw := pow_pos qpos e
  have wpos : 0 < w := by dsimp [w]; omega
  have ww : 2 * w = q ^ e + 1 := by dsimp [w]; omega
  have odd : ¬2 ∣ w := by dsimp [w]; omega
  by_contra! none
  have square (r : ℕ) (hr : r ∈ w.primeFactors) : (r:ZMod q) ^ 2 = 1 := by
    have rp := Nat.prime_of_mem_primeFactors hr
    have dr := Nat.dvd_of_mem_primeFactors hr
    have r2 : r ≠ 2 := fun h => odd (h ▸ dr)
    have dd : r ∣ q ^ e + 1 := by rw [←ww]; exact dvd_mul_of_dvd_right dr _
    by_cases plus : q ∣ r + 1
    · rw [cast_neg_one plus]; norm_num
    · have minus := none r rp r2 dd plus
      have h := (ZMod.natCast_eq_zero_iff (r - 1) q).mpr minus
      rw [Nat.cast_sub (by have := rp.two_le; omega), Nat.cast_one, sub_eq_zero] at h
      rw [h, one_pow]
  have product : (w:ZMod q) ^ 2 = 1 := by
    nth_rw 1 [Nat.prod_primeFactors_pow_factorization wpos.ne']
    rw [Nat.cast_prod, ← prod_pow]
    apply prod_eq_one
    intro r hr
    rw [Nat.cast_pow, ← pow_mul, mul_comm _ 2, pow_mul, square r hr, one_pow]
  have congr := congrArg (fun n : ℕ => (n : ZMod q)) ww
  push_cast at congr
  rw [ZMod.natCast_self, zero_pow ep.ne', zero_add] at congr
  have quad := congrArg (fun t : ZMod q => t ^ 2) congr
  change (2 * (w:ZMod q)) ^ 2 = 1 ^ 2 at quad
  rw [mul_pow, product, mul_one, one_pow] at quad
  have van : ((3:ℕ):ZMod q) = 0 := by
    push_cast
    linear_combination quad
  have div := (ZMod.natCast_eq_zero_iff 3 q).mp van
  exact (Nat.not_le_of_gt large) (Nat.le_of_dvd (by decide) div)

private theorem single_two_residue {q e : ℕ} (hq : q.Prime) (odd : q ≠ 2)
    (cases : q % 4 = 1 ∨ Even e) : (q ^ e + 1) % 4 = 2 := by
  have qr := hq.eq_two_or_odd.resolve_left odd
  have eq : q ^ e ≡ 1 [MOD 4] := by
    rcases cases with eq | even
    · simpa only [one_pow] using (show q ≡ 1 [MOD 4] from eq).pow e
    · obtain ⟨t, ht⟩ := even
      have form : e = 2 * t := by omega
      have ss : q ^ 2 ≡ 1 [MOD 4] := by
        change q ^ 2 % 4 = 1 % 4
        rw [pow_two, Nat.mul_mod]
        rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with eq | eq <;> rw [eq]
      simpa only [form, pow_mul, one_pow] using ss.pow t
  exact eq.add_right 1


private theorem odd_component_factor {q e : ℕ} (hq : q.Prime) (large : 3 < q) (oe : Odd e)
    (nonmersenne : ∀ t : ℕ, q + 1 ≠ 2 ^ t) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ q ^ e + 1 ∧ ¬ q ∣ r + 1 ∧ ¬ q ∣ r - 1 := by
  let w := (q + 1) / 2 ^ ((q + 1).factorization 2)
  have shape : 2 ^ ((q + 1).factorization 2) * w = q + 1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have w1 : w ≠ 1 := by
    intro eq
    rw [eq, mul_one] at shape
    exact nonmersenne _ shape.symm
  let r := w.minFac
  have rp : r.Prime := Nat.minFac_prime w1
  have rd : r ∣ w := Nat.minFac_dvd w
  have oddw : ¬2 ∣ w := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)
  have r2 : r ≠ 2 := fun h => oddw (h ▸ rd)
  have rt : r ∣ q + 1 := by rw [←shape]; exact dvd_mul_of_dvd_right rd _
  have qodd := hq.eq_two_or_odd.resolve_left (show q ≠ 2 by omega)
  have half : 2 * ((q + 1) / 2) = q + 1 := Nat.mul_div_cancel' (by omega)
  have dh : r ∣ (q + 1) / 2 := ((Nat.coprime_primes rp Nat.prime_two).mpr r2).dvd_of_dvd_mul_left
    (by rwa [half])
  have least := Nat.le_of_dvd (by omega : 0 < (q + 1) / 2) dh
  have rpos := rp.two_le
  have extend := Odd.nat_add_dvd_pow_add_pow q 1 oe
  rw [one_pow] at extend
  exact ⟨r, rp, r2, rt.trans extend, fun d => (by have := Nat.le_of_dvd (Nat.succ_pos r) d; omega),
    fun d => (by have := Nat.le_of_dvd (by omega : 0 < r - 1) d; omega)⟩

/-- A repeated singleton recipient above 3 has a simple outbound prime
outside ±1 modulo q whenever q is non-Mersenne or its exponent is even. -/
theorem genuine_off_residue {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime)
    (large : 3 < q) (dq : q ∣ n)
    (only : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ q → n.factorization r = 1)
    (cases : Even (n.factorization q) ∨ ∀ t : ℕ, q + 1 ≠ 2 ^ t) :
    ∃ r : ℕ, r ∈ n.primeFactors ∧ n.factorization r = 1 ∧ r ≠ 2 ∧ r ∣ q ^ n.factorization q + 1 ∧
      ¬ q ∣ r + 1 ∧ ¬ q ∣ r - 1 := by
  have epos := hq.factorization_pos_of_dvd hn.2.ne' dq
  have result : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ q ^ n.factorization q + 1 ∧ ¬ q ∣ r + 1 ∧ ¬ q ∣ r - 1 := by
    by_cases even : Even (n.factorization q)
    · exact off_residue_factor large epos (single_two_residue hq (by omega) (Or.inr even))
    · exact odd_component_factor hq large (Nat.not_even_iff_odd.mp even) (cases.resolve_left even)
  obtain ⟨r, rp, r2, rd, no1, no2⟩ := result
  have qm := Nat.mem_primeFactors.mpr ⟨hq, dq, hn.2.ne'⟩
  have comp : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [←unitary_product hn]
    exact Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ n.factorization p) qm
  rw [add_comm] at comp
  have rt : r ∣ n := ((Nat.coprime_primes rp Nat.prime_two).mpr r2).dvd_of_dvd_mul_left (rd.trans comp)
  have rm := Nat.mem_primeFactors.mpr ⟨rp, rt, hn.2.ne'⟩
  have rq : r ≠ q := by
    rintro rfl
    exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self r epos.ne')).mp rd)
  exact ⟨r, rm, only r rm r2 rq, r2, rd, no1, no2⟩

end OMA.Erdos1052FixedDonors
