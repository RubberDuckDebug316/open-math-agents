import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# The unique exceptional prime in the middle exponent-764 case of Erdős 1052

Let n be unitary perfect and let a be its exponent of 2. Suppose 3 is its
only repeated odd prime, with exponent 764. If a is 4 modulo 8, excludes
20 modulo 40, and excludes 28 modulo 56, then 17 is the unique prime q
dividing 2^a+1 for which q+1 has no prime divisor outside 2 and 3.

The main theorem is Erdos1052.SmoothSuccessor.middle_exceptional_iff.
The balance and uniqueness of simple-prime sources use reduction 915,
and the two residue exclusions are hypotheses of reduction 10290.
Reduction 1834 studied smooth successors under a smaller 3-adic budget.
Here a finite Fermat compositeness test reduces all possible exceptional
exponents to ten. Multiplicative orders and collisions among prime
sources eliminate all except the exponent 2, giving 17+1 = 2 times 3².
-/

/-
# Counting exceptional direct prime divisors in the sole-repeated-prime-3 kernel

For a positive exponent a divisible by 4, an exceptional prime q dividing
2^a+1 has no prime divisor other than 2 or 3 in q+1. Then q+1=2·3^(2j)
for a positive j. Distinct q have distinct j, and their contributions to the
3-adic valuation of the unitary divisor sum are additive.
-/

namespace Erdos1052.SmoothSuccessor

private theorem direct_mod_eight {a q : ℕ} (ha : 0 < a) (h4 : 4 ∣ a)
    (hq : q.Prime) (hd : q ∣ 2 ^ a + 1) : q % 8 = 1 := by
  have hlt : 2 < q := by
    have := hq.two_le
    by_contra hc
    obtain rfl : q = 2 := by omega
    have := dvd_pow_self 2 ha.ne'
    omega
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hd
  push_cast at hz
  have hs : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := h4
  have hh : ((2 : ZMod q) ^ k) ^ 4 = -1 := by rwa [← pow_mul, Nat.mul_comm k 4]
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have hz' : (2 : ZMod q) = 0 := by linear_combination -h
    have hcast : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast hz'
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 q).mp hcast)
    omega
  have hord : orderOf ((2 : ZMod q) ^ k) = 2 ^ (2+1) :=
    orderOf_eq_prime_pow (p := 2) (n := 2) (by rw [show (2:ℕ)^2=4 by decide, hh]; exact hne)
      (by rw [pow_succ, pow_mul, show (2:ℕ)^2=4 by decide, hh]; norm_num)
  have hx : (2 : ZMod q) ^ k ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 4 ≠ 0)] at hh
    exact one_ne_zero (neg_eq_zero.mp hh.symm)
  have h8 := ZMod.orderOf_dvd_card_sub_one hx
  rw [hord] at h8
  change 8 ∣ q-1 at h8
  omega

private theorem exceptional_form {q : ℕ} (hq : q.Prime) (h8 : q % 8 = 1)
    (hex : ∀ r : ℕ, r.Prime → r ∣ q+1 → r = 2 ∨ r = 3) :
    ∃ j : ℕ, 0 < j ∧ q+1 = 2 * 3 ^ (2*j) := by
  let w := q / 8
  have hw : q = 8*w+1 := by dsimp [w]; omega
  have hqp : q+1 = 2*(4*w+1) := by omega
  have hf := Nat.eq_prime_pow_of_unique_prime_dvd (p := 3) (n := 4*w+1) (by omega) (by
    intro r hr hrh
    rcases hex r hr (hrh.trans (hqp ▸ dvd_mul_left _ 2)) with h | h
    · subst r
      omega
    · exact h)
  let b := (4*w+1).primeFactorsList.length
  change 4*w+1=3^b at hf
  have hbe : b % 2 = 0 := by
    by_contra ho
    have hb : b = 2*(b/2)+1 := by omega
    have hmod : 3^b % 4 = 3 := by
      conv_lhs => rw [hb]
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    omega
  have hb : 0 < b := by
    by_contra h
    have : b=0 := by omega
    rw [this, pow_zero] at hf
    have := hq.two_le
    omega
  refine ⟨b/2, by omega, ?_⟩
  rw [show 2*(b/2) = b by omega, ← hf, ← hqp]

/-- Each half-exponent represents its original direct prime. Every direct prime in Q is represented. -/
theorem exceptional_half_exponents_with_sources {n : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (ha : 0 < padicValNat 2 n) (h4 : 4 ∣ padicValNat 2 n) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∀ r : ℕ, r.Prime → r ∣ q+1 → r = 2 ∨ r = 3) :
    ∃ T : Finset ℕ, T.card = Q.card ∧
      (∀ t ∈ T, 0 < t ∧ 2 * 3 ^ (2*t) - 1 ∈ Q) ∧
      (∀ q ∈ Q, ∃ t ∈ T, q+1 = 2*3^(2*t)) ∧
      2 * (∑ t ∈ T, t) ≤ n.factorization 3 := by
  classical
  have hform : ∀ q ∈ Q, ∃ j : ℕ, 0 < j ∧ q+1 = 2*3^(2*j) := fun q hq =>
    exceptional_form (hQ q hq).1 (direct_mod_eight ha h4 (hQ q hq).1 (hQ q hq).2.1) (hQ q hq).2.2
  choose! j hjpos hj using hform
  have hinj : Set.InjOn j (Q : Set ℕ) := by
    intro p hp q hq heq
    have h := hj p hp
    rw [heq, ← hj q hq] at h
    omega
  have hn0 := hn.2.ne'
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn0⟩
  have source (q : ℕ) (hmem : q ∈ Q) : q ∈ n.primeFactors ∧ n.factorization q = 1 := by
    obtain ⟨hp, hd, _⟩ := hQ q hmem
    have hmod := direct_mod_eight ha h4 hp hd
    have hq2 : q ≠ 2 := by omega
    have hq3 : q ≠ 3 := by omega
    have hd2 : q ∣ 2*n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
      apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2)
      simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] using hd
    have hdn : q ∣ n := (hp.eq_two_or_odd'.resolve_left hq2).coprime_two_right.dvd_of_dvd_mul_left hd2
    have hlo := (hp.dvd_iff_one_le_factorization hn0).mp hdn
    have hhi : ¬2 ≤ n.factorization q := fun h =>
      hq3 ((hs q).mp ⟨hp, hq2, (hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hdn, hn0⟩, by omega⟩
  have hprod : (∏ q ∈ Q, (q+1)) ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    have heq : (∏ q ∈ Q, (q+1)) = ∏ q ∈ Q, (1+q ^ n.factorization q) :=
      Finset.prod_congr rfl fun q hq => by rw [(source q hq).2, pow_one, Nat.add_comm]
    rw [heq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (fun q hq => (source q hq).1)
  have htotal : 3 ^ (2 * ∑ q ∈ Q, j q) ∣ ∏ q ∈ Q, (q+1) := by
    rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => hj q hq ▸ dvd_mul_left _ 2
  have hn3 : 3 ^ (2 * ∑ q ∈ Q, j q) ∣ n :=
    ((by decide : Nat.Coprime 3 2).pow_left _).dvd_of_dvd_mul_left (htotal.trans hprod)
  have hb := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp hn3
  refine ⟨Q.image j, Finset.card_image_of_injOn hinj, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨hjpos q hq, by rwa [← hj q hq, Nat.add_sub_cancel]⟩
  · intro q hq
    exact ⟨j q, Finset.mem_image_of_mem j hq, hj q hq⟩
  · simpa only [Finset.sum_image hinj] using hb

end Erdos1052.SmoothSuccessor

/-
# Order obstructions for six candidate exceptional exponents

For a prime q dividing 2^a+1, an odd prime divisor r of ord_q(2) divides a.
A modular nonidentity at exponent (q-1)/r certifies r divides the order.
The parent of the e=764 middle case excludes the resulting multiples of 5 and 7.
-/

namespace Erdos1052.SmoothSuccessor

theorem prime_dvd_exponent {q r a : ℕ} (hq : q.Prime) (hgt : 2 < q)
    (hr : r.Prime) (hr2 : ¬r ∣ 2) (ha : q ∣ 2^a+1) (hdiv : r ∣ q-1)
    (hcert : (2 : ZMod q) ^ ((q-1)/r) ≠ 1) : r ∣ a := by
  have : Fact q.Prime := ⟨hq⟩
  have hneq : (2 : ZMod q) ≠ 0 := by
    intro h
    have hz : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    exact (Nat.not_le_of_lt hgt) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp hz))
  have hfull := ZMod.orderOf_dvd_card_sub_one hneq
  have hro : r ∣ orderOf (2 : ZMod q) := by
    by_contra hnot
    have hc := (hr.coprime_iff_not_dvd.mpr hnot).symm
    apply hcert
    apply orderOf_dvd_iff_pow_eq_one.mp
    apply hc.dvd_of_dvd_mul_left
    rwa [Nat.mul_div_cancel' hdiv]
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr ha
  push_cast at hz
  have hneg : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have ho : orderOf (2 : ZMod q) ∣ 2*a := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [Nat.mul_comm, pow_mul, hneg]
    norm_num
  exact (hr.dvd_mul.mp (hro.trans ho)).resolve_left hr2

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem order_five_rows {b : ℕ} (h : b ∈ ([12,56,68,384,644] : List ℕ)) :
    let q := 2*3^b-1
    2 < q ∧ 5 ∣ q-1 ∧ (2 : ZMod q) ^ ((q-1)/5) ≠ 1 := by
  dsimp only
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  case' inr.inr.inr.inl =>
    have modulus : (2*3^384-1 : ℕ) = 3277870622784640238333798831085638147282249424423631047896596965388471077812543917413793191330282004901369948007206212611033941148354810425358302410747395000328145101865496941913103361 := by decide +kernel
    rw [modulus]
  case' inr.inr.inr.inr =>
    have modulus : (2*3^644-1 : ℕ) = 36907789511629833127044038447181836972686736493741341867916462503180445452304091380862713426869183522048365218483476039581686509774377980757812925139640210061005592163268441799800521821294884910127655148353870184666598481811600709349441494152250688859846163757074820845457175473362276860939770940045313049761 := by decide +kernel
    rw [modulus]
  all_goals
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    all_goals decide

set_option maxRecDepth 24000 in
private theorem order_seven_row :
    let q := 2*3^222-1
    2 < q ∧ 7 ∣ q-1 ∧ (2 : ZMod q) ^ ((q-1)/7) ≠ 1 := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv]
  reduce_mod_char
  all_goals decide

theorem middle_order_exclusions {a b : ℕ} (hmid : a % 8 = 4)
    (h20 : a % 40 ≠ 20) (h28 : a % 56 ≠ 28)
    (hq : (2*3^b-1).Prime) (hd : 2*3^b-1 ∣ 2^a+1) :
    b ∉ ([12,56,68,384,644,222] : List ℕ) := by
  intro h
  have h5 : ¬5 ∣ a := by omega
  have h7 : ¬7 ∣ a := by omega
  have hb : b ∈ ([12,56,68,384,644] : List ℕ) ∨ b=222 := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, or_assoc] using h
  rcases hb with hsmall | rfl
  · obtain ⟨hgt, hr, hw⟩ := order_five_rows hsmall
    exact h5 (prime_dvd_exponent hq hgt (by decide) (by decide) hd hr hw)
  · obtain ⟨hgt, hr, hw⟩ := order_seven_row
    exact h7 (prime_dvd_exponent hq hgt (by decide) (by decide) hd hr hw)

theorem middle_dvd_41 {a : ℕ} (hp : (2*3^8-1).Prime) (hd : 2*3^8-1 ∣ 2^a+1) : 41 ∣ a := by
  apply prime_dvd_exponent hp (by decide) (by decide +kernel) (by decide) hd (by decide)
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv]
  reduce_mod_char
  decide

theorem middle_dvd_61 {a : ℕ} (hp : (2*3^20-1).Prime) (hd : 2*3^20-1 ∣ 2^a+1) : 61 ∣ a := by
  apply prime_dvd_exponent hp (by decide) (by decide +kernel) (by decide) hd (by decide)
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv]
  reduce_mod_char
  decide

end Erdos1052.SmoothSuccessor

/-
# Fermat compositeness test for the full exceptional-prime budget

For positive t with 2t at most 764, a prime of the form 2·9^t−1
must have t in an explicit list of ten possibilities. The certificates
use Fermat's little theorem to eliminate the other exponents.
-/

namespace Erdos1052.SmoothSuccessor

private theorem fails_fermat {q : ℕ} (h : (2 : ZMod q)^q ≠ 2) : ¬q.Prime := by
  intro hp
  let : Fact q.Prime := ⟨hp⟩
  exact h (ZMod.pow_card _)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
private theorem full_budget_check (j i : ℕ) (hj : j < 3) (hi : i < 128) :
    128*j+i=0 ∨ 128*j+i ∈ ([1,4,6,10,28,31,34,111,192,322] : List ℕ) ∨
      ¬ (2*((9^128)^j*9^i)-1).Prime := by
  interval_cases j <;> interval_cases i <;> first
    | exact Or.inl (by decide)
    | exact Or.inr (Or.inl (by decide))
    | right
      right
      apply fails_fermat
      simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub]
      reduce_mod_char
      all_goals decide

theorem exceptional_half_candidates {t : ℕ} (hpos : 0 < t) (hb : 2*t ≤ 764)
    (hp : (2*3^(2*t)-1).Prime) :
    t ∈ ([1,4,6,10,28,31,34,111,192,322] : List ℕ) := by
  have hj : t/128 < 3 := by omega
  have hi : t%128 < 128 := Nat.mod_lt _ (by decide)
  have he : 128*(t/128)+t%128=t := by omega
  have hs := full_budget_check (t/128) (t%128) hj hi
  rw [he, ← pow_mul, ← pow_add, he] at hs
  rcases hs with hz | hm | hc
  · omega
  · exact hm
  · exact (hc (by simpa only [pow_mul, show (3:ℕ)^2=9 by decide] using hp)).elim

end Erdos1052.SmoothSuccessor

/-
# Two more exceptional successor exponents contradict the fixed source at 41

When the exponent of 3 is 764, its unitary factor supplies 41, hence 41
supplies 7. The order obstructions at the putative exponents 8 and 20 force
other sources of those same simple primes.
-/

namespace Erdos1052.SmoothSuccessor

private theorem prime_8562191377 : Nat.Prime 8562191377 := by
  refine lucas_primality _ (5 : ZMod 8562191377) (by reduce_mod_char) (fun r hr hd => ?_)
  rw [show 8562191377-1 = [2^4, 3^1, 41^1, 4350707^1].prod by norm_num] at hd
  obtain ⟨x, hx, hxr⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow hxr)] <;>
    reduce_mod_char <;> decide

theorem exclude_eight_twenty {n b : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 764)
    (hmid : padicValNat 2 n % 8 = 4) (hq : (2*3^b-1).Prime)
    (hd : 2*3^b-1 ∣ 2 ^ padicValNat 2 n + 1) : b ≠ 8 ∧ b ≠ 20 := by
  have hn0 := hn.2.ne'
  have h3pf : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans
      ((hs 3).mpr rfl).2.2, hn0⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr₂ hr₃
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpositive := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h =>
      hr₃ ((hs r).mp ⟨hp, hr₂, (hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one
    hn h3pf (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 764 → c ∈ ({3} : Finset ℕ) :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow Nat.prime_three
  obtain ⟨S1, S2, S3, _, _, _, S7, S8⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK E
  have seed41 : 41 ∣ 1 + 3 ^ 764 := by decide +kernel
  have p41 := S7 41 (by norm_num1) (by decide) (by decide) seed41
  constructor
  · rintro rfl
    have hmul := middle_dvd_41 hq hd
    have seed := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul
      (d := 164) (m := padicValNat 2 n) (by omega)
    have p8562 := S2 8562191377 prime_8562191377 (by decide) (by decide)
      ((by decide +kernel : 8562191377 ∣ 2^164+1).trans seed)
    have p13 := S1 13 (by norm_num1) (by decide) (by decide) 8562191377 p8562 (by decide)
    exact (by decide : (13:ℕ) ≠ 41)
      (S3 7 (by norm_num1) (by decide) (by decide) 13 p13 41 p41 (by decide) (by decide))
  · rintro rfl
    have hmul := middle_dvd_61 hq hd
    have seed := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul
      (d := 244) (m := padicValNat 2 n) (by omega)
    have p977 := S2 977 (by norm_num1) (by decide) (by decide)
      ((by decide +kernel : 977 ∣ 2^244+1).trans seed)
    have p163 := S1 163 (by norm_num1) (by decide) (by decide) 977 p977 (by decide)
    exact S8 41 (by norm_num1) (by decide) (by decide) seed41 163 p163 (by decide)

end Erdos1052.SmoothSuccessor

/-
# The four remaining exceptions in the middle branch

The primality sieve leaves ten possible half-exponents. The order test and
the two residue exclusions in the parent eliminate six of them.
-/

namespace Erdos1052.SmoothSuccessor

theorem middle_half_candidates {a t : ℕ} (hmid : a % 8 = 4)
    (h20 : a % 40 ≠ 20) (h28 : a % 56 ≠ 28) (ht : 0 < t) (hb : 2*t ≤ 764)
    (hp : (2*3^(2*t)-1).Prime) (hd : 2*3^(2*t)-1 ∣ 2^a+1) :
    t ∈ ({1,4,10,31} : Finset ℕ) := by
  have h := exceptional_half_candidates ht hb hp
  have hn := middle_order_exclusions hmid h20 h28 hp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h hn
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The exceptional set consists of at most four explicit shapes. -/
theorem middle_exceptional_shapes {n : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 764)
    (hmid : padicValNat 2 n % 8 = 4)
    (h20 : padicValNat 2 n % 40 ≠ 20) (h28 : padicValNat 2 n % 56 ≠ 28)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∀ r : ℕ, r.Prime → r ∣ q+1 → r = 2 ∨ r = 3) :
    Q.card ≤ 4 ∧ ∀ q ∈ Q, ∃ t ∈ ({1,4,10,31} : Finset ℕ), q + 1 = 2*3^(2*t) := by
  obtain ⟨T,hc,ht,hrep,hbudget⟩ := exceptional_half_exponents_with_sources hn hs
    (by omega) (by omega) Q hQ
  rw [he] at hbudget
  have hsub : T ⊆ ({1,4,10,31} : Finset ℕ) := by
    intro t h
    obtain ⟨hpos, hq⟩ := ht t h
    obtain ⟨hp, hd, _⟩ := hQ _ hq
    have hsingle : t ≤ ∑ x ∈ T, x := Finset.single_le_sum (fun (x : ℕ) _ => Nat.zero_le x) h
    exact middle_half_candidates hmid h20 h28 hpos (by omega) hp hd
  constructor
  · rw [← hc]
    exact (Finset.card_le_card hsub).trans (by decide)
  · intro q hq
    obtain ⟨t, hT, heq⟩ := hrep q hq
    exact ⟨t, hsub hT, heq⟩

end Erdos1052.SmoothSuccessor

/- Only the direct-prime shapes 17 and 2·3^62−1 survive these exclusions. -/

namespace Erdos1052.SmoothSuccessor

theorem exceptional_middle_pair {n : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 764)
    (hmid : padicValNat 2 n % 8 = 4)
    (h20 : padicValNat 2 n % 40 ≠ 20) (h28 : padicValNat 2 n % 56 ≠ 28)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧
      ∀ r : ℕ, r.Prime → r ∣ q+1 → r = 2 ∨ r = 3) :
    Q ⊆ ({17, 2*3^62-1} : Finset ℕ) := by
  obtain ⟨_, hshapes⟩ := middle_exceptional_shapes hn hs he hmid h20 h28 Q hQ
  intro q hmem
  obtain ⟨t, ht, hshape⟩ := hshapes q hmem
  have heq : q = 2*3^(2*t)-1 := by omega
  obtain ⟨hp, hd, _⟩ := hQ q hmem
  rw [heq] at hp hd
  obtain ⟨h8,h20'⟩ := exclude_eight_twenty hn hs he hmid hp hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
  rcases ht with rfl | rfl | rfl | rfl
  · exact Or.inl (by simpa using heq)
  · exact (h8 rfl).elim
  · exact (h20' rfl).elim
  · exact Or.inr heq

end Erdos1052.SmoothSuccessor

/-
# The exceptional exponent 62 would repeat the simple prime 17

Divisibility of the seed by 2·3^62−1 forces 6883 to divide a.
At a = 4 modulo 8 this forces both 17 and 4547405377 into the seed.
The latter prime supplies a second factor of 17. The disjointness of
these two sources is clause four of the balance facts in reduction 915.
-/

namespace Erdos1052.SmoothSuccessor

private theorem prime_4547405377 : Nat.Prime 4547405377 := by
  refine lucas_primality _ (5 : ZMod 4547405377) (by reduce_mod_char) (fun r hr hd => ?_)
  rw [show 4547405377-1 = [2^6,3^2,31^1,37^1,6883^1].prod by norm_num] at hd
  obtain ⟨x,hx,hxr⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hr (by norm_num1)).mp (hr.dvd_of_dvd_pow hxr)] <;>
    reduce_mod_char <;> decide

private theorem seed_of_residue {a d p : ℕ} (hres : a % (2*d) = d) (hd : p ∣ 2^d + 1) :
    p ∣ 2^a+1 := by
  have h := Nat.mod_add_div a (2*d)
  rw [hres] at h
  have ha : a = d*(2*(a/(2*d))+1) := h.symm.trans (by ring)
  have hod : Odd (2*(a/(2*d))+1) := ⟨_,rfl⟩
  exact hd.trans (by simpa only [one_pow, ← pow_mul, ← ha] using
    hod.nat_add_dvd_pow_add_pow (2^d) 1)

private theorem seed_divisor_of_zmod {a p : ℕ} (h : (2 : ZMod p)^a+1=0) : p ∣ 2^a+1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

private theorem residue_from_6883 {a : ℕ} (hmid : a%8=4) (h6883 : 6883 ∣ a) :
    a % (2*27532) = 27532 := by
  obtain ⟨t,ht⟩ := h6883
  rw [ht, Nat.mul_mod, show 6883%8 = 3 by decide] at hmid
  have ht4 := Nat.mod_add_div t 8
  have htform : t = 8*(t/8)+4 := by omega
  have haform : a = (2*27532)*(t/8)+27532 := by
    calc
      a = 6883*(8*(t/8)+4) := ht.trans (congrArg (fun x => 6883*x) htform)
      _ = _ := by ring
  rw [haform, Nat.add_mod]
  simp

theorem exclude_sixtytwo {n a : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (ha : a = padicValNat 2 n)
    (hmid : a%8=4) (hq : (2*3^62-1).Prime) (hseed : 2*3^62-1 ∣ 2^a+1) : False := by
  have h6883 : 6883 ∣ a := by
    apply prime_dvd_exponent hq (by decide) (by norm_num1) (by decide) hseed (by decide)
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char
    decide
  have hres := residue_from_6883 hmid h6883
  have hd : 4547405377 ∣ 2^27532+1 := seed_divisor_of_zmod (by reduce_mod_char)
  have hd17 : 17 ∣ 2^a+1 := seed_of_residue (d := 4) hmid (by decide)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hs 3).mpr rfl).2.2, hn.2.ne'⟩
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hlo := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have hhi : ¬ 2 ≤ n.factorization r := fun h =>
      hr3 ((hs r).mp ⟨hpr, hr2, (hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hhi)) hlo
  obtain ⟨hP,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h3
    (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two, ← ha] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^n.factorization 3 → c ∈ ({3} : Finset ℕ) :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow Nat.prime_three
  obtain ⟨_,root,_,disjoint,_,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK E
  have hmember := root 4547405377 prime_4547405377 (by decide) (by decide)
    (seed_of_residue hres hd)
  exact disjoint 17 (by norm_num1) (by decide) (by decide) hd17 4547405377 hmember (by decide)

end Erdos1052.SmoothSuccessor

/-
# The unique direct prime with a successor supported on 2 and 3

Under the exponent-764 middle-case assumptions, 17 is exactly the prime q
dividing 2^a+1 for which every prime divisor of q+1 belongs to {2,3}.
-/

namespace Erdos1052.SmoothSuccessor

theorem middle_exceptional_iff {n : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 764)
    (hmid : padicValNat 2 n % 8 = 4)
    (h20 : padicValNat 2 n % 40 ≠ 20) (h28 : padicValNat 2 n % 56 ≠ 28) (q : ℕ) :
    (q.Prime ∧ q ∣ 2^padicValNat 2 n+1 ∧
      ∀ r : ℕ, r.Prime → r ∣ q+1 → r=2 ∨ r=3) ↔ q=17 := by
  constructor
  · intro hq
    have hQ := exceptional_middle_pair hn hs he hmid h20 h28 ({q} : Finset ℕ)
      (by intro z hz; rwa [Finset.mem_singleton.mp hz])
    have hm := hQ (Finset.mem_singleton_self q)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact h
    · exact (exclude_sixtytwo hn hs rfl hmid (h ▸ hq.1) (h ▸ hq.2.1)).elim
  · rintro rfl
    refine ⟨by norm_num1, ?_, ?_⟩
    · exact (show 17 ∣ 2^4+1 by decide).trans
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul
          (d := 4) hmid)
    · intro r hr hd
      rw [show 17+1=2*3^2 by decide] at hd
      exact (hr.dvd_mul.mp hd).imp ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp)
        (fun h => (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h))

end Erdos1052.SmoothSuccessor
