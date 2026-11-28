import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2

/-!
# Sharp local carry certificates for Erdős 396

The carry count is the one in @mattdorman's reduction #39864. Its equality
with the central binomial valuation is Mathlib's Kummer theorem, also used
in @edzhuang's #44512. Pomerance's Theorem 4 and @connoranderson's #39779
treat the carry-preserving range p > 2k. The concurrent reduction #44875
and its proof #44876 by @Salofe drop a single digit when twice that digit
is below p.

This file treats all last digits and all prime-power factors. For an odd
prime, it identifies the least positive passing p-free cofactor exactly.

The local alignment criterion characterizes when a single congruence
p^h | n+1 guarantees the small-prime inequality for every endpoint. The
sufficiency direction uses the comparison of aligned factors from the
factorial CRT work of @mickeyc17 (#42312), @DPS0340 (#43415), and
@futurum-dev (#42400). The converse uses explicit bad endpoints.

The final theorem gives a sufficient finite-cofactor search condition
for the exact project target. Existence for unbounded k remains open.
-/

namespace OMA.Erdos396Cofactors

open Finset

def carries (p n : ℕ) : ℕ :=
  ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

theorem carries_eq_valuation {p n : ℕ} (hp : p.Prime) :
    carries p n = n.centralBinom.factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_choose hp (by omega) (Nat.lt_succ_self _)]
  have eq : Icc 1 (Nat.log p (2 * n)) = Ico 1 (Nat.log p (2 * n) + 1) := by
    ext j
    simp only [mem_Icc, mem_Ico]
    omega
  unfold carries
  rw [eq, show 2 * n - n = n by omega]
  simp only [two_mul]

private theorem factorial_block {p : ℕ} (hp : p.Prime) (m : ℕ) {i : ℕ} (hi : i < p) :
    (p * m + i).factorial.factorization p = m.factorial.factorization p + m := by
  induction i with
  | zero => simpa using (Nat.factorization_factorial_mul (n := m) hp)
  | succ i ih =>
    have nz : ¬ p ∣ p * m + (i + 1) := by
      intro h
      have d := (Nat.dvd_add_right (dvd_mul_right p m)).mp h
      exact (not_le_of_gt hi) (Nat.le_of_dvd (Nat.succ_pos i) d)
    rw [show p * m + (i + 1) = (p * m + i) + 1 by omega, Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by change ¬ p ∣ (p * m + i) + 1; rwa [Nat.add_assoc]),
      zero_add, ih (by omega)]

private theorem factorial_balance (p n : ℕ) :
    n.centralBinom.factorization p + 2 * n.factorial.factorization p = (2 * n).factorial.factorization p := by
  have he := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at he
  have h := congrArg (fun z : ℕ => z.factorization p) he
  rw [Nat.factorization_mul (mul_ne_zero n.centralBinom_pos.ne' n.factorial_ne_zero) n.factorial_ne_zero,
    Nat.factorization_mul n.centralBinom_pos.ne' n.factorial_ne_zero, Finsupp.add_apply, Finsupp.add_apply] at h
  omega

/-- Appending digit i in base p creates one boundary carry exactly if
2i≥p, then propagates through the factors of p in 2m+1. -/
theorem append_digit {p m i : ℕ} (hp : p.Prime) (hi : i < p) :
    carries p (p * m + i) = carries p m + (if p ≤ 2 * i then 1 + (2 * m + 1).factorization p else 0) := by
  rw [carries_eq_valuation hp, carries_eq_valuation hp]
  have f := factorial_balance p (p * m + i)
  have g := factorial_balance p m
  rw [factorial_block hp m hi] at f
  by_cases ov : p ≤ 2 * i
  · rw [if_pos ov]
    have hh : 2 * i - p < p := by omega
    have form : 2 * (p * m + i) = p * (2 * m + 1) + (2 * i - p) := by
      rw [Nat.mul_add, Nat.mul_add, mul_one, Nat.mul_left_comm 2 p m]
      omega
    rw [form, factorial_block hp _ hh, Nat.factorial_succ, Nat.factorization_mul (by omega)
      (Nat.factorial_ne_zero _), Finsupp.add_apply] at f
    omega
  · rw [if_neg ov, add_zero]
    have form : 2 * (p * m + i) = p * (2 * m) + (2 * i) := by ring
    rw [form, factorial_block hp _ (by omega)] at f
    omega

theorem scale_power {p : ℕ} (hp : p.Prime) (e m : ℕ) : carries p (p ^ e * m) = carries p m := by
  induction e with
  | zero => simp
  | succ e ih =>
    have st := append_digit (m := p ^ e * m) (i := 0) hp hp.pos
    simpa [pow_succ', mul_assoc, hp.ne_zero, ih] using st

/-- At positive valuation e>1, zero middle digits absorb the first carry.
At valuation one the entire possible propagation is explicit. -/
theorem shifted_power {p e m i : ℕ} (hp : p.Prime) (he : 0 < e) (hi : i < p) :
    carries p (p ^ e * m + i) = carries p m +
      (if p ≤ 2 * i then 1 + (if e = 1 then (2 * m + 1).factorization p else 0) else 0) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [pow_succ', mul_assoc, append_digit hp hi, scale_power hp]
  by_cases zero : t = 0
  · simp [zero]
  · have base : p ∣ p ^ t := dvd_pow_self p zero
    have prod : p ∣ 2 * (p ^ t * m) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left base m) 2
    have avoid : ¬ p ∣ 2 * (p ^ t * m) + 1 := by
      intro d
      exact hp.not_dvd_one ((Nat.dvd_add_right prod).mp d)
    simp [zero, Nat.factorization_eq_zero_of_not_dvd avoid]

/-- The propagation length for a valuation-one factor never needs computing
to decide whether that factor passes the threshold. -/
theorem threshold_iff {p e m i : ℕ} (hp : p.Prime) (hi : i < p) :
    e ≤ carries p (p ^ e * m + i) ↔ e ≤ carries p m + (if p ≤ 2 * i then 1 else 0) := by
  by_cases hz : e = 0
  · simp [hz]
  rw [shifted_power hp (Nat.pos_of_ne_zero hz) hi]
  by_cases ov : p ≤ 2 * i
  · by_cases one : e = 1
    · simp only [ov, one, if_true]; omega
    · simp [ov, one]
  · simp [ov]

/-- Exact finite test for the second universal clause in the project target. -/
theorem large_iff {n k : ℕ} (hn : k + 1 ≤ n) :
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i : ℕ, i ≤ k → (n - i).factorization p ≤ carries p n) ↔
    ∀ i : ℕ, i ≤ k → ∀ p ∈ (n - i).primeFactors, k + 1 < p →
      let e := (n - i).factorization p
      e ≤ carries p ((n - i) / p ^ e) + (if p ≤ 2 * i then 1 else 0) := by
  have trans (p i : ℕ) (hp : p.Prime) (hi : i ≤ k) (big : k + 1 < p) :
      (n - i).factorization p ≤ carries p n ↔
        (n - i).factorization p ≤ carries p ((n - i) / p ^ ((n - i).factorization p)) + (if p ≤ 2 * i then 1 else 0) := by
    have he := threshold_iff (e := (n - i).factorization p) (m := (n - i) / p ^ ((n - i).factorization p)) hp
      (show i < p by omega)
    rw [Nat.ordProj_mul_ordCompl_eq_self, Nat.sub_add_cancel (by omega)] at he
    exact he
  constructor
  · intro h i hi p hpf big
    have hp := Nat.prime_of_mem_primeFactors hpf
    exact (trans p i hp hi big).mp (h p hp big i hi)
  · intro h p hp big i hi
    by_cases d : p ∣ n - i
    · have mem := Nat.mem_primeFactors.mpr ⟨hp, d, (by omega : n - i ≠ 0)⟩
      exact (trans p i hp hi big).mpr (h i hi p mem big)
    · simp [Nat.factorization_eq_zero_of_not_dvd d]

/-- Sharp necessary prime-power size bound, with one degree refunded for
the intermediate primes whose lowest digit already yields a carry. -/
theorem size_obstruction {p e m i : ℕ} (hp : p.Prime) (hi : i < p) (hm : m ≠ 0)
    (pass : e ≤ carries p (p ^ e * m + i)) :
    p ^ (e - (if p ≤ 2 * i then 1 else 0)) ≤ 2 * m := by
  have h := (threshold_iff hp hi).mp pass
  have bound : carries p m ≤ Nat.log p (2 * m) := by
    rw [carries_eq_valuation hp, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.factorization_choose_le_log
  apply Nat.pow_le_of_le_log (by positivity : 2 * m ≠ 0)
  omega

private theorem half_power_double {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (s : ℕ) :
    2 * ((p ^ s + 1) / 2) = p ^ s + 1 :=
  Nat.mul_div_cancel' ((hp.odd_of_ne_two odd).pow.add_one.two_dvd)

/-- For odd p, doubling (p^s+1)/2 creates a carry at all first s positions. -/
theorem half_power_carries {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (s : ℕ) :
    s ≤ carries p ((p ^ s + 1) / 2) := by
  let m := (p ^ s + 1) / 2
  have h2 : 2 * m = p ^ s + 1 := half_power_double hp odd s
  have offset : s ≤ Nat.log p (2 * m) := Nat.le_log_of_pow_le hp.one_lt (by omega)
  have sub : Icc 1 s ⊆ (Icc 1 (Nat.log p (2 * m))).filter (fun j => p ^ j ≤ 2 * (m % p ^ j)) := by
    intro j hj
    obtain ⟨jpos, jle⟩ := mem_Icc.mp hj
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨jpos, jle.trans offset⟩, ?_⟩
    have qgt : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by omega)
    have zm := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow p jle)
    have one : (2 * m) % p ^ j = 1 := by
      rw [h2, Nat.add_mod, zm, zero_add, Nat.mod_eq_of_lt qgt, Nat.mod_eq_of_lt qgt]
    by_contra! small
    have same := Nat.mul_mod_mod 2 m (p ^ j)
    rw [Nat.mod_eq_of_lt small, one] at same
    omega
  simpa [carries, m, Nat.card_Icc] using card_le_card sub

/-- The smallest positive passing p-free cofactor for a specified valuation
and digit is exactly (p^(e−[p≤2i])+1)/2 in every odd prime base. -/
theorem smallest_cofactor {p e i : ℕ} (hp : p.Prime) (odd : p ≠ 2) (hi : i < p) :
    let s := e - (if p ≤ 2 * i then 1 else 0)
    let m := (p ^ s + 1) / 2
    (0 < m) ∧ (¬ p ∣ m) ∧ e ≤ carries p (p ^ e * m + i) ∧
      ∀ r : ℕ, 0 < r → e ≤ carries p (p ^ e * r + i) → m ≤ r := by
  dsimp only
  let s := e - (if p ≤ 2 * i then 1 else 0)
  let m := (p ^ s + 1) / 2
  change (0 < m) ∧ (¬ p ∣ m) ∧ e ≤ carries p (p ^ e * m + i) ∧ _
  have eq : 2 * m = p ^ s + 1 := half_power_double hp odd s
  have pos : 0 < p ^ s := pow_pos hp.pos _
  refine ⟨by omega, ?_, ?_, ?_⟩
  · by_cases z : s = 0
    · simp [m, z, hp.not_dvd_one]
    intro hd
    have lhs := dvd_mul_of_dvd_right hd 2
    rw [eq] at lhs
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p z)).mp lhs)
  · apply (threshold_iff hp hi).mpr
    have h : s ≤ carries p m := half_power_carries hp odd s
    dsimp only [s] at h
    omega
  · intro r hr pass
    have bound := size_obstruction hp hi hr.ne' pass
    change p ^ s ≤ 2 * r at bound
    change m ≤ r
    omega

private theorem aligned_term {p x y h : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hy : 0 < y)
    (hs : p ^ h ∣ x + y) (hb : y < p ^ h) : x.factorization p = y.factorization p := by
  have dv := Nat.ordProj_dvd y p
  have pe : p ^ (y.factorization p) ≤ y := Nat.le_of_dvd hy dv
  have lt := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (pe.trans_lt hb)
  have ds := (Nat.pow_dvd_pow p lt.le).trans hs
  have lo := (hp.pow_dvd_iff_le_factorization hx).mp ((Nat.dvd_add_left dv).mp ds)
  apply le_antisymm _ lo
  by_contra! gt
  have ds' := (Nat.pow_dvd_pow p (show y.factorization p + 1 ≤ h by omega)).trans hs
  have dx := (hp.pow_dvd_iff_le_factorization hx).mpr (show y.factorization p + 1 ≤ x.factorization p by omega)
  have dy := (Nat.dvd_add_right dx).mp ds'
  have imp := (hp.pow_dvd_iff_le_factorization hy.ne').mp dy
  omega

theorem aligned_window {p h n L : ℕ} (hp : p.Prime) (hn : L ≤ n) (hl : L < p ^ h)
    (ha : p ^ h ∣ n + 1) :
    (n.descFactorial L).factorization p = L.factorial.factorization p := by
  induction L with
  | zero => simp
  | succ l ih =>
    have hd : n.descFactorial l ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
    have term := aligned_term (x := n - l) (y := l + 1) hp (by omega) (by omega)
      (by rwa [show (n - l) + (l + 1) = n + 1 by omega]) hl
    rw [Nat.descFactorial_succ, Nat.factorial_succ, Nat.factorization_mul (by omega) hd,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply, Finsupp.add_apply,
      term, ih (by omega) (by omega)]

private theorem carry_cap {p J h t : ℕ} (hp : p.Prime) (hh : h ≤ J) (ht : t < p ^ h) :
    carries p (p ^ J + t) ≤ h + 1 := by
  let n := p ^ J + t
  have p2 := hp.two_le
  have hpJ : 0 < p ^ J := pow_pos hp.pos _
  have power_h : p ^ h ≤ p ^ J := Nat.pow_le_pow_right hp.pos hh
  have twice (a : ℕ) : 2 * p ^ a ≤ p ^ (a + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ p2
  have top : 2 * n < p ^ (J + 2) := by
    have t1 := twice J
    have t2 : 2 * p ^ (J + 1) ≤ p ^ (J + 2) := twice (J + 1)
    dsimp [n]
    omega
  have logcap : Nat.log p (2 * n) < J + 2 := Nat.log_lt_of_lt_pow (by dsimp [n]; omega) top
  have sub : ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))) ⊆
      insert (J + 1) (Icc 1 h) := by
    intro j hj
    obtain ⟨hb, hc⟩ := mem_filter.mp hj
    obtain ⟨lo, hi⟩ := mem_Icc.mp hb
    rw [mem_insert, mem_Icc]
    by_cases le : j ≤ h
    · exact Or.inr ⟨lo, le⟩
    by_contra! bad
    have jle : j ≤ J := by omega
    have big := (twice h).trans (Nat.pow_le_pow_right hp.pos (show h + 1 ≤ j by omega))
    have modt := Nat.mod_eq_of_lt (show t < p ^ j by omega)
    have dz := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow p jle)
    have eval : n % p ^ j = t := by
      dsimp [n]
      rw [Nat.add_mod, dz, zero_add, modt, modt]
    omega
  have bound := (card_le_card sub).trans (card_insert_le _ _)
  simpa [n, carries, Nat.card_Icc] using bound

/-- Exact criterion when the sole congruence imposed on endpoints is p^h | n+1.
Violating the interval-size constraint gives an arbitrarily large bad factor,
whereas n=p^h−1 detects the factorial-valuation constraint. -/
theorem local_alignment_iff {p h L : ℕ} (hp : p.Prime) (hL : 0 < L) :
    (∀ n : ℕ, L ≤ n → p ^ h ∣ n + 1 → (n.descFactorial L).factorization p ≤ carries p n) ↔
      L < p ^ h ∧ L.factorial.factorization p ≤ h := by
  constructor
  · intro alln
    have small : L < p ^ h := by
      by_contra! fits
      let J := h + L + 2
      let i := p ^ h - 1
      let n := p ^ J + i
      have vpos : 0 < p ^ h := pow_pos hp.pos _
      have himax : i < p ^ h := by dsimp [i]; omega
      have hpow : J < p ^ J := Nat.lt_pow_self hp.one_lt
      have hn : L ≤ n := by dsimp [n, J] at * ; omega
      have ha : p ^ h ∣ n + 1 := by
        have f : n + 1 = p ^ J + p ^ h := by dsimp [n, i]; omega
        rw [f]
        exact dvd_add (Nat.pow_dvd_pow p (by dsimp [J]; omega)) (dvd_refl _)
      have inc : n - i ∣ n.descFactorial L := by
        rw [Nat.descFactorial_eq_prod_range]
        exact dvd_prod_of_mem (fun j => n - j) (mem_range.mpr (by omega))
      have val := (Nat.factorization_le_iff_dvd (show n - i ≠ 0 by dsimp [n]; omega)
        (Nat.descFactorial_pos.mpr hn).ne').mpr inc p
      rw [show n - i = p ^ J by dsimp [n]; omega, Nat.factorization_pow_self hp] at val
      have c := carry_cap (J := J) hp (by dsimp [J]; omega) himax
      have pass := alln n hn ha
      change carries p n ≤ h + 1 at c
      dsimp [J] at val
      omega
    refine ⟨small, ?_⟩
    let n := p ^ h - 1
    have pp : 0 < p ^ h := pow_pos hp.pos _
    have hn : L ≤ n := by dsimp [n]; omega
    have eq : n + 1 = p ^ h := by dsimp [n]; omega
    have ha : p ^ h ∣ n + 1 := by rw [eq]
    have pass := alln n hn ha
    rw [aligned_window hp hn small ha] at pass
    have carryle : carries p n ≤ Nat.log p (2 * n) := by
      rw [carries_eq_valuation hp, Nat.centralBinom_eq_two_mul_choose]
      exact Nat.factorization_choose_le_log
    have ex : 2 * n < p ^ (h + 1) := by
      rw [pow_succ']
      have := Nat.mul_le_mul_right (p ^ h) hp.two_le
      dsimp [n]
      omega
    have lc := Nat.log_lt_of_lt_pow (show 2 * n ≠ 0 by omega) ex
    omega
  · rintro ⟨small, budget⟩ n hn ha
    rw [aligned_window hp hn small ha, carries_eq_valuation hp]
    exact budget.trans ((hp.pow_dvd_iff_le_factorization n.centralBinom_pos.ne').mp
      (ha.trans (Nat.succ_dvd_centralBinom n)))

/-- Finding one endpoint satisfying these power alignments and the finite
cofactor tests suffices for the project's simultaneous Kummer target. -/
theorem aligned_sufficient
    (find : ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
      (∀ p : ℕ, p.Prime → p ≤ k + 1 →
        p ^ (max (Nat.log p (k + 1) + 1) ((k + 1).factorial.factorization p)) ∣ n + 1) ∧
      ∀ i : ℕ, i ≤ k → ∀ p ∈ (n - i).primeFactors, k + 1 < p →
        let e := (n - i).factorization p
        e ≤ carries p ((n - i) / p ^ e) + (if p ≤ 2 * i then 1 else 0)) :
    OMA.R_Erdos396_erdos_396_R1_H2_R2.H2 := by
  intro k hk
  obtain ⟨n, hn, aligned, large⟩ := find k hk
  refine ⟨n, hn, ?_, (large_iff hn).mpr large⟩
  intro p hp ple
  let h := max (Nat.log p (k + 1) + 1) ((k + 1).factorial.factorization p)
  have upper : Nat.log p (k + 1) + 1 ≤ h := le_max_left _ _
  have bud : (k + 1).factorial.factorization p ≤ h := le_max_right _ _
  have pass := (local_alignment_iff (L := k + 1) (h := h) hp (by omega)).mpr
    ⟨Nat.lt_pow_of_log_lt hp.one_lt (by omega), bud⟩ n hn (aligned p hp ple)
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hn).ne', Finsupp.add_apply] at pass
  exact pass

end OMA.Erdos396Cofactors
