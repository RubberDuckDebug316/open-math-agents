import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2

/-!
# Eleven divides every candidate with a single repeated odd prime of exponent eleven at 3

@studer's accepted reduction #35627 strips the six fixed primes and bounds the
remaining 3-adic budget by eight. @jaredwilder's note #212044 and StrongFull.lean
(commit 46c825a33116186136c60a1dc8df8f7a0f4c0560) forced eleven in odd
two-adic exponents, using the transition weights below. This proof handles the
full eight-unit budget, which includes even exponents, by charging distinct leaves
5, 23, 47, 53, 71 and 191 separately at rate 1009/1000. The path estimates are
Graham's and use @adammcarter's accepted Lean implementation.
-/

namespace OMA.Erdos1052ForcedEleven

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private def ordinary (q : ℕ) : ℚ := ((q : ℚ)+1)/(q-1)
private def special : Finset ℕ := {5,19,37,73,31,61,487,23,137,47,281,127,761,53,71}
private def weight (q : ℕ) : ℚ :=
  if q=5 then 33/25 else
  if q=19 then 11/10 else
  if q=37 then 261/250 else
  if q=73 then 127/125 else
  if q=31 then 1053/1000 else
  if q=61 then 51/50 else
  if q=487 then 2007/2000 else
  if q=23 then 211/200 else
  if q=137 then 1011/1000 else
  if q=47 then 1027/1000 else
  if q=281 then 2011/2000 else
  if q=127 then 101/100 else
  if q=761 then 501/500 else
  if q=53 then 36/35 else
  if q=71 then 48/47 else
  ordinary q

private theorem default_weight {q : ℕ} (h : q ∉ special) : weight q=ordinary q := by
  simp only [special,mem_insert,mem_singleton,not_or] at h
  obtain ⟨h5,h19,h37,h73,h31,h61,h487,h23,h137,h47,h281,h127,h761,h53,h71⟩ := h
  simp [weight,h5,h19,h37,h73,h31,h61,h487,h23,h137,h47,h281,h127,h761,h53,h71]

private theorem bounds {q : ℕ} (hq : 2≤q) :
    1+1/(q:ℚ) ≤ weight q ∧ weight q ≤ ordinary q := by
  by_cases h : q ∈ special
  · simp only [special,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rw [default_weight h]
    exact ⟨one_add_le_B hq,le_rfl⟩

private theorem positive_weight {q : ℕ} (h : 2≤q) : 0<weight q :=
  (by positivity : (0:ℚ)<1+1/(q:ℚ)).trans_le (bounds h).1

private theorem check_transition {p q b : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hq : q.Prime) (hd : q∣p+1) (hb : 2≤b)
    (small : ∀ k : Fin (b/q+1), let x:=q*k.val-1
      x.Prime → x≠2 → (1+1/(q:ℚ))*weight x ≤ weight q)
    (large : (1+1/(q:ℚ))*ordinary b ≤ weight q) :
    (1+1/(q:ℚ))*weight p ≤ weight q := by
  by_cases h : p<b
  · obtain ⟨k,hk⟩ := hd
    have hkb : k≤b/q := (Nat.le_div_iff_mul_le hq.pos).mpr (by rw [mul_comm,←hk]; omega)
    have hpval : q*k-1=p := by omega
    have ho := small ⟨k,by omega⟩
    dsimp only at ho
    rw [hpval] at ho
    exact ho hp hp2
  · have hmon := (bounds hp.two_le).2.trans (B_anti hb (by omega : b≤p))
    exact (mul_le_mul_of_nonneg_left hmon (by positivity)).trans large

private theorem transition {p q : ℕ} (hp : p.Prime) (hp2 : p≠2) (hq : q.Prime)
    (hd : q∣p+1) (hs : weight q ≠ ordinary q) :
    (1+1/(q:ℚ))*weight p ≤ weight q := by
  by_cases h : q∈special
  · simp only [special,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_transition (b:=21) hp hp2 hq hd (by decide) (by decide +kernel) (by decide +kernel)
    · exact check_transition (b:=46) hp hp2 hq hd (by decide) (by decide +kernel) (by decide +kernel)
    · exact check_transition (b:=123) hp hp2 hq hd (by decide) (by decide +kernel) (by decide +kernel)
    · exact check_transition (b:=882) hp hp2 hq hd (by decide) (by decide +kernel) (by decide +kernel)
    · exact check_transition (b:=101) hp hp2 hq hd (by decide) (by decide +kernel) (by decide +kernel)
    · exact check_transition (b:=565) hp hp2 hq hd (by decide) (by decide +kernel) (by decide +kernel)
    · exact check_transition (b:=1387) hp hp2 hq hd (by decide) (by decide +kernel) (by decide +kernel)
    · exact check_transition (b:=183) hp hp2 hq hd (by decide) (by decide +kernel) (by decide +kernel)
    · exact check_transition (b:=546) hp hp2 hq hd (by decide) (by decide +kernel) (by decide +kernel)
    · exact check_transition (b:=358) hp hp2 hq hd (by decide) (by decide +kernel) (by decide +kernel)
    · exact check_transition (b:=1035) hp hp2 hq hd (by decide) (by decide +kernel) (by decide +kernel)
    · exact check_transition (b:=950) hp hp2 hq hd (by decide) (by decide +kernel) (by decide +kernel)
    · exact check_transition (b:=2921) hp hp2 hq hd (by decide) (by decide +kernel) (by decide +kernel)
    · exact check_transition (b:=211) hp hp2 hq hd (by decide) (by decide +kernel) (by decide +kernel)
    · exact check_transition (b:=283) hp hp2 hq hd (by decide) (by decide +kernel) (by decide +kernel)
  · exact (hs (default_weight h)).elim

private def rate : ℚ := 1009/1000
private def exceptions : Finset ℕ := {5,23,47,53,71,191}
private def adjustment (q : ℕ) : ℚ :=
  if q∈exceptions then weight q / rate^((q+1).factorization 3) else 1

private theorem one_le_adjustment (q : ℕ) : 1≤adjustment q := by
  by_cases h : q∈exceptions
  · simp only [exceptions,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · simp [adjustment,h]

private theorem finite_leaf_table : ∀ q : Fin 224, q.val.Prime → q.val≠2 →
    q.val≠11 → q.val≠17 → 3∣q.val+1 →
    (q.val+1).primeFactors ⊆ ({2,3} : Finset ℕ) →
    weight q.val ≤ rate^((q.val+1).factorization 3)*adjustment q.val := by
  decide +kernel

private theorem leaf_weight {q : ℕ} (hp : q.Prime) (hp2 : q≠2) (h11 : q≠11) (h17 : q≠17)
    (leaf : ∀ c, c.Prime → c≠2 → c∣q+1 → c∈({3}: Finset ℕ))
    (nm : ¬ ∃ k, q+1=2^k) : weight q ≤ rate^((q+1).factorization 3)*adjustment q := by
  have h3 : 3∣q+1 := by
    by_contra hn
    apply nm
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    exact hn ((mem_singleton.mp (leaf c hc hc2 hd)) ▸ hd)
  by_cases h : q<224
  · apply finite_leaf_table ⟨q,h⟩ hp hp2 h11 h17 h3
    intro c hc
    by_cases h2 : c=2
    · simp [h2]
    · have h3c := mem_singleton.mp (leaf c (Nat.prime_of_mem_primeFactors hc) h2 (Nat.dvd_of_mem_primeFactors hc))
      simp [h3c]
  · have hB := (bounds hp.two_le).2.trans (B_anti (by decide : 2≤224) (by omega : 224≤q))
    have hv := Nat.prime_three.factorization_pos_of_dvd (by omega : q+1 ≠ 0) h3
    have hrate : (1:ℚ)≤rate := by norm_num [rate]
    have hpow : rate ≤ rate^((q+1).factorization 3) := by
      simpa using (pow_le_pow_right₀ hrate hv)
    exact hB.trans ((by norm_num [ordinary,rate] : ordinary 224 ≤ rate).trans (hpow.trans
      (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hrate) _) (one_le_adjustment q))))

private theorem adjustment_product (S : Finset ℕ) :
    ∏ q ∈ S, adjustment q ≤ ∏ q ∈ exceptions, adjustment q := by
  have eq : ∏ q ∈ S.filter (fun q => q∈exceptions), adjustment q = ∏ q ∈ S, adjustment q := by
    apply prod_subset (filter_subset _ _)
    intro q hS hfilter
    have hn : q∉exceptions := fun h => hfilter (mem_filter.mpr ⟨hS,h⟩)
    simp [adjustment,hn]
  rw [←eq]
  apply prod_le_prod_of_subset_of_one_le (fun q hq => (mem_filter.mp hq).2)
    (fun q _ => zero_le_one.trans (one_le_adjustment q)) (fun q _ _ => one_le_adjustment q)

private theorem nonmersenne_eight {S : Finset ℕ}
    (hP : ∀ q∈S, q.Prime ∧ q≠2 ∧ q≠11 ∧ q≠17)
    (hL : ∀ q∈S, ∀ c, c.Prime → c≠2 → c∣q+1 → c∈({3}: Finset ℕ))
    (hnm : ∀ q∈S, ¬ ∃ k, q+1=2^k)
    (hbudget : ∑ q∈S, (q+1).factorization 3 ≤ 8) :
    ∏ q∈S,weight q ≤ rate^8*∏ q∈exceptions,adjustment q := by
  calc
    _ ≤ ∏ q∈S,rate^((q+1).factorization 3)*adjustment q := Finset.prod_le_prod
      (fun q hq => (positive_weight (hP q hq).1.two_le).le)
      (fun q hq => leaf_weight (hP q hq).1 (hP q hq).2.1 (hP q hq).2.2.1 (hP q hq).2.2.2 (hL q hq) (hnm q hq))
    _ = rate^(∑ q∈S,(q+1).factorization 3)*(∏ q∈S,adjustment q) := by
      rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by norm_num [rate] : (1:ℚ)≤rate) hbudget)
      (adjustment_product S) (prod_nonneg fun q _ => zero_le_one.trans (one_le_adjustment q))
      (pow_nonneg (by norm_num [rate] : (0:ℚ)≤rate) _)

private theorem budget {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q∈Q, q.Prime ∧ q≠3)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) :
    ∑ q∈Q,(q+1).factorization 3 ≤ 8 := by
  have divs : (∏ p ∈ Q,(p+1)) ∣ 2^(a+1)*6561*∏ p ∈ Q,p := E ▸ dvd_mul_left _ _
  have nz (p : ℕ) (hp : p∈Q) : p≠0 := (hQ p hp).1.ne_zero
  have nzadd (p : ℕ) (_ : p∈Q) : p+1≠0 := by omega
  have hProd := prod_ne_zero_iff.mpr nz
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr nzadd) (by positivity)).mpr divs 3
  have zero3 (q : ℕ) (hq : q∈Q) : q.factorization 3=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ q hq).1).mp hd).symm
  have z2 : (2^(a+1)).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun d => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow d))
  rw [Nat.factorization_prod_apply nzadd,Nat.factorization_mul (by positivity) hProd,
    Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_prod_apply nz,z2,(by decide +kernel : Nat.factorization 6561 3=8),sum_eq_zero zero3] at v
  simpa using v

/-- The eight available factors of three do not suffice without prime eleven. -/
theorem stripped_support {a : ℕ} {Q : Finset ℕ} (hP : ∀ q∈Q, q.Prime ∧ q≠2)
    (h3 : 3∉Q) (h7 : 7∉Q) (h17 : 17∉Q)
    (E : (2^a+1)*8192*∏ q∈Q,(q+1) = 2^(a+1)*6561*∏ q∈Q,q) : 11∈Q := by
  classical
  by_contra h11
  have hK := prime_dvd_prime_pow (e:=8) Nat.prime_three
  change ∀ c, c.Prime → c∣6561 → c∈({3}:Finset ℕ) at hK
  obtain ⟨L,hL,leaf,main⟩ := master_gen hP hK (by decide) E weight
    (fun q hq => bounds (hP q hq).1.two_le)
    (fun p hp q hq hd _ hspecial => transition (hP p hp).1 (hP p hp).2 (hP q hq).1 hd hspecial)
  let M := L.filter (fun q => ∃ k, q+1=2^k)
  let T := L.filter (fun q => ¬ ∃ k, q+1=2^k)
  have hM : M ⊆ Q := (filter_subset _ _).trans hL
  have hT : T ⊆ Q := (filter_subset _ _).trans hL
  let γ (q : ℕ) := if q=3 ∨ q=7 then (1:ℚ) else weight q
  have same (q : ℕ) (hq : q∈M) : γ q=weight q := by
    have hn3 : q≠3 := fun eq => h3 (eq ▸ hM hq)
    have hn7 : q≠7 := fun eq => h7 (eq ▸ hM hq)
    simp [γ,hn3,hn7]
  have mers := mersenne_bound γ M (fun q hq => (hP q (hM hq)).1)
    (fun _ hq => (mem_filter.mp hq).2)
    (fun q hq => by rw [same q hq]; exact ⟨positive_weight (hP q (hM hq)).1.two_le,(bounds (hP q (hM hq)).1.two_le).2⟩)
    (by norm_num [γ,weight,ordinary])
  rw [prod_congr rfl same] at mers
  have mBound : ∏ q∈M,weight q ≤ (1053/1000:ℚ)*(101/100)*(2048/2047) :=
    mers.trans (by norm_num [γ,weight,ordinary])
  have fullBudget := budget (fun q hq => ⟨(hP q hq).1,fun eq => h3 (eq ▸ hq)⟩) E
  have tBound := nonmersenne_eight (S:=T)
    (fun q hq => ⟨(hP q (hT hq)).1,(hP q (hT hq)).2,fun eq => h11 (eq ▸ hT hq),fun eq => h17 (eq ▸ hT hq)⟩)
    (fun q hq => leaf q (mem_filter.mp hq).1) (fun _ hq => (mem_filter.mp hq).2)
    ((sum_le_sum_of_subset hT).trans fullBudget)
  have parts : (∏ q∈M,weight q)*(∏ q∈T,weight q)=∏ q∈L,weight q :=
    prod_filter_mul_prod_filter_not L _ weight
  rw [←parts] at main
  have tPos : 0≤∏ q∈T,weight q := prod_nonneg fun q hq => (positive_weight (hP q (hT hq)).1.two_le).le
  have mPos : 0≤∏ q∈M,weight q := prod_nonneg fun q hq => (positive_weight (hP q (hM hq)).1.two_le).le
  have sizes := mul_le_mul mBound tBound tPos (by norm_num)
  have a12 := ElevenLeaves.twelve_after_strip hP E
  have fa : 1+1/(2:ℚ)^a ≤ 1+1/(2:ℚ)^12 := by
    gcongr
    norm_num
  have result := main.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right fa (by norm_num : (0:ℚ)≤8192/6561)) sizes (mul_nonneg mPos tPos) (by norm_num))
  have final_scalar : (1+1/(2:ℚ)^12)*(8192/6561)*
      (((1053/1000)*(101/100)*(2048/2047))*(rate^8*∏ q∈exceptions,adjustment q)) < 2 := by
    decide +kernel
  exact (not_lt_of_ge result) final_scalar

/-- The prime eleven belongs to the simple support for either parity of a. -/
theorem balanced_support {a : ℕ} {P : Finset ℕ} (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (h3 : 3∉P)
    (E : (2^a+1)*(1+3^11)*∏ p∈P,(p+1) = 2^(a+1)*3^11*∏ p∈P,p) : 11∈P := by
  obtain ⟨step,_,_,_,_,_,seed,_⟩ := facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  have sub := E1052Strip.forced_fixed step seed
  have strip := E1052Strip.strip_eleven sub E
  apply sdiff_subset (t:={7,17,67,83,331,661})
  apply stripped_support (fun q hq => hP q (mem_sdiff.mp hq).1)
    (fun h => h3 (mem_sdiff.mp h).1) (fun h => (mem_sdiff.mp h).2 (by decide))
    (fun h => (mem_sdiff.mp h).2 (by decide)) strip

/-- Every unitary perfect n whose only repeated odd prime is 3, with v₃(n)=11,
is divisible by eleven, without assumptions on its two-adic exponent. -/
theorem eleven_dvd_unitary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=11) : 11∣n := by
  have hn0 := hn.2.ne'
  have hs (q : ℕ) (hq : q∈n.primeFactors) (hq2 : q≠2) (hq3 : q≠3) : n.factorization q=1 := by
    have hp := Nat.prime_of_mem_primeFactors hq
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq)
    have hlt : ¬ 2≤n.factorization q := fun h =>
      hq3 ((hS q).mp ⟨hp,hq2,(hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3n : 3∣n := Nat.dvd_of_factorization_pos (by omega)
  have h3m := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3m (by decide) hs
  rw [he] at E
  have h3 : 3∉(n.primeFactors.erase 2).filter (fun q => ¬ q∈({3} : Finset ℕ)) := by simp
  have h11 := balanced_support hP h3 E
  exact Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h11).1)

end OMA.Erdos1052ForcedEleven
