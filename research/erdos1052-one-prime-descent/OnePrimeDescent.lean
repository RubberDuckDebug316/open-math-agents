import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
# One-prime extension and descent for unitary perfect numbers

If two even unitary perfect numbers have the same odd part except for
one new simple prime q, and their 2-adic exponents differ by d>0,
then either d=1 and q=2^a+1, or d=2 and 3q=2^a+1, where a is the
larger exponent. Conversely each case transfers unitary perfection
in both directions. The simple-seed case at e=11 inherits the full
exponent sieve after replacing a by a-2.

The product formula is the Subbarao–Warren identity in @adammcarter's
accepted reduction. @drdedge's PR 40235 performs the corresponding
single-root cancellation for an abstract stripped balance. The shifted
congruences were proposed by @MechaNuggan in note #205772 and checked
by @chrisneeley (#206272). The transferred sieves are the accepted
PRs 9785 and 36608.
-/

namespace OMA.Erdos1052OnePrimeDescent

private def sigma (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (1+p^n.factorization p)

private theorem perfect_iff {n : ℕ} (hn : 0 < n) :
    Erdos1052.IsUnitaryPerfect n ↔ sigma n = 2*n := by
  have h := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add hn.ne'] at h
  change (∑ d ∈ Erdos1052.properUnitaryDivisors n,d) + n = sigma n at h
  change ((∑ d ∈ Erdos1052.properUnitaryDivisors n,d) = n ∧ 0 < n) ↔ _
  omega

private theorem sigma_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    sigma (m*n) = sigma m*sigma n := by
  unfold sigma
  rw [Nat.primeFactors_mul hm.ne' hn.ne',Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_of_coprime_left hcop (by simpa using hp)]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_of_coprime_right hcop (by simpa using hp)]

private theorem sigma_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    sigma (p^k) = 1+p^k := by
  simp [sigma,Nat.primeFactors_pow _ hk.ne',hp.primeFactors,hp.factorization_self]

private theorem sigma_pair {b d q w : ℕ} (hb : 0 < b) (hq : q.Prime) (hq2 : q ≠ 2)
    (hw : 0 < w) (h2w : Nat.Coprime 2 w) (hqw : q.Coprime w) :
    sigma (2^(b+d)*(q*w)) = (1+2^(b+d))*(1+q)*sigma w ∧
    sigma (2^b*w) = (1+2^b)*sigma w := by
  have h2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  have hs : sigma q=1+q := by simpa using (sigma_prime_pow (k:=1) hq (by decide))
  constructor
  · rw [sigma_mul (by positivity) (mul_pos hq.pos hw) ((h2q.mul_right h2w).pow_left _),
      sigma_mul hq.pos hw hqw, sigma_prime_pow Nat.prime_two (by omega), hs]
    ring
  · rw [sigma_mul (by positivity) hw (h2w.pow_left _), sigma_prime_pow Nat.prime_two hb]

/-- Given the prime data, changing the power of 2 and adjoining q preserves
the unitary-perfect equation precisely under this arithmetic identity. -/
theorem prime_extension_iff {b d q w : ℕ} (hb : 0 < b) (hq : q.Prime) (hq2 : q ≠ 2)
    (hw : 0 < w) (h2w : Nat.Coprime 2 w) (hqw : q.Coprime w)
    (hm : Erdos1052.IsUnitaryPerfect (2^b*w)) :
    Erdos1052.IsUnitaryPerfect (2^(b+d)*(q*w)) ↔ 2^(b+d)+1+q = 2^d*q := by
  have hqpos := hq.pos
  obtain ⟨hbig,hsmall⟩ := sigma_pair (d:=d) hb hq hq2 hw h2w hqw
  rw [perfect_iff (by positivity),hbig]
  have hs := (perfect_iff (by positivity)).mp hm
  rw [hsmall] at hs
  have hwgt : 0 < sigma w := by
    by_contra! hz
    have h0 : sigma w=0 := by omega
    rw [h0,mul_zero] at hs
    have hpos : 0 < 2*(2^b*w) := by positivity
    omega
  have step : (1+2^(b+d))*(1+q)*sigma w = 2*(2^(b+d)*(q*w)) ↔
      (1+2^(b+d))*(1+q) = 2^d*q*(1+2^b) := by
    have rhs : 2*(2^(b+d)*(q*w)) = (2^d*q*(1+2^b))*sigma w := by
      calc
        _ = 2^d*q*(2*(2^b*w)) := by rw [pow_add]; ring
        _ = _ := by rw [← hs]; ring
    rw [rhs]
    exact ⟨Nat.eq_of_mul_eq_mul_right hwgt, fun hh => congrArg (fun x => x*sigma w) hh⟩
  rw [step,pow_add]
  constructor <;> intro h <;> nlinarith only [h]

/-- Under the single-prime identity, either of the two natural numbers
is unitary perfect if and only if the other is. -/
theorem prime_descent_iff {b d q w : ℕ} (hb : 0 < b) (hq : q.Prime) (hq2 : q ≠ 2)
    (hw : 0 < w) (h2w : Nat.Coprime 2 w) (hqw : q.Coprime w)
    (hid : 2^(b+d)+1+q = 2^d*q) :
    Erdos1052.IsUnitaryPerfect (2^(b+d)*(q*w)) ↔ Erdos1052.IsUnitaryPerfect (2^b*w) := by
  have hqpos := hq.pos
  constructor
  · intro h
    obtain ⟨hbig,hsmall⟩ := sigma_pair (d:=d) hb hq hq2 hw h2w hqw
    have hp := (perfect_iff (by positivity)).mp h
    rw [hbig] at hp
    rw [perfect_iff (by positivity),hsmall]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^d*q by positivity)
    have hcoeff : (1+2^(b+d))*(1+q) = 2^d*q*(1+2^b) := by
      rw [pow_add] at hid ⊢
      nlinarith only [hid]
    rw [←mul_assoc,←hcoeff,hp,pow_add]
    ring
  · intro hm
    exact (prime_extension_iff hb hq hq2 hw h2w hqw hm).mpr hid


private theorem possible_changes {a d : ℕ} (hd : 0 < d) (hdiv : 2^d-1 ∣ 2^a+1) :
    d=1 ∨ d=2 := by
  by_contra! h
  have hge : 3 ≤ d := by omega
  let M := 2^d-1
  have hper : Nat.ModEq M (2^d) 1 := Nat.modEq_sub (Nat.one_le_pow d 2 (by decide))
  have hx : Nat.ModEq M (2^a) (2^(a%d)) := by
    have hpow := (hper.pow (a/d)).mul_left (2^(a%d))
    rw [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at hpow
    exact hpow
  have hz : M ∣ 2^(a%d)+1 := Nat.modEq_zero_iff_dvd.mp
    ((hx.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
  have ht := Nat.le_of_dvd (by positivity : 0 < 2^(a%d)+1) hz
  have hsmall : a%d ≤ d-1 := by have := Nat.mod_lt a hd; omega
  have hpower := Nat.pow_le_pow_right (by decide : 0<2) hsmall
  have hfour : 4 ≤ 2^(d-1) := show (2:ℕ)^2 ≤ 2^(d-1) from Nat.pow_le_pow_right (by decide) (by omega)
  have heq : 2^d = 2^(d-1)*2 := by
    conv_lhs => rw [show d = (d-1)+1 by omega,pow_succ]
  dsimp [M] at ht
  omega

/-- The two possible extensions are by the prime 2^a+1 with a one-step
change in the 2-exponent, or by (2^a+1)/3 with a two-step change. -/
theorem extension_classification {b d q w : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hq : q.Prime) (hq2 : q ≠ 2) (hw : 0 < w)
    (h2w : Nat.Coprime 2 w) (hqw : q.Coprime w)
    (hm : Erdos1052.IsUnitaryPerfect (2^b*w)) :
    Erdos1052.IsUnitaryPerfect (2^(b+d)*(q*w)) ↔
      (d=1 ∧ q=2^(b+d)+1) ∨ (d=2 ∧ 3*q=2^(b+d)+1) := by
  rw [prime_extension_iff hb hq hq2 hw h2w hqw hm]
  constructor
  · intro eqn
    have hf : 2^d-1+1=2^d := Nat.sub_add_cancel (Nat.one_le_pow d 2 (by decide))
    have hdiv : 2^d-1 ∣ 2^(b+d)+1 := ⟨q,by nlinarith only [eqn,congrArg (fun x => x*q) hf]⟩
    rcases possible_changes hd hdiv with rfl | rfl
    · left
      norm_num at eqn
      exact ⟨rfl,by omega⟩
    · right
      norm_num at eqn
      exact ⟨rfl,by omega⟩
  · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩) <;> norm_num <;> omega


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one three_dvd_two_pow_add_one)

private theorem e11_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=11) :
    let a := padicValNat 2 n
    let P := (n.primeFactors.erase 2).erase 3
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ 3 ∉ P ∧
      (2^a+1)*(1+3^11)*∏ p ∈ P, (p+1) = 2^(a+1)*3^11*∏ p ∈ P,p := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p=1 := by
    intro p hp hp2 hp3
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬2 ≤ n.factorization p := fun hx =>
      hp3 ((hS p).mp ⟨hpr,hp2,(hpr.pow_dvd_iff_le_factorization hn0).mpr hx⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3mem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two,he] at E
  have hset : (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3}:Finset ℕ)) =
      (n.primeFactors.erase 2).erase 3 := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    tauto
  rw [hset] at hP E
  exact ⟨hP,Finset.notMem_erase _ _,E⟩

theorem single_seed_descent {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=11)
    (ha : 5 ≤ padicValNat 2 n) (hq : q.Prime) (hF : 3*q=2^(padicValNat 2 n)+1) :
    let m := n/(4*q)
    Erdos1052.IsUnitaryPerfect m ∧ m < n ∧ padicValNat 2 m=padicValNat 2 n-2 ∧
    m.factorization 3=11 ∧ (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ m ↔ p=3) := by
  let a := padicValNat 2 n
  let b := a-2
  let T := ordCompl[2] n
  let w := T/q
  let m := 2^b*w
  have hn0 := hn.2.ne'
  have hp2 : 0 < 2^a := by positivity
  have hab : a=b+2 := by dsimp [b,a]; omega
  have hb : 0 < b := by dsimp [b,a]; omega
  have qbig : 3<q := by
    have hz : (2:ℕ)^4 ≤ 2^(padicValNat 2 n) := Nat.pow_le_pow_right (by decide) (by omega)
    change 16 ≤ _ at hz
    omega
  have hpq := hq.pos
  obtain ⟨hP,_,E⟩ := e11_balance hn hS he
  obtain ⟨_,start,_⟩ := facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  have qmem := start q hq (by omega) (by simpa using (show q≠3 by omega))
    (show q ∣ 2^(padicValNat 2 n)+1 from hF ▸ dvd_mul_left q 3)
  have hqn := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase qmem))
  have hnform : 2^a*T=n := by
    have h := Nat.ordProj_mul_ordCompl_eq_self n 2
    change 2^(n.factorization 2)*T=n at h
    rwa [Nat.factorization_def n Nat.prime_two] at h
  have Tpos : 0<T := Nat.pos_of_ne_zero (fun h => hn0 (by rw [←hnform,h,mul_zero]))
  have qT : q ∣ T := by
    rw [←hnform] at hqn
    refine (hq.dvd_mul.mp hqn).resolve_left (fun h => ?_)
    have hh := Nat.le_of_dvd (by decide : 0<2) (hq.dvd_of_dvd_pow h)
    omega
  have hTw : q*w=T := Nat.mul_div_cancel' qT
  have hw : 0<w := Nat.pos_of_ne_zero (fun h => Tpos.ne' (by rw [←hTw,h,mul_zero]))
  have h2T : Nat.Coprime 2 T := Nat.coprime_ordCompl Nat.prime_two hn0
  have h2w : Nat.Coprime 2 w := h2T.of_dvd_right (hTw ▸ dvd_mul_left w q)
  have hqw : q.Coprime w := hq.coprime_iff_not_dvd.mpr (fun h => by
    have hq2 : q^2 ∣ n := by
      rw [←hnform,←hTw,pow_two]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left q h) _
    have h3 := (hS q).mp ⟨hq,by omega,hq2⟩
    omega)
  have hnq : n=2^(b+2)*(q*w) := by rw [←hab,hTw,hnform]
  have hid : 2^(b+2)+1+q=2^2*q := by rw [←hab]; change 2^a+1+q=4*q; dsimp [a]; omega
  have hm : Erdos1052.IsUnitaryPerfect m := (prime_descent_iff hb hq (by omega) hw h2w hqw hid).mp
    (hnq ▸ hn)
  have hmul : n=(4*q)*m := by rw [hnq,pow_add]; dsimp [m]; ring
  have h4q : 0<4*q := by positivity
  have hdiv : n/(4*q)=m := by rw [hmul,Nat.mul_div_cancel_left _ h4q]
  change Erdos1052.IsUnitaryPerfect (n/(4*q)) ∧ _
  rw [hdiv]
  have hlt : m<n := by
    rw [hmul]
    have hmpos := hm.2
    nlinarith only [Nat.mul_le_mul_right m (show 2 ≤ 4*q by omega),hmpos]
  have hval2 : padicValNat 2 m=b := by
    rw [← Nat.factorization_def m Nat.prime_two]
    change (2^b*w).factorization 2=b
    rw [Nat.factorization_mul (by positivity) hw.ne',Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two]
    rw [Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp h2w),add_zero]
  have h3n : ¬3 ∣ 4*q := by
    rw [Nat.prime_three.dvd_mul]
    rintro (h | h)
    · exact (by decide : ¬3∣4) h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
      omega
  have hval3 : m.factorization 3=11 := by
    rw [hmul,Nat.factorization_mul h4q.ne' hm.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h3n,zero_add] at he
    exact he
  refine ⟨hm,hlt,hval2,hval3,?_⟩
  intro p
  constructor
  · rintro ⟨hp,hp2,hpm⟩
    apply (hS p).mp
    exact ⟨hp,hp2,hpm.trans (hmul ▸ dvd_mul_left m (4*q))⟩
  · rintro rfl
    exact ⟨Nat.prime_three,by decide,(Nat.prime_three.pow_dvd_iff_le_factorization hm.2.ne').mpr (by omega)⟩


/-- Extra excluded divisors from the e=11 sieve in PR 36608. -/
def additionalExclusions : Finset ℕ :=
  {269,271,311,313,347,353,383,401,431,439,443,457,461,463,467,479,487,491,499,509,521,523,541,
   547,557,563,569,571,577,587,593,599,601,607,641,643,647,653,659,661,673,677,683,691,709,719,
   727,733,743,757,761,769,773,787,797,809,821,823,829,839,857,859,877,881,887,907,919,929,941,
   947,967,971,991}

private theorem odd_multiple_eq {b d : ℕ} (hb : Odd b) (hd : d ∣ b) : b%(2*d)=d := by
  have hdp := (hb.of_dvd_nat hd).pos
  obtain ⟨k,hk⟩ := hd
  have hkb : k ∣ b := ⟨d,by rw [hk,mul_comm]⟩
  obtain ⟨r,hr⟩ := hb.of_dvd_nat hkb
  have form : b=d+(2*d)*r := by rw [hk,hr]; ring
  rw [form,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

set_option maxRecDepth 4096 in
/-- The complete published e=11 finite sieve also holds at a-2
whenever the odd seed quotient is prime. -/
theorem shifted_exponent_sieve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=11)
    (ha : 5 ≤ padicValNat 2 n) (ho : Odd (padicValNat 2 n))
    (hq : ((2^(padicValNat 2 n)+1)/3).Prime) :
    let b := padicValNat 2 n-2
    (∀ d : ℕ, 1 ≤ d → d ≤ 400 → d ∣ b → d ∈ ({1,3,5,7,9,11,13} : Finset ℕ)) ∧
    ∀ d ∈ additionalExclusions, ¬ d ∣ b := by
  let a := padicValNat 2 n
  let q := (2^a+1)/3
  let m := n/(4*q)
  let b := a-2
  have hF : 3*q=2^a+1 := Nat.mul_div_cancel' (three_dvd_two_pow_add_one (Nat.odd_iff.mp ho))
  obtain ⟨hm,_,hv,h3,hs⟩ := single_seed_descent hn hS he ha hq hF
  change padicValNat 2 m=b at hv
  obtain ⟨hP,h3P,E⟩ := e11_balance hm hs h3
  have hbase := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.sieve hP h3P E
  have hnew := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.nsieve hP h3P E
  change ∀ d ∈ additionalExclusions, padicValNat 2 m % (2*d) ≠ d at hnew
  rw [hv] at hnew
  have hbodd : Odd b := by
    apply Nat.odd_iff.mpr
    have := Nat.odd_iff.mp ho
    dsimp [b,a]
    omega
  have hex : ∀ d ∈ additionalExclusions, ¬ d ∣ b :=
    fun d hd hdiv => hnew d hd (odd_multiple_eq hbodd hdiv)
  refine ⟨?_,hex⟩
  intro d hd0 hdmax hdiv
  change d ∣ b at hdiv
  have hrem := odd_multiple_eq hbodd hdiv
  have hodd := Nat.odd_iff.mp (hbodd.of_dvd_nat hdiv)
  have old : d ∈ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) := by
    by_contra hout
    have no := hbase d hd0 hdmax hout
    change padicValNat 2 m % (2*d) ≠ d at no
    rw [hv] at no
    exact no hrem
  simp only [Finset.mem_insert,Finset.mem_singleton] at old
  rcases old with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | decide | omega | exact (hex _ (by decide) hdiv).elim

end OMA.Erdos1052OnePrimeDescent
