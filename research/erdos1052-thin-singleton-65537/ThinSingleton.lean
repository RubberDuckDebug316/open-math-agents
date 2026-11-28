import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# The repeated prime 65537 in the thin 16381 branch

For a sole repeated odd prime 65537, the unitary-perfect forest has a sparse
set of leaves with odd part 65537. The single small one is 262147. The
unitary-perfect equation forces that prime and exactly one of 126943 and
131071. When both kernel exponents are even, a simple supplier of 262147
is at least 116917561. The remaining simple-prime cutoffs are 341018 and
314417 respectively. This gives
new leaf bounds for all three 16381 nodes in @tinhnhatpham’s
PR #41975, head 23f60ebe3653aa48a65056a10d5aa91ab3adf1fc. The fixed
factor chains and their local weights in the final application are from that
PR. The parent reduction is @sanchan’s #24494, with the Graham forest
formalized in the earlier project modules. @MattGaiser (#194599) had
previously investigated singleton kernels using residue weights.
-/

namespace OMA.Erdos1052Single65537

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.Erdos1052C19

private theorem composite {p x y : ℕ} (hx : 1<x) (hy : 1<y) (h : p=x*y) : ¬p.Prime := by
  rw [h]
  intro hp
  rcases Nat.prime_mul_iff.mp hp with h | h <;> omega

private theorem first_leaf {k : ℕ} (hk : k<14) (hp : (2^k*65537-1).Prime) :
    2^k*65537-1=262147 := by
  interval_cases k
  · exact (composite (p:=65536) (x:=2) (y:=32768) (by decide) (by decide) (by decide) hp).elim
  · exact (composite (p:=131073) (x:=3) (y:=43691) (by decide) (by decide) (by decide) hp).elim
  · rfl
  · exact (composite (p:=524295) (x:=3) (y:=174765) (by decide) (by decide) (by decide) hp).elim
  · exact (composite (p:=1048591) (x:=19) (y:=55189) (by decide) (by decide) (by decide) hp).elim
  · exact (composite (p:=2097183) (x:=3) (y:=699061) (by decide) (by decide) (by decide) hp).elim
  · exact (composite (p:=4194367) (x:=53) (y:=79139) (by decide) (by decide) (by decide) hp).elim
  · exact (composite (p:=8388735) (x:=3) (y:=2796245) (by decide) (by decide) (by decide) hp).elim
  · exact (composite (p:=16777471) (x:=3079) (y:=5449) (by decide) (by decide) (by decide) hp).elim
  · exact (composite (p:=33554943) (x:=3) (y:=11184981) (by decide) (by decide) (by decide) hp).elim
  · exact (composite (p:=67109887) (x:=13) (y:=5162299) (by decide) (by decide) (by decide) hp).elim
  · exact (composite (p:=134219775) (x:=3) (y:=44739925) (by decide) (by decide) (by decide) hp).elim
  · exact (composite (p:=268439551) (x:=37) (y:=7255123) (by decide) (by decide) (by decide) hp).elim
  · exact (composite (p:=536879103) (x:=3) (y:=178959701) (by decide) (by decide) (by decide) hp).elim

private theorem nonnegative_ratio {q : ℕ} (hq : q.Prime) :
    0≤((q:ℚ)+1)/(q-1) := by
  have hq' : (2:ℚ)≤q := by exact_mod_cast hq.two_le
  exact div_nonneg (by linarith) (by linarith)

private theorem tail_without_first (Q : Finset ℕ)
    (pr : ∀ q∈Q,q.Prime) (form : ∀ q∈Q, ∃ k : ℕ, q+1=2^k*65537) :
    ∏ q∈Q.erase 262147, (((q:ℚ)+1)/(q-1)) ≤
      (((1073758207:ℕ):ℚ)+1)/(((1073758207:ℕ):ℚ)-3) := by
  let T := Q.erase 262147
  have hge (q : ℕ) (hq : q∈T) : 1073758207≤q := by
    obtain ⟨hn,hqQ⟩ := mem_erase.mp hq
    obtain ⟨k,he⟩ := form q hqQ
    have hk : 14≤k := by
      by_contra! h
      have eq : 2^k*65537-1=q := by omega
      have small := first_leaf h (eq ▸ pr q hqQ)
      exact hn (eq ▸ small)
    have pw := Nat.pow_le_pow_right (by decide : 0<2) hk
    norm_num at pw
    omega
  have spaced (q : ℕ) (hq : q∈T) (r : ℕ) (hr : r∈T) (h : q<r) : 2*q+1≤r := by
    obtain ⟨k,hk⟩ := form q (mem_of_mem_erase hq)
    obtain ⟨l,hl⟩ := form r (mem_of_mem_erase hr)
    have hkl : k<l := by
      by_contra! hn
      have hv := Nat.pow_le_pow_right (by decide : 0<2) hn
      omega
    have hv := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤l by omega)
    rw [pow_succ] at hv
    omega
  exact tail_bound T.card T 1073758207 rfl (by decide) hge spaced

/-- The first fiber contains a single possible small prime; its rest starts
at 1073758207, and successive values at least double. -/
theorem first_fiber (Q : Finset ℕ)
    (pr : ∀ q∈Q,q.Prime) (form : ∀ q∈Q, ∃ k : ℕ, q+1=2^k*65537) :
    ∏ q∈Q, (((q:ℚ)+1)/(q-1)) ≤ 1+1/130000 := by
  let T:=Q.erase 262147
  have small := tail_without_first Q pr form
  have comparison : ∏ q∈Q, (((q:ℚ)+1)/(q-1)) ≤
      (262148/262146:ℚ)*∏ q∈T,(((q:ℚ)+1)/(q-1)) := by
    by_cases h : 262147∈Q
    · rw [←mul_prod_erase Q (fun q:ℕ => ((q:ℚ)+1)/(q-1)) h]
      change (((262147:ℕ):ℚ)+1)/(((262147:ℕ):ℚ)-1)*_ ≤ _
      norm_num [T]
    · dsimp [T]
      rw [erase_eq_of_notMem h]
      exact le_mul_of_one_le_left (prod_nonneg fun q hq => nonnegative_ratio (pr q hq)) (by norm_num)
  calc _ ≤ _ := comparison
       _ ≤ (262148/262146:ℚ)*(((1073758207:ℕ):ℚ)+1)/(((1073758207:ℕ):ℚ)-3) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left small (by norm_num)
       _ ≤ _ := by norm_num

/-- Without 262147, every leaf in the first fiber contributes together less
than one part in 200 million above one. -/
theorem first_fiber_without (Q : Finset ℕ)
    (pr : ∀ q∈Q,q.Prime) (form : ∀ q∈Q, ∃ k : ℕ, q+1=2^k*65537)
    (missing : 262147∉Q) : ∏ q∈Q, (((q:ℚ)+1)/(q-1)) ≤ 1+1/200000000 := by
  have t := tail_without_first Q pr form
  rw [erase_eq_of_notMem missing] at t
  exact t.trans (by norm_num)

private def price (present : Bool) : ℚ := if present then 1/130000 else 1/200000000

private def charge (present : Bool) (u : ℕ) : ℚ := if u=65537 then price present else 2/(u:ℚ)

/-- After removing 1 and 65537, the reciprocal sum of the remaining
65537-smooth numbers is at most 1/(65537·65536). -/
private theorem smooth_tail (T : Finset ℕ) (hz : 65537∉T)
    (hT : ∀ u∈T,u≠0 ∧ u≠1 ∧ ∀ r : ℕ,r.Prime → r∣u → r∈({65537}:Finset ℕ)) :
    ∑ u∈T,1/(u:ℚ) ≤ 1/(65537*65536) := by
  have h1 : 1∉insert 65537 T := by
    simp only [mem_insert,not_or]
    exact ⟨by decide,fun h => (hT 1 h).2.1 rfl⟩
  have prime : Nat.Prime 65537 := by norm_num
  have h := smooth_recip ({65537}:Finset ℕ) (by simpa using prime)
    (insert 1 (insert 65537 T)) (fun u hu => by
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨one_ne_zero,fun r pr hd => False.elim (by have := Nat.le_of_dvd one_pos hd; have := pr.two_le; omega)⟩
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨by decide,fun r pr hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr prime).mp hd)⟩
      · exact ⟨(hT u hu).1,(hT u hu).2.2⟩)
  rw [sum_insert h1,sum_insert hz,prod_singleton] at h
  norm_num at h ⊢
  linarith

private theorem charge_budget (present : Bool) (U : Finset ℕ)
    (hU : ∀ u∈U,u≠0 ∧ u≠1 ∧ ∀ r : ℕ,r.Prime → r∣u → r∈({65537}:Finset ℕ)) :
    ∑ u∈U,charge present u ≤ price present + 2/(65537*65536) := by
  let T:=U.erase 65537
  have no : 65537∉T := notMem_erase _ _
  have tail := smooth_tail T no (fun u hu => hU u (mem_of_mem_erase hu))
  have eq : ∑ u∈T,charge present u = 2*∑ u∈T,1/(u:ℚ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro u hu
    simp [charge,ne_of_mem_erase hu,div_eq_mul_inv]
  have first : ∑ u∈U,charge present u ≤ price present + ∑ u∈T,charge present u := by
    by_cases hz : 65537∈U
    · rw [←add_sum_erase U (charge present) hz]
      simp [charge,T]
    · dsimp [T]
      rw [erase_eq_of_notMem hz]
      have pp : 0≤price present := by cases present <;> norm_num [price]
      linarith
  rw [eq] at first
  linarith


/-- The project grouping by odd part, with primality used in the first fiber. -/
theorem single_nleaf {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hNs : N={65537}) (present : Bool) (hDlo : price present + 2/(65537*65536) ≤ D)
    (L : Finset ℕ) (prime : ∀ q∈L,q.Prime) (gate : 262147∈L → present=true)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 (u : ℕ) (_ : u∈U) : 0≤charge present u := by
    unfold charge
    split
    · cases present <;> norm_num [price]
    · positivity
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1+charge present u)
    (fun u _ => Finset.prod_nonneg fun q hq => nonnegative_ratio (prime q (Finset.mem_filter.mp hq).1))
    (fun u hu' => ?_)).trans ?_
  · let Q := L.filter (fun q => (q+1)/2^(q+1).factorization 2=u)
    have form (q : ℕ) (hq : q∈Q) : q+1=2^((q+1).factorization 2)*u := by
      obtain ⟨hqL,hqu⟩ := Finset.mem_filter.mp hq
      rw [←hqu]
      exact (hu q hqL).2.2.2
    by_cases hz : u=65537
    · have rep (q : ℕ) (hq : q∈Q) : ∃ k : ℕ,q+1=2^k*65537 :=
        ⟨_,(form q hq).trans (by rw [hz])⟩
      have pr (q : ℕ) (hq : q∈Q) : q.Prime := prime q (Finset.mem_filter.mp hq).1
      cases present with
      | true => simpa only [charge,if_pos hz,price,if_true] using first_fiber Q pr rep
      | false =>
        have missing (h : 262147∈Q) : False := by
          have := gate (Finset.mem_filter.mp h).1
          contradiction
        simp only [charge,if_pos hz]
        exact first_fiber_without Q pr rep missing
    · have hf := fiber3 (h3 u hu').1 (h3 u hu').2.1 Q (fun q hq =>
        ⟨(hL q (Finset.mem_filter.mp hq).1).2.1,_,(hu q (Finset.mem_filter.mp hq).1).2.2.1,form q hq⟩)
      have hu4 : 4≤u := by obtain ⟨hh,hn,_⟩ := h3 u hu'; omega
      have hu'4 : (4:ℚ)≤u := by exact_mod_cast hu4
      apply hf.trans
      simp only [charge,if_neg hz]
      gcongr
      split <;> rw [div_le_div_iff₀ (by linarith) (by linarith)] <;> linarith
  have hσ := (charge_budget present U (fun u hm => by simpa only [←hNs] using (h3 u hm).2.2)).trans hDlo
  have hL1 := one_sub_sum_mul_prod_le U (charge present) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + charge present u) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, charge present u := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]


private theorem master_single {m K K' : ℕ} {N P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime ∧ p≠2) (hN : ∀ z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z)
    (hK : ∀ c,c.Prime → c∣K → c∈N) (hKr : (K':ℚ)/K≤1+1/(125000*5000))
    (hNb : ∀ z∈N,2100≤z) (hNs : N={65537})
    (D : ℚ) (present : Bool) (dsmall : D<1) (dcap : price present + 2/(65537*65536)≤D)
    (gate : 262147∈P → present=true)
    (E : (2^m+1)*K'*∏ p∈P,(p+1) = 2^(m+1)*K*∏ p ∈ P, p) (hm : 48 ≤ m)
    (β : ℕ → ℚ) (hB : ∀ p∈P,1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/(p-1))
    (h4 : ∀ p∈P, ∀ c∈P,c∣p+1 →
      (∀ c',c'.Prime → c'≠2 → c'∉N → c'∣p+1 → c ≤ c') →
      β c≠((c:ℚ)+1)/(c-1) → (1+1/(c:ℚ))*β p≤β c)
    (h1 : 1≤β 3 ∧ 1≤β 7 ∧ 1≤β 31 ∧ 1≤β 127)
    (h8 : 1≤β 8191) (h17 : 1≤β 131071) (h19 : 1≤β 524287)
    (hfin : 281474976710657 / 281474976710656 * (β 3 * β 7 * β 31 * β 127) *
      (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (125000 * 5000)) * (1 / (1 - D))) < 2) : False := by
  classical
  obtain ⟨L,hL,leaf,balance⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen hP hK
    (K_pos hN hK) E β hB h4
  let M := L.filter (fun q => ∃ k,q+1=2^k)
  let T := L.filter (fun q => ¬ ∃ k,q+1=2^k)
  have hM : M⊆P := (filter_subset _ _).trans hL
  have hT : T⊆P := (filter_subset _ _).trans hL
  have positive (p : ℕ) (hp : p∈P) : 0<β p :=
    (by positivity : (0:ℚ)<1+1/(p:ℚ)).trans_le (hB p hp).1
  have mBound := mersenne_bound19 β M (fun p hp => (hP p (hM hp)).1)
    (fun _ hp => (mem_filter.mp hp).2)
    (fun p hp => ⟨positive p (hM hp),(hB p (hM hp)).2⟩) h1 h8 h17 h19
  have smooth (q : ℕ) (hq : q∈T) :
      2∣q+1 ∧ (q+1)%3=2 ∧ (q+1)/2^(q+1).factorization 2≠1 ∧
      ∀ c,c.Prime → c≠2 → c∣q+1 → c∈N := by
    obtain ⟨hl,hnm⟩ := mem_filter.mp hq
    have hqP := hP q (hL hl)
    have hodd := Nat.odd_iff.mp (hqP.1.odd_of_ne_two hqP.2)
    have hno3 : ¬3∣q+1 := fun d => by
      have hz := hNb 3 (leaf q hl 3 Nat.prime_three (by decide) d)
      omega
    have hnot : ¬3∣q := fun d => by
      obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqP.1).mp d
      exact hnm ⟨2,rfl⟩
    refine ⟨by omega,by omega,?_,leaf q hl⟩
    intro eq
    have e := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    rw [eq,mul_one] at e
    exact hnm ⟨_,e.symm⟩
  have tBound := (prod_le_prod (fun p hp => (positive p (hT hp)).le)
    (fun p hp => (hB p (hT hp)).2)).trans
    (single_nleaf (fun z hz => ⟨(hN z hz).1,hNb z hz⟩) D dsmall hNs present dcap T
      (fun p hp => (hP p (hT hp)).1) (fun hp => gate (hT hp)) smooth)
  have split : (∏ p∈M,β p)*(∏ p∈T,β p)=∏ p∈L,β p := prod_filter_mul_prod_filter_not L _ β
  rw [←split] at balance
  have m0 : 0≤∏ p∈M,β p := prod_nonneg fun p hp => (positive p (hM hp)).le
  have t0 : 0≤∏ p∈T,β p := prod_nonneg fun p hp => (positive p (hT hp)).le
  have ab : 1+1/(2:ℚ)^m ≤ 281474976710657 / 281474976710656 := by
    calc _ ≤ 1+1/(2:ℚ)^48 := by gcongr; norm_num
         _ = _ := by norm_num
  have hK0 : (0:ℚ)≤(K':ℚ)/K := by positivity
  have b := balance.trans (mul_le_mul (mul_le_mul ab hKr hK0 (by norm_num))
    (mul_le_mul mBound tBound t0 (m0.trans mBound)) (mul_nonneg m0 t0) (by norm_num))
  apply (not_lt_of_ge b)
  convert hfin using 1 <;> first | rfl | ring


/- The donor and mutual-exclusion lemmas that follow are from @tinhnhatpham, PR #41975. -/
theorem T16381_33548287 {p : ℕ} (hp : p.Prime) (hd : 16381 ∣ p + 1)
    (hsq : ¬ 16381 * 16381 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 16381 ∨ 13215 ≤ r) :
    33548287 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 10 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 10 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 16381 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e
    · exact absurd hp (not_prime_of_mul (a := 181) (b := 181) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 21841) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 7) (b := 18721) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 87365) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 19) (b := 27589) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 349461) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 233) (b := 8999) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 1397845) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 7) (b := 1198153) (by decide) (by decide) (by decide))
    · exact absurd hp (not_prime_of_mul (a := 3) (b := 5591381) (by decide) (by decide) (by decide))
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 16381 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    rcases hgap r hr hr2 hrp with rfl | h
    · exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · generalize 2 ^ e * (r * k) = t at hj hrk; omega

-- Mutual exclusion of 126943 and 131071 when 8191, 16381 ∈ P.
theorem excl_126943_131071 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK1 : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h8191 : 8191 ∈ P)
    (h16 : 16381 ∈ P) (h126 : 126943 ∈ P) (h131 : 131071 ∈ P) : False := by
  have hA : ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943, 131071} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
    · exact h3967
    · exact h8191
    · exact h16
    · exact h126
    · exact h131
  have h := S_abund hP (K_pos hN hK) hKK1 E hA
  have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943, 131071} : Finset ℕ), (p + 1) =
      148280292510988679803154737397760 := by decide
  have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943, 131071} : Finset ℕ), p =
      74140080835517103888998305782945 := by decide
  rw [e1, e2] at h
  omega


/- These two larger-prime exclusions and fixed forest nodes use #41975. -/
theorem gap_126943 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK1 : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h8191 : 8191 ∈ P)
    (h16 : 16381 ∈ P) (h126 : 126943 ∈ P) :
    ∀ q ∈ P, q < 148213 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381 ∨ q = 126943 := by
  have hA : ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
    · exact h3967
    · exact h8191
    · exact h16
    · exact h126
  intro q hq hlt
  by_cases hqA : q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hqA
    exact hqA
  · exfalso
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943} : Finset ℕ), (p + 1) =
        1131288852775487364220846080 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 126943} : Finset ℕ), p =
        565648242826537555134227295 := by decide
    rw [e1, e2] at h
    omega

-- Simple-prime gap 142956 when 8191, 16381, 131071 ∈ P.
theorem gap_131071 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK1 : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h8191 : 8191 ∈ P)
    (h16 : 16381 ∈ P) (h131 : 131071 ∈ P) :
    ∀ q ∈ P, q < 142956 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381 ∨ q = 131071 := by
  have hA : ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 131071} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
    · exact h3967
    · exact h8191
    · exact h16
    · exact h131
  intro q hq hlt
  by_cases hqA : q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 131071} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hqA
    exact hqA
  · exfalso
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 131071} : Finset ℕ), (p + 1) =
        1168076415671388012061655040 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381, 131071} : Finset ℕ), p =
        584042293277432421551391615 := by decide
    rw [e1, e2] at h
    omega

private theorem node_without_1 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hPN : ∀ p ∈ P, p ∉ N)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hN25 : ∀ z ∈ N, 25000 ≤ z)
    (single : N={65537}) (missing : 262147∉P)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h8191 : 8191 ∈ P)
    (h16 : 16381 ∈ P) (h19423 : 19423 ∉ P) (h126 : 126943 ∈ P) (h131 : 131071 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    rcases hs 127 h (by norm_num) with e | e | e | e | e <;> norm_num at e
  have h3967N : 3967 ∉ N := fun h => by have := hN25 3967 h; omega
  have h8191N : 8191 ∉ N := fun h => by have := hN25 8191 h; omega
  have h16N : 16381 ∉ N := fun h => by have := hN25 16381 h; omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 3967 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 3967 h3967 hd (by norm_num)
  have T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 126943 := fun p hp hd =>
    S2 3967 (by norm_num) (by norm_num) h3967N p hp 126943 h126 hd (by decide)
  have T8191 : ∀ p ∈ P, 8191 ∣ p + 1 → p = 16381 := fun p hp hd =>
    S2 8191 (by norm_num) (by norm_num) h8191N p hp 16381 h16 hd (by decide)
  have h994 : 9943873 ∉ P := fun h => by
    have := T8191 9943873 h (by decide)
    norm_num at this
  have gap := gap9_8191 hP hN hK hKK1 E m3 m5 m7 m19 m31 h223 h607 h3967 h8191
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      25000 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨
        r = 3967 ∨ r = 8191 ∨ 13215 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hN25 r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      by_cases e3967 : r = 3967; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e3967)))))))
      by_cases e8191 : r = 8191; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e8191))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (gap r hrP e3 e5 e7 e19 e31 e223 e607 e3967 e8191)))))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (16043010 / 16043008)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (16043010 / 16043008))) else
      if p = 19 then 20 / 19 * (608 / 607 * (16043010 / 16043008)) else
      if p = 607 then 608 / 607 * (16043010 / 16043008) else
      if p = 7 then 8 / 7 * (224 / 223 * (5893890 / 5893888)) else
      if p = 223 then 224 / 223 * (5893890 / 5893888) else
      if p = 31 then 32 / 31 * (3968 / 3967 * (126944 / 126943 * (16248704 / 16248702))) else
      if p = 3967 then 3968 / 3967 * (126944 / 126943 * (16248704 / 16248702)) else
      if p = 126943 then 126944 / 126943 * (16248704 / 16248702) else
      if p = 127 then 1 else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else
      if p = 16381 then 16382 / 16381 * (33548288 / 33548286) else
      if p = 131071 then 1 else
      if p = 524287 then 524288 / 524287 * (1048574 / 1048572) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (16043010 / 16043008)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (16043010 / 16043008))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (16043010 / 16043008)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (16043010 / 16043008) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (5893890 / 5893888)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (5893890 / 5893888) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3967 * (126944 / 126943 * (16248704 / 16248702))) := by rw [hβ]; norm_num
  have b3967 : β 3967 = 3968 / 3967 * (126944 / 126943 * (16248704 / 16248702)) := by rw [hβ]; norm_num
  have b126 : β 126943 = 126944 / 126943 * (16248704 / 16248702) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (33548288 / 33548286) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 1 := by rw [hβ]; norm_num
  have b524287 : β 524287 = 524288 / 524287 * (1048574 / 1048572) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 3967 →
      c ≠ 126943 → c ≠ 127 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 524287 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e3967 e126 e127 e8191 e16 e131 e524 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e3967, if_neg e126, if_neg e127, if_neg e8191, if_neg e16, if_neg e131, if_neg e524]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e3967 : p = 3967; · subst e3967; rw [b3967]; norm_num
    by_cases e126 : p = 126943; · subst e126; rw [b126]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e16 : p = 16381; · subst e16; rw [b16381]; norm_num
    by_cases e131 : p = 131071; · subst e131; exact absurd hp h131
    by_cases e524 : p = 524287; · subst e524; rw [b524287]; norm_num
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e3967 e126 e127 e8191 e16 e131 e524]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_single hP hN hK hKr hNb single (228/100000000) false (by norm_num)
    (by norm_num [price]) (fun hp => (missing hp).elim) E hm β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 16043009 ≤ p := T607_16043009 (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            by_cases e3967 : r = 3967
            · subst e3967; obtain rfl := T3967 p hp hrd; norm_num at hd
            · omega)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h19423 (h ▸ hp))
        (fun h => h994 (h ▸ hp))
      rw [b607]
      exact step_ge (c := 607) (t := 16043009) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 5893889 ≤ p := T223_5893889 (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            by_cases e3967 : r = 3967
            · subst e3967; obtain rfl := T3967 p hp hrd; norm_num at hd
            · omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
      rw [b223]
      exact step_ge (c := 223) (t := 5893889) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31; · subst e31; obtain rfl : p = 3967 := T31 p hp hd; rw [b31, b3967]; norm_num
    by_cases e3967 : c = 3967; · subst e3967; obtain rfl : p = 126943 := T3967 p hp hd; rw [b3967, b126]; norm_num
    by_cases e126 : c = 126943
    · subst e126
      have hge : 16248703 ≤ p := T126943_13215 (hP p hp).1 hd
        (S4b 126943 (hP 126943 hc).1 (by norm_num) (hPN 126943 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b126]
      exact step_ge (c := 126943) (t := 16248703) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    by_cases e8191 : c = 8191; · subst e8191; obtain rfl : p = 16381 := T8191 p hp hd; rw [b8191, b16381]; norm_num
    by_cases e16 : c = 16381
    · subst e16
      have hge : 33548287 ≤ p := T16381_33548287 (hP p hp).1 hd
        (S4b 16381 (by norm_num) (by norm_num) h16N p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b16381]
      exact step_ge (c := 16381) (t := 33548287) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131 : c = 131071; · subst e131; exact absurd hc h131
    by_cases e524 : c = 524287
    · subst e524
      have hge : 1048573 ≤ p := by
        have := two_mul_le (hP 524287 hc).1 (by norm_num) (hP p hp).1 (hP p hp).2 hd
        omega
      rw [b524287]
      exact step_ge (c := 524287) (t := 1048573) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e3967 e126 e127 e8191 e16 e131 e524) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b131071]
  · rw [b524287]; norm_num
  · rw [b3, b7, b31, b127, b8191, b131071, b524287]; norm_num


private theorem node_without_2 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hPN : ∀ p ∈ P, p ∉ N)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hN25 : ∀ z ∈ N, 25000 ≤ z)
    (single : N={65537}) (missing : 262147∉P)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h8191 : 8191 ∈ P)
    (h16 : 16381 ∈ P) (h19423 : 19423 ∉ P) (h126 : 126943 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    rcases hs 127 h (by norm_num) with e | e | e | e | e <;> norm_num at e
  have h3967N : 3967 ∉ N := fun h => by have := hN25 3967 h; omega
  have h8191N : 8191 ∉ N := fun h => by have := hN25 8191 h; omega
  have h16N : 16381 ∉ N := fun h => by have := hN25 16381 h; omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 3967 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 3967 h3967 hd (by norm_num)
  have T8191 : ∀ p ∈ P, 8191 ∣ p + 1 → p = 16381 := fun p hp hd =>
    S2 8191 (by norm_num) (by norm_num) h8191N p hp 16381 h16 hd (by decide)
  have gap := gap9_8191 hP hN hK hKK1 E m3 m5 m7 m19 m31 h223 h607 h3967 h8191
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      25000 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨
        r = 3967 ∨ r = 8191 ∨ 13215 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hN25 r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      by_cases e3967 : r = 3967; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e3967)))))))
      by_cases e8191 : r = 8191; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e8191))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (gap r hrP e3 e5 e7 e19 e31 e223 e607 e3967 e8191)))))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872))) else
      if p = 19 then 20 / 19 * (608 / 607 * (9943874 / 9943872)) else
      if p = 607 then 608 / 607 * (9943874 / 9943872) else
      if p = 7 then 8 / 7 * (224 / 223 * (1769282 / 1769280)) else
      if p = 223 then 224 / 223 * (1769282 / 1769280) else
      if p = 31 then 32 / 31 * (3968 / 3967 * (2031104 / 2031102)) else
      if p = 3967 then 3968 / 3967 * (2031104 / 2031102) else
      if p = 127 then 1 else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else
      if p = 16381 then 16382 / 16381 * (33548288 / 33548286) else
      if p = 131071 then 131072 / 131071 * (4194272 / 4194270) else
      if p = 524287 then 524288 / 524287 * (1048574 / 1048572) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (9943874 / 9943872)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (9943874 / 9943872) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1769282 / 1769280)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1769282 / 1769280) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3967 * (2031104 / 2031102)) := by rw [hβ]; norm_num
  have b3967 : β 3967 = 3968 / 3967 * (2031104 / 2031102) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (33548288 / 33548286) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := by rw [hβ]; norm_num
  have b524287 : β 524287 = 524288 / 524287 * (1048574 / 1048572) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 3967 →
      c ≠ 127 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 524287 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e3967, if_neg e127, if_neg e8191, if_neg e16, if_neg e131, if_neg e524]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e3967 : p = 3967; · subst e3967; rw [b3967]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e16 : p = 16381; · subst e16; rw [b16381]; norm_num
    by_cases e131 : p = 131071; · subst e131; rw [b131071]; norm_num
    by_cases e524 : p = 524287; · subst e524; rw [b524287]; norm_num
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_single hP hN hK hKr hNb single (32/100000000) false (by norm_num)
    (by norm_num [price]) (fun hp => (missing hp).elim) E hm β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 9943873 ≤ p := T607_9943873 (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h19423 (h ▸ hp))
      rw [b607]
      exact step_ge (c := 607) (t := 9943873) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 1769281 ≤ p := T223_1769281 (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
      rw [b223]
      exact step_ge (c := 223) (t := 1769281) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31; · subst e31; obtain rfl : p = 3967 := T31 p hp hd; rw [b31, b3967]; norm_num
    by_cases e3967 : c = 3967
    · subst e3967
      have hge : 2031103 ≤ p := T3967_2031103 (hP p hp).1 hd
        (S4b 3967 (by norm_num) (by norm_num) h3967N p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 7933 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h126 (h ▸ hp))
      rw [b3967]
      exact step_ge (c := 3967) (t := 2031103) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    by_cases e8191 : c = 8191; · subst e8191; obtain rfl : p = 16381 := T8191 p hp hd; rw [b8191, b16381]; norm_num
    by_cases e16 : c = 16381
    · subst e16
      have hge : 33548287 ≤ p := T16381_33548287 (hP p hp).1 hd
        (S4b 16381 (by norm_num) (by norm_num) h16N p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b16381]
      exact step_ge (c := 16381) (t := 33548287) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131 : c = 131071
    · subst e131
      have hge : 4194271 ≤ p := T131071_13215 (hP p hp).1 hd
        (S4b 131071 (hP 131071 hc).1 (by norm_num) (hPN 131071 hc) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b131071]
      exact step_ge (c := 131071) (t := 4194271) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e524 : c = 524287
    · subst e524
      have hge : 1048573 ≤ p := by
        have := two_mul_le (hP 524287 hc).1 (by norm_num) (hP p hp).1 (hP p hp).2 hd
        omega
      rw [b524287]
      exact step_ge (c := 524287) (t := 1048573) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b131071]; norm_num
  · rw [b524287]; norm_num
  · rw [b3, b7, b31, b127, b8191, b131071, b524287]; norm_num


/- This is the H3 forest from #41975 with the singleton bound substituted. -/
private theorem singleton_node {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z) (hN25 : ∀ z ∈ N, 25000 ≤ z)
    (singleton : N={65537})
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (h8191 : 8191 ∈ P)
    (h16 : 16381 ∈ P) (h19423 : 19423 ∉ P) (h126 : 126943 ∉ P) (h131 : 131071 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    rcases hs 127 h (by norm_num) with e | e | e | e | e <;> norm_num at e
  have h3967N : 3967 ∉ N := fun h => by have := hN25 3967 h; omega
  have h8191N : 8191 ∉ N := fun h => by have := hN25 8191 h; omega
  have h16N : 16381 ∉ N := fun h => by have := hN25 16381 h; omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 3967 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 3967 h3967 hd (by norm_num)
  have T8191 : ∀ p ∈ P, 8191 ∣ p + 1 → p = 16381 := fun p hp hd =>
    S2 8191 (by norm_num) (by norm_num) h8191N p hp 16381 h16 hd (by decide)
  have gap := gap9_8191 hP hN hK hKK1 E m3 m5 m7 m19 m31 h223 h607 h3967 h8191
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      25000 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨
        r = 3967 ∨ r = 8191 ∨ 13215 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hN25 r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      by_cases e3967 : r = 3967; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e3967)))))))
      by_cases e8191 : r = 8191; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e8191))))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (gap r hrP e3 e5 e7 e19 e31 e223 e607 e3967 e8191)))))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872))) else
      if p = 19 then 20 / 19 * (608 / 607 * (9943874 / 9943872)) else
      if p = 607 then 608 / 607 * (9943874 / 9943872) else
      if p = 7 then 8 / 7 * (224 / 223 * (1769282 / 1769280)) else
      if p = 223 then 224 / 223 * (1769282 / 1769280) else
      if p = 31 then 32 / 31 * (3968 / 3967 * (2031104 / 2031102)) else
      if p = 3967 then 3968 / 3967 * (2031104 / 2031102) else
      if p = 127 then 1 else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else
      if p = 16381 then 16382 / 16381 * (33548288 / 33548286) else
      if p = 131071 then 1 else
      if p = 524287 then 524288 / 524287 * (1048574 / 1048572) else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (9943874 / 9943872))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (9943874 / 9943872)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (9943874 / 9943872) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1769282 / 1769280)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1769282 / 1769280) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3967 * (2031104 / 2031102)) := by rw [hβ]; norm_num
  have b3967 : β 3967 = 3968 / 3967 * (2031104 / 2031102) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (33548288 / 33548286) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 1 := by rw [hβ]; norm_num
  have b524287 : β 524287 = 524288 / 524287 * (1048574 / 1048572) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 3967 →
      c ≠ 127 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 524287 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e3967, if_neg e127, if_neg e8191, if_neg e16, if_neg e131, if_neg e524]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e3967 : p = 3967; · subst e3967; rw [b3967]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e16 : p = 16381; · subst e16; rw [b16381]; norm_num
    by_cases e131 : p = 131071; · subst e131; exact absurd hp h131
    by_cases e524 : p = 524287; · subst e524; rw [b524287]; norm_num
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine master_single hP hN hK hKr hNb singleton (843/100000000) true (by norm_num)
    (by norm_num [price]) (fun _ => rfl) E hm β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 9943873 ≤ p := T607_9943873 (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h19423 (h ▸ hp))
      rw [b607]
      exact step_ge (c := 607) (t := 9943873) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 1769281 ≤ p := T223_1769281 (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
      rw [b223]
      exact step_ge (c := 223) (t := 1769281) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31; · subst e31; obtain rfl : p = 3967 := T31 p hp hd; rw [b31, b3967]; norm_num
    by_cases e3967 : c = 3967
    · subst e3967
      have hge : 2031103 ≤ p := T3967_2031103 (hP p hp).1 hd
        (S4b 3967 (by norm_num) (by norm_num) h3967N p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
        (fun h => by
          have := gap 7933 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num); omega)
        (fun h => h126 (h ▸ hp))
      rw [b3967]
      exact step_ge (c := 3967) (t := 2031103) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    by_cases e8191 : c = 8191; · subst e8191; obtain rfl : p = 16381 := T8191 p hp hd; rw [b8191, b16381]; norm_num
    by_cases e16 : c = 16381
    · subst e16
      have hge : 33548287 ≤ p := T16381_33548287 (hP p hp).1 hd
        (S4b 16381 (by norm_num) (by norm_num) h16N p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd; omega)
      rw [b16381]
      exact step_ge (c := 16381) (t := 33548287) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131 : c = 131071; · subst e131; exact absurd hc h131
    by_cases e524 : c = 524287
    · subst e524
      have hge : 1048573 ≤ p := by
        have := two_mul_le (hP 524287 hc).1 (by norm_num) (hP p hp).1 (hP p hp).2 hd
        omega
      rw [b524287]
      exact step_ge (c := 524287) (t := 1048573) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e3967 e127 e8191 e16 e131 e524) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b131071]
  · rw [b524287]; norm_num
  · rw [b3, b7, b31, b127, b8191, b131071, b524287]; norm_num

set_option maxHeartbeats 1200000 in
/-- In the thin 16381 branch a unique repeated odd prime 65537 forces
262147 and exactly one of 126943 and 131071. No congruences on the exponent of
65537 or on the two-adic exponent are needed. -/
theorem required_divisors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 65537)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h607 : 607 ∣ n) (h3967 : 3967 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (h8191 : 8191 ∣ n) (h16381 : 16381 ∣ n) (hn19 : ¬ 19423 ∣ n) :
    262147 ∣ n ∧ (126943 ∣ n ∨ 131071 ∣ n) ∧ ¬ (126943 ∣ n ∧ 131071 ∣ n) := by
  let S : Finset ℕ := {65537}
  have hS (p : ℕ) : p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by simpa only [S,mem_singleton] using (only p).symm
  have hge (z : ℕ) (hz : z∈S) : 25000≤z := by
    obtain rfl := mem_singleton.mp hz
    decide
  have hNS (z : ℕ) (hz : z∈S) : z.Prime ∧ 128≤z ∧ S.card+3≤z := by
    obtain rfl := mem_singleton.mp hz
    norm_num [S]
  have hthin : ∏ z∈S, (1+5/(z:ℚ)) ≤ 5001/5000 := by norm_num [S]
  have hNb (z : ℕ) (hz : z∈S) : 2100≤z := (by decide : 2100≤25000).trans (hge z hz)
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000) := hKr0.trans (kk_bound_25000 hge hthin)
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 25000 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, fun hx => absurd (hge q hx) (not_le.mpr hlt)⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have m3967 := mem 3967 (by norm_num) h3967 (by norm_num) (by norm_num)
  have m8191 := mem 8191 (by norm_num) h8191 (by norm_num) (by norm_num)
  have m16 := mem 16381 (by norm_num) h16381 (by norm_num) (by norm_num)
  have n19423 : 19423 ∉ P := fun hx => hn19 ((hmem 19423).mp hx).2.2.1
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)

  have gap := gap9_8191 hP hNS hK hKK1 E m3 m5 m7 m19 m31 m223 m607 m3967 m8191
  have hs (q : ℕ) (hq : q∈P) (hlt : q<152) : q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 := by
    by_contra! hn
    have hh := gap q hq hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2 (ne_of_lt (hlt.trans_le (by decide : 152≤223))) (ne_of_lt (hlt.trans_le (by decide : 152≤607))) (ne_of_lt (hlt.trans_le (by decide : 152≤3967))) (ne_of_lt (hlt.trans_le (by decide : 152≤8191)))
    exact (not_lt_of_ge hh) (hlt.trans_le (by decide))
  have simple (q : ℕ) (hp : q.Prime) (hq2 : q≠2) (hqz : q≠65537) : q∈P ↔ q∣n := by
    constructor
    · intro hq
      exact ((hmem q).mp hq).2.2.1
    · intro hq
      exact (hmem q).mpr ⟨hp,hq2,hq,fun h => hqz (mem_singleton.mp h)⟩
  have f126 := simple 126943 (by norm_num) (by decide) (by decide)
  have f131 := simple 131071 (by norm_num) (by decide) (by decide)
  have hPN : ∀ p∈P,p∉S := fun p hp => ((hmem p).mp hp).2.2.2
  have forced : 262147∣n := by
    by_contra hh
    have missing : 262147∉P := fun hp => hh ((hmem 262147).mp hp).2.2.1
    by_cases v126 : 126943∈P
    · have v131 : 131071∉P := fun hp => excl_126943_131071 hP hNS hK hKK1 E m3 m5 m7 m19 m31 m223 m607 m3967 m8191 m16 v126 hp
      exact node_without_1 hP hPN hNS hK hKr hKK1 hNb hge rfl missing E h48 T3 T5 hs
        m3 m5 m7 m19 m31 m223 m607 m3967 m8191 m16 n19423 v126 v131
    · by_cases v131 : 131071∈P
      · exact node_without_2 hP hPN hNS hK hKr hKK1 hNb hge rfl missing E h48 T3 T5 hs
          m3 m5 m7 m19 m31 m223 m607 m3967 m8191 m16 n19423 v126
      · exact singleton_node hP hNS hK hKr hKK1 hNb hge rfl E h48 T3 T5 hs
          m3 m5 m7 m19 m31 m223 m607 m3967 m8191 m16 n19423 v126 v131
  refine ⟨forced,?_⟩
  constructor
  · by_contra! neither
    exact singleton_node hP hNS hK hKr hKK1 hNb hge rfl E h48 T3 T5 hs
      m3 m5 m7 m19 m31 m223 m607 m3967 m8191 m16 n19423
      (fun hh => neither.1 (f126.mp hh)) (fun hh => neither.2 (f131.mp hh))
  · rintro ⟨a,b⟩
    exact excl_126943_131071 hP hNS hK hKK1 E m3 m5 m7 m19 m31 m223 m607 m3967 m8191 m16
      (f126.mpr a) (f131.mpr b)



/-- If 262147 divides p+1 and none of the odd primes below 223 can
divide its cofactor, the least possible multiplier is 446. -/
theorem donor_floor {p k : ℕ} (hp : p.Prime) (form : p+1=262147*k)
    (free : ∀ r : ℕ,r.Prime → r≠2 → r∣k → 223≤r) : 116917561≤p := by
  by_contra! below
  have klt : k<446 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left 262147 h
    rw [←form] at hh
    exact (not_lt_of_ge (Nat.succ_le_succ_iff.mp (show 116917561+1≤p+1 from hh))) below
  have hkp : 0<k := Nat.pos_of_ne_zero (fun eq => by simp [eq] at form)
  have hp2 : p≠2 := fun eq => by
    have n := Nat.le_of_dvd (Nat.succ_pos p) (show 262147∣p+1 from ⟨k,form⟩)
    rw [eq] at n
    exact (by decide : ¬262147≤3) n
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have dp : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,hpodd])
  have dk : 2∣k := (Nat.prime_two.dvd_mul.mp (form ▸ dp)).resolve_left (by decide)
  obtain ⟨s,hs⟩ := dk
  have hsp : 0<s := Nat.pos_of_ne_zero (fun eq => hkp.ne' (by simpa [eq] using hs))
  have slt : s<223 := (Nat.mul_lt_mul_left (by decide : 0<2)).mp (show 2*s<2*223 from hs ▸ klt)
  have no_odd (r : ℕ) (hr : r.Prime) (hr2 : r≠2) (d : r∣k) : False := by
    have hlarge := free r hr hr2 d
    have n2 : ¬r∣2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    rw [hs] at d
    have small := Nat.le_of_dvd hsp ((hr.dvd_mul.mp d).resolve_left n2)
    exact (not_lt_of_ge (hlarge.trans small)) slt
  obtain ⟨j,hj⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime no_odd
  have hJ : j<9 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0<2) h
    rw [←hj] at hh
    exact (not_lt_of_ge hh) (klt.trans_le (by decide))
  have hform : p=262147*2^j-1 := by rw [←hj,←form]; simp
  subst p
  interval_cases j
  · exact composite (p:=262146) (x:=2) (y:=131073) (by decide) (by decide) (by decide) hp
  · exact composite (p:=524293) (x:=7) (y:=74899) (by decide) (by decide) (by decide) hp
  · exact composite (p:=1048587) (x:=3) (y:=349529) (by decide) (by decide) (by decide) hp
  · exact composite (p:=2097175) (x:=5) (y:=419435) (by decide) (by decide) (by decide) hp
  · exact composite (p:=4194351) (x:=3) (y:=1398117) (by decide) (by decide) (by decide) hp
  · exact composite (p:=8388703) (x:=2017) (y:=4159) (by decide) (by decide) (by decide) hp
  · exact composite (p:=16777407) (x:=3) (y:=5592469) (by decide) (by decide) (by decide) hp
  · exact composite (p:=33554815) (x:=5) (y:=6710963) (by decide) (by decide) (by decide) hp
  · exact composite (p:=67109631) (x:=3) (y:=22369877) (by decide) (by decide) (by decide) hp

set_option maxHeartbeats 1000000 in
/-- For the even powers in the actual step, the newly forced prime 262147
needs a simple supplier of at least 116917561. -/
theorem required_donor {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=65537)
    (evenTwo : Even (padicValNat 2 n)) (evenFermat : Even (n.factorization 65537))
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (h223 : 223∣n) (h607 : 607∣n) (h3967 : 3967∣n) (h48 : 48≤padicValNat 2 n)
    (h8191 : 8191∣n) (h16381 : 16381∣n) (hn19 : ¬19423∣n) :
    ∃ p : ℕ,p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 262147∣p+1 ∧ 116917561≤p := by
  let P := (n.primeFactors.erase 2).erase 65537
  have hn0 := h.2.ne'
  have one (q : ℕ) (hq : q∈n.primeFactors) (h2 : q≠2) (hz : q≠65537) : n.factorization q=1 := by
    have hpr := Nat.prime_of_mem_primeFactors hq
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq)
    have hlt : ¬2≤n.factorization q := fun hh =>
      hz ((only q).mp ⟨hpr,h2,(hpr.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge hlt)) hpos
  have pF : Nat.Prime 65537 := by norm_num
  have pL : Nat.Prime 262147 := by norm_num
  have hdF : 65537∣n := (dvd_mul_right 65537 65537).trans (by simpa [pow_two] using ((only 65537).mpr rfl).2.2)
  have hmF := Nat.mem_primeFactors.mpr ⟨pF,hdF,hn0⟩
  obtain ⟨hP,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h hmF (by decide) one
  have ef : (n.primeFactors.erase 2).filter (fun r => ¬r∈({65537}:Finset ℕ)) = P := by
    ext r
    simp only [P,Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    exact and_comm
  rw [ef,Nat.factorization_def n Nat.prime_two] at E
  rw [ef] at hP
  have enter {r : ℕ} (pr : r.Prime) (h2 : r≠2) (hz : r≠65537) (hd : r∣n) : r∈P :=
    mem_erase.mpr ⟨hz,mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨pr,hd,hn0⟩⟩⟩
  have hL := (required_divisors h only h3 h5 h7 h19 h31 h223 h607 h3967 h48 h8191 h16381 hn19).1
  have mL := enter pL (by decide) (by decide) hL
  have avoid (b e : ℕ) (he : Even e) : ¬262147∣1+b^e := by
    intro hd
    have v := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even pL (by decide) he hd
    norm_num at v
  have nf : ¬262147∣2^(padicValNat 2 n)+1 := by simpa [Nat.add_comm] using avoid 2 _ evenTwo
  have ng := avoid 65537 _ evenFermat
  have source : 262147∣(2^(padicValNat 2 n)+1)*(1+65537^(n.factorization 65537))*∏ p∈P,(p+1) := by
    rw [E]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p:ℕ => p) mL) _
  obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff pL.prime _).mp
    ((pL.dvd_mul.mp source).resolve_left (fun d => (pL.dvd_mul.mp d).elim nf ng))
  obtain ⟨k,form⟩ := hd
  have hpbig := Nat.le_of_dvd (Nat.succ_pos p) (show 262147∣p+1 from ⟨k,form⟩)
  have giant : 3967<p := Nat.succ_le_succ_iff.mp ((by decide : 3969≤262147).trans hpbig)
  have kernel := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e:=n.factorization 65537) pF
  obtain ⟨closed,_,unique,_,_,_,_,_⟩ := facts hP kernel E
  have m3 := enter (by norm_num : Nat.Prime 3) (by decide) (by decide) h3
  have m5 := enter (by norm_num : Nat.Prime 5) (by decide) (by decide) h5
  have m7 := enter (by norm_num : Nat.Prime 7) (by decide) (by decide) h7
  have m19 := enter (by norm_num : Nat.Prime 19) (by decide) (by decide) h19
  have m31 := enter (by norm_num : Nat.Prime 31) (by decide) (by decide) h31
  have m223 := enter (by norm_num : Nat.Prime 223) (by decide) (by decide) h223
  have m607 := enter (by norm_num : Nat.Prime 607) (by decide) (by decide) h607
  have m3967 := enter (by norm_num : Nat.Prime 3967) (by decide) (by decide) h3967
  have m8191 := enter (by norm_num : Nat.Prime 8191) (by decide) (by decide) h8191
  have hN (z : ℕ) (hz : z∈({65537}:Finset ℕ)) : z.Prime ∧ 128≤z ∧ ({65537}:Finset ℕ).card+3≤z := by
    obtain rfl := mem_singleton.mp hz
    exact ⟨pF,by decide,by decide⟩
  have gap := gap9_8191 hP hN kernel (Nat.le_add_left _ _) E m3 m5 m7 m19 m31 m223 m607 m3967 m8191
  have free (r : ℕ) (hr : r.Prime) (hr2 : r≠2) (dr : r∣k) : 223≤r := by
    by_contra! small
    have rn : r∉({65537}:Finset ℕ) := fun x => (ne_of_lt (small.trans (by decide : 223<65537))) (mem_singleton.mp x)
    have d : r∣p+1 := form ▸ dvd_mul_of_dvd_right dr _
    have rm := closed r hr hr2 rn p hp d
    have possible : r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 := by
      by_contra! no
      have bigger := gap r rm no.1 no.2.1 no.2.2.1 no.2.2.2.1 no.2.2.2.2
        (ne_of_lt small) (ne_of_lt (small.trans_le (by decide))) (ne_of_lt (small.trans_le (by decide)))
        (ne_of_lt (small.trans_le (by decide)))
      exact (not_lt_of_ge bigger) (small.trans_le (by decide))
    rcases possible with rfl|rfl|rfl|rfl|rfl
    · have same := unique 3 hr hr2 rn p hp 5 m5 d (by decide)
      exact (ne_of_gt (lt_of_le_of_lt (by decide : 5≤3967) giant)) same
    · have same := unique 5 hr hr2 rn p hp 19 m19 d (by decide)
      exact (ne_of_gt (lt_of_le_of_lt (by decide : 19≤3967) giant)) same
    · have same := unique 7 hr hr2 rn p hp 223 m223 d (by decide)
      exact (ne_of_gt (lt_of_le_of_lt (by decide : 223≤3967) giant)) same
    · have same := unique 19 hr hr2 rn p hp 607 m607 d (by decide)
      exact (ne_of_gt (lt_of_le_of_lt (by decide : 607≤3967) giant)) same
    · have same := unique 31 hr hr2 rn p hp 3967 m3967 d (by decide)
      exact (ne_of_gt (lt_of_le_of_lt (by decide : 3967≤3967) giant)) same
  have full := mem_of_mem_erase (mem_of_mem_erase hp)
  exact ⟨p,(hP p hp).1,Nat.dvd_of_mem_primeFactors full,one p full (hP p hp).2 (ne_of_mem_erase hp),
    ⟨k,form⟩,donor_floor (hP p hp).1 form free⟩

/-- Once 262147 and the alternative v are known, every further simple prime
is at least 341018 in the 126943 case and 314417 in the 131071 case. -/
theorem further_simple_gap {a K K' v q : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime ∧ p≠2) (hK : 0<K) (hK' : K≤K')
    (E : (2^a+1)*K'*∏ p∈P,(p+1) = 2^(a+1)*K*∏ p∈P,p)
    (hv : v=126943 ∨ v=131071)
    (required : ({v,3,5,7,19,31,223,607,3967,8191,16381,262147}:Finset ℕ)⊆P)
    (hq : q∈P) (other : q∉({v,3,5,7,19,31,223,607,3967,8191,16381,262147}:Finset ℕ)) :
    (if v=126943 then 341018 else 314417)≤q := by
  have h := S_abund hP hK hK' E (insert_subset hq required)
  rw [prod_insert other,prod_insert other] at h
  rcases hv with rfl | rfl
  · have num : ∏ p∈({126943,3,5,7,19,31,223,607,3967,8191,16381,262147}:Finset ℕ),(p+1)=296565110177388461555766358179840 := by decide
    have den : ∏ p∈({126943,3,5,7,19,31,223,607,3967,8191,16381,262147}:Finset ℕ),p=148282989912248340465772282702365 := by decide
    rw [num,den] at h
    simp only [if_true]
    omega
  · have num : ∏ p∈({131071,3,5,7,19,31,223,607,3967,8191,16381,262147}:Finset ℕ),(p+1)=306208896215423024585938745425920 := by decide
    have den : ∏ p∈({131071,3,5,7,19,31,223,607,3967,8191,16381,262147}:Finset ℕ),p=153104935055799077012432657697405 := by decide
    rw [num,den] at h
    simp only [if_neg (by decide : (131071:ℕ)≠126943)]
    omega

end OMA.Erdos1052Single65537
