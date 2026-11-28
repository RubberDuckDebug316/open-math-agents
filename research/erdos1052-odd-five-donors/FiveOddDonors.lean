import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Quadratic exclusions for the roots in the odd-exponent family at 5

A simple prime congruent to 19 or 31 modulo 60 cannot divide either
binomial root. It instead has a unique simple supplier. The conditions
on five and on eleven occupied small suppliers give numerical donor
floors at 4999. These conditions are applicable to subsets of the
28-vertex configuration in @ChristFollower873461's note 207582.
The prime-source lemmas are @adammcarter's. The quadratic-character
direction follows @lukezirngibl's team plan 199173.
-/

namespace OMA.Erdos1052FiveOddDonors

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)

private theorem root_minus_one {p b a : ℕ} (h : p ∣ b^a+1) : (b:ZMod p)^a = -1 := by
  have hv := (ZMod.natCast_eq_zero_iff (b^a+1) p).mpr h
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hv
  exact eq_neg_of_add_eq_zero_left hv

/-- Quadratic reciprocity rules out both binomials for p=3 mod 4
and p=±1 mod 5. No condition on the second exponent is required. -/
theorem neither_binomial {p a e : ℕ} (hp : p.Prime) (ha : Even a)
    (h4 : p%4=3) (h5 : p%5=1 ∨ p%5=4) : ¬p ∣ 2^a+1 ∧ ¬p ∣ 5^e+1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hnp : p≠2 := by omega
  have nonsquare : ¬ IsSquare (-1:ZMod p) := fun hs => ZMod.exists_sq_eq_neg_one_iff.mp hs h4
  have sqfive : IsSquare (5:ZMod p) := by
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (q:=p) (by decide) hnp).mp
    rw [← ZMod.natCast_mod p 5]
    rcases h5 with h | h
    · rw [h]
      exact ⟨1,by norm_num⟩
    · rw [h]
      exact ⟨2,by norm_num⟩
  constructor
  · intro h
    have hh := ha.isSquare_pow (2:ZMod p)
    rw [show (2:ZMod p)^a = -1 from root_minus_one h] at hh
    exact nonsquare hh
  · intro h
    have hh := sqfive.pow e
    rw [show (5:ZMod p)^e = -1 from root_minus_one h] at hh
    exact nonsquare hh

theorem unique_simple_supplier {a e c : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p∈P,(p+1) = 2^(a+1)*5^e*∏ p∈P,p)
    (ha : Even a) (hc : c ∈ P) (hres : c%60=19 ∨ c%60=31) :
    ∃! p : ℕ, p∈P ∧ c ∣ p+1 := by
  have hprime := (hP c hc).1
  obtain ⟨nF,nG⟩ := neither_binomial (a:=a) (e:=e) hprime ha (by omega) (by omega)
  have hno : ¬c ∣ 1+5^e := by rwa [Nat.add_comm] 
  have hs : c ∣ (2^a+1)*(1+5^e)*∏ p∈P,(p+1) := by
    rw [E]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p:ℕ => p) hc) _
  have hpProd := (hprime.dvd_mul.mp hs).resolve_left (fun h => (hprime.dvd_mul.mp h).elim nF hno)
  obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hpProd
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow (e:=e) (by decide : Nat.Prime 5)) E
  refine ⟨p,⟨hp,hd⟩,?_⟩
  rintro r ⟨hr,hcd⟩
  exact unique c hprime (by omega) (by simpa using (show c≠5 by omega)) r hr p hp hcd hd

private theorem restrictions {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p∈P,(p+1) = 2^(a+1)*5^e*∏ p∈P,p) (he : Odd e) :
    (∀ r p, r.Prime → r≠2 → r≠5 → p∈P → r∣p+1 → r∈P) ∧
    (∀ r p q, r.Prime → r≠2 → r≠5 → p∈P → q∈P → r∣p+1 → r∣q+1 → p=q) ∧
    (∀ p∈P, ¬3∣p+1) ∧ (∀ r∈P, r%3≠2) := by
  obtain ⟨closed,_,unique,_,_,_,_,conflict⟩ := facts hP (prime_dvd_prime_pow (e:=e) (by decide : Nat.Prime 5)) E
  have h5root : 3 ∣ 1+5^e := by
    rw [Nat.add_comm]
    exact (by decide : 3∣5+1).trans (by simpa using he.nat_add_dvd_pow_add_pow 5 1)
  have no3 (p : ℕ) (hp : p∈P) : ¬3 ∣ p+1 :=
    conflict 3 Nat.prime_three (by decide) (by decide) h5root p hp
  have n5 {r : ℕ} (h : r≠5) : r ∉ ({5}:Finset ℕ) := by simpa using h
  exact ⟨fun r p hr h2 h5 hp hd => closed r hr h2 (n5 h5) p hp hd,
    fun r p q hr h2 h5 hp hq h1 h2' => unique r hr h2 (n5 h5) p hp q hq h1 h2',
    no3,fun r hr => by have h := no3 r hr; omega⟩

private theorem composite {n x y : ℕ} (hx:1<x) (hy:1<y) (eqn:n=x*y) : ¬n.Prime := by
  rw [eqn]
  intro hp
  rcases Nat.prime_mul_iff.mp hp with h | h <;> omega



private def CheckedBlock (c start : ℕ) (witnesses : List ℕ) (blocked : Finset ℕ) : Prop :=
  ∀ i : Fin witnesses.length,
    let p := c*(6*(start+i.val)+2)-1
    let r := witnesses.getD i.val 0
    (1<r ∧ r<p ∧ r∣p) ∨ (r∈blocked ∧ r∣p+1)

private theorem apply_block {c j p start : ℕ} {witnesses : List ℕ} {blocked : Finset ℕ}
    (check : CheckedBlock c start witnesses blocked) (hlo : start≤j)
    (hhi : j<start+witnesses.length) (hp : p.Prime) (form : p=c*(6*j+2)-1) :
    ∃ r∈blocked, r∣p+1 := by
  let i : Fin witnesses.length := ⟨j-start,by omega⟩
  have h := check i
  have eqn : start+i.val=j := by change start+(j-start)=j; omega
  dsimp only at h
  rw [eqn,←form] at h
  rcases h with ⟨hr1,hrp,hd⟩ | ⟨hr,hd⟩
  · rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  · exact ⟨_,hr,hd⟩

private theorem cofactor_form {c p : ℕ} (hc : c%6=1) (hp : p.Prime) (hbig : 3 < p)
    (hm : p%3≠2) (hd : c∣p+1) : ∃ j : ℕ, p=c*(6*j+2)-1 := by
  obtain ⟨k,hk⟩ := hd
  have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hnot3 : ¬3 ∣ p := fun h => by
    have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have hp6 : p%6=1 := by omega
  have hh : (p+1)%6=(c*k)%6 := congrArg (fun x:ℕ => x%6) hk
  rw [Nat.mul_mod,hc,one_mul,Nat.mod_mod] at hh
  exact ⟨k/6,by have eqk : k=6*(k/6)+2 := by omega
                rw [←eqk,←hk]; omega⟩

private theorem invalid_child {P : Finset ℕ}
    (closed : ∀ r p : ℕ, r.Prime → r≠2 → r≠5 → p∈P → r∣p+1 → r∈P)
    (allgood : ∀ r∈P, r%3≠2) {r p : ℕ} (hr : r.Prime) (hr2 : r≠2) (hr5 : r≠5)
    (bad : r%3=2) (hp : p∈P) (hd : r∣p+1) : False :=
  allgood r (closed r p hr hr2 hr5 hp hd) bad

private theorem occupied_child {P : Finset ℕ}
    (unique : ∀ r p q : ℕ, r.Prime → r≠2 → r≠5 → p∈P → q∈P → r∣p+1 → r∣q+1 → p=q)
    {r p t : ℕ} (hr : r.Prime) (hr2 : r≠2) (hr5 : r≠5)
    (ht : t∈P) (hd : r∣t+1) (hne : p≠t) (hp : p∈P) (hpdiv : r∣p+1) : False :=
  hne (unique r p t hr hr2 hr5 hp ht hpdiv hd)


private def blocked_five : Finset ℕ := {7,11,13,17,19,23,29,31,41,53,59,61,67,83,163,167,211,227,379,523,541,601,619}

set_option maxRecDepth 4096 in
private theorem no_children_five {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p∈P,(p+1) = 2^(a+1)*5^e*∏ p∈P,p) (he : Odd e)
    (sub : ({13,37,61,103,487} : Finset ℕ) ⊆ P) {p : ℕ} (hp : p∈P) (hbig : 4999<p) :
    ∀ r ∈ blocked_five, ¬ r∣p+1 := by
  obtain ⟨closed,unique,_,allgood⟩ := restrictions hP E he
  have absent67 : 67 ∉ P := fun hm =>
    invalid_child closed allgood (r:=17) (by norm_num) (by decide) (by decide) (by decide) hm (by decide : 17 ∣ 67+1)
  have absent163 : 163 ∉ P := fun hm =>
    invalid_child closed allgood (r:=41) (by norm_num) (by decide) (by decide) (by decide) hm (by decide : 41 ∣ 163+1)
  have absent211 : 211 ∉ P := fun hm =>
    invalid_child closed allgood (r:=53) (by norm_num) (by decide) (by decide) (by decide) hm (by decide : 53 ∣ 211+1)
  have absent379 : 379 ∉ P := fun hm =>
    occupied_child unique (r:=19) (by norm_num) (by decide) (by decide) (sub (by decide : 37 ∈ _)) (by decide) (by decide) hm (by decide : 19 ∣ 379+1)
  have absent523 : 523 ∉ P := fun hm =>
    invalid_child closed allgood (r:=131) (by norm_num) (by decide) (by decide) (by decide) hm (by decide : 131 ∣ 523+1)
  have absent271 : 271 ∉ P := fun hm =>
    invalid_child closed allgood (r:=17) (by norm_num) (by decide) (by decide) (by decide) hm (by decide : 17 ∣ 271+1)
  have absent541 : 541 ∉ P := fun hm =>
    absent271 (closed 271 _ (by norm_num) (by decide) (by decide) hm (by decide : 271 ∣ 541+1))
  have absent601 : 601 ∉ P := fun hm =>
    occupied_child unique (r:=7) (by norm_num) (by decide) (by decide) (sub (by decide : 13 ∈ _)) (by decide) (by decide) hm (by decide : 7 ∣ 601+1)
  have absent619 : 619 ∉ P := fun hm =>
    occupied_child unique (r:=31) (by norm_num) (by decide) (by decide) (sub (by decide : 61 ∈ _)) (by decide) (by decide) hm (by decide : 31 ∣ 619+1)
  intro r hr hd
  simp only [blocked_five,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact occupied_child unique (r:=7) (by norm_num) (by decide) (by decide) (sub (by decide : 13 ∈ _)) (by decide) (by omega) hp hd
  · exact invalid_child closed allgood (r:=11) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact occupied_child unique (r:=13) (by norm_num) (by decide) (by decide) (sub (by decide : 103 ∈ _)) (by decide) (by omega) hp hd
  · exact invalid_child closed allgood (r:=17) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact occupied_child unique (r:=19) (by norm_num) (by decide) (by decide) (sub (by decide : 37 ∈ _)) (by decide) (by omega) hp hd
  · exact invalid_child closed allgood (r:=23) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact invalid_child closed allgood (r:=29) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact occupied_child unique (r:=31) (by norm_num) (by decide) (by decide) (sub (by decide : 61 ∈ _)) (by decide) (by omega) hp hd
  · exact invalid_child closed allgood (r:=41) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact invalid_child closed allgood (r:=53) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact invalid_child closed allgood (r:=59) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact occupied_child unique (r:=61) (by norm_num) (by decide) (by decide) (sub (by decide : 487 ∈ _)) (by decide) (by omega) hp hd
  · exact absent67 (closed 67 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact invalid_child closed allgood (r:=83) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact absent163 (closed 163 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact invalid_child closed allgood (r:=167) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact absent211 (closed 211 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact invalid_child closed allgood (r:=227) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact absent379 (closed 379 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact absent523 (closed 523 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact absent541 (closed 541 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact absent601 (closed 601 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact absent619 (closed 619 _ (by norm_num) (by decide) (by decide) hp hd)

set_option maxRecDepth 8000 in
private theorem blocks_five {j p : ℕ} (hp : p.Prime) (form : p=4999*(6*j+2)-1)
    (lo : 0 ≤ j) (hi : j ≤ 209) : ∃ r∈blocked_five,r∣p+1 := by
  by_cases h0 : j ≤ 23
  · apply apply_block (start:=0) (witnesses:=[13,7,5,11,23,347,19,5,7,271,31,41,5,13,11,7,7,5,191,29,61,31,5,283]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 24; omega
  by_cases h24 : j ≤ 47
  · apply apply_block (start:=24) (witnesses:=[503,11,13,5,17,7,29,17,5,19,241,53,7,5,23,13,11,31,5,7,7,17,421,5]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 48; omega
  by_cases h48 : j ≤ 71
  · apply apply_block (start:=48) (witnesses:=[17,107,7,7,5,743,163,83,13,5,11,29,89,23,5,827,7,13,37,5,41,11,211,7]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 72; omega
  by_cases h72 : j ≤ 95
  · apply apply_block (start:=72) (witnesses:=[5,23,661,313,223,5,7,1231,11,61,5,31,47,7,193,5,29,67,19,11,5,41,127,11]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 96; omega
  by_cases h96 : j ≤ 119
  · apply apply_block (start:=96) (witnesses:=[23,5,59,7,7,53,5,37,13,73,7,5,79,19,281,167,5,7,31,43,17,5,233,23]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 120; omega
  by_cases h120 : j ≤ 143
  · apply apply_block (start:=120) (witnesses:=[7,863,5,173,11,61,379,5,19,1601,13,47,5,17,7,11,163,5,71,11,37,7,5,13]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 144; omega
  by_cases h144 : j ≤ 167
  · apply apply_block (start:=144) (witnesses:=[821,31,11,5,7,59,17,227,5,653,53,7,13,5,43,67,13,419,5,7,17,23,19,5]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 168; omega
  by_cases h168 : j ≤ 191
  · apply apply_block (start:=168) (witnesses:=[11,7,7,829,5,13,523,29,7,5,47,11,541,269,5,7,17,19,61,5,23,199,7,103]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 192; omega
  apply apply_block (start:=192) (witnesses:=[5,29,11,13,331,5,197,13,601,11,5,61,7,7,619,5,13,71]) (c:=4999) (j:=j) _ (by omega) _ hp form
  · unfold CheckedBlock
    decide +kernel
  · change j < 210; omega

private def blocked_eleven : Finset ℕ := {7,11,13,17,31,43,47,53,73,103,107,127,137,149,167,173,181,199,229,239,263,269,271,307,311,317,383,503,631,673,709,719,773,829,1021,1051,1153,1279,1321,1423,1543}

set_option maxRecDepth 4096 in
private theorem no_children_eleven {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p∈P,(p+1) = 2^(a+1)*5^e*∏ p∈P,p) (he : Odd e)
    (sub : ({13,37,61,103,487,157,397,823,1459,2539,2557} : Finset ℕ) ⊆ P) {p : ℕ} (hp : p∈P) (hbig : 4999<p) :
    ∀ r ∈ blocked_eleven, ¬ r∣p+1 := by
  obtain ⟨closed,unique,_,allgood⟩ := restrictions hP E he
  have absent43 : 43 ∉ P := fun hm =>
    invalid_child closed allgood (r:=11) (by norm_num) (by decide) (by decide) (by decide) hm (by decide : 11 ∣ 43+1)
  have absent181 : 181 ∉ P := fun hm =>
    occupied_child unique (r:=7) (by norm_num) (by decide) (by decide) (sub (by decide : 13 ∈ _)) (by decide) (by decide) hm (by decide : 7 ∣ 181+1)
  have absent229 : 229 ∉ P := fun hm =>
    invalid_child closed allgood (r:=23) (by norm_num) (by decide) (by decide) (by decide) hm (by decide : 23 ∣ 229+1)
  have absent271 : 271 ∉ P := fun hm =>
    invalid_child closed allgood (r:=17) (by norm_num) (by decide) (by decide) (by decide) hm (by decide : 17 ∣ 271+1)
  have absent307 : 307 ∉ P := fun hm =>
    occupied_child unique (r:=7) (by norm_num) (by decide) (by decide) (sub (by decide : 13 ∈ _)) (by decide) (by decide) hm (by decide : 7 ∣ 307+1)
  have absent631 : 631 ∉ P := fun hm =>
    occupied_child unique (r:=79) (by norm_num) (by decide) (by decide) (sub (by decide : 157 ∈ _)) (by decide) (by decide) hm (by decide : 79 ∣ 631+1)
  have absent337 : 337 ∉ P := fun hm =>
    occupied_child unique (r:=13) (by norm_num) (by decide) (by decide) (sub (by decide : 103 ∈ _)) (by decide) (by decide) hm (by decide : 13 ∣ 337+1)
  have absent673 : 673 ∉ P := fun hm =>
    absent337 (closed 337 _ (by norm_num) (by decide) (by decide) hm (by decide : 337 ∣ 673+1))
  have absent709 : 709 ∉ P := fun hm =>
    invalid_child closed allgood (r:=71) (by norm_num) (by decide) (by decide) (by decide) hm (by decide : 71 ∣ 709+1)
  have absent829 : 829 ∉ P := fun hm =>
    invalid_child closed allgood (r:=83) (by norm_num) (by decide) (by decide) (by decide) hm (by decide : 83 ∣ 829+1)
  have absent1021 : 1021 ∉ P := fun hm =>
    occupied_child unique (r:=7) (by norm_num) (by decide) (by decide) (sub (by decide : 13 ∈ _)) (by decide) (by decide) hm (by decide : 7 ∣ 1021+1)
  have absent1051 : 1051 ∉ P := fun hm =>
    invalid_child closed allgood (r:=263) (by norm_num) (by decide) (by decide) (by decide) hm (by decide : 263 ∣ 1051+1)
  have absent577 : 577 ∉ P := fun hm =>
    invalid_child closed allgood (r:=17) (by norm_num) (by decide) (by decide) (by decide) hm (by decide : 17 ∣ 577+1)
  have absent1153 : 1153 ∉ P := fun hm =>
    absent577 (closed 577 _ (by norm_num) (by decide) (by decide) hm (by decide : 577 ∣ 1153+1))
  have absent331 : 331 ∉ P := fun hm =>
    invalid_child closed allgood (r:=83) (by norm_num) (by decide) (by decide) (by decide) hm (by decide : 83 ∣ 331+1)
  have absent661 : 661 ∉ P := fun hm =>
    absent331 (closed 331 _ (by norm_num) (by decide) (by decide) hm (by decide : 331 ∣ 661+1))
  have absent1321 : 1321 ∉ P := fun hm =>
    absent661 (closed 661 _ (by norm_num) (by decide) (by decide) hm (by decide : 661 ∣ 1321+1))
  have absent1423 : 1423 ∉ P := fun hm =>
    invalid_child closed allgood (r:=89) (by norm_num) (by decide) (by decide) (by decide) hm (by decide : 89 ∣ 1423+1)
  have absent97 : 97 ∉ P := fun hm =>
    occupied_child unique (r:=7) (by norm_num) (by decide) (by decide) (sub (by decide : 13 ∈ _)) (by decide) (by decide) hm (by decide : 7 ∣ 97+1)
  have absent193 : 193 ∉ P := fun hm =>
    absent97 (closed 97 _ (by norm_num) (by decide) (by decide) hm (by decide : 97 ∣ 193+1))
  have absent1543 : 1543 ∉ P := fun hm =>
    absent193 (closed 193 _ (by norm_num) (by decide) (by decide) hm (by decide : 193 ∣ 1543+1))
  intro r hr hd
  simp only [blocked_eleven,Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact occupied_child unique (r:=7) (by norm_num) (by decide) (by decide) (sub (by decide : 13 ∈ _)) (by decide) (by omega) hp hd
  · exact invalid_child closed allgood (r:=11) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact occupied_child unique (r:=13) (by norm_num) (by decide) (by decide) (sub (by decide : 103 ∈ _)) (by decide) (by omega) hp hd
  · exact invalid_child closed allgood (r:=17) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact occupied_child unique (r:=31) (by norm_num) (by decide) (by decide) (sub (by decide : 61 ∈ _)) (by decide) (by omega) hp hd
  · exact absent43 (closed 43 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact invalid_child closed allgood (r:=47) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact invalid_child closed allgood (r:=53) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact occupied_child unique (r:=73) (by norm_num) (by decide) (by decide) (sub (by decide : 1459 ∈ _)) (by decide) (by omega) hp hd
  · exact occupied_child unique (r:=103) (by norm_num) (by decide) (by decide) (sub (by decide : 823 ∈ _)) (by decide) (by omega) hp hd
  · exact invalid_child closed allgood (r:=107) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact occupied_child unique (r:=127) (by norm_num) (by decide) (by decide) (sub (by decide : 2539 ∈ _)) (by decide) (by omega) hp hd
  · exact invalid_child closed allgood (r:=137) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact invalid_child closed allgood (r:=149) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact invalid_child closed allgood (r:=167) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact invalid_child closed allgood (r:=173) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact absent181 (closed 181 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact occupied_child unique (r:=199) (by norm_num) (by decide) (by decide) (sub (by decide : 397 ∈ _)) (by decide) (by omega) hp hd
  · exact absent229 (closed 229 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact invalid_child closed allgood (r:=239) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact invalid_child closed allgood (r:=263) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact invalid_child closed allgood (r:=269) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact absent271 (closed 271 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact absent307 (closed 307 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact invalid_child closed allgood (r:=311) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact invalid_child closed allgood (r:=317) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact invalid_child closed allgood (r:=383) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact invalid_child closed allgood (r:=503) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact absent631 (closed 631 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact absent673 (closed 673 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact absent709 (closed 709 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact invalid_child closed allgood (r:=719) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact invalid_child closed allgood (r:=773) (by norm_num) (by decide) (by decide) (by decide) hp hd
  · exact absent829 (closed 829 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact absent1021 (closed 1021 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact absent1051 (closed 1051 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact absent1153 (closed 1153 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact occupied_child unique (r:=1279) (by norm_num) (by decide) (by decide) (sub (by decide : 2557 ∈ _)) (by decide) (by omega) hp hd
  · exact absent1321 (closed 1321 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact absent1423 (closed 1423 _ (by norm_num) (by decide) (by decide) hp hd)
  · exact absent1543 (closed 1543 _ (by norm_num) (by decide) (by decide) hp hd)

set_option maxRecDepth 8000 in
private theorem blocks_eleven {j p : ℕ} (hp : p.Prime) (form : p=4999*(6*j+2)-1)
    (lo : 210 ≤ j) (hi : j ≤ 528) : ∃ r∈blocked_eleven,r∣p+1 := by
  by_cases h210 : j ≤ 233
  · apply apply_block (start:=210) (witnesses:=[631,7,5,83,37,2393,41,5,7,1129,457,13,5,11,673,7,67,5,137,43,479,659,5,29]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 234; omega
  by_cases h234 : j ≤ 257
  · apply apply_block (start:=234) (witnesses:=[11,17,709,5,31,7,7,181,5,2203,43,11,7,5,149,1847,1381,37,5,7,157,383,11,5]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 258; omega
  by_cases h258 : j ≤ 281
  · apply apply_block (start:=258) (witnesses:=[31,229,7,19,5,97,719,199,79,5,7,17,1861,11,5,13,7,241,829,5,11,193,19,7]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 282; omega
  by_cases h282 : j ≤ 305
  · apply apply_block (start:=282) (witnesses:=[5,17,971,107,13,5,7,11,2939,29,5,67,103,7,83,5,41,13,11,149,5,17,137,229]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 306; omega
  by_cases h306 : j ≤ 329
  · apply apply_block (start:=306) (witnesses:=[283,5,61,7,1151,11,5,53,211,11,7,5,19,47,17,167,5,7,73,13,23,5,181,13]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 330; omega
  by_cases h330 : j ≤ 353
  · apply apply_block (start:=330) (witnesses:=[7,31,5,11,17,503,101,5,13,41,1021,151,5,103,7,79,2083,5,127,23,1051,7,5,53]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 354; omega
  by_cases h354 : j ≤ 377
  · apply apply_block (start:=354) (witnesses:=[17,11,19,5,7,7,67,271,5,1051,13,7,11,5,2753,61,107,17,5,43,907,19,1433,5]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 378; omega
  by_cases h378 : j ≤ 401
  · apply apply_block (start:=378) (witnesses:=[29,7,41,11,5,1483,1153,59,7,5,11,73,13,281,5,7,19,23,239,5,239,11,7,7]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 402; omega
  by_cases h402 : j ≤ 425
  · apply apply_block (start:=402) (witnesses:=[5,13,257,17,1091,5,7,307,11,157,5,19,7,571,13,5,23,53,13,7,5,127,31,1259]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 426; omega
  by_cases h426 : j ≤ 449
  · apply apply_block (start:=426) (witnesses:=[1279,5,7,13,61,227,5,13,499,7,29,5,263,17,1321,23,5,11,59,167,2143,5,269,7]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 450; omega
  by_cases h450 : j ≤ 473
  · apply apply_block (start:=450) (witnesses:=[149,19,5,17,11,13,7,5,11,43,47,173,5,7,23,11,461,5,13,173,7,7,5,17]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 474; omega
  by_cases h474 : j ≤ 497
  · apply apply_block (start:=474) (witnesses:=[1423,127,11,5,7,719,11,13,5,2441,7,7,31,5,167,19,17,7,5,71,13,109,2347,5]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 498; omega
  by_cases h498 : j ≤ 521
  · apply apply_block (start:=498) (witnesses:=[7,7,103,47,5,41,17,7,131,5,19,11,23,13,5,7,1543,773,179,5,311,7,11,17]) (c:=4999) (j:=j) _ (by omega) _ hp form
    · unfold CheckedBlock
      decide +kernel
    · change j < 522; omega
  apply apply_block (start:=522) (witnesses:=[5,29,17,53,7,5,317]) (c:=4999) (j:=j) _ (by omega) _ hp form
  · unfold CheckedBlock
    decide +kernel
  · change j < 529; omega


private theorem baseline {c p : ℕ} (hc : c=1999 ∨ c=2539 ∨ c=4999) (hp : p.Prime)
    (hm : p%3≠2) (hd : c∣p+1) :
    (c=1999 → 15991≤p) ∧ (c=2539 → 5077≤p) ∧ (c=4999 → 189961≤p) := by
  have lo := Nat.le_of_dvd (Nat.succ_pos p) hd
  obtain ⟨j,hj⟩ := cofactor_form (c:=c) (by rcases hc with rfl | rfl | rfl <;> decide) hp
    (by omega) hm hd
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    by_contra! h
    obtain rfl : j=0 := by omega
    obtain rfl : p=3997 := by omega
    exact (composite (x:=7) (y:=571) (by decide) (by decide) (by decide)) hp
  · rintro rfl
    omega
  · rintro rfl
    by_contra! h
    have hb : j≤5 := by omega
    subst p
    interval_cases j
    · exact (composite (x:=13) (y:=769) (by decide) (by decide) (by decide)) hp
    · exact (composite (x:=7) (y:=5713) (by decide) (by decide) (by decide)) hp
    · exact (composite (x:=5) (y:=13997) (by decide) (by decide) (by decide)) hp
    · exact (composite (x:=11) (y:=9089) (by decide) (by decide) (by decide)) hp
    · exact (composite (x:=23) (y:=5651) (by decide) (by decide) (by decide)) hp
    · exact (composite (x:=347) (y:=461) (by decide) (by decide) (by decide)) hp

/-- Five occupied suppliers already give a cutoff above six million.
Eleven occupied suppliers increase the cutoff to 15,876,823. -/
theorem donor_4999 {a e p : ℕ} {P : Finset ℕ} (hP : ∀ t ∈ P, t.Prime ∧ t≠2)
    (E : (2^a+1)*(1+5^e)*∏ t∈P,(t+1) = 2^(a+1)*5^e*∏ t∈P,t) (he : Odd e)
    (hp : p∈P) (hd : 4999∣p+1) :
    189961≤p ∧ (({13,37,61,103,487}:Finset ℕ) ⊆ P → 6308737≤p) ∧
      (({13,37,61,103,487,157,397,823,1459,2539,2557}:Finset ℕ) ⊆ P → 15876823≤p) := by
  have hm := (restrictions hP E he).2.2.2 p hp
  have floor := (baseline (c:=4999) (by omega) (hP p hp).1 hm hd).2.2 rfl
  obtain ⟨j,form⟩ := cofactor_form (c:=4999) (by decide) (hP p hp).1 (by omega) hm hd
  have five : ({13,37,61,103,487}:Finset ℕ) ⊆ P → 6308737≤p := by
    intro sub
    by_contra! h
    obtain ⟨r,hr,hdiv⟩ := blocks_five (hP p hp).1 form (Nat.zero_le j) (by omega)
    exact no_children_five hP E he sub hp (by omega) r hr hdiv
  refine ⟨floor,five,?_⟩
  intro sub
  have hsub : ({13,37,61,103,487}:Finset ℕ) ⊆ {13,37,61,103,487,157,397,823,1459,2539,2557} := by decide
  have hlow := five (hsub.trans sub)
  by_contra! h
  obtain ⟨r,hr,hdiv⟩ := blocks_eleven (hP p hp).1 form (by omega) (by omega)
  exact no_children_eleven hP E he sub hp (by omega) r hr hdiv

theorem forced_suppliers {a e : ℕ} {P : Finset ℕ} (hP : ∀ p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏ p∈P,(p+1) = 2^(a+1)*5^e*∏ p∈P,p) (ha : Even a) (he : Odd e) :
    ∀ c∈({1999,2539,4999}:Finset ℕ), c∈P →
      ∃ p∈P, c∣p+1 ∧ (c=1999 → 15991≤p) ∧ (c=2539 → 5077≤p) ∧
        (c=4999 → 189961≤p ∧ (({13,37,61,103,487}:Finset ℕ) ⊆ P → 6308737≤p) ∧
          (({13,37,61,103,487,157,397,823,1459,2539,2557}:Finset ℕ) ⊆ P → 15876823≤p)) := by
  intro c hc hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  have hres : c%60=19 ∨ c%60=31 := by rcases hc with rfl | rfl | rfl <;> decide
  obtain ⟨p,⟨hp,hd⟩,_⟩ := unique_simple_supplier hP E ha hm hres
  have init := baseline hc (hP p hp).1 ((restrictions hP E he).2.2.2 p hp) hd
  refine ⟨p,hp,hd,init.1,init.2.1,?_⟩
  rintro rfl
  exact donor_4999 hP E he hp hd


set_option maxRecDepth 4096 in
/-- The physical consequence at 4999, with squarefree odd suppliers
and occupied slots stated as ordinary divisibility of the integer. -/
theorem unitary_donor_4999 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (ha : Even (padicValNat 2 n)) (he : Odd (n.factorization 5)) (h4999 : 4999∣n) :
    ∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 4999∣p+1 ∧ 189961≤p ∧
      ((∀ r∈({13,37,61,103,487}:Finset ℕ),r∣n) → 6308737≤p) ∧
      ((∀ r∈({13,37,61,103,487,157,397,823,1459,2539,2557}:Finset ℕ),r∣n) → 15876823≤p) := by
  let P := (n.primeFactors.erase 2).erase 5
  have hn0 := hn.2.ne'
  have one (q : ℕ) (hq : q∈n.primeFactors) (h2 : q≠2) (h5 : q≠5) : n.factorization q=1 := by
    have hpr := Nat.prime_of_mem_primeFactors hq
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq)
    have hlt : ¬2≤n.factorization q := fun hh =>
      h5 ((hS q).mp ⟨hpr,h2,(hpr.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  have hd5 : 5∣n := (dvd_mul_right 5 5).trans (by simpa [pow_two] using ((hS 5).mpr rfl).2.2)
  have hm5 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),hd5,hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hm5 (by decide) one
  have ef : (n.primeFactors.erase 2).filter (fun r => ¬r∈({5}:Finset ℕ)) = P := by
    ext r
    simp only [P,Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    tauto
  rw [ef,Nat.factorization_def n Nat.prime_two] at E
  rw [ef] at hP
  have start {r : ℕ} (hp : r.Prime) (h2 : r≠2) (h5 : r≠5) (hd : r∣n) : r∈P :=
    Finset.mem_erase.mpr ⟨h5,Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,hn0⟩⟩⟩
  have hp4999 := start (by norm_num : Nat.Prime 4999) (by decide) (by decide) h4999
  obtain ⟨p,⟨hp,hd⟩,_⟩ := unique_simple_supplier hP E ha hp4999 (by decide)
  obtain ⟨hbase,hfive,heleven⟩ := donor_4999 hP E he hp hd
  have hpfull := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
  have enter {S : Finset ℕ} (H : ∀ r∈S, r.Prime ∧ r≠2 ∧ r≠5)
      (D : ∀ r∈S, r∣n) : S ⊆ P := by
    intro r hr
    exact start (H r hr).1 (H r hr).2.1 (H r hr).2.2 (D r hr)
  exact ⟨p,(hP p hp).1,Nat.dvd_of_mem_primeFactors hpfull,
    one p hpfull (hP p hp).2 (Finset.ne_of_mem_erase hp),hd,hbase,
    fun h => hfive (enter (by decide +kernel) h),
    fun h => heleven (enter (by decide +kernel) h)⟩

end OMA.Erdos1052FiveOddDonors
