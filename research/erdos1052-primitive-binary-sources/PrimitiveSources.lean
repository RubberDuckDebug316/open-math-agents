import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2
import Theory.NumberTheory.BinaryPrimitiveDivisor.General
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# The binary prime support in the four-divisible exponent branch of Erdős 1052

The parent unitary identities and congruences come from the project reduction
by DPS0340 (#42366). The companion reductions #47616, #47659 and #47697
handle the decomposition and uniform lower bounds in this branch.

The binary Bang--Zsigmondy theorem is imported from Qiuzhen-CFSG/CFSG,
Theory/NumberTheory/BinaryPrimitiveDivisor/General.lean at commit
0c6635528a02dd46f2e93e2ade0c4ac647ad1eb7 (Apache-2.0).
-/

namespace OMA.Erdos1052PrimitiveSources

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R2 (prime_dvd_two_pow_four_dvd_add_one)
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem from_root {p b : ℕ} (h : (2 : ZMod p)^b = -1) : p ∣ 2^b+1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h,neg_add_cancel]

/-- A prime supplied by the binary component can have full exact order.
Quadratic residuosity of 2 doubles its universal predecessor divisor. -/
theorem primitive_at {b : ℕ} (hb : 0<b) (h4 : 4∣b) :
    ∃ p : ℕ,p.Prime ∧ orderOf (2 : ZMod p) = 2*b ∧ p∣2^b+1 ∧ 4*b∣p-1 ∧ 4*b<p := by
  obtain ⟨p,pp,ord⟩ := Theory.NumberTheory.exists_prime_orderOf_two (m:=2*b) (by omega) (by omega)
  let : Fact p.Prime := ⟨pp⟩
  have p2 : p≠2 := by
    rintro rfl
    rw [show (2 : ZMod 2) = 0 by simpa using ZMod.natCast_self 2, orderOf_zero] at ord
    omega
  have bound := pp.two_le
  have nz : (2 : ZMod p)≠0 := by
    intro eq
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using eq)
    have := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  have full := pow_orderOf_eq_one (2 : ZMod p)
  rw [ord,mul_comm 2 b,pow_mul] at full
  have half : (2 : ZMod p)^b = -1 := by
    rcases sq_eq_one_iff.mp full with pos | neg
    · have bad := orderOf_dvd_of_pow_eq_one pos
      rw [ord] at bad
      have := Nat.le_of_dvd hb bad
      omega
    · exact neg
  have divides := from_root half
  have mod8 := prime_dvd_two_pow_four_dvd_add_one pp h4 hb divides
  have sqrt2 := (ZMod.exists_sq_eq_two_iff p2).mpr (Or.inl mod8)
  have ordhalf := orderOf_dvd_of_pow_eq_one ((ZMod.euler_criterion p nz).mp sqrt2)
  rw [ord] at ordhalf
  obtain ⟨t,ht⟩ := ordhalf
  have hminus : 4*b∣p-1 := by
    refine ⟨t,?_⟩
    calc p-1 = 2*(p/2) := by omega
         _ = 4*b*t := by rw [ht]; ring
  have strict := Nat.le_of_dvd (by omega : 0<p-1) hminus
  exact ⟨p,pp,ord,divides,hminus,by omega⟩

private theorem lift_odd {b m p : ℕ} (odd : Odd m) (base : p∣2^b+1) : p∣2^(b*m)+1 := by
  have dd := Odd.nat_add_dvd_pow_add_pow ((2 : ℕ)^b) 1 odd
  rw [one_pow,←pow_mul] at dd
  exact base.trans dd

/-- Each divisor d of the odd cofactor m gives a different primitive order.
The chosen sources belong to n and exceed 4Bd. -/
theorem divisor_sources {n B m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (positive : 0<B) (four : 4∣B) (odd : Odd m) (binary : padicValNat 2 n=B*m) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑m.divisors ∧ ∀ d∈m.divisors,
      let p:=f d
      p.Prime ∧ p∈n.primeFactors ∧ orderOf (2 : ZMod p)=2*(B*d) ∧
        p∣2^(padicValNat 2 n)+1 ∧ 4*(B*d)∣p-1 ∧ 4*(B*d)<p := by
  have every (d : ℕ) (hd : d∈m.divisors) :
      ∃ p : ℕ,p.Prime ∧ p∈n.primeFactors ∧ orderOf (2 : ZMod p)=2*(B*d) ∧
        p∣2^(padicValNat 2 n)+1 ∧ 4*(B*d)∣p-1 ∧ 4*(B*d)<p := by
    obtain ⟨u,hu⟩ := (Nat.mem_divisors.mp hd).1
    have ou : Odd u := by rw [hu] at odd; exact (Nat.odd_mul.mp odd).2
    have dd : 0<d := Nat.pos_of_mem_divisors hd
    obtain ⟨p,pp,ord,base,modp,gt⟩ := primitive_at (mul_pos positive dd) (dvd_mul_of_dvd_left four d)
    have dbin : p∣2^(padicValNat 2 n)+1 := by
      rw [binary,hu,←mul_assoc]
      exact lift_odd ou base
    have total := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_pow_add_one_dvd_two_mul hn
    have p2 : p≠2 := by have := mul_pos positive dd; omega
    have dn : p∣n := ((Nat.coprime_primes pp Nat.prime_two).mpr p2).dvd_of_dvd_mul_left (dbin.trans total)
    exact ⟨p,pp,Nat.mem_primeFactors.mpr ⟨pp,dn,hn.2.ne'⟩,ord,dbin,modp,gt⟩
  classical
  have cover (d : ℕ) : ∃ p : ℕ, d∉m.divisors ∨ p.Prime ∧ p∈n.primeFactors ∧
      orderOf (2:ZMod p)=2*(B*d) ∧ p∣2^(padicValNat 2 n)+1 ∧ 4*(B*d)∣p-1 ∧ 4*(B*d)<p := by
    by_cases hd : d∈m.divisors
    · obtain ⟨p,hp⟩ := every d hd
      exact ⟨p,Or.inr hp⟩
    · exact ⟨0,Or.inl hd⟩
  choose f cert using cover
  have ok (d : ℕ) (hd : d∈m.divisors) := (cert d).resolve_left (not_not.mpr hd)
  refine ⟨f,?_,ok⟩
  intro d hd j hj eq
  have o := (ok d hd).2.2.1
  rw [eq,(ok j hj).2.2.1] at o
  exact Nat.eq_of_mul_eq_mul_left positive (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) o).symm



/-- The binary component must have at least tau(m) distinct prime factors
when a=B*m, four divides B and m is odd. -/
theorem binary_card_lower {n B m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (positive : 0<B) (four : 4∣B) (odd : Odd m) (binary : padicValNat 2 n=B*m) :
    m.divisors.card ≤ (2^(padicValNat 2 n)+1).primeFactors.card := by
  obtain ⟨f,inj,good⟩ := divisor_sources hn positive four odd binary
  apply card_le_card_of_injOn f _ inj
  intro d hd
  obtain ⟨pp,_,_,db,_,_⟩ := good d hd
  exact Nat.mem_primeFactors.mpr ⟨pp,db,by positivity⟩

private theorem component {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (zm : z∈n.primeFactors) :
    z^n.factorization z+1∣2*n := by
  rw [←prod_eq_two_mul hn,add_comm]
  exact dvd_prod_of_mem (fun q => 1+q^n.factorization q) zm

private theorem unique_parent {n r p t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (r2 : r≠2) (re : n.factorization r=1)
    (pm : p∈n.primeFactors) (tm : t∈n.primeFactors)
    (dp : r∣p^n.factorization p+1) (dt : r∣t^n.factorization t+1) : p=t := by
  by_contra diff
  have sub : ({p,t} : Finset ℕ) ⊆ n.primeFactors := by
    intro s hs
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact pm
    · exact tm
  have total := prod_dvd_prod_of_subset _ _ (fun z : ℕ => 1+z^n.factorization z) sub
  rw [prod_pair diff,prod_eq_two_mul hn] at total
  have sq : r^2∣2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [add_comm] using dp : r∣1+p^n.factorization p)
      (by simpa [add_comm] using dt : r∣1+t^n.factorization t)).trans total
  have h := (rp.pow_dvd_iff_le_factorization (mul_ne_zero (by decide : 2≠0) hn.2.ne')).mp sq
  rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun d => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d)),re] at h
  omega

private theorem simple_of_misses {n B r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (cover : ∀ z∈n.primeFactors, z≠2 → 2≤n.factorization z → z∣B)
    (rm : r∈n.primeFactors) (r2 : r≠2) (rb : ¬r∣B) : n.factorization r=1 := by
  have rp := Nat.prime_of_mem_primeFactors rm
  have pos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rm)
  have upper : ¬2≤n.factorization r := fun he => rb (cover r rm r2 he)
  omega

private theorem next_simple_prime {n B d p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (cover : ∀ z∈n.primeFactors, z≠2 → 2≤n.factorization z → z∣B)
    (Bp : 0<B) (dp : 0<d)
    (pm : p∈n.primeFactors) (pred : 4*(B*d)∣p-1) (gt : 4*(B*d)<p)
    (binary_pos : 0<padicValNat 2 n) :
    let r:=((p+1)/2).minFac
    n.factorization p=1 ∧ r∈n.primeFactors ∧ r≠2 ∧ n.factorization r=1 ∧
      r<p ∧ r∣p+1 ∧ ¬r∣B*d ∧ ¬r∣2^(padicValNat 2 n)+1 := by
  let u := (p+1)/2
  let r := u.minFac
  have prodpos := Nat.mul_pos Bp dp
  have BB : B≤B*d := by simpa using Nat.mul_le_mul_left B (show 1≤d by omega)
  have p2 : p≠2 := by omega
  have pn : ¬p∣B := fun dv => (by have := Nat.le_of_dvd Bp dv; omega)
  have pe := simple_of_misses hn cover pm p2 pn
  have four : 4∣p-1 := (dvd_mul_right 4 (B*d)).trans pred
  have pmod : p%4=1 := by omega
  have ub : 1<u := by dsimp [u]; omega
  have ue : 2*u=p+1 := by dsimp [u]; omega
  have uodd : ¬2∣u := by dsimp [u]; omega
  have rp : r.Prime := Nat.minFac_prime ub.ne'
  have ru : r∣u := Nat.minFac_dvd u
  have r2 : r≠2 := fun eq => uodd (eq ▸ ru)
  have rr : r∣p+1 := by rw [←ue]; exact dvd_mul_of_dvd_right ru 2
  have rb : ¬r∣B*d := by
    intro dv
    have rprev := (dvd_mul_of_dvd_right dv 4).trans pred
    have d2 := Nat.dvd_sub rr rprev
    rw [show (p+1)-(p-1)=2 by omega] at d2
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d2)
  have rb0 : ¬r∣B := fun h => rb (dvd_mul_of_dvd_left h d)
  have comp := component hn pm
  rw [pe,pow_one] at comp
  have dn : r∣n := ((Nat.coprime_primes rp Nat.prime_two).mpr r2).dvd_of_dvd_mul_left (rr.trans comp)
  have rm := Nat.mem_primeFactors.mpr ⟨rp,dn,hn.2.ne'⟩
  have re := simple_of_misses hn cover rm r2 rb0
  have less : r<p := by have := Nat.le_of_dvd (Nat.zero_lt_of_lt ub) ru; dsimp [u] at *; omega
  have notbin : ¬r∣2^(padicValNat 2 n)+1 := by
    intro s
    have div2 : 2∣n := dvd_of_one_le_padicValNat binary_pos
    have tm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,div2,hn.2.ne'⟩
    have eq := unique_parent hn rp r2 re pm tm (by rwa [pe,pow_one]) (by rwa [Nat.factorization_def n Nat.prime_two])
    exact p2 eq
  exact ⟨pe,rm,r2,re,less,rr,rb,notbin⟩

/-- If the repeated odd primes all divide B, every odd divisor index
forces two simple primes. The second primes occur outside the binary
component and are distinct even across different indices. -/
theorem paired_simple_sources {n B m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (positive : 0<B) (four : 4∣B) (odd : Odd m) (binary : padicValNat 2 n=B*m)
    (cover : ∀ z∈n.primeFactors, z≠2 → 2≤n.factorization z → z∣B) :
    ∃ f g : ℕ → ℕ, Set.InjOn f ↑m.divisors ∧ Set.InjOn g ↑m.divisors ∧
      Disjoint (m.divisors.image f) (m.divisors.image g) ∧
      2*m.divisors.card ≤ (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).card ∧
      ∀ d∈m.divisors, f d∈n.primeFactors ∧ n.factorization (f d)=1 ∧
        orderOf (2:ZMod (f d))=2*(B*d) ∧ f d∣2^(padicValNat 2 n)+1 ∧ 4*(B*d)∣f d-1 ∧
        4*(B*d)<f d ∧ g d∈n.primeFactors ∧ n.factorization (g d)=1 ∧
        g d<f d ∧ g d∣f d+1 ∧ ¬g d∣B*d ∧ ¬g d∣2^(padicValNat 2 n)+1 := by
  classical
  obtain ⟨f,inj,good⟩ := divisor_sources hn positive four odd binary
  let g := fun d => ((f d+1)/2).minFac
  have mpos := odd.pos
  have apos : 0<padicValNat 2 n := binary.symm ▸ Nat.mul_pos positive mpos
  have pair (d : ℕ) (hd : d∈m.divisors) := next_simple_prime hn cover positive (Nat.pos_of_mem_divisors hd)
    (good d hd).2.1 (good d hd).2.2.2.2.1 (good d hd).2.2.2.2.2 apos
  have gi : Set.InjOn g ↑m.divisors := by
    intro i hi j hj eq
    have a := pair i hi
    have b := pair j hj
    change g i=g j at eq
    have aa : g i∣f i^n.factorization (f i)+1 := by rw [a.1,pow_one]; exact a.2.2.2.2.2.1
    have bb : g i∣f j^n.factorization (f j)+1 := by rw [eq,b.1,pow_one]; exact b.2.2.2.2.2.1
    exact inj hi hj (unique_parent hn (Nat.prime_of_mem_primeFactors a.2.1) a.2.2.1 a.2.2.2.1
      (good i hi).2.1 (good j hj).2.1 aa bb)
  have dis : Disjoint (m.divisors.image f) (m.divisors.image g) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,eq⟩ := mem_image.mp hp'
    have div : g j∣2^(padicValNat 2 n)+1 := eq ▸ (good d hd).2.2.2.1
    exact (pair j hj).2.2.2.2.2.2.2 div
  let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  have sub : (m.divisors.image f) ∪ (m.divisors.image g) ⊆ S := by
    intro p hp
    rcases mem_union.mp hp with hi | hj
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
      have dd := Nat.mul_pos positive (Nat.pos_of_mem_divisors hd)
      have gt := (good d hd).2.2.2.2.2
      exact mem_filter.mpr ⟨(good d hd).2.1,by omega,(pair d hd).1⟩
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
      have pair' := pair d hd
      exact mem_filter.mpr ⟨pair'.2.1,pair'.2.2.1,pair'.2.2.2.1⟩
  have cb := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injOn inj,card_image_of_injOn gi,←two_mul] at cb
  refine ⟨f,g,inj,gi,dis,cb,?_⟩
  intro d hd
  obtain ⟨_,fm,order,root,modp,gt⟩ := good d hd
  obtain ⟨fv,rm,_,rv,lt,link,rb,nob⟩ := pair d hd
  exact ⟨fm,fv,order,root,modp,gt,rm,rv,lt,link,rb,nob⟩

private theorem classify_order {v m t : ℕ} (regular : t∣2*(2^v*m)) (proper : ¬t∣2^v*m) :
    ∃ d, d∣m ∧ t=2*(2^v*d) := by
  obtain ⟨c,hc⟩ := regular
  have co : Odd c := by
    rw [Nat.odd_iff]
    by_contra h
    have ce : 2∣c := by omega
    obtain ⟨k,hk⟩ := ce
    apply proper
    refine ⟨k,Nat.eq_of_mul_eq_mul_left (by decide : 0<2) ?_⟩
    rw [hc,hk]
    ring
  have power : 2^(v+1)∣t*c := ⟨m,by rw [←hc,pow_succ']; ring⟩
  have cop := (Nat.coprime_two_left.mpr co).pow_left (v+1)
  obtain ⟨d,ht⟩ := cop.dvd_of_dvd_mul_right power
  have md : m=d*c := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(v+1))
    calc 2^(v+1)*m = 2*(2^v*m) := by rw [pow_succ']; ring
         _ = t*c := hc
         _ = 2^(v+1)*(d*c) := by rw [ht]; ring
  exact ⟨d,⟨c,md⟩,by rw [ht,pow_succ']; ring⟩

private theorem order_dvd_double {p a : ℕ} (pp : p.Prime) (ap : 0<a) (h : p∣2^a+1) :
    orderOf (2:ZMod p)∣2*a ∧ ¬orderOf (2:ZMod p)∣a := by
  have p2 : p≠2 := by
    rintro rfl
    have ev := dvd_pow_self 2 ap.ne'
    omega
  have pble := pp.two_le
  let : Fact p.Prime := ⟨pp⟩
  let : Fact (2<p) := ⟨by omega⟩
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr h
  push_cast at hz
  have half : (2:ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left hz
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm 2 a,pow_mul,half,neg_one_sq]
  · intro div
    have bad := orderOf_dvd_iff_pow_eq_one.mp div
    rw [half] at bad
    exact ZMod.neg_one_ne_one bad

/-- The multiplicative orders of 2 on the binary support are exactly the
doublings of the divisors retaining its full 2-part. -/
theorem order_spectrum {v m : ℕ} (v2 : 2≤v) (odd : Odd m) :
    (2^(2^v*m)+1).primeFactors.image (fun p => orderOf (2:ZMod p)) =
      m.divisors.image (fun d => 2*(2^v*d)) := by
  classical
  have bpos : 0<2^v := by positivity
  have four : 4∣2^v := by
    obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le v2
    rw [e,pow_add]
    exact dvd_mul_right 4 (2^u)
  ext t
  constructor
  · intro ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨reg,proper⟩ := order_dvd_double (Nat.prime_of_mem_primeFactors hp) (mul_pos bpos odd.pos)
      (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨d,div,eq⟩ := classify_order reg proper
    exact mem_image.mpr ⟨d,Nat.mem_divisors.mpr ⟨div,odd.pos.ne'⟩,eq.symm⟩
  · intro ht
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
    obtain ⟨c,hc⟩ := (Nat.mem_divisors.mp hd).1
    have oc : Odd c := by rw [hc] at odd; exact (Nat.odd_mul.mp odd).2
    obtain ⟨p,pp,eq,h,_,_⟩ := primitive_at (mul_pos bpos (Nat.pos_of_mem_divisors hd)) (dvd_mul_of_dvd_left four d)
    have dv : p∣2^(2^v*m)+1 := by
      rw [hc,←mul_assoc]
      exact lift_odd oc h
    exact mem_image.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨pp,dv,by positivity⟩,eq⟩

/-- The binary support for a four-divisible positive exponent is contained
in another positive exponent's binary support exactly at its odd multiples. -/
theorem support_subset_iff {a b : ℕ} (ap : 0<a) (four : 4∣a) (bp : 0<b) :
    (2^a+1).primeFactors ⊆ (2^b+1).primeFactors ↔ ∃ u,Odd u ∧ b=a*u := by
  constructor
  · intro sub
    obtain ⟨p,pp,ord,root,_,_⟩ := primitive_at ap four
    have pm := sub (Nat.mem_primeFactors.mpr ⟨pp,root,by positivity⟩)
    have ⟨reg,proper⟩ := order_dvd_double pp bp (Nat.dvd_of_mem_primeFactors pm)
    rw [ord] at reg proper
    obtain ⟨u,hu⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) reg
    refine ⟨u,?_,hu⟩
    rw [Nat.odd_iff]
    by_contra h
    have even : 2∣u := by omega
    obtain ⟨k,hk⟩ := even
    exact proper ⟨k,by rw [hu,hk]; ring⟩
  · rintro ⟨u,odd,rfl⟩ p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      lift_odd odd (Nat.dvd_of_mem_primeFactors hp),by positivity⟩

end OMA.Erdos1052PrimitiveSources
