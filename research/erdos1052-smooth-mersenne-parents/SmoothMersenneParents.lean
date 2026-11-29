import Mathlib

/-!
# Mersenne children of direct binary-seed suppliers

For a Mersenne child q = 2^m - 1 and its unary parent p = 2q - 1 dividing
2^a + 1, rounded modular exponents give m² < 2a. Combining this with
the first negative residue at a divisor of gcd(a/2, 2^(m-1)-1) and
lifting the exponent bounds m uniformly when the odd prime support of a is
fixed. If it is contained in {3,5}, then (q,p) is (7,13) or (31,61).

The direct, unary branch and the seed parity already occur in reductions
#51619 and #65845 of the Left to Solve project. Mersenne exponent extraction
follows the proof of interior_mersenne in #65845. The complement bound for a
general branching cofactor is included as branching_seed_bound.

Lean 4.33.1, formal-conjectures 9097e2f90e66, Mathlib 0df444a360ea.
-/

namespace OMA.MersenneShiftOrder

/-- A modular complement for a high binary power.  The gaps `s` are allowed
to use any multiple of `w`, including the least multiple above `a`. -/
theorem rounded_plus {p A B w a k s : ℕ} (link : A * 2 ^ w ≡ B [MOD p])
    (seed : p ∣ 2 ^ a + 1) (exps : w * k = a + s) :
    p ∣ B ^ k + A ^ k * 2 ^ s := by
  have left : A ^ k * (2 ^ a * 2 ^ s) ≡ B ^ k [MOD p] := by
    simpa only [mul_pow, ← pow_mul, exps, pow_add] using link.pow k
  have small : B ^ k + A ^ k * 2 ^ s ≡
      A ^ k * 2 ^ s * (2 ^ a + 1) [MOD p] := by
    convert left.symm.add_right (A ^ k * 2 ^ s) using 1
    ring
  exact Nat.modEq_zero_iff_dvd.mp (small.trans
    (Nat.modEq_zero_iff_dvd.mpr (seed.mul_left _)))

/-- For a binary period, the same complement gives a difference of the two
small powers; this statement avoids choosing their ordering. -/
theorem rounded_period {p A B w a k s : ℕ} (link : A * 2 ^ w ≡ B [MOD p])
    (period : 2 ^ a ≡ 1 [MOD p]) (exps : w * k = a + s) :
    B ^ k ≡ A ^ k * 2 ^ s [MOD p] := by
  have left : A ^ k * (2 ^ a * 2 ^ s) ≡ B ^ k [MOD p] := by
    simpa only [mul_pow, ← pow_mul, exps, pow_add] using link.pow k
  simpa only [one_mul] using left.symm.trans ((period.mul_right (2 ^ s)).mul_left (A ^ k))

/-- Ceiling division without rounding assumptions on the exponents. -/
theorem positive_ceiling {w a : ℕ} (hw : 0 < w) (ha : 0 < a) :
    ∃ k s : ℕ, w * k = a + s ∧ s < w ∧ 0 < k ∧ w * (k-1) < a := by
  let t := (a-1)/w
  let u := (a-1)%w
  have decomp : u + w*t = a-1 := Nat.mod_add_div (a-1) w
  have small : u < w := Nat.mod_lt _ hw
  refine ⟨t+1, w-1-u, ?_, by omega, Nat.zero_lt_succ t, ?_⟩
  · rw [Nat.mul_succ]
    omega
  · simpa only [Nat.add_sub_cancel] using (show w*t < a by omega)

/-- If 2^w=p+t with small t, every binary exponent at which 2^a is -1
has a large ceiling quotient. Neither p nor t needs to be prime. -/
theorem small_offset_seed {p t w j a : ℕ} (hshape : p + t = 2 ^ w)
    (hw : 2 ≤ w) (hsmall : t < 2 ^ (w-2)) (ht : t ≤ 2 ^ j)
    (seed : p ∣ 2 ^ a + 1) (ha : 0 < a) :
    ∃ k s : ℕ, w*k = a+s ∧ s < w ∧ w*(k-1)<a ∧ p ∣ t^k+2^s ∧ w-2 < j*k := by
  obtain ⟨k,s,exps,rem,_,lower⟩ := positive_ceiling (by omega : 0<w) ha
  have link : 1 * 2 ^ w ≡ t [MOD p] := by
    rw [one_mul, ← hshape]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).add_right t
  have dvd := rounded_plus link seed exps
  simp only [one_pow,one_mul] at dvd
  refine ⟨k,s,exps,rem,lower,dvd,?_⟩
  by_contra! small
  have tp : t^k ≤ 2^(w-2) :=
    (Nat.pow_le_pow_left ht _).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) small)
  have sp : 2^s ≤ 2^(w-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have wA : w-1=(w-2)+1 := by omega
  have wB : w=(w-2)+1+1 := by omega
  rw [wA,pow_succ] at sp
  have great : p ≤ t^k+2^s :=
    Nat.le_of_dvd (by have := Nat.two_pow_pos s; omega) dvd
  have eq : p+t=2^(w-2)*2*2 := by
    calc p+t=2^w := hshape
         _=2^(w-2)*2*2 := by conv_lhs => rw [wB,pow_succ,pow_succ]
  omega

/-- For a direct Cunningham parent of q=2^m-1, its Mersenne exponent
costs at least quadratically in each binary exponent whose power is -1. -/
theorem cunningham_seed_cost {p q m a : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    (child : q+1=2^m) (parent : p+1=2*q) (seed : p ∣ 2^a+1) (ha : 0<a) :
    m^2 < 2*a := by
  have shape : p+3 = 2^(m+1) := by rw [pow_succ, ← child]; omega
  have gap : 3 < 2^((m+1)-2) := by
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show 2 ≤ (m+1)-2 by omega)
    omega
  obtain ⟨k,_,_,_,lo,_,large⟩ := small_offset_seed shape (by omega) gap
    (show 3 ≤ 2^2 by decide) seed ha
  obtain ⟨t,ht⟩ := ho
  have kth : t ≤ k-1 := by omega
  have prod := Nat.mul_le_mul_left (m+1) kth
  nlinarith only [prod,lo,ht]

/-- A positive period also needs a large complement. Two congruent
integers below p would instead equate a nontrivial odd power to a power of two. -/
theorem small_offset_period {p t w j a : ℕ} (hshape : p+t=2^w)
    (hw : 2 ≤ w) (hsmall : t<2^(w-2)) (ht : t ≤ 2^j) (todd : Odd t) (tb : 1<t)
    (period : 2^a ≡ 1 [MOD p]) (ha : 0<a) :
    ∃ k s : ℕ, w*k=a+s ∧ s<w ∧ w*(k-1)<a ∧ t^k ≡ 2^s [MOD p] ∧ w-2<j*k := by
  obtain ⟨k,s,exps,rem,kpos,lower⟩ := positive_ceiling (by omega : 0<w) ha
  have link : 1*2^w ≡ t [MOD p] := by
    rw [one_mul,←hshape]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).add_right t
  have congr := rounded_period link period exps
  simp only [one_pow,one_mul] at congr
  refine ⟨k,s,exps,rem,lower,congr,?_⟩
  by_contra! short
  have bnd : t^k ≤ 2^(w-2) := (Nat.pow_le_pow_left ht _).trans (by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) short)
  have sb : 2^s ≤ 2^(w-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hw1 : w-1=(w-2)+1 := by omega
  have hw2 : w=(w-2)+1+1 := by omega
  rw [hw1,pow_succ] at sb
  have eq : p+t=2^(w-2)*2*2 := by
    calc p+t=2^w := hshape
         _=_ := by conv_lhs => rw [hw2,pow_succ,pow_succ]
  have same : t^k=2^s := by
    change t^k%p=2^s%p at congr
    simpa only [Nat.mod_eq_of_lt (by omega : t^k<p),
      Nat.mod_eq_of_lt (by omega : 2^s<p)] using congr
  have huge := one_lt_pow₀ tb kpos.ne'
  have s0 : s≠0 := by rintro rfl; simp at same; omega
  have odd := Nat.odd_iff.mp (todd.pow : Odd (t^k))
  have even := Nat.even_iff.mp (Nat.even_pow.mpr ⟨by decide,s0⟩ : Even (2^s))
  omega

/-- Every positive multiplicative order exponent for any unary parent,
including an interior vertex, satisfies this quantitative constraint. -/
theorem unary_period_profile {p q m v a : ℕ} (hm : 3 ≤ m) (hv : 0<v)
    (child : q+1=2^m) (parent : p+1=2^v*q)
    (period : 2^a ≡ 1 [MOD p]) (ha : 0<a) :
    ∃ k s : ℕ, (m+v)*k=a+s ∧ s < m+v ∧ (m+v)*(k-1)<a ∧
      (2^v+1)^k ≡ 2^s [MOD p] ∧ m+v-2<(v+1)*k := by
  have big := Nat.one_lt_two_pow hv.ne'
  have odd : Odd (2^v+1) := by
    have ev := Nat.even_iff.mp (Nat.even_pow.mpr ⟨by decide,hv.ne'⟩ : Even (2^v))
    rw [Nat.odd_iff]
    omega
  have shape : p+(2^v+1)=2^(m+v) := by
    rw [pow_add,←child]
    nlinarith only [parent]
  have small : 2^v+1<2^(m+v-2) := by
    have grow := Nat.pow_le_pow_right (n:=2) (by decide) (show v+1 ≤ m+v-2 by omega)
    rw [pow_succ] at grow
    omega
  exact small_offset_period shape (by omega) small (by rw [pow_succ]; omega)
    odd (by omega) period ha

/-- Reduce an anti-period 2n to twice the odd gcd dictated by the parent.
The congruence now depends only on a divisor of both n and 2^(m-1)-1. -/
theorem cunningham_seed_gcd {p q m n : ℕ} (pp : p.Prime)
    (hm : 3 ≤ m) (child : q+1=2^m) (parent : p+1=2*q)
    (seed : p ∣ 2^(2*n)+1) :
    p ∣ 2^(2*(n.gcd (2^(m-1)-1)))+1 := by
  let M := 2^(m-1)-1
  let d := n.gcd M
  let z : ZMod p := 2
  have h24 : 8 ≤ 2^m := Nat.pow_le_pow_right (n:=2) (by decide) hm
  have big : 2 < p := by omega
  have powm : 2^m = 2^(m-1)*2 := by
    calc 2^m=2^((m-1)+1) := by congr 1; omega
         _=_ := pow_succ _ _
  have Mdef : M+1=2^(m-1) := by dsimp [M]; have := Nat.two_pow_pos (m-1); omega
  have span : p-1=4*M := by omega
  let : Fact p.Prime := ⟨pp⟩
  have zne : z ≠ 0 := by
    intro bad
    have dv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa [z] using bad)
    have := Nat.le_of_dvd (by decide : 0 < 2) dv
    omega
  have neg : (-1:ZMod p) ≠ 1 := by
    intro bad
    apply zne
    change (2:ZMod p) = 0
    linear_combination -bad
  have small : z^(2*n) = -1 := by
    have sum := (ZMod.natCast_eq_zero_iff (2^(2*n)+1) p).mpr seed
    push_cast at sum
    exact eq_neg_of_add_eq_zero_left sum
  have per : orderOf z ∣ 4*n := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4*n=(2*n)*2 by ring, pow_mul, small]
    ring
  have euler : orderOf z ∣ 4*M := by
    rw [← span]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one zne)
  have gcdper := Nat.dvd_gcd per euler
  rw [Nat.gcd_mul_left] at gcdper
  have square : (z^(2*d))^2=1 := by
    rw [← pow_mul, show 2*d*2=4*d by ring]
    exact orderOf_dvd_iff_pow_eq_one.mp gcdper
  have ad : 2*d ∣ 2*n := Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_left n M)
  have nonone : z^(2*d) ≠ 1 := by
    intro one
    apply neg
    exact small.symm.trans (orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_pow_eq_one one).trans ad))
  have final := (sq_eq_one_iff.mp square).resolve_left nonone
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast
  change z^(2*d)+1=0
  rw [final,neg_add_cancel]

/-- Fixing a common binary period for all prime factors of d gives an
elementary effective linear bound on the supported part of 2^h-1. -/
theorem smooth_part_dvd {L h d : ℕ} (hL : 0<L) (hh : 0<h) (hd : 0<d)
    (dv : d ∣ 2^h-1)
    (supp : ∀ r ∈ d.primeFactors, r ∣ 2^L-1) :
    d ∣ (2^L-1)*h := by
  let C := 2^L-1
  have base : 1 < 2^L := Nat.one_lt_two_pow hL.ne'
  have Cpos : 0<C := by dsimp [C]; omega
  have powpos : 1 < (2^L)^h := one_lt_pow₀ base hh.ne'
  have dt : d ∣ (2^L)^h-1 := by
    rw [← pow_mul]
    exact dv.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left h L))
  apply (Nat.factorization_prime_le_iff_dvd hd.ne' (Nat.mul_pos Cpos hh).ne').mp
  intro r rp
  by_cases rd : r ∣ d
  · have rC := supp r (Nat.mem_primeFactors.mpr ⟨rp, rd, hd.ne'⟩)
    have rz : ¬r ∣ 2^L := by
      intro bad
      have step : (2^L-1)+1=2^L := by omega
      have one : r ∣ 1 := (Nat.dvd_add_right rC).mp (step ▸ bad)
      exact rp.not_dvd_one one
    have r2 : r ≠ 2 := by rintro rfl; exact rz (dvd_pow_self 2 hL.ne')
    have odd : Odd r := rp.odd_of_ne_two r2
    let : Fact r.Prime := ⟨rp⟩
    have vle := (Nat.factorization_le_iff_dvd hd.ne' (by omega : (2^L)^h-1 ≠ 0)).mpr dt r
    have lift := padicValNat.pow_sub_pow (p:=r) odd (y:=1) base (by simpa using rC) rz hh.ne'
    simp only [one_pow] at lift
    rw [Nat.factorization_def ((2^L)^h-1) rp, lift, ← Nat.factorization_def _ rp,
      ← Nat.factorization_def _ rp] at vle
    simpa only [Nat.factorization_mul Cpos.ne' hh.ne', Finsupp.add_apply] using vle
  · rw [Nat.factorization_eq_zero_of_not_dvd rd]
    exact Nat.zero_le _

/-- An effective period covering any prescribed finite family of odd primes. -/
theorem finite_binary_period (T : Finset ℕ)
    (ht : ∀ r ∈ T, r.Prime ∧ r ≠ 2) :
    0 < (∏ r ∈ T, (r-1)) ∧ ∀ r ∈ T, r ∣ 2^(∏ s ∈ T, (s-1))-1 := by
  refine ⟨Finset.prod_pos (fun r hr => by have := (ht r hr).1.two_le; omega), ?_⟩
  intro r hr
  obtain ⟨rp,ne⟩ := ht r hr
  let : Fact r.Prime := ⟨rp⟩
  have zne : (2 : ZMod r) ≠ 0 := by
    intro bad
    exact ne ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp (by simpa only [Nat.cast_ofNat] using bad)))
  have ferm : (1:ℕ) ≡ 2^(r-1) [MOD r] :=
    (ZMod.natCast_eq_natCast_iff _ _ r).mp (by
      push_cast
      exact (ZMod.pow_card_sub_one_eq_one zne).symm)
  have fd : r ∣ 2^(r-1)-1 :=
    (Nat.modEq_iff_dvd' (Nat.two_pow_pos _)).mp ferm
  exact fd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2
    (Finset.dvd_prod_of_mem (fun s : ℕ => s-1) hr))

/-- The exponent gcd is both larger than one quarter of the square of
the Mersenne exponent and a divisor of the supported linear bound. -/
theorem smooth_seed_profile {p q m n L : ℕ} (pp : p.Prime)
    (hm : 3 ≤ m) (ho : Odd m) (hn : 0<n) (hL : 0<L)
    (child : q+1=2^m) (parent : p+1=2*q) (seed : p ∣ 2^(2*n)+1)
    (cover : ∀ r ∈ n.primeFactors, r ∣ 2^L-1) :
    let d := n.gcd (2^(m-1)-1)
    p ∣ 2^(2*d)+1 ∧ m^2<4*d ∧ d ∣ (2^L-1)*(m-1) ∧ m < 4*(2^L-1) := by
  intro d
  have dp : 0<d := Nat.gcd_pos_of_pos_left _ hn
  have seed' := cunningham_seed_gcd pp hm child parent seed
  have cost := cunningham_seed_cost hm ho child parent seed' (by omega : 0<2*d)
  have big : m^2<4*d := by omega
  have div := smooth_part_dvd hL (by omega : 0< m-1) dp (Nat.gcd_dvd_right _ _)
    (fun r hr => cover r (Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) hn.ne' hr))
  have Cpos : 0<2^L-1 := by have := Nat.one_lt_two_pow hL.ne'; omega
  have bound := Nat.le_of_dvd (Nat.mul_pos Cpos (by omega : 0< m-1)) div
  have mpos : 0< m := by omega
  have short : m-1< m := by omega
  have lt : (2^L-1)*(m-1) < (2^L-1)*m := Nat.mul_lt_mul_of_pos_left short Cpos
  refine ⟨seed',big,div,?_⟩
  by_contra! neg
  have huge := Nat.mul_le_mul_right m neg
  nlinarith only [huge,big,bound,lt]

/-- A fixed finite set of odd prime divisors of the half-exponent gives a
uniform Mersenne exponent bound independent of its multiplicities. -/
theorem finite_support_bound (T : Finset ℕ) (ht : ∀ r ∈ T,r.Prime ∧ r ≠ 2) :
    ∃ K : ℕ, ∀ p q m n : ℕ, p.Prime → 3 ≤ m → Odd m → 0<n →
      q+1=2^m → p+1=2*q → p∣2^(2*n)+1 → n.primeFactors ⊆ T → m<K := by
  obtain ⟨pos, period⟩ := finite_binary_period T ht
  refine ⟨4*(2^(∏ r ∈ T,(r-1))-1),?_⟩
  intro p q m n pp hm ho hn child parent seed supp
  exact (smooth_seed_profile pp hm ho hn pos child parent seed
    (fun r hr => period r (supp hr))).2.2.2

/-- Raise a negative binary residue to any odd multiple of its exponent. -/
theorem odd_multiple_seed {p d G : ℕ} (gd : d ∣ G) (odd : Odd G)
    (seed : p ∣ 2^(2*d)+1) : p ∣ 2^(2*G)+1 := by
  obtain ⟨k,hk⟩ := gd
  have ok : Odd k := (Nat.odd_mul.mp (hk ▸ odd)).2
  have dvd := ok.nat_add_dvd_pow_add_pow (2^(2*d)) 1
  rw [← pow_mul, one_pow, Nat.mul_assoc, ← hk] at dvd
  exact seed.trans dvd

/-- Numerical part of the smooth 3,5 classification. -/
private theorem check_small_exponents : ∀ m : Fin 60, 3 ≤ m.val → m.val%2=1 →
    (2^(m.val+1)-3) ∣
      (2^Nat.gcd (15*(m.val-1)) (2^(m.val-1)-1))^2+1 →
    m.val=3 ∨ m.val=5 := by decide

/-- The only direct Cunningham parents for a half-exponent supported on
3 and 5 are 13 and 61. Both are actually attained by such binary seeds. -/
theorem three_five_classification {p q m n : ℕ} (pp : p.Prime)
    (hm : 3 ≤ m) (ho : Odd m) (hn : 0<n)
    (child : q+1=2^m) (parent : p+1=2*q) (seed : p ∣ 2^(2*n)+1)
    (smooth : n.primeFactors ⊆ {3,5}) :
    (m=3 ∧ q=7 ∧ p=13) ∨ (m=5 ∧ q=31 ∧ p=61) := by
  have cov (r : ℕ) (hr : r ∈ n.primeFactors) : r ∣ 2^4-1 := by
    have h := smooth hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> decide
  obtain ⟨sd,_,cap,small⟩ := smooth_seed_profile pp hm ho hn
    (by decide : 0<4) child parent seed cov
  change m<60 at small
  let M := 2^(m-1)-1
  let G := (15*(m-1)).gcd M
  have gd : n.gcd M ∣ G := Nat.dvd_gcd cap (Nat.gcd_dvd_right _ _)
  have om : Odd M := by
    have e := Nat.even_iff.mp (Nat.even_pow.mpr ⟨by decide, by omega⟩ : Even (2^(m-1)))
    have pos := Nat.two_pow_pos (m-1)
    change Odd (2^(m-1)-1)
    rw [Nat.odd_iff]
    omega
  have full := odd_multiple_seed gd (om.of_dvd_nat (Nat.gcd_dvd_right _ _)) sd
  have pform : p=2^(m+1)-3 := by rw [pow_succ,←child]; omega
  have square : p ∣ (2^G)^2+1 := by simpa only [← pow_mul, Nat.mul_comm G 2] using full
  rw [pform] at square
  rcases check_small_exponents ⟨m,small⟩ hm (Nat.odd_iff.mp ho) square with eq|eq
  · change m=3 at eq
    subst m
    norm_num at child
    exact Or.inl ⟨rfl,by omega,by omega⟩
  · change m=5 at eq
    subst m
    norm_num at child
    exact Or.inr ⟨rfl,by omega,by omega⟩

theorem both_pairs_occur :
    13 ∣ 2^(2*3)+1 ∧ 61 ∣ 2^(2*15)+1 := by decide

/-- Mersenne exponent extraction as in the interior graph reduction #65845. -/
private theorem prime_mersenne_exponent {q : ℕ} (qp : q.Prime) (big : 3 < q)
    (pure : ordCompl[2] (1+q)=1) :
    ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧ q+1=2^m := by
  let m := (1+q).factorization 2
  have eq := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
  rw [pure,mul_one] at eq
  change 2^m=1+q at eq
  have low : 3 ≤ m := by
    by_contra! small
    have cap : 2^m ≤ 4 := Nat.pow_le_pow_right (n:=2) (by decide) (show m ≤ 2 by omega)
    omega
  have sub : (2^m-1).Prime := by simpa only [eq,Nat.add_sub_cancel_left] using qp
  have mp := (Nat.prime_of_pow_sub_one_prime (by omega : m≠1) sub).2
  exact ⟨m,low,mp.odd_of_ne_two (by omega),by omega⟩

/-- On the application's direct unary branch a two-prime sieve {7,31}
removes every occupied successor when all primes of a/2 belong to {3,5}. -/
theorem three_five_sieve {S : Finset ℕ} {n : ℕ} (hn : 0<n)
    (support : n.primeFactors ⊆ {3,5}) (primes : ∀ p∈S, p.Prime) :
    S.filter (fun p => p∣2^(2*n)+1 ∧
      (∃ q∈S, 3<q ∧ ordCompl[2] (1+q)=1 ∧ 1+p=2*q) ∧
      ∀ r∈({7,31} : Finset ℕ), ¬r∣1+p) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨ps,sd,⟨q,qs,big,pure,edge⟩,avoid⟩ := Finset.mem_filter.mp hp
  obtain ⟨m,hm,ho,child⟩ := prime_mersenne_exponent (primes q qs) big pure
  have pair := three_five_classification (primes p ps) hm ho hn child
    ((Nat.add_comm p 1).trans edge) sd support
  have qmem : q∈({7,31} : Finset ℕ) := by
    rcases pair with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> decide
  exact avoid q qmem (edge ▸ dvd_mul_left q 2)

/-- A forward remainder for a high binary power, complementary to rounded_plus. -/
theorem remainder_plus {p A B w a k r : ℕ} (link : A*2^w ≡ B [MOD p])
    (seed : p∣2^a+1) (exps : w*k+r=a) :
    p ∣ 2^r*B^k+A^k := by
  have left : A^k * 2^(w*k) ≡ B^k [MOD p] := by
    simpa only [mul_pow, ← pow_mul] using link.pow k
  have small : 2^r*B^k+A^k ≡ A^k*(2^a+1) [MOD p] := by
    rw [←exps,pow_add]
    convert (left.symm.mul_left (2^r)).add_right (A^k) using 1
    ring
  exact Nat.modEq_zero_iff_dvd.mp (small.trans (Nat.modEq_zero_iff_dvd.mpr (seed.mul_left _)))

/-- For arbitrary cofactor D, both remainders give multiples of the parent,
one with residual exponent at most half of m+v. -/
theorem branching_seed_bound {p q m v D a : ℕ} (hw : 0 < m+v) (hd : 0<D)
    (child : q+1=2^m) (parent : p+1=2^v*D*q) (seed : p∣2^a+1) :
    p ≤ (2^((m+v)/2)+1)*(2^v*D+1)^(a/(m+v)+1) := by
  let w := m+v
  let B := 2^v*D+1
  let k := a/w
  let r := a%w
  have Bpos : 0<B := Nat.zero_lt_succ _
  have powpos := Nat.two_pow_pos v
  have AB : D ≤ B := by
    dsimp [B]
    nlinarith only [Nat.mul_le_mul_right D (show 1 ≤ 2^v by omega)]
  have base : D*2^w=p+B := by
    dsimp [w,B]
    rw [pow_add,←child]
    nlinarith only [parent]
  have link : D*2^w ≡ B [MOD p] := by
    rw [base]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).add_right B
  have decomp : w*k+r=a := by simpa only [Nat.add_comm] using Nat.mod_add_div a w
  have small : r<w := Nat.mod_lt _ hw
  have Bk : B^k ≤ B^(k+1) := Nat.pow_le_pow_right Bpos (by omega)
  have Dk : D^k ≤ B^(k+1) := (Nat.pow_le_pow_left AB _).trans Bk
  have Dk1 := Nat.pow_le_pow_left AB (k+1)
  change p≤(2^(w/2)+1)*B^(k+1)
  by_cases first : r ≤ w/2
  · have pos : 0<2^r*B^k+D^k := by positivity
    have count := Nat.le_of_dvd pos (remainder_plus link seed decomp)
    have hh := Nat.mul_le_mul (Nat.pow_le_pow_right (n:=2) (by decide) first) Bk
    nlinarith only [count,hh,Dk]
  · have rem : w-r ≤ w/2 := by omega
    have exps : w*(k+1)=a+(w-r) := by rw [Nat.mul_succ]; omega
    have pos : 0<B^(k+1)+D^(k+1)*2^(w-r) := by positivity
    have count := Nat.le_of_dvd pos (rounded_plus link seed exps)
    have hh := Nat.mul_le_mul Dk1 (Nat.pow_le_pow_right (n:=2) (by decide) rem)
    nlinarith only [count,hh]

/-- The seed exponent is twice an odd integer.  This is the direct
Cunningham instance of the residue restriction in reduction #65845. -/
theorem cunningham_seed_exponent {p q m a : ℕ} (pp : p.Prime) (hm : 3 ≤ m)
    (child : q+1=2^m) (parent : p+1=2*q) (seed : p∣2^a+1) :
    ∃ n : ℕ, a=2*n ∧ Odd n := by
  have multiple : 8 ∣ 2^m := pow_dvd_pow 2 hm
  have p5 : p%8=5 := by omega
  have pn : p ≠ 2 := by omega
  let : Fact p.Prime := ⟨pp⟩
  have zne : (2:ZMod p) ≠ 0 := by
    intro z
    exact pn ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using z)))
  have neg : (-1:ZMod p) ≠ 1 := by
    intro eq
    apply zne
    linear_combination -eq
  have zero := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr seed
  push_cast at zero
  have minus : (2:ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left zero
  have even : Even a := by
    by_contra ne
    obtain ⟨t,ht⟩ := Nat.not_even_iff_odd.mp ne
    have sq : IsSquare (-2 : ZMod p) := by
      refine ⟨2^(t+1),?_⟩
      calc (-2:ZMod p) = 2^a*2 := by rw [minus]; ring
           _=2^(t+1)*2^(t+1) := by rw [←pow_succ,←pow_add]; congr 1; omega
    have := (ZMod.exists_sq_eq_neg_two_iff (p:=p) pn).mp sq
    omega
  obtain ⟨n,hn⟩ := even
  have adef : a=2*n := by omega
  refine ⟨n,adef,?_⟩
  by_contra no
  have evn : Even n := by
    by_contra nev
    exact no (Nat.not_even_iff_odd.mp nev)
  obtain ⟨j,hj⟩ := evn
  let t := (p-1)/4
  have odd : Odd t := ⟨p/8,by dsimp [t]; omega⟩
  have four : 4*t=p-1 := by dsimp [t]; omega
  have e : a*t=(p-1)*j := by
    have aj : a=4*j := by omega
    rw [aj,←four]
    ring
  apply neg
  calc (-1:ZMod p)=(-1)^t := odd.neg_one_pow.symm
       _=(2^a)^t := by rw [minus]
       _=(2^(p-1))^j := by rw [←pow_mul,←pow_mul,e]
       _=1 := by rw [ZMod.pow_card_sub_one_eq_one zne,one_pow]

private theorem half_support {a n : ℕ} (eq : a=2*n) (odd : Odd n) :
    n.primeFactors ⊆ a.primeFactors.erase 2 := by
  intro r hr
  have no : r ≠ 2 := by
    rintro rfl
    have := Nat.dvd_of_mem_primeFactors hr
    rw [Nat.odd_iff] at odd
    omega
  apply Finset.mem_erase.mpr
  refine ⟨no,Nat.primeFactors_mono (show n ∣ a by rw [eq]; exact dvd_mul_left _ _) ?_ hr⟩
  have := odd.pos
  omega

/-- For all seed exponents supported on a fixed finite set of odd
primes together with 2, a single finite odd-prime sieve removes every
direct unary Mersenne supplier in every simple-prime set. -/
theorem finite_support_sieve (U : Finset ℕ) (oddPrimes : ∀ r∈U,r.Prime ∧ r≠2) :
    ∃ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ r ≠ 2) ∧
      ∀ (a : ℕ) (S : Finset ℕ), a.primeFactors.erase 2 ⊆ U →
      (∀ p∈S,p.Prime) →
      S.filter (fun p => p ∣ 2^a+1 ∧
        (∃ q∈S, 3<q ∧ ordCompl[2] (1+q)=1 ∧ 1+p=2*q) ∧
        ∀ r∈T, ¬r∣1+p) = ∅ := by
  obtain ⟨K, cap⟩ := finite_support_bound U oddPrimes
  let T := (Finset.range (2^K)).filter (fun r : ℕ => r.Prime ∧ r≠2)
  refine ⟨T,fun r hr => (Finset.mem_filter.mp hr).2,?_⟩
  intro a S hs hp
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hmem
  obtain ⟨ps,sd,⟨q,qs,big,pure,edge⟩,avoid⟩ := Finset.mem_filter.mp hmem
  have qp := hp q qs
  have pp := hp p ps
  obtain ⟨m,hm,ho,child⟩ := prime_mersenne_exponent qp big pure
  have par := (Nat.add_comm p 1).trans edge
  obtain ⟨n,ae,odd⟩ := cunningham_seed_exponent pp hm child par sd
  have msmall := cap p q m n pp hm ho odd.pos child par (ae ▸ sd) ((half_support ae odd).trans hs)
  have grow : 2^m ≤ 2^K := Nat.pow_le_pow_right (by decide) msmall.le
  have keep : q∈T := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),qp,by omega⟩
  exact avoid q keep (edge ▸ dvd_mul_left q 2)

/-- With arbitrary powers of 2,3,5 in a, the only possible direct unary
parents are the attained values 13 and 61. -/
theorem three_five_full {a p q m : ℕ} (pp : p.Prime) (hm : 3 ≤ m) (ho : Odd m)
    (child : q+1=2^m) (parent : p+1=2*q) (seed : p∣2^a+1)
    (smooth : a.primeFactors.erase 2 ⊆ {3,5}) :
    (m=3 ∧ q=7 ∧ p=13) ∨ (m=5 ∧ q=31 ∧ p=61) := by
  obtain ⟨n,ae,no⟩ := cunningham_seed_exponent pp hm child parent seed
  exact three_five_classification pp hm ho no.pos child parent (ae ▸ seed)
    ((half_support ae no).trans smooth)

end OMA.MersenneShiftOrder
