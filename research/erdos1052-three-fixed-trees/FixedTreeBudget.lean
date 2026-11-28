import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# The nonseed primes outside the fixed trees for e = 11, 13, 19

For a unitary perfect integer n with 3 as its only repeated odd prime,
put e = v₃(n), a = v₂(n), F = 2^a+1, and t = v₃(F). Remove from the
simple odd primes both the prime factors of F and the known entire
successor tree C of 3^e+1. If the product of the remaining primes is U,
then 9 * 3^t * F ≤ 11 * (3^u * U)^2, where u is 8, 9 or 14.
For every fixed k, a second estimate gives 3^t * F^k ≤
4^(k * 4^(k+1)) * (3^u * U)^(k+1). In particular the coefficient of
log F in the resulting lower estimate for log U approaches 1.

The balance and source facts are @adammcarter's. The three fixed trees
are in @Dugongue's accepted PR 6856; their 3-adic costs appear also in
team notes by @596050 and @jacklarmer (#194119). This proof uses the
quadratic characters of -1 and -2 to control all non-3 seed successors
in either parity, and cancels each fixed tree from the full balance.
-/

namespace OMA.Erdos1052ThreeFixedTrees

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one two_dvd_of_isUnitaryPerfect)

private def child (q : ℕ) : ℕ := if q % 4 = 1 then (q+1)/2 else (q+1)/4

private theorem seed_residue {a q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hd : q ∣ 2^a+1) :
    q % 4 = 1 ∨ q % 8 = 3 := by
  let : Fact q.Prime := ⟨hq⟩
  have hv := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr hd
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hv
  have hr : (2:ZMod q)^a = -1 := eq_neg_of_add_eq_zero_left hv
  rcases Nat.even_or_odd a with ⟨k,hk⟩ | ⟨k,hk⟩
  · have hs : IsSquare (-1:ZMod q) := by
      refine ⟨(2:ZMod q)^k, ?_⟩
      simpa [hk,pow_add] using hr.symm
    have h4 := ZMod.exists_sq_eq_neg_one_iff.mp hs
    have hodd := hq.eq_two_or_odd.resolve_left h2
    omega
  · have hs : IsSquare (-2:ZMod q) := by
      refine ⟨(2:ZMod q)^(k+1), ?_⟩
      calc
        -(2:ZMod q) = (2:ZMod q)^a * 2 := by rw [hr]; ring
        _ = (2:ZMod q)^(k+1) * (2:ZMod q)^(k+1) := by
          rw [← pow_succ, ← pow_add]
          congr 1
          omega
    have h8 := (ZMod.exists_sq_eq_neg_two_iff h2).mp hs
    omega

private theorem child_data {q : ℕ} (hbig : 3 < q) (hmod : q%4=1 ∨ q%8=3) :
    child q ∣ q+1 ∧ ¬2 ∣ child q ∧ (q ≠ 11 → q ≤ (child q)^2) := by
  rcases hmod with hl | hr
  · rw [child, if_pos hl]
    have he : q+1 = 2*((q+1)/2) := by omega
    refine ⟨⟨2,by omega⟩,by omega,?_⟩
    intro _
    have hs : 2 ≤ (q+1)/2 := by omega
    nlinarith [Nat.mul_le_mul_right ((q+1)/2) hs]
  · have hn : q%4 ≠ 1 := by omega
    rw [child, if_neg hn]
    have he : q+1 = 4*((q+1)/4) := by omega
    refine ⟨⟨4,by omega⟩,by omega,?_⟩
    intro hx
    have hs : 4 ≤ (q+1)/4 := by omega
    nlinarith [Nat.mul_le_mul_right ((q+1)/4) hs]

private theorem seed_product_le {Q : Finset ℕ}
    (h : ∀ q ∈ Q, q ≠ 11 → q ≤ (child q)^2) :
    9*(∏ q ∈ Q, q) ≤ 11*(∏ q ∈ Q, child q)^2 := by
  classical
  have single : ∀ S : Finset ℕ, (∀ q ∈ S, q ≠ 11 → q ≤ (child q)^2) → 11 ∉ S →
      (∏ q ∈ S, q) ≤ (∏ q ∈ S, child q)^2 := by
    intro S hS hn
    rw [←Finset.prod_pow]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun q hq => hS q hq (fun eq => hn (eq ▸ hq)))
  by_cases h11 : 11 ∈ Q
  · have hx := single (Q.erase 11) (fun q hq => h q (Finset.mem_of_mem_erase hq))
      (Finset.notMem_erase 11 Q)
    have h11child : child 11=3 := by decide
    rw [←Finset.prod_erase_mul Q (fun q:ℕ => q) h11,
      ←Finset.prod_erase_mul Q child h11,h11child]
    nlinarith [Nat.mul_le_mul_right 99 hx]
  · exact (Nat.mul_le_mul_left 9 (single Q h h11)).trans
      (Nat.mul_le_mul_right _ (by decide : 9≤11))

private theorem seed_factorization {F : ℕ} (hF : F ≠ 0)
    (hs : ∀ q ∈ F.primeFactors.erase 3, F.factorization q=1) :
    F = 3^(F.factorization 3) * ∏ q ∈ F.primeFactors.erase 3, q := by
  classical
  have hh : (∏ q ∈ F.primeFactors.erase 3, q^(F.factorization q)) =
      ∏ q ∈ F.primeFactors.erase 3, q :=
    Finset.prod_congr rfl fun q hq => by rw [hs q hq,pow_one]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hF]
  by_cases h3 : 3 ∈ F.primeFactors
  · rw [← Finset.prod_erase_mul F.primeFactors (fun q => q^(F.factorization q)) h3,hh,mul_comm]
  · have hn : ¬3 ∣ F := fun hd => h3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,hd,hF⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hn,pow_zero,one_mul]
    rw [Finset.erase_eq_of_notMem h3] at hh ⊢
    exact hh

private theorem uniform_growth {Q : Finset ℕ} (hh : ∀ q ∈ Q, q ≤ 4*child q ∧ 0 < child q) (k : ℕ) :
    (∏ q ∈ Q,q)^k ≤ 4^(k*4^(k+1))*(∏ q ∈ Q,child q)^(k+1) := by
  classical
  let N := 4^(k+1)
  let S := Q.filter (fun q => q<N)
  have hS : S ⊆ Finset.range N := fun q hq => Finset.mem_range.mpr (Finset.mem_filter.mp hq).2
  have hcard : S.card ≤ N := by simpa using Finset.card_le_card hS
  have hlocal : ∀ q ∈ Q, q^k ≤ (if q<N then 4^k else 1)*(child q)^(k+1) := by
    intro q hq
    obtain ⟨hqsize,hpos⟩ := hh q hq
    have hb := Nat.pow_le_pow_left hqsize k
    rw [mul_pow] at hb
    by_cases hsmall : q < N
    · rw [if_pos hsmall]
      exact hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (Nat.le_succ k)))
    · rw [if_neg hsmall,one_mul,pow_succ]
      have ht : 4^k ≤ child q := by
        have hv : N=4^k*4 := pow_succ 4 k
        omega
      simpa [mul_comm] using hb.trans (Nat.mul_le_mul_right ((child q)^k) ht)
  have hscalar : (∏ q ∈ Q, (if q<N then 4^k else 1)) = (4^k)^S.card := by
    rw [← Finset.prod_filter]
    simp [S]
  have hmax : (4^k)^S.card ≤ 4^(k*N) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_right (by positivity) hcard
  calc
    _ = ∏ q ∈ Q,q^k := (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ q ∈ Q, (if q<N then 4^k else 1)*(child q)^(k+1) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hlocal
    _ = (4^k)^S.card*(∏ q ∈ Q,child q)^(k+1) := by
      rw [Finset.prod_mul_distrib,hscalar,Finset.prod_pow]
    _ ≤ _ := Nat.mul_le_mul_right _ hmax


private theorem residual_budget {a b u : ℕ} {P : Finset ℕ} (ha : 0 < a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*2^b*∏ p ∈ P, (p+1) = 2^(a+1)*3^u*∏ p ∈ P, p) :
    let F := 2^a+1
    let Q := F.primeFactors.erase 3
    9*3^(F.factorization 3)*F ≤ 11*(3^u*∏ p ∈ P\Q, p)^2 ∧
      F ≤ 4^Q.card*(3^u*∏ p ∈ P\Q,p) ∧
      ∀ k : ℕ, 3^(F.factorization 3)*F^k ≤
        4^(k*4^(k+1))*(3^u*∏ p ∈ P\Q,p)^(k+1) := by
  classical
  let F := 2^a+1
  let Q := F.primeFactors.erase 3
  let T := 3^(F.factorization 3)
  let D := ∏ q ∈ Q, child q
  have hF0 : F ≠ 0 := by dsimp [F]; positivity
  have h2 : ¬2 ∣ F := by
    intro hd
    have := (Nat.dvd_add_right (dvd_pow_self 2 ha.ne')).mp hd
    omega
  have dQ : ∀ q ∈ Q, q.Prime ∧ 3 < q ∧ q ∣ F := by
    intro q hq
    obtain ⟨hn3,hm⟩ := Finset.mem_erase.mp hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
    have hq2 : q ≠ 2 := fun h => h2 (h ▸ hd)
    exact ⟨hp,by have := hp.two_le; omega,hd⟩
  obtain ⟨_,S2,_,_,S5,_,_,_⟩ := facts hP (prime_dvd_prime_pow (e:=u) Nat.prime_three) E
  have hQP : Q ⊆ P := by
    intro q hq
    obtain ⟨hp,hh,hd⟩ := dQ q hq
    exact S2 q hp (by omega) (by simpa using (show q≠3 by omega)) hd
  have hF : F = T*∏ q ∈ Q, q := by
    apply seed_factorization hF0
    intro q hq
    obtain ⟨hp,hh,hd⟩ := dQ q hq
    have hpos := hp.factorization_pos_of_dvd hF0 hd
    have hlt : ¬ 2 ≤ F.factorization q := by
      intro hle
      have hs := (hp.pow_dvd_iff_le_factorization hF0).mpr hle
      exact S5 q hp (by omega) (by simpa using (show q≠3 by omega)) (by simpa [pow_two] using hs)
    omega
  have hchild : ∀ q ∈ Q, child q ∣ q+1 ∧ ¬2 ∣ child q ∧ (q ≠ 11 → q ≤ (child q)^2) := by
    intro q hq
    obtain ⟨hp,hh,hd⟩ := dQ q hq
    exact child_data hh (seed_residue hp (by omega) hd)
  have hDP : D ∣ ∏ p ∈ P, (p+1) := by
    exact (Finset.prod_dvd_prod_of_dvd child (fun q => q+1) (fun q hq => (hchild q hq).1)).trans
      (Finset.prod_dvd_prod_of_subset Q P (fun p => p+1) hQP)
  have hboth : F*D ∣ (2^a+1)*2^b*∏ p ∈ P, (p+1) :=
    mul_dvd_mul (dvd_mul_right F (2^b)) hDP
  rw [E,←Finset.prod_sdiff (f:=fun p:ℕ => p) hQP,hF] at hboth
  have hQpos : 0 < ∏ q ∈ Q, q := Finset.prod_pos fun q hq => (dQ q hq).1.pos
  have hcancel : T*D ∣ 2^(a+1)*(3^u*∏ p ∈ P\Q,p) := by
    apply (Nat.mul_dvd_mul_iff_left hQpos).mp
    convert hboth using 1 <;> ac_rfl
  have hodd : ¬2 ∣ T*D := by
    rw [Nat.prime_two.dvd_mul]
    rintro (ht | hd)
    · exact (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow ht)
    · obtain ⟨q,hq,hh⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hd
      exact (hchild q hq).2.1 hh
  have hdiv := (((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm.pow_right (a+1)).dvd_mul_left).mp hcancel
  have hpos : 0 < 3^u*∏ p ∈ P\Q,p := mul_pos (by positivity)
    (Finset.prod_pos fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1.pos)
  have hcap := Nat.le_of_dvd hpos hdiv
  have hsize : 9*(∏ q ∈ Q, q) ≤ 11*D^2 := seed_product_le (fun q hq => (hchild q hq).2.2)

  have hpoint : ∀ q ∈ Q, q ≤ 4*child q ∧ 0 < child q := by
    intro q hq
    obtain ⟨hp,hbig,hd⟩ := dQ q hq
    have hr := seed_residue hp (by omega) hd
    rcases hr with h | h
    · rw [child,if_pos h]
      omega
    · have h4 : q%4 ≠ 1 := by omega
      rw [child,if_neg h4]
      omega
  constructor
  · change 9*T*F ≤ _
    rw [hF]
    calc
      _ = T^2*(9*∏ q ∈ Q,q) := by ring
      _ ≤ T^2*(11*D^2) := Nat.mul_le_mul_left _ hsize
      _ = 11*(T*D)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 11 (Nat.pow_le_pow_left hcap 2)
  constructor
  · have hcount : (∏ q ∈ Q,q) ≤ 4^Q.card*D := by
      calc
        _ ≤ ∏ q ∈ Q,4*child q := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun q hq => (hpoint q hq).1)
        _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const]
    change F ≤ _
    rw [hF]
    calc
      _ ≤ T*(4^Q.card*D) := Nat.mul_le_mul_left _ hcount
      _ = 4^Q.card*(T*D) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcap
  · intro k
    change T*F^k ≤ _
    rw [hF,mul_pow]
    have hg := uniform_growth hpoint k
    calc
      _ = T^(k+1)*(∏ q ∈ Q,q)^k := by rw [pow_succ]; ring
      _ ≤ T^(k+1)*(4^(k*4^(k+1))*D^(k+1)) := Nat.mul_le_mul_left _ hg
      _ = 4^(k*4^(k+1))*(T*D)^(k+1) := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcap (k+1))

private theorem cancel_tree {a b c e u : ℕ} {P C : Finset ℕ} (hCP : C ⊆ P)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (he : e=c+u)
    (hC : (1+3^e)*∏ p ∈ C, (p+1) = 2^b*3^c*∏ p ∈ C,p)
    (E : (2^a+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(a+1)*3^e*∏ p ∈ P, p) :
    (2^a+1)*2^b*∏ p ∈ P\C, (p+1) = 2^(a+1)*3^u*∏ p ∈ P\C, p := by
  classical
  have E' := E
  rw [←Finset.prod_sdiff (f:=fun p:ℕ => p+1) hCP,
    ←Finset.prod_sdiff (f:=fun p:ℕ => p) hCP] at E'
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 3^c*∏ p ∈ C,p from mul_pos (by positivity)
    (Finset.prod_pos fun p hp => (hP p (hCP hp)).1.pos))
  calc
    _ = (2^a+1)*((1+3^e)*∏ p ∈ C,(p+1))*(∏ p ∈ P\C,(p+1)) := by rw [hC]; ac_rfl
    _ = 2^(a+1)*3^e*(∏ p ∈ P\C,p)*(∏ p ∈ C,p) := by convert E' using 1 <;> ac_rfl
    _ = _ := by rw [he,pow_add 3 c u]; ac_rfl


/-- The complete odd-prime successor tree starting at 3^e+1, with 3 omitted. -/
def fixedTree : ℕ → Finset ℕ
  | 11 => {67,661,17,331,83,7}
  | 13 => {398581,17,19,617,103,13,7,5}
  | 19 => {2851,101917,23,31,131,389,11,5,13,7}
  | _ => ∅

/-- The residual 3-adic budget after the fixed tree is canceled. -/
def remainingBudget : ℕ → ℕ
  | 11 => 8
  | 13 => 9
  | 19 => 14
  | _ => 0

private theorem fixed_subset {a e : ℕ} {P : Finset ℕ}
    (he : e=11 ∨ e=13 ∨ e=19) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(a+1)*3^e*∏ p ∈ P,p) :
    fixedTree e ⊆ P := by
  obtain ⟨S1,_,_,_,_,_,S7,_⟩ := facts hP (prime_dvd_prime_pow (e:=e) Nat.prime_three) E
  have hn3 : ∀ {q:ℕ}, q ≠ 3 → q ∉ ({3}:Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  rcases he with rfl | rfl | rfl
  · have m67 : 67 ∈ P := S7 67 (by norm_num) (by decide) (hn3 (by decide)) (by decide)
    have m661 : 661 ∈ P := S7 661 (by norm_num) (by decide) (hn3 (by decide)) (by decide)
    have m17 : 17 ∈ P := S1 17 (by norm_num) (by decide) (hn3 (by decide)) 67 m67 (by decide)
    have m331 : 331 ∈ P := S1 331 (by norm_num) (by decide) (hn3 (by decide)) 661 m661 (by decide)
    have m83 : 83 ∈ P := S1 83 (by norm_num) (by decide) (hn3 (by decide)) 331 m331 (by decide)
    have m7 : 7 ∈ P := S1 7 (by norm_num) (by decide) (hn3 (by decide)) 83 m83 (by decide)
    intro p hp
    simp only [fixedTree,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have m398581 : 398581 ∈ P := S7 398581 (by norm_num) (by decide) (hn3 (by decide)) (by decide)
    have m17 : 17 ∈ P := S1 17 (by norm_num) (by decide) (hn3 (by decide)) 398581 m398581 (by decide)
    have m19 : 19 ∈ P := S1 19 (by norm_num) (by decide) (hn3 (by decide)) 398581 m398581 (by decide)
    have m617 : 617 ∈ P := S1 617 (by norm_num) (by decide) (hn3 (by decide)) 398581 m398581 (by decide)
    have m103 : 103 ∈ P := S1 103 (by norm_num) (by decide) (hn3 (by decide)) 617 m617 (by decide)
    have m13 : 13 ∈ P := S1 13 (by norm_num) (by decide) (hn3 (by decide)) 103 m103 (by decide)
    have m7 : 7 ∈ P := S1 7 (by norm_num) (by decide) (hn3 (by decide)) 13 m13 (by decide)
    have m5 : 5 ∈ P := S1 5 (by norm_num) (by decide) (hn3 (by decide)) 19 m19 (by decide)
    intro p hp
    simp only [fixedTree,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have m2851 : 2851 ∈ P := S7 2851 (by norm_num) (by decide) (hn3 (by decide)) (by decide)
    have m101917 : 101917 ∈ P := S7 101917 (by norm_num) (by decide) (hn3 (by decide)) (by decide)
    have m23 : 23 ∈ P := S1 23 (by norm_num) (by decide) (hn3 (by decide)) 2851 m2851 (by decide)
    have m31 : 31 ∈ P := S1 31 (by norm_num) (by decide) (hn3 (by decide)) 2851 m2851 (by decide)
    have m131 : 131 ∈ P := S1 131 (by norm_num) (by decide) (hn3 (by decide)) 101917 m101917 (by decide)
    have m389 : 389 ∈ P := S1 389 (by norm_num) (by decide) (hn3 (by decide)) 101917 m101917 (by decide)
    have m11 : 11 ∈ P := S1 11 (by norm_num) (by decide) (hn3 (by decide)) 131 m131 (by decide)
    have m5 : 5 ∈ P := S1 5 (by norm_num) (by decide) (hn3 (by decide)) 389 m389 (by decide)
    have m13 : 13 ∈ P := S1 13 (by norm_num) (by decide) (hn3 (by decide)) 389 m389 (by decide)
    have m7 : 7 ∈ P := S1 7 (by norm_num) (by decide) (hn3 (by decide)) 13 m13 (by decide)
    intro p hp
    simp only [fixedTree,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem fixed_balance {e : ℕ} (he : e=11 ∨ e=13 ∨ e=19) :
    ∃ b c : ℕ, e = c + remainingBudget e ∧
      (1+3^e)*∏ p ∈ fixedTree e, (p+1) = 2^b*3^c*∏ p ∈ fixedTree e,p := by
  rcases he with rfl | rfl | rfl
  · refine ⟨13,3,rfl,?_⟩
    norm_num [fixedTree,Finset.prod_insert]
  · refine ⟨15,4,rfl,?_⟩
    norm_num [fixedTree,Finset.prod_insert]
  · refine ⟨23,5,rfl,?_⟩
    norm_num [fixedTree,Finset.prod_insert]

theorem outside_product_bounds_balance {a e : ℕ} {P : Finset ℕ} (ha : 0 < a)
    (he : e=11 ∨ e=13 ∨ e=19) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ p ∈ P,(p+1) = 2^(a+1)*3^e*∏ p ∈ P,p) :
    let F := 2^a+1
    let U := (P\fixedTree e)\(F.primeFactors.erase 3)
    9*3^(F.factorization 3)*F ≤ 11*(3^(remainingBudget e)*∏ p ∈ U,p)^2 ∧
      F ≤ 4^(F.primeFactors.erase 3).card*(3^(remainingBudget e)*∏ p ∈ U,p) ∧
      ∀ k : ℕ, 3^(F.factorization 3)*F^k ≤
        4^(k*4^(k+1))*(3^(remainingBudget e)*∏ p ∈ U,p)^(k+1) := by
  have hC := fixed_subset he hP E
  obtain ⟨b,c,hbc,hF⟩ := fixed_balance he
  exact residual_budget ha (fun p hp => hP p (Finset.mem_sdiff.mp hp).1) (cancel_tree hC hP hbc hF E)

private theorem prepared_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (h3pos : 0 < n.factorization 3) :
    let a := padicValNat 2 n
    let e := n.factorization 3
    let P := (n.primeFactors.erase 2).erase 3
    0 < a ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (2^a+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(a+1)*3^e*∏ p ∈ P,p := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p=1 := by
    intro p hp hp2 hp3
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬2 ≤ n.factorization p := fun hx =>
      hp3 ((hS p).mp ⟨hpr,hp2,(hpr.pow_dvd_iff_le_factorization hn0).mpr hx⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos h3pos.ne'
  have h3mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  have ha := Nat.factorization_def n Nat.prime_two
  have hpos : 0 < padicValNat 2 n := by
    rw [← ha]
    exact Nat.prime_two.factorization_pos_of_dvd hn0 (two_dvd_of_isUnitaryPerfect hn)
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3mem (by decide) hs
  rw [ha] at E
  have hset : (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3}:Finset ℕ)) =
      (n.primeFactors.erase 2).erase 3 := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    tauto
  rw [hset] at hP E
  exact ⟨hpos,hP,E⟩

theorem outside_product_bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=11 ∨ n.factorization 3=13 ∨ n.factorization 3=19) :
    let e := n.factorization 3
    let F := 2^(padicValNat 2 n)+1
    let P := (n.primeFactors.erase 2).erase 3
    let U := (P\fixedTree e)\(F.primeFactors.erase 3)
    9*3^(F.factorization 3)*F ≤ 11*(3^(remainingBudget e)*∏ p ∈ U,p)^2 ∧
      F ≤ 4^(F.primeFactors.erase 3).card*(3^(remainingBudget e)*∏ p ∈ U,p) ∧
      ∀ k : ℕ, 3^(F.factorization 3)*F^k ≤
        4^(k*4^(k+1))*(3^(remainingBudget e)*∏ p ∈ U,p)^(k+1) := by
  obtain ⟨ha,hP,E⟩ := prepared_balance hn hS (by omega)
  exact outside_product_bounds_balance ha he hP E


theorem outside_prime {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=11 ∨ n.factorization 3=13 ∨ n.factorization 3=19)
    (ha : (n.factorization 3=11 → 26 ≤ padicValNat 2 n) ∧
      (n.factorization 3=13 → 29 ≤ padicValNat 2 n) ∧
      (n.factorization 3=19 → 45 ≤ padicValNat 2 n)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∣ n ∧ p ∉ fixedTree (n.factorization 3)
      ∧ ¬p ∣ 2^(padicValNat 2 n)+1 := by
  classical
  let e := n.factorization 3
  let a := padicValNat 2 n
  let F := 2^a+1
  let P := (n.primeFactors.erase 2).erase 3
  let U := (P\fixedTree e)\(F.primeFactors.erase 3)
  have hm := (outside_product_bounds hn hS he).1
  change 9*3^(F.factorization 3)*F ≤ 11*(3^(remainingBudget e)*∏ p ∈ U,p)^2 at hm
  have hnonempty : U.Nonempty := by
    by_contra! hU
    rw [hU,Finset.prod_empty,mul_one] at hm
    have hlow : 9*F ≤ 9*3^(F.factorization 3)*F := by
      exact Nat.mul_le_mul_right F (by
        simpa using (Nat.mul_le_mul_left 9 (Nat.one_le_pow (F.factorization 3) 3 (by decide))))
    have hall := hlow.trans hm
    have obstruction (L : ℕ) (hL : L ≤ a)
        (h : 11*(3^(remainingBudget e))^2 < 9*2^L) : False := by
      have hpow : 2^L ≤ F := (Nat.pow_le_pow_right (by decide) hL).trans (Nat.le_succ _)
      exact (not_le_of_gt h) ((Nat.mul_le_mul_left 9 hpow).trans hall)
    rcases he with h | h | h
    · apply obstruction 26 (ha.1 h)
      norm_num [e,h,remainingBudget]
    · apply obstruction 29 (ha.2.1 h)
      norm_num [e,h,remainingBudget]
    · apply obstruction 45 (ha.2.2 h)
      norm_num [e,h,remainingBudget]
  obtain ⟨p,hp⟩ := hnonempty
  obtain ⟨hR,hnq⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hP,hC⟩ := Finset.mem_sdiff.mp hR
  have hne3 : p ≠ 3 := Finset.ne_of_mem_erase hP
  have hP2 := Finset.mem_of_mem_erase hP
  have hne2 : p ≠ 2 := Finset.ne_of_mem_erase hP2
  have hpn := Finset.mem_of_mem_erase hP2
  have hprime := Nat.prime_of_mem_primeFactors hpn
  refine ⟨p,hprime,hne2,hne3,Nat.dvd_of_mem_primeFactors hpn,hC,?_⟩
  intro hd
  exact hnq (Finset.mem_erase.mpr ⟨hne3,Nat.mem_primeFactors.mpr ⟨hprime,hd,by dsimp [F]; positivity⟩⟩)

end OMA.Erdos1052ThreeFixedTrees
