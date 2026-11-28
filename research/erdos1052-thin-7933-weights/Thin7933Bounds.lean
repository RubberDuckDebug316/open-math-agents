import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Donor floors and final scalar comparison in the thin 63463/131071 branch

The two prime divisibility estimates below replace the 13947 cutoff at
223 and 607 in @sanchan's PR 24201 by any cutoff up to 25000.
They verify two of the path improvements in @AlfredMelson's argument
(desk notes 204800, 204813, 204927); the scalar lemmas check the
three rational budgets and the final comparison in the hardest case.
-/

namespace OMA.Erdos1052Thin7933Audit

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9 (split_odd)

private theorem composite_certificate {p x y : ℕ} (hx : 1<x) (hy : 1<y) (h : p=x*y) : ¬p.Prime := by
  rw [h]
  intro hp
  have he := (Nat.prime_mul_iff.mp hp)
  rcases he with h | h <;> omega

private theorem small_cofactor {B m : ℕ} (hm : 0 < m) (hsize : m < B*B)
    (hf : ∀ r : ℕ, r.Prime → r ∣ m → B ≤ r) : m=1 ∨ m.Prime := by
  by_cases hm1 : m=1
  · exact Or.inl hm1
  right
  obtain ⟨r,hr,hrm⟩ := Nat.exists_prime_and_dvd hm1
  have hBr := hf r hr hrm
  obtain ⟨t,ht⟩ := hrm
  by_cases ht1 : t=1
  · simpa [ht,ht1] using hr
  obtain ⟨s,hs,hst⟩ := Nat.exists_prime_and_dvd ht1
  have hsm : s ∣ m := hst.trans (ht ▸ dvd_mul_left t r)
  have hBs := hf s hs hsm
  have htpos : 0 < t := Nat.pos_of_ne_zero fun hz => hm.ne' (by rw [ht,hz,mul_zero])
  have hb := Nat.mul_le_mul hBr (hBs.trans (Nat.le_of_dvd htpos hst))
  omega

private theorem exclude_223_1 {e p : ℕ} (hp : p.Prime) (he : e ≤ 14)
    (eqn : p=2*223*2^e*1-1) (h1783 : p ≠ 1783) : False := by
  subst p
  interval_cases e
  · exact (composite_certificate (x:=5) (y:=89) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=297) (by decide) (by decide) (by decide)) hp
  · exact h1783 (by decide)
  · exact (composite_certificate (x:=3) (y:=1189) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=5) (y:=1427) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=4757) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=17) (y:=1679) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=19029) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=5) (y:=22835) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=76117) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=13) (y:=35131) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=304469) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=5) (y:=365363) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=1217877) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=17) (y:=429839) (by decide) (by decide) (by decide)) hp

private theorem exclude_223_607 {e p : ℕ} (hp : p.Prime) (he : e ≤ 5)
    (eqn : p=2*223*2^e*607-1) (h1783 : p ≠ 1783) : False := by
  subst p
  interval_cases e
  · exact (composite_certificate (x:=11) (y:=24611) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=180481) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=13) (y:=83299) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=721925) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=7) (y:=618793) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=2887701) (by decide) (by decide) (by decide)) hp

private theorem exclude_223_7933 {e p : ℕ} (hp : p.Prime) (he : e ≤ 1)
    (eqn : p=2*223*2^e*7933-1) (h1783 : p ≠ 1783) : False := by
  subst p
  interval_cases e
  · exact (composite_certificate (x:=11) (y:=321647) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=2358745) (by decide) (by decide) (by decide)) hp

theorem donor_floor_223 {p L : ℕ} (hp : p.Prime) (hL : L ≤ 25000) (hd : 223 ∣ p+1)
    (hsq : ¬223*223 ∣ p+1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r=223 ∨ r=607 ∨ r=7933 ∨ L ≤ r)
    (h1783 : p ≠ 1783) : 2*223*L-1 ≤ p := by
  by_contra! hlt
  have hp2 : p≠2 := by rintro rfl; norm_num at hd
  obtain ⟨e,m,hmo,hform⟩ := split_odd hp hp2 (by norm_num) hd
  have hmpos := hmo.pos
  have hpow : 1 ≤ 2^e := Nat.one_le_two_pow
  have hratio : 2^e*m<L := by
    have eqn : p+1=446*(2^e*m) := by rw [hform]
    omega
  have hms : m<L := (Nat.le_mul_of_pos_left m hpow).trans_lt hratio
  have hco (r : ℕ) (hr : r.Prime) (hrm : r ∣ m) : r=607 ∨ r=7933 := by
    have hr2 : r≠2 := by rintro rfl; have := Nat.odd_iff.mp (hmo.of_dvd_nat hrm); omega
    have hrp : r ∣ p+1 := by rw [hform]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hrm _) _
    have hrc : r≠223 := by
      rintro rfl
      obtain ⟨k,hk⟩ := hrm
      exact hsq ⟨2*2^e*k,by rw [hform,hk]; ring⟩
    have hrl : r<L := (Nat.le_of_dvd hmpos hrm).trans_lt hms
    have hopt := hgap r hr hr2 hrp
    omega
  have opts := small_cofactor (B:=223) hmpos (by omega) (fun r hr hrm => by have := hco r hr hrm; omega)
  rcases opts with hm | hp_m
  · subst m
    have hepow : 2^e < 2^15 := by norm_num at hratio ⊢; omega
    have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hepow
    exact exclude_223_1 (e:=e) hp (by omega) (by omega) h1783
  · rcases hco m hp_m (dvd_refl _) with hm | hm
    · subst m
      have hepow : 2^e < 2^6 := by norm_num at hratio ⊢; omega
      have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hepow
      exact exclude_223_607 (e:=e) hp (by omega) (by omega) h1783
    · subst m
      have hepow : 2^e < 2^2 := by norm_num at hratio ⊢; omega
      have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hepow
      exact exclude_223_7933 (e:=e) hp (by omega) (by omega) h1783

private theorem exclude_607_1 {e p : ℕ} (hp : p.Prime) (he : e ≤ 14)
    (eqn : p=2*607*2^e*1-1) (h1213 : p ≠ 1213) (h19423 : p ≠ 19423) : False := by
  subst p
  interval_cases e
  · exact h1213 (by decide)
  · exact (composite_certificate (x:=3) (y:=809) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=5) (y:=971) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=3237) (by decide) (by decide) (by decide)) hp
  · exact h19423 (by decide)
  · exact (composite_certificate (x:=3) (y:=12949) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=5) (y:=15539) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=51797) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=11) (y:=28253) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=207189) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=5) (y:=248627) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=828757) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=29) (y:=171467) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=3315029) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=5) (y:=3978035) (by decide) (by decide) (by decide)) hp

theorem donor_floor_607 {p L : ℕ} (hp : p.Prime) (hL : L ≤ 25000) (hd : 607 ∣ p+1)
    (hsq : ¬607*607 ∣ p+1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r=607 ∨ L ≤ r)
    (h1213 : p ≠ 1213) (h19423 : p ≠ 19423) : 2*607*L-1 ≤ p := by
  by_contra! hlt
  have hp2 : p≠2 := by rintro rfl; norm_num at hd
  obtain ⟨e,m,hmo,hform⟩ := split_odd hp hp2 (by norm_num) hd
  have hmpos := hmo.pos
  have hpow : 1 ≤ 2^e := Nat.one_le_two_pow
  have hratio : 2^e*m<L := by
    have eqn : p+1=1214*(2^e*m) := by rw [hform]
    omega
  have hms : m<L := (Nat.le_mul_of_pos_left m hpow).trans_lt hratio
  have hco (r : ℕ) (hr : r.Prime) (hrm : r ∣ m) : False := by
    have hr2 : r≠2 := by rintro rfl; have := Nat.odd_iff.mp (hmo.of_dvd_nat hrm); omega
    have hrp : r ∣ p+1 := by rw [hform]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hrm _) _
    have hrc : r≠607 := by
      rintro rfl
      obtain ⟨k,hk⟩ := hrm
      exact hsq ⟨2*2^e*k,by rw [hform,hk]; ring⟩
    have hrl : r<L := (Nat.le_of_dvd hmpos hrm).trans_lt hms
    have hopt := hgap r hr hr2 hrp
    omega
  have opts := small_cofactor (B:=223) hmpos (by omega) (fun r hr hrm => (hco r hr hrm).elim)
  rcases opts with hm | hp_m
  · subst m
    have hepow : 2^e < 2^15 := by norm_num at hratio ⊢; omega
    have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hepow
    exact exclude_607_1 (e:=e) hp (by omega) (by omega) h1213 h19423
  · exact hco m hp_m (dvd_refl _)



/-- The lower abundance bound for the thirteen mandatory simple vertices. -/
theorem gap_thirteen {m K K' : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK : 0<K) (hK1 : K≤K')
    (E : (2^m+1)*K'*∏ p∈P,(p+1) = 2^(m+1)*K*∏ p∈P,p)
    (sub : ({3,5,7,19,31,223,607,3967,7933,63463,131071,524287,1048573} : Finset ℕ) ⊆ P) :
    ∀ p ∈ P, p ∉ ({3,5,7,19,31,223,607,3967,7933,63463,131071,524287,1048573} : Finset ℕ) → 22001 ≤ p := by
  let C : Finset ℕ := {3,5,7,19,31,223,607,3967,7933,63463,131071,524287,1048573}
  intro p hp hn
  change p ∉ C at hn
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.S_abund hP hK hK1 E (Finset.insert_subset hp sub)
  change (∏ q∈insert p C,(q+1)) < 2*∏ q∈insert p C,q at hprod
  rw [Finset.prod_insert hn,Finset.prod_insert hn] at hprod
  have htop : (∏ q∈C,(q+1))=2409367401163029828335683989023930449920 := by norm_num [C,Finset.prod_insert]
  have hbase : (∏ q∈C,q)=1204738456487650929485180815904942232885 := by norm_num [C,Finset.prod_insert]
  rw [htop,hbase] at hprod
  omega

theorem donor_choice_131071 {p : ℕ} (hp : p.Prime) (hd : 131071 ∣ p+1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → 13947 ≤ r) :
    p=4194271 ∨ 8388543 ≤ p := by
  by_contra! hx
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e,m,hmo,form⟩ := split_odd hp hp2 (by norm_num) hd
  have hsub : 2^e*m<32 := by
    have : p+1=262142*(2^e*m) := by rw [form]
    omega
  have hml : m<32 := (Nat.le_mul_of_pos_left m Nat.one_le_two_pow).trans_lt hsub
  have hm1 : m=1 := by
    by_contra hm
    obtain ⟨r,hr,hrm⟩ := Nat.exists_prime_and_dvd hm
    have hr2 : r≠2 := by rintro rfl; have := Nat.odd_iff.mp (hmo.of_dvd_nat hrm); omega
    have hrd : r ∣ p+1 := by rw [form]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hrm _) _
    have hbig := hgap r hr hr2 hrd
    have hrle := Nat.le_of_dvd hmo.pos hrm
    omega
  subst m
  rw [mul_one] at form hsub
  have he : e<5 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hsub
  obtain rfl : p=2*131071*2^e-1 := by omega
  interval_cases e
  · exact (composite_certificate (x:=11) (y:=23831) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=174761) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=13) (y:=80659) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=699045) (by decide) (by decide) (by decide)) hp
  · exact hx.1 (by decide)

theorem donor_floor_4194271 {p : ℕ} (hp : p.Prime) (hd : 4194271 ∣ p+1) :
    33554167 ≤ p := by
  obtain ⟨j,hj⟩ := hd
  by_contra! hlt
  have hj0 : 0<j := by omega
  have hj8 : j<8 := by omega
  obtain rfl : p=4194271*j-1 := by omega
  interval_cases j
  · exact (composite_certificate (x:=2) (y:=2097135) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=7) (y:=1198363) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=2) (y:=6291406) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=3) (y:=5592361) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=2) (y:=10485677) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=5) (y:=5033125) (by decide) (by decide) (by decide)) hp
  · exact (composite_certificate (x:=2) (y:=14679948) (by decide) (by decide) (by decide)) hp

private theorem ratio_bound {p L : ℕ} (hL : 1<L) (hp : L≤p) :
    ((p:ℚ)+1)/((p:ℚ)-1) ≤ ((L:ℚ)+1)/((L:ℚ)-1) := by
  have ht : (1:ℚ)<L := by exact_mod_cast hL
  have hs : (L:ℚ)≤p := by exact_mod_cast hp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

theorem edge_4194271 {p : ℕ} (hp : p.Prime) (hd : 4194271 ∣ p+1) :
    (1+1/(4194271:ℚ))*(((p:ℚ)+1)/((p:ℚ)-1)) ≤ 1+(5/4)/4194270 := by
  have h := ratio_bound (L:=33554167) (by decide) (donor_floor_4194271 hp hd)
  have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 1+1/4194271)
  exact hh.trans (by norm_num)

theorem alternate_parent_weight {p : ℕ} (hp : p.Prime) (hd : 131071 ∣ p+1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → 13947 ≤ r)
    (w : ℚ) (hex : p=4194271 → w ≤ 1+(5/4)/4194270)
    (hw : w ≤ ((p:ℚ)+1)/((p:ℚ)-1)) : w ≤ 1+(5/4)/4194270 := by
  rcases donor_choice_131071 hp hd hgap with h | h
  · exact hex h
  · exact (hw.trans (ratio_bound (by decide : 1<8388543) h)).trans (by norm_num)


/-- Both donor cutoffs in the hardest case, now with the arithmetic gaps
derived from the unitary balance and the thirteen specified simple primes. -/
theorem hard_donors {m K K' : ℕ} {P N : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK : 0 < K) (hK1 : K≤K')
    (hker : ∀ c, c.Prime → c ∣ K → c ∈ N) (hN : ∀ z ∈ N, 25000 ≤ z)
    (E : (2^m+1)*K'*∏ p∈P,(p+1) = 2^(m+1)*K*∏ p∈P,p)
    (sub : ({3,5,7,19,31,223,607,3967,7933,63463,131071,524287,1048573} : Finset ℕ) ⊆ P) :
    let least := fun c p : ℕ => ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ N → r ∣ p+1 → c≤r
    (∀ p∈P, 223 ∣ p+1 → least 223 p → 9812445 ≤ p) ∧
    (∀ p∈P, 607 ∣ p+1 → least 607 p → 26709213 ≤ p) ∧
    (∀ p∈P, 131071 ∣ p+1 → least 131071 p → p=4194271 ∨ 8388543 ≤ p) := by
  obtain ⟨closed,_,unique,_,_,square,_,_⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hker E
  have gap := gap_thirteen hP hK hK1 E sub
  have outside {c : ℕ} (hc : c<25000) : c ∉ N := fun h => (not_le_of_gt hc) (hN c h)
  have absent {q : ℕ} (hq : q < 22001)
      (hn : q ∉ ({3,5,7,19,31,223,607,3967,7933,63463,131071,524287,1048573}:Finset ℕ)) :
      q ∉ P := fun h => (not_le_of_gt hq) (gap q h hn)
  have small {r p c : ℕ} (hp : p∈P) (hr : r.Prime) (hr2 : r≠2) (hd : r∣p+1)
      (hmin : ∀ t : ℕ, t.Prime → t≠2 → t∉N → t∣p+1 → c≤t) :
      22001 ≤ r ∨ (c≤r ∧ (r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=607 ∨ r=3967 ∨ r=7933)) := by
    by_cases hn : r∈N
    · left; have := hN r hn; omega
    have hm := closed r hr hr2 hn p hp hd
    by_cases hhard : r∈({3,5,7,19,31,223,607,3967,7933,63463,131071,524287,1048573}:Finset ℕ)
    · have hle := hmin r hr hr2 hn hd
      simp only [Finset.mem_insert,Finset.mem_singleton] at hhard
      omega
    · exact Or.inl (gap r hm hhard)
  have source3967 (p : ℕ) (hp : p∈P) (hd : 3967 ∣ p+1) : p=7933 :=
    unique 3967 (by norm_num) (by decide) (outside (by decide)) p hp 7933 (sub (by decide)) hd (by decide)
  have source7933 (p : ℕ) (hp : p∈P) (hd : 7933 ∣ p+1) : p=63463 :=
    unique 7933 (by norm_num) (by decide) (outside (by decide)) p hp 63463 (sub (by decide)) hd (by decide)
  refine ⟨?_,?_,?_⟩
  · intro p hp hd hmin
    apply donor_floor_223 (L:=22001) (hP p hp).1 (by decide) hd
      (square 223 (by norm_num) (by decide) (outside (by decide)) p hp)
    · intro r hr hr2 hrd
      have hh := small hp hr hr2 hrd hmin
      have hr3967 : r≠3967 := by rintro rfl; rw [source3967 p hp hrd] at hd; norm_num at hd
      omega
    · rintro rfl
      exact absent (by decide) (by decide) hp
  · intro p hp hd hmin
    apply donor_floor_607 (L:=22001) (hP p hp).1 (by decide) hd
      (square 607 (by norm_num) (by decide) (outside (by decide)) p hp)
    · intro r hr hr2 hrd
      have hh := small hp hr hr2 hrd hmin
      have hr3967 : r≠3967 := by rintro rfl; rw [source3967 p hp hrd] at hd; norm_num at hd
      have hr7933 : r≠7933 := by rintro rfl; rw [source7933 p hp hrd] at hd; norm_num at hd
      omega
    · rintro rfl
      exact absent (by decide) (by decide) hp
    · rintro rfl
      exact absent (by decide) (by decide) hp
  · intro p hp hd hmin
    apply donor_choice_131071 (hP p hp).1 hd
    intro r hr hr2 hrd
    have hh := small hp hr hr2 hrd hmin
    omega


/-- Use one valid weight on Mersenne leaves and another valid weight
on the actual non-Mersenne leaves, taking the pointwise minimum on
internal vertices. This is the interface to a profiled leaf bound. -/
theorem mixed_leaf_product (P : Finset ℕ) (g : ℕ → ℕ) (β γ : ℕ → ℚ)
    (hpos : ∀ p ∈ P, 0 < p) (hlt : ∀ p ∈ P, g p ∈ P → g p < p)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p=g p' → p=p')
    (bases : ∀ p ∈ P, 1+1/(p:ℚ) ≤ β p ∧ 1+1/(p:ℚ) ≤ γ p)
    (edges : ∀ p ∈ P, g p ∈ P →
      (1+1/(g p:ℚ))*β p ≤ β (g p) ∧ (1+1/(g p:ℚ))*γ p ≤ γ (g p)) :
    let leaves := P.filter (fun q => g q ∉ P)
    (∏ p ∈ P,(1+1/(p:ℚ))) ≤
      (∏ q ∈ leaves.filter (fun q => ordCompl[2] (q+1) = 1),β q) *
      (∏ q ∈ leaves.filter (fun q => ¬ ordCompl[2] (q+1) = 1),γ q) := by
  classical
  let w := fun p => min (β p) (γ p)
  let leaves := P.filter (fun q => g q ∉ P)
  let keep := fun q => ordCompl[2] (q+1) = 1
  have hbase : ∀ p ∈ P, 1+1/(p:ℚ) ≤ w p := fun p hp =>
    le_min (bases p hp).1 (bases p hp).2
  have hstep : ∀ p ∈ P, g p ∈ P → (1+1/(g p:ℚ))*w p ≤ w (g p) := by
    intro p hp hgp
    have pos : (0:ℚ) ≤ 1+1/(g p:ℚ) := by positivity
    exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) pos).trans (edges p hp hgp).1)
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) pos).trans (edges p hp hgp).2)
  have hp := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.path_bound g w P.card P rfl
    hpos hlt hinj hbase hstep
  have hwpos : ∀ p ∈ leaves, 0≤w p := fun p hh =>
    (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (hbase p (Finset.mem_filter.mp hh).1)
  have hβpos : ∀ p ∈ leaves.filter keep, 0≤β p := fun p hh =>
    (hwpos p (Finset.mem_filter.mp hh).1).trans (min_le_left _ _)
  have hfirst : (∏ q ∈ leaves.filter keep,w q) ≤ ∏ q ∈ leaves.filter keep,β q :=
    Finset.prod_le_prod (fun q hq => hwpos q (Finset.mem_filter.mp hq).1) (fun _ _ => min_le_left _ _)
  have hsecond : (∏ q ∈ leaves.filter (fun p => ¬keep p),w q) ≤
      ∏ q ∈ leaves.filter (fun p => ¬keep p),γ q :=
    Finset.prod_le_prod (fun q hq => hwpos q (Finset.mem_filter.mp hq).1) (fun _ _ => min_le_right _ _)
  change (∏ p∈P,(1+1/(p:ℚ))) ≤
    (∏ q∈leaves.filter keep,β q)*(∏ q∈leaves.filter (fun p => ¬keep p),γ q)
  calc
    _ ≤ ∏ q ∈ leaves,w q := hp
    _ = _ := (Finset.prod_filter_mul_prod_filter_not leaves keep w).symm
    _ ≤ _ := mul_le_mul hfirst hsecond
      (Finset.prod_nonneg fun q hq => hwpos q (Finset.mem_filter.mp hq).1) (Finset.prod_nonneg hβpos)


private theorem phi_mono {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    x^2/(1-x) ≤ y^2/(1-y) := by
  have hxs : x^2 ≤ y^2 := pow_le_pow_left₀ hx hxy 2
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    (mul_le_mul hxs (by linarith) (by linarith) (sq_nonneg _))

/-- The cost estimate in the written proof reduces to these two
profile inequalities and the two original reciprocal budgets. -/
theorem smooth_cost_budget {h : ℕ} {s D : ℚ} (hs : 0 ≤ s) (hthin : s ≤ 1/25000)
    (hadm : ((h:ℚ)+3)*s ≤ 4/2097)
    (profile : D ≤ (25000/24999) * ((1113/1000)*s + (h:ℚ)*(661/(3000*10^8)) +
      236343431/10^15 + (4/3)*s^2/(1-s)))
    (coarse : D ≤ (25000/24999) * ((4/3)*s + (4/3)*s^2/(1-s))) :
    D ≤ 3364022197454707/74994000120000000000 := by
  have fine (S H : ℚ) (hS : s ≤ S) (hS1 : S < 1) (hH : (h:ℚ) ≤ H) :
      D ≤ (25000/24999)*((1113/1000)*S + H*(661/(3000*10^8)) +
        236343431/10^15 + (4/3)*S^2/(1-S)) := by
    have hquad := phi_mono hs hS hS1
    ring_nf at profile hquad ⊢
    linarith
  by_cases h44 : h≤44
  · have hb := fine (1/25000) 44 hthin (by norm_num) (by exact_mod_cast h44)
    exact hb.trans (by norm_num)
  by_cases h54 : h≤54
  · have hl : (45:ℚ) ≤ h := by exact_mod_cast (show 45≤h by omega)
    have hS : s ≤ 4/(48*2097) := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) hs]
    have hb := fine (4/(48*2097)) 54 hS (by norm_num) (by exact_mod_cast h54)
    exact hb.trans (by norm_num)
  · have hl : (55:ℚ) ≤ h := by exact_mod_cast (show 55≤h by omega)
    have hS : s ≤ 4/(58*2097) := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) hs]
    have hquad := phi_mono hs hS (by norm_num)
    ring_nf at coarse hquad ⊢
    linarith

/-- The hardest Mersenne configuration (both 524287 and 1048573 simple)
has a strict total weight below two with the profiled cost. -/
theorem hard_scalar {D : ℚ} (hD : D ≤ 3364022197454707/74994000120000000000) :
    (281474976710657/281474976710656)*
      (4/3*(6/5*(20/19*(608/607*((2*607*22001)/(2*607*22001-2))))))*
      (8/7*(224/223*((2*223*22001)/(2*223*22001-2))))*
      (32/31*(3968/3967*(7934/7933*(63464/63463*(1770236922/1770236920)))))*
      (131072/131071*(1+(5/4)/4194270))*
      (524288/524287*(1048574/1048573*(2147477504/2147477502)))*
      (536870912/536870911)*(1+1/(125000*5000))/(1-D) < 2 := by
  rw [div_lt_iff₀ (by linarith : 0 < 1-D)]
  norm_num
  linarith

end OMA.Erdos1052Thin7933Audit
