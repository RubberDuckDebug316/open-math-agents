import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
# A necessary bounded odd supplier for the thick 607 branch

Suppose 2048 divides a and the thick 607 product exceeds 5001/5000.
The admissibility cap bounds the support by 44 (project note #189950).
The exact two parity tables below list the possible bounded base-two
factors. Combining the individual reciprocal weights with the remaining
44 possible slots forces some repeated prime below 2000000 to receive
its copies wholly from the odd prime-power components. The method extends
the separate 991/1783 calculation in PR 41552 and the order proof in
@adammcarter's PR 8836. When 16384 divides a, the mandatory direct prime congruent to 2 modulo 3
is at least 2000000, and another, wholly odd-supplied member is below
1100000. Team plan #199384.
-/

namespace OMA.Erdos1052Thick607

private theorem neg_of_root {q a : ℕ} (h : q ∣ 2^a + 1) : (2:ZMod q)^a = -1 := by
  have hv := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr h
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hv
  exact eq_neg_of_add_eq_zero_left hv

private theorem neg_one_different {q : ℕ} (h : 2 < q) : (-1:ZMod q) ≠ 1 := by
  intro hx
  have h2 : (2:ZMod q) = 0 := by linear_combination -hx
  have hcast : ((2:ℕ):ZMod q) = 0 := by simpa using h2
  have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 q).mp hcast)
  omega

private theorem pminus_one {q t : ℕ} (hq : q.Prime) (hgt : 2 < q)
    (hr : (2:ZMod q)^(2048*t) = -1) : 4096 ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hx : ((2:ZMod q)^t)^2048 = -1 := by rwa [←pow_mul, Nat.mul_comm t]
  have ho : orderOf ((2:ZMod q)^t) = 2^(11+1) := orderOf_eq_prime_pow (p:=2) (n:=11)
    (by rw [show (2:ℕ)^11 = 2048 by decide,hx];exact neg_one_different hgt)
    (by rw [show (2:ℕ)^(11+1) = 2048*2 by decide,pow_mul,hx];norm_num)
  have hn : (2:ZMod q) ≠ 0 := by
    intro he
    have hcast : ((2:ℕ):ZMod q) = 0 := by simpa using he
    have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 q).mp hcast)
    omega
  simpa only [ho, show (2:ℕ)^(11+1)=4096 by decide] using ZMod.orderOf_dvd_card_sub_one (pow_ne_zero t hn)

private theorem odd_refutes {q b t s : ℕ} (hq : 2 < q) (hs : Odd s)
    (hperiod : (b : ZMod q)^s = 1) (hroot : (b : ZMod q)^t = -1) : False := by
  have hneg : ((b:ZMod q)^t)^s = -1 := by rw [hroot,hs.neg_one_pow]
  rw [←pow_mul, mul_comm t s, pow_mul,hperiod,one_pow] at hneg
  exact neg_one_different hq hneg.symm


private theorem base_certificate {q u b : ℕ}
    (hu : (2:ZMod q)^32 = u) (hb : (u:ZMod q)^64 = b) : (2:ZMod q)^2048 = b := by
  rw [show (2048:ℕ) = 32*64 by decide, pow_mul,hu,hb]

private theorem eq_sign_powers {q b e t : ℕ}
    (he : (b:ZMod q)^e = -1) (ht : (b:ZMod q)^t = -1) :
    (-1:ZMod q)^e = (-1:ZMod q)^t := by
  calc
    _ = ((b:ZMod q)^t)^e := by rw [ht]
    _ = ((b:ZMod q)^e)^t := by rw [←pow_mul, mul_comm, pow_mul]
    _ = _ := by rw [he]

private theorem root_odd {q b e t : ℕ} (hq : 2 < q) (ho : Odd e)
    (he : (b:ZMod q)^e = -1) (ht : (b:ZMod q)^t = -1) : Odd t := by
  by_contra hn
  have ht_even := Nat.not_odd_iff_even.mp hn
  have h := eq_sign_powers he ht
  rw [ho.neg_one_pow,ht_even.neg_one_pow] at h
  exact neg_one_different hq h

private theorem root_even {q b e t : ℕ} (hq : 2 < q) (ho : Even e)
    (he : (b:ZMod q)^e = -1) (ht : (b:ZMod q)^t = -1) : Even t := by
  by_contra hn
  have ht_odd := Nat.not_even_iff_odd.mp hn
  have h := eq_sign_powers he ht
  rw [ho.neg_one_pow,ht_odd.neg_one_pow] at h
  exact neg_one_different hq h.symm

private theorem large_power {q b v d j m : ℕ}
    (h32 : (b : ZMod q)^32 = v) (h : (v:ZMod q)^d * (b:ZMod q)^j = m) :
    (b:ZMod q)^(32*d+j) = m := by rw [pow_add,pow_mul,h32,h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem possible_prime {q : ℕ} (hq : q.Prime) (hbig : 2 < q) (hbound : q < 2000000)
    (hmod : 4096 ∣ q-1) : q ∈ ({12289, 40961, 61441, 65537, 86017, 114689, 147457, 151553, 163841, 176129, 184321, 188417, 249857, 270337, 286721, 307201, 319489, 331777, 380929, 417793, 430081, 471041, 495617, 520193, 557057, 577537, 638977, 643073, 667649, 675841, 724993, 737281, 765953, 778241, 786433, 790529, 921601, 925697, 946177, 962561, 974849, 995329, 1032193, 1073153, 1093633, 1097729, 1130497, 1146881, 1179649, 1191937, 1196033, 1253377, 1318913, 1355777, 1376257, 1417217, 1437697, 1454081, 1503233, 1589249, 1597441, 1662977, 1708033, 1712129, 1720321, 1724417, 1732609, 1748993, 1769473, 1785857, 1794049, 1810433, 1843201, 1847297, 1892353, 1908737, 1990657} : Finset ℕ) := by
  obtain ⟨k,hk⟩ := hmod
  have hkle : k ≤ 488 := by omega
  have heq : q = 4096*k+1 := by omega
  subst q
  interval_cases k <;> first | decide | exact (by norm_num at hq)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem bounded_support {q t : ℕ} (hq : q.Prime) (hbig : 2 < q) (hbound : q < 2000000)
    (hd : q ∣ 2^(2048*t)+1) :
    (q ∈ ({188417, 319489, 417793, 638977, 778241, 974849, 1196033, 1253377, 1712129, 1720321, 1785857, 1794049, 1810433, 1908737} : Finset ℕ) ∧ Odd t) ∨
    (q ∈ ({114689, 163841, 737281, 786433, 1130497, 1146881, 1179649, 1589249, 1769473} : Finset ℕ) ∧ Even t) := by
  have hr := neg_of_root hd
  have hk := pminus_one hq hbig hr
  rw [pow_mul] at hr
  have hset := possible_prime hq hbig hbound hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hset
  rcases hset with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    rw [base_certificate (q:=12289) (u:=10952) (b:=6048) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=3) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=40961) (u:=1641) (b:=5114) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=5) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=61441) (u:=57073) (b:=49200) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=5) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=65537) (u:=1) (b:=1) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=1) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=86017) (u:=52469) (b:=51331) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=21) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=114689) (u:=93624) (b:=56022) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact Or.inr ⟨by decide, root_even (e:=2) (by decide) (by decide) (by reduce_mod_char) hr⟩
  · subst q
    rw [base_certificate (q:=147457) (u:=134714) (b:=3260) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=9) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=151553) (u:=106829) (b:=12381) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=37) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=163841) (u:=39322) (b:=104823) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact Or.inr ⟨by decide, root_even (e:=20) (by decide) (by decide) (by reduce_mod_char) hr⟩
  · subst q
    rw [base_certificate (q:=176129) (u:=61631) (b:=96147) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=43) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=184321) (u:=103675) (b:=36123) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=45) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=188417) (u:=1781) (b:=101898) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact Or.inl ⟨by decide, root_odd (e:=23) (by decide) (by decide) (by reduce_mod_char) hr⟩
  · subst q
    rw [base_certificate (q:=249857) (u:=175323) (b:=184471) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=61) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=270337) (u:=123377) (b:=45429) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=33) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=286721) (u:=173437) (b:=249402) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=5) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=307201) (u:=297316) (b:=29955) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (29955:ZMod 307201)^75 = 1 := by
      rw [show (75:ℕ)=32*2+11 by decide]
      exact large_power (v:=69312) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=75) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=319489) (u:=76669) (b:=319488) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact Or.inl ⟨by decide, root_odd (e:=1) (by decide) (by decide) (by reduce_mod_char) hr⟩
  · subst q
    rw [base_certificate (q:=331777) (u:=114031) (b:=315142) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (315142:ZMod 331777)^81 = 1 := by
      rw [show (81:ℕ)=32*2+17 by decide]
      exact large_power (v:=263559) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=81) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=380929) (u:=373750) (b:=193770) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (193770:ZMod 380929)^93 = 1 := by
      rw [show (93:ℕ)=32*2+29 by decide]
      exact large_power (v:=22652) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=93) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=417793) (u:=55256) (b:=268807) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact Or.inl ⟨by decide, root_odd (e:=17) (by decide) (by decide) (by reduce_mod_char) hr⟩
  · subst q
    rw [base_certificate (q:=430081) (u:=178430) (b:=67847) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=21) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=471041) (u:=15458) (b:=379576) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (379576:ZMod 471041)^115 = 1 := by
      rw [show (115:ℕ)=32*3+19 by decide]
      exact large_power (v:=194077) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=115) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=495617) (u:=445991) (b:=44047) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (44047:ZMod 495617)^121 = 1 := by
      rw [show (121:ℕ)=32*3+25 by decide]
      exact large_power (v:=145823) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=121) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=520193) (u:=253888) (b:=484432) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (484432:ZMod 520193)^127 = 1 := by
      rw [show (127:ℕ)=32*3+31 by decide]
      exact large_power (v:=393199) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=127) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=557057) (u:=57826) (b:=116715) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=17) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=577537) (u:=402164) (b:=378819) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=47) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=638977) (u:=402879) (b:=580227) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact Or.inl ⟨by decide, root_odd (e:=13) (by decide) (by decide) (by reduce_mod_char) hr⟩
  · subst q
    rw [base_certificate (q:=643073) (u:=525802) (b:=273064) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (273064:ZMod 643073)^157 = 1 := by
      rw [show (157:ℕ)=32*4+29 by decide]
      exact large_power (v:=97920) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=157) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=667649) (u:=648928) (b:=234012) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (234012:ZMod 667649)^163 = 1 := by
      rw [show (163:ℕ)=32*5+3 by decide]
      exact large_power (v:=575367) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=163) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=675841) (u:=673582) (b:=218210) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=11) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=724993) (u:=108764) (b:=445246) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (445246:ZMod 724993)^177 = 1 := by
      rw [show (177:ℕ)=32*5+17 by decide]
      exact large_power (v:=176963) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=177) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=737281) (u:=305471) (b:=434978) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (434978:ZMod 737281)^90 = 737280 := by
      rw [show (90:ℕ)=32*2+26 by decide]
      exact large_power (v:=130476) (by reduce_mod_char) (by reduce_mod_char)
    exact Or.inr ⟨by decide, root_even (e:=90) (by decide) (by decide) ((show _ = _ from hp).trans (by reduce_mod_char)) hr⟩
  · subst q
    rw [base_certificate (q:=765953) (u:=268825) (b:=82777) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (82777:ZMod 765953)^187 = 1 := by
      rw [show (187:ℕ)=32*5+27 by decide]
      exact large_power (v:=349095) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=187) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=778241) (u:=633458) (b:=6725) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact Or.inl ⟨by decide, root_odd (e:=19) (by decide) (by decide) (by reduce_mod_char) hr⟩
  · subst q
    rw [base_certificate (q:=786433) (u:=256683) (b:=515284) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (515284:ZMod 786433)^96 = 786432 := by
      rw [show (96:ℕ)=32*3+0 by decide]
      exact large_power (v:=393985) (by reduce_mod_char) (by reduce_mod_char)
    exact Or.inr ⟨by decide, root_even (e:=96) (by decide) (by decide) ((show _ = _ from hp).trans (by reduce_mod_char)) hr⟩
  · subst q
    rw [base_certificate (q:=790529) (u:=23239) (b:=185268) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (185268:ZMod 790529)^193 = 1 := by
      rw [show (193:ℕ)=32*6+1 by decide]
      exact large_power (v:=140319) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=193) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=921601) (u:=306636) (b:=139157) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=45) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=925697) (u:=658913) (b:=869767) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (869767:ZMod 925697)^113 = 1 := by
      rw [show (113:ℕ)=32*3+17 by decide]
      exact large_power (v:=262468) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=113) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=946177) (u:=269893) (b:=944367) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=33) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=962561) (u:=20114) (b:=484319) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (484319:ZMod 962561)^235 = 1 := by
      rw [show (235:ℕ)=32*7+11 by decide]
      exact large_power (v:=350992) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=235) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=974849) (u:=757451) (b:=974848) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact Or.inl ⟨by decide, root_odd (e:=1) (by decide) (by decide) (by reduce_mod_char) hr⟩
  · subst q
    rw [base_certificate (q:=995329) (u:=122661) (b:=984497) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (984497:ZMod 995329)^81 = 1 := by
      rw [show (81:ℕ)=32*2+17 by decide]
      exact large_power (v:=569968) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=81) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1032193) (u:=12223) (b:=896809) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=63) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=1073153) (u:=208990) (b:=1020149) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (1020149:ZMod 1073153)^131 = 1 := by
      rw [show (131:ℕ)=32*4+3 by decide]
      exact large_power (v:=906452) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=131) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1093633) (u:=270505) (b:=406653) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (406653:ZMod 1093633)^267 = 1 := by
      rw [show (267:ℕ)=32*8+11 by decide]
      exact large_power (v:=642083) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=267) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1097729) (u:=651448) (b:=238876) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (238876:ZMod 1097729)^67 = 1 := by
      rw [show (67:ℕ)=32*2+3 by decide]
      exact large_power (v:=106721) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=67) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1130497) (u:=209193) (b:=976989) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact Or.inr ⟨by decide, root_even (e:=46) (by decide) (by decide) (by reduce_mod_char) hr⟩
  · subst q
    rw [base_certificate (q:=1146881) (u:=1044832) (b:=347586) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (347586:ZMod 1146881)^70 = 1146880 := by
      rw [show (70:ℕ)=32*2+6 by decide]
      exact large_power (v:=237976) (by reduce_mod_char) (by reduce_mod_char)
    exact Or.inr ⟨by decide, root_even (e:=70) (by decide) (by decide) ((show _ = _ from hp).trans (by reduce_mod_char)) hr⟩
  · subst q
    rw [base_certificate (q:=1179649) (u:=1044936) (b:=959230) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (959230:ZMod 1179649)^72 = 1179648 := by
      rw [show (72:ℕ)=32*2+8 by decide]
      exact large_power (v:=433557) (by reduce_mod_char) (by reduce_mod_char)
    exact Or.inr ⟨by decide, root_even (e:=72) (by decide) (by decide) ((show _ = _ from hp).trans (by reduce_mod_char)) hr⟩
  · subst q
    rw [base_certificate (q:=1191937) (u:=418285) (b:=239256) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (239256:ZMod 1191937)^97 = 1 := by
      rw [show (97:ℕ)=32*3+1 by decide]
      exact large_power (v:=798466) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=97) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1196033) (u:=12793) (b:=261638) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (261638:ZMod 1196033)^73 = 1196032 := by
      rw [show (73:ℕ)=32*2+9 by decide]
      exact large_power (v:=839639) (by reduce_mod_char) (by reduce_mod_char)
    exact Or.inl ⟨by decide, root_odd (e:=73) (by decide) (by decide) ((show _ = _ from hp).trans (by reduce_mod_char)) hr⟩
  · subst q
    rw [base_certificate (q:=1253377) (u:=897694) (b:=688121) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (688121:ZMod 1253377)^153 = 1253376 := by
      rw [show (153:ℕ)=32*4+25 by decide]
      exact large_power (v:=1098431) (by reduce_mod_char) (by reduce_mod_char)
    exact Or.inl ⟨by decide, root_odd (e:=153) (by decide) (by decide) ((show _ = _ from hp).trans (by reduce_mod_char)) hr⟩
  · subst q
    rw [base_certificate (q:=1318913) (u:=586568) (b:=738307) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (738307:ZMod 1318913)^161 = 1 := by
      rw [show (161:ℕ)=32*5+1 by decide]
      exact large_power (v:=270811) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=161) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1355777) (u:=1221537) (b:=538902) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (538902:ZMod 1355777)^331 = 1 := by
      rw [show (331:ℕ)=32*10+11 by decide]
      exact large_power (v:=1162008) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=331) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1376257) (u:=1045456) (b:=1275060) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (s:=21) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=1417217) (u:=799786) (b:=104283) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (104283:ZMod 1417217)^173 = 1 := by
      rw [show (173:ℕ)=32*5+13 by decide]
      exact large_power (v:=743825) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=173) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1437697) (u:=566357) (b:=1015419) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (1015419:ZMod 1437697)^351 = 1 := by
      rw [show (351:ℕ)=32*10+31 by decide]
      exact large_power (v:=864514) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=351) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1454081) (u:=1066103) (b:=860572) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (860572:ZMod 1454081)^355 = 1 := by
      rw [show (355:ℕ)=32*11+3 by decide]
      exact large_power (v:=930025) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=355) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1503233) (u:=230615) (b:=1256258) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (1256258:ZMod 1503233)^367 = 1 := by
      rw [show (367:ℕ)=32*11+15 by decide]
      exact large_power (v:=1091838) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=367) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1589249) (u:=816498) (b:=276759) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (276759:ZMod 1589249)^194 = 1589248 := by
      rw [show (194:ℕ)=32*6+2 by decide]
      exact large_power (v:=916708) (by reduce_mod_char) (by reduce_mod_char)
    exact Or.inr ⟨by decide, root_even (e:=194) (by decide) (by decide) ((show _ = _ from hp).trans (by reduce_mod_char)) hr⟩
  · subst q
    rw [base_certificate (q:=1597441) (u:=1045888) (b:=924180) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (924180:ZMod 1597441)^195 = 1 := by
      rw [show (195:ℕ)=32*6+3 by decide]
      exact large_power (v:=1298022) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=195) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1662977) (u:=1160682) (b:=1023930) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (1023930:ZMod 1662977)^203 = 1 := by
      rw [show (203:ℕ)=32*6+11 by decide]
      exact large_power (v:=1624075) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=203) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1708033) (u:=972334) (b:=1695535) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (1695535:ZMod 1708033)^417 = 1 := by
      rw [show (417:ℕ)=32*13+1 by decide]
      exact large_power (v:=1539985) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=417) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1712129) (u:=947764) (b:=637136) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (637136:ZMod 1712129)^209 = 1712128 := by
      rw [show (209:ℕ)=32*6+17 by decide]
      exact large_power (v:=528576) (by reduce_mod_char) (by reduce_mod_char)
    exact Or.inl ⟨by decide, root_odd (e:=209) (by decide) (by decide) ((show _ = _ from hp).trans (by reduce_mod_char)) hr⟩
  · subst q
    rw [base_certificate (q:=1720321) (u:=1046080) (b:=1408826) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact Or.inl ⟨by decide, root_odd (e:=21) (by decide) (by decide) (by reduce_mod_char) hr⟩
  · subst q
    rw [base_certificate (q:=1724417) (u:=1168966) (b:=1060267) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (1060267:ZMod 1724417)^421 = 1 := by
      rw [show (421:ℕ)=32*13+5 by decide]
      exact large_power (v:=623339) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=421) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1732609) (u:=1562194) (b:=1144921) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (1144921:ZMod 1732609)^141 = 1 := by
      rw [show (141:ℕ)=32*4+13 by decide]
      exact large_power (v:=1237283) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=141) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1748993) (u:=1189481) (b:=1159369) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (1159369:ZMod 1748993)^427 = 1 := by
      rw [show (427:ℕ)=32*13+11 by decide]
      exact large_power (v:=269117) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=427) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1769473) (u:=456325) (b:=864752) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (864752:ZMod 1769473)^72 = 1769472 := by
      rw [show (72:ℕ)=32*2+8 by decide]
      exact large_power (v:=1387910) (by reduce_mod_char) (by reduce_mod_char)
    exact Or.inr ⟨by decide, root_even (e:=72) (by decide) (by decide) ((show _ = _ from hp).trans (by reduce_mod_char)) hr⟩
  · subst q
    rw [base_certificate (q:=1785857) (u:=1767068) (b:=1410936) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (1410936:ZMod 1785857)^109 = 1785856 := by
      rw [show (109:ℕ)=32*3+13 by decide]
      exact large_power (v:=1172523) (by reduce_mod_char) (by reduce_mod_char)
    exact Or.inl ⟨by decide, root_odd (e:=109) (by decide) (by decide) ((show _ = _ from hp).trans (by reduce_mod_char)) hr⟩
  · subst q
    rw [base_certificate (q:=1794049) (u:=13990) (b:=1595746) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (1595746:ZMod 1794049)^219 = 1794048 := by
      rw [show (219:ℕ)=32*6+27 by decide]
      exact large_power (v:=1311591) (by reduce_mod_char) (by reduce_mod_char)
    exact Or.inl ⟨by decide, root_odd (e:=219) (by decide) (by decide) ((show _ = _ from hp).trans (by reduce_mod_char)) hr⟩
  · subst q
    rw [base_certificate (q:=1810433) (u:=620220) (b:=731946) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact Or.inl ⟨by decide, root_odd (e:=17) (by decide) (by decide) (by reduce_mod_char) hr⟩
  · subst q
    rw [base_certificate (q:=1843201) (u:=308966) (b:=1177669) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (1177669:ZMod 1843201)^225 = 1 := by
      rw [show (225:ℕ)=32*7+1 by decide]
      exact large_power (v:=453210) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=225) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1847297) (u:=1771) (b:=1440734) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (1440734:ZMod 1847297)^451 = 1 := by
      rw [show (451:ℕ)=32*14+3 by decide]
      exact large_power (v:=1193126) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=451) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1892353) (u:=1218339) (b:=123011) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (123011:ZMod 1892353)^77 = 1 := by
      rw [show (77:ℕ)=32*2+13 by decide]
      exact large_power (v:=82114) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=77) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=1908737) (u:=309046) (b:=118699) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (118699:ZMod 1908737)^233 = 1908736 := by
      rw [show (233:ℕ)=32*7+9 by decide]
      exact large_power (v:=1230744) (by reduce_mod_char) (by reduce_mod_char)
    exact Or.inl ⟨by decide, root_odd (e:=233) (by decide) (by decide) ((show _ = _ from hp).trans (by reduce_mod_char)) hr⟩
  · subst q
    rw [base_certificate (q:=1990657) (u:=1120147) (b:=1897730) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (1897730:ZMod 1990657)^243 = 1 := by
      rw [show (243:ℕ)=32*7+19 by decide]
      exact large_power (v:=1051472) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (s:=243) (by decide) (by decide) hp hr).elim


private theorem support_sum (S C : Finset ℕ)
    (hc : S.card ≤ 44) (hcover : ∀ z ∈ S, z < 2000000 → z ∈ C)
    (hC : ∀ z ∈ C, 0 < z ∧ z ≤ 2000000) :
    (∑ z ∈ S, 5/(z:ℚ)) ≤
      44*(5/2000000) + ∑ z ∈ C, (5/(z:ℚ)-5/2000000) := by
  classical
  have hrest : (∑ z ∈ S.filter (fun z => z ∈ C), (5/(z:ℚ)-5/2000000)) ≤
      ∑ z ∈ C, (5/(z:ℚ)-5/2000000) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (Finset.mem_filter.mp hz).2)
    intro z hz _
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (hC z hz).1)
      (by exact_mod_cast (hC z hz).2)
  calc
    _ ≤ ∑ z ∈ S, (5/2000000 + if z ∈ C then 5/(z:ℚ)-5/2000000 else 0) := by
      apply Finset.sum_le_sum
      intro z hz
      by_cases hzin : z ∈ C
      · rw [if_pos hzin]; linarith
      · rw [if_neg hzin,add_zero]
        have hzbig : 2000000 ≤ z := by
          by_contra! hl
          exact hzin (hcover z hz hl)
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hzbig)
    _ = (S.card:ℚ)*(5/2000000) + ∑ z ∈ S.filter (fun z => z ∈ C), (5/(z:ℚ)-5/2000000) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_filter]
    _ ≤ _ := by
      apply add_le_add _ hrest
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by norm_num)

private theorem impossible_sum (S : Finset ℕ)
    (hthick : 5001/5000 < ∏ z ∈ S, (1+5/(z:ℚ)))
    (hsmall : (∑ z ∈ S, 5/(z:ℚ)) ≤ 1/5001) : False := by
  have h := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.one_sub_sum_mul_prod_le
    S (fun z => 5/(z:ℚ)) (fun z _ => by positivity))
  have hp : 0 ≤ ∏ z ∈ S, (1+5/(z:ℚ)) := by linarith
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hsmall)]

theorem bounded_nondirect_607 {a : ℕ} (S : Finset ℕ) (hm : 2048 ∣ a)
    (hp : ∀ z ∈ S, z.Prime ∧ 2 < z) (hc : S.card ≤ 44)
    (hthick : 5001/5000 < ∏ z ∈ S, (1+5/(z:ℚ))) :
    ∃ z ∈ S, z < 2000000 ∧ ¬z ∣ 2^a+1 := by
  obtain ⟨t,rfl⟩ := hm
  by_contra! hdir
  apply impossible_sum S hthick
  by_cases hodd : Odd t
  · have hcover : ∀ q ∈ S, q < 2000000 → q ∈ ({188417, 319489, 417793, 638977, 778241, 974849, 1196033, 1253377, 1712129, 1720321, 1785857, 1794049, 1810433, 1908737} : Finset ℕ) := by
      intro q hq hb
      have h := bounded_support (hp q hq).1 (hp q hq).2 hb (hdir q hq hb)
      exact (h.resolve_right (fun h => Nat.not_even_iff_odd.mpr hodd h.2)).1
    refine (support_sum S ({188417, 319489, 417793, 638977, 778241, 974849, 1196033, 1253377, 1712129, 1720321, 1785857, 1794049, 1810433, 1908737} : Finset ℕ) hc hcover ?_).trans ?_
    · intro q hq
      fin_cases hq <;> decide
    · norm_num [Finset.sum_insert]
  · have hcover : ∀ q ∈ S, q < 2000000 → q ∈ ({114689, 163841, 737281, 786433, 1130497, 1146881, 1179649, 1589249, 1769473} : Finset ℕ) := by
      intro q hq hb
      have h := bounded_support (hp q hq).1 (hp q hq).2 hb (hdir q hq hb)
      exact (h.resolve_left (fun h => hodd h.2)).1
    refine (support_sum S ({114689, 163841, 737281, 786433, 1130497, 1146881, 1179649, 1589249, 1769473} : Finset ℕ) hc hcover ?_).trans ?_
    · intro q hq
      fin_cases hq <;> decide
    · norm_num [Finset.sum_insert]

private theorem card_le_44 (S : Finset ℕ)
    (hadm : ∀ z ∈ S, S.card+3 ≤ z)
    (hupper : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (hthick : 5001/5000 < ∏ z ∈ S, (1+5/(z:ℚ))) : S.card ≤ 44 := by
  by_contra! hc
  have hk : (45:ℚ) ≤ S.card := by exact_mod_cast hc
  have hcompare : ∏ z ∈ S, (1+48/(z:ℚ)) ≤
      ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) := by
    apply Finset.prod_le_prod (fun z _ => by positivity)
    intro z hz
    have hbase : (S.card:ℚ)+3 ≤ z := by exact_mod_cast hadm z hz
    have hpos : 0 < (z:ℚ) := by linarith
    have hd : 0 < (z:ℚ)-2-(S.card:ℚ) := by linarith
    apply (le_div_iff₀ hd).mpr
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hpos.le]
  have hscale := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.prod_one_add_mul_le
    S (fun z => 48/(z:ℚ)) (5/48) (by norm_num) (by norm_num) (fun z _ => by positivity)
  have heq : (∏ z ∈ S, (1+5/48*(48/(z:ℚ)))) = ∏ z ∈ S, (1+5/(z:ℚ)) := by
    apply Finset.prod_congr rfl
    intro z _
    ring
  rw [heq] at hscale
  linarith [hcompare.trans hupper]

theorem odd_supplied_from_parent {a : ℕ} (S : Finset ℕ) (hm : 2048 ∣ a)
    (hp : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card+3 ≤ z)
    (hupper : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (hthick : 5001/5000 < ∏ z ∈ S, (1+5/(z:ℚ))) :
    ∃ z ∈ S, z < 2000000 ∧ ¬z ∣ 2^a+1 := by
  exact bounded_nondirect_607 S hm (fun z hz =>
    ⟨(hp z hz).1, lt_of_lt_of_le (by decide : 2 < 128) (hp z hz).2.1⟩)
    (card_le_44 S (fun z hz => (hp z hz).2.2) hupper hthick) hthick


private theorem complete_odd_supply {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrs : r^2 ∣ n)
    (hno : ¬r ∣ 2^(padicValNat 2 n)+1) :
    r^(n.factorization r) ∣ ∏ p ∈ (n.primeFactors.erase 2).erase r, (1+p^(n.factorization p)) := by
  have hrn : r ∣ n := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hrs
  have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.2.ne'⟩
  have hrm : r ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨hr2,Nat.mem_primeFactors.mpr ⟨hr,hrn,hn.2.ne'⟩⟩
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2m, ← Finset.mul_prod_erase _ _ hrm,
    Nat.factorization_def n Nat.prime_two] at hbal
  have hfull := ((hr.pow_dvd_iff_le_factorization hn.2.ne').mpr
    (le_refl (n.factorization r))).trans (dvd_mul_left n 2)
  rw [← hbal] at hfull
  have hbase : ¬r ∣ 1 + 2^padicValNat 2 n := by rwa [Nat.add_comm]
  have hself : ¬r ∣ 1 + r^(n.factorization r) := by
    rw [Nat.add_comm]
    have he := hr.factorization_pos_of_dvd hn.2.ne' hrn
    exact fun h => hr.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self r he.ne')).mp h)
  have hrest := ((hr.coprime_iff_not_dvd.mpr hbase).pow_left (n.factorization r)).dvd_mul_left.mp hfull
  exact ((hr.coprime_iff_not_dvd.mpr hself).pow_left (n.factorization r)).dvd_mul_left.mp hrest

theorem bounded_wholly_odd_supplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (S : Finset ℕ) (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (hm : 2048 ∣ padicValNat 2 n) (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hupper : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (hthick : 5001/5000 < ∏ z ∈ S, (1+5/(z:ℚ))) :
    ∃ r ∈ S, r < 2000000 ∧ ¬r ∣ 2^(padicValNat 2 n)+1 ∧
      r^(n.factorization r) ∣ ∏ p ∈ (n.primeFactors.erase 2).erase r, (1+p^(n.factorization p)) := by
  obtain ⟨r,hr,hrb,hno⟩ := odd_supplied_from_parent S hm
    (fun z hz => ⟨((hS z).mp hz).1,hadm z hz⟩) hupper hthick
  obtain ⟨hrp,hr2,hrs⟩ := (hS r).mp hr
  exact ⟨r,hr,hrb,hno,complete_odd_supply hn h2 hrp hr2 hrs hno⟩

private theorem three_high_roots {q a : ℕ} (hq : q.Prime) (hbig : 2 < q) (hb : q < 2000000)
    (hm : 16384 ∣ a) (hd : q ∣ 2^a+1) : q=786433 ∨ q=1179649 ∨ q=1769473 := by
  obtain ⟨u,hu⟩ := hm
  have he : a=2048*(8*u) := by omega
  have hc := bounded_support hq hbig hb (show q ∣ 2^(2048*(8*u))+1 by rwa [←he])
  have hroot := neg_of_root hd
  rw [hu,pow_mul] at hroot
  have ht : Even (8*u) := ⟨4*u,by omega⟩
  have hset := (hc.resolve_left (fun h => Nat.not_odd_iff_even.mpr ht h.2)).1
  simp only [Finset.mem_insert,Finset.mem_singleton] at hset
  rcases hset with h | h | h | h | h | h | h | h | h
  · subst q
    have hb' : (2:ZMod 114689)^16384 = 1 := by
      rw [show (16384:ℕ)=2048*8 by decide,pow_mul,
        base_certificate (q:=114689) (u:=93624) (b:=56022) (by reduce_mod_char) (by reduce_mod_char)]
      reduce_mod_char
    rw [hb'] at hroot
    exact (odd_refutes (q:=114689) (b:=1) (s:=1) (by decide) (by decide) (by reduce_mod_char) hroot).elim
  · subst q
    have hb' : (2:ZMod 163841)^16384 = 74102 := by
      rw [show (16384:ℕ)=2048*8 by decide,pow_mul,
        base_certificate (q:=163841) (u:=39322) (b:=104823) (by reduce_mod_char) (by reduce_mod_char)]
      reduce_mod_char
    rw [hb'] at hroot
    exact (odd_refutes (q:=163841) (b:=74102) (s:=5) (by decide) (by decide) (by reduce_mod_char) hroot).elim
  · subst q
    have hb' : (2:ZMod 737281)^16384 = 275421 := by
      rw [show (16384:ℕ)=2048*8 by decide,pow_mul,
        base_certificate (q:=737281) (u:=305471) (b:=434978) (by reduce_mod_char) (by reduce_mod_char)]
      reduce_mod_char
    rw [hb'] at hroot
    exact (odd_refutes (q:=737281) (b:=275421) (s:=45) (by decide) (by decide) (by reduce_mod_char) hroot).elim
  · subst q; decide
  · subst q
    have hb' : (2:ZMod 1130497)^16384 = 845355 := by
      rw [show (16384:ℕ)=2048*8 by decide,pow_mul,
        base_certificate (q:=1130497) (u:=209193) (b:=976989) (by reduce_mod_char) (by reduce_mod_char)]
      reduce_mod_char
    rw [hb'] at hroot
    exact (odd_refutes (q:=1130497) (b:=845355) (s:=23) (by decide) (by decide) (by reduce_mod_char) hroot).elim
  · subst q
    have hb' : (2:ZMod 1146881)^16384 = 312052 := by
      rw [show (16384:ℕ)=2048*8 by decide,pow_mul,
        base_certificate (q:=1146881) (u:=1044832) (b:=347586) (by reduce_mod_char) (by reduce_mod_char)]
      reduce_mod_char
    rw [hb'] at hroot
    exact (odd_refutes (q:=1146881) (b:=312052) (s:=35) (by decide) (by decide) (by reduce_mod_char) hroot).elim
  · subst q; decide
  · subst q
    have hb' : (2:ZMod 1589249)^16384 = 1218957 := by
      rw [show (16384:ℕ)=2048*8 by decide,pow_mul,
        base_certificate (q:=1589249) (u:=816498) (b:=276759) (by reduce_mod_char) (by reduce_mod_char)]
      reduce_mod_char
    rw [hb'] at hroot
    have hp : (1218957:ZMod 1589249)^97 = 1 := by
      rw [show (97:ℕ)=32*3+1 by decide]
      exact large_power (v:=552572) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=1589249) (b:=1218957) (s:=97) (by decide) (by decide) hp hroot).elim
  · subst q; decide

private theorem except_one (P : Finset ℕ) (hc : P.card ≤ 43)
    (hlarge : ∀ z ∈ P, z ≠ 786433 → 1100000 ≤ z) :
    (∑ z ∈ P, 5/(z:ℚ)) ≤ 5/786433 + 42*(5/1100000) := by
  classical
  by_cases hm : 786433 ∈ P
  · have hc' : (P.erase 786433).card ≤ 42 := by rw [Finset.card_erase_of_mem hm]; omega
    rw [← Finset.add_sum_erase P (fun z => 5/(z:ℚ)) hm]
    apply add_le_add le_rfl
    calc
      _ ≤ ∑ _z ∈ P.erase 786433, (5/1100000:ℚ) := by
        apply Finset.sum_le_sum
        intro z hz
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (by exact_mod_cast hlarge z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz))
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by norm_num)
  · have he : ∀ z ∈ P, 1100000 ≤ z := fun z hz => hlarge z hz (fun eq => hm (eq ▸ hz))
    calc
      _ ≤ ∑ _z ∈ P, (5/1100000:ℚ) := by
        apply Finset.sum_le_sum
        intro z hz
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast he z hz)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have hk : (P.card:ℚ) ≤ 43 := by exact_mod_cast hc
        linarith

theorem smaller_nondirect_607 {a : ℕ} (S : Finset ℕ) (hm : 16384 ∣ a)
    (hp : ∀ z ∈ S, z.Prime ∧ 2 < z) (hc : S.card ≤ 44)
    (hroot : ∃ w ∈ S, w ∣ 2^a+1 ∧ w%3=2)
    (hthick : 5001/5000 < ∏ z ∈ S, (1+5/(z:ℚ))) :
    ∃ r ∈ S, r < 1100000 ∧ ¬r ∣ 2^a+1 := by
  classical
  obtain ⟨w,hwS,hwd,hw3⟩ := hroot
  have hwlarge : 2000000 ≤ w := by
    by_contra! h
    rcases three_high_roots (hp w hwS).1 (hp w hwS).2 h hm hwd with rfl | rfl | rfl <;> norm_num at hw3
  by_contra! hdir
  have hrest : ∀ z ∈ S.erase w, z ≠ 786433 → 1100000 ≤ z := by
    intro z hz hne
    by_contra! hlt
    have hzm := Finset.mem_of_mem_erase hz
    have hb : z < 2000000 := lt_trans hlt (by decide)
    rcases three_high_roots (hp z hzm).1 (hp z hzm).2 hb hm (hdir z hzm hlt) with eq | rfl | rfl
    · exact hne eq
    · omega
    · omega
  have hc' : (S.erase w).card ≤ 43 := by rw [Finset.card_erase_of_mem hwS]; omega
  apply impossible_sum S hthick
  rw [← Finset.add_sum_erase S (fun z => 5/(z:ℚ)) hwS]
  have hweight : 5/(w:ℚ) ≤ 5/2000000 := div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (by exact_mod_cast hwlarge)
  linarith [except_one (S.erase w) hc' hrest]

theorem smaller_wholly_odd_supplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (S : Finset ℕ) (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (hm : 16384 ∣ padicValNat 2 n) (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hupper : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (hroot : ∃ w ∈ S, w ∣ 2^(padicValNat 2 n)+1 ∧ w%3=2)
    (hthick : 5001/5000 < ∏ z ∈ S, (1+5/(z:ℚ))) :
    ∃ r ∈ S, r < 1100000 ∧ ¬r ∣ 2^(padicValNat 2 n)+1 ∧
      r^(n.factorization r) ∣ ∏ p ∈ (n.primeFactors.erase 2).erase r, (1+p^(n.factorization p)) := by
  have hp : ∀ z ∈ S, z.Prime ∧ 2 < z := fun z hz =>
    ⟨((hS z).mp hz).1,lt_of_lt_of_le (by decide : 2 < 128) (hadm z hz).1⟩
  obtain ⟨r,hr,hrb,hno⟩ := smaller_nondirect_607 S hm hp
    (card_le_44 S (fun z hz => (hadm z hz).2) hupper hthick) hroot hthick
  obtain ⟨hrp,hr2,hrs⟩ := (hS r).mp hr
  exact ⟨r,hr,hrb,hno,complete_odd_supply hn h2 hrp hr2 hrs hno⟩


end OMA.Erdos1052Thick607
