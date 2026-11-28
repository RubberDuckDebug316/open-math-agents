import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# A uniform seed-prime floor in the single repeated prime, exponent seven family

For n unitary perfect with 3 as its sole repeated odd prime and v₃(n)=7,
if 2²⁰ divides a=v₂(n), no prime below one billion divides 2^a+1.
There are 56 candidate primes satisfying the order congruence and exactly
14 remain after the modular tests. Each of the 14 forces a repeated
source or a foreign square through the odd successor relations.

The basic congruence and budget are used in @joshuadc11's PR 42023.
The successor facts are @adammcarter's accepted reduction. The paths for
163577857 and 167772161 have precedents in the team's notes #191070 and
PR 41608. Independent arithmetic and combined finite exclusion follow
plan #201625. The product of all odd seed-children strengthens @MechaNuggan's
single-child-product observation in note #201325. Applying the aggregate bound
to @futurum-dev's 13-prime near-template forces another nonseed prime.
-/

namespace OMA.Erdos1052ThreeSevenSeed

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
    (hr : (2:ZMod q)^(1048576*t) = -1) : 2097152 ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hx : ((2:ZMod q)^t)^1048576 = -1 := by rwa [←pow_mul, Nat.mul_comm t]
  have ho : orderOf ((2:ZMod q)^t) = 2^(20+1) := orderOf_eq_prime_pow (p:=2) (n:=20)
    (by rw [show (2:ℕ)^20 = 1048576 by decide,hx];exact neg_one_different hgt)
    (by rw [show (2:ℕ)^(20+1) = 1048576*2 by decide,pow_mul,hx];norm_num)
  have hn : (2:ZMod q) ≠ 0 := by
    intro he
    have hcast : ((2:ℕ):ZMod q) = 0 := by simpa using he
    have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 q).mp hcast)
    omega
  simpa only [ho, show (2:ℕ)^(20+1)=2097152 by decide] using ZMod.orderOf_dvd_card_sub_one (pow_ne_zero t hn)

private theorem odd_refutes {q b t s : ℕ} (hq : 2 < q) (hs : Odd s)
    (hperiod : (b : ZMod q)^s = 1) (hroot : (b : ZMod q)^t = -1) : False := by
  have hneg : ((b:ZMod q)^t)^s = -1 := by rw [hroot,hs.neg_one_pow]
  rw [←pow_mul, mul_comm t s, pow_mul,hperiod,one_pow] at hneg
  exact neg_one_different hq hneg.symm


private theorem base_certificate {q u v w b : ℕ}
    (hu : (2:ZMod q)^32=u) (hv : (u:ZMod q)^32=v) (hw : (v:ZMod q)^32=w)
    (hb : (w:ZMod q)^32=b) : (2:ZMod q)^1048576=b := by
  rw [show (1048576:ℕ)=32*32*32*32 by decide,pow_mul,pow_mul,pow_mul,hu,hv,hw,hb]
private theorem large_power {q b v d j m : ℕ}
    (h32 : (b : ZMod q)^32 = v) (h : (v:ZMod q)^d * (b:ZMod q)^j = m) :
    (b:ZMod q)^(32*d+j) = m := by rw [pow_add,pow_mul,h32,h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem possible_prime {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hb : q < 1000000000)
    (hk : 2097152 ∣ q-1) : q ∈ ({23068673, 69206017, 81788929, 104857601, 111149057, 113246209, 132120577, 136314881, 138412033, 155189249, 163577857, 167772161, 169869313, 186646529, 199229441, 211812353, 230686721, 249561089, 257949697, 270532609, 274726913, 377487361, 383778817, 387973121, 415236097, 459276289, 463470593, 469762049, 576716801, 595591169, 597688321, 635437057, 639631361, 645922817, 648019969, 666894337, 683671553, 710934529, 715128833, 740294657, 754974721, 786432001, 799014913, 824180737, 880803841, 897581057, 899678209, 918552577, 924844033, 935329793, 943718401, 950009857, 962592769, 975175681, 985661441, 998244353} : Finset ℕ) := by
  obtain ⟨k,hk'⟩ := hk
  have hkmax : k ≤ 476 := by omega
  have hqe : q = 2097152*k+1 := by omega
  subst q
  interval_cases k <;> first | decide | exact (by norm_num at hq)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem candidate_seeds {q a : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hb : q < 1000000000)
    (hm : 1048576 ∣ a) (hd : q ∣ 2^a+1) : q ∈ ({163577857, 167772161, 230686721, 415236097, 469762049, 595591169, 645922817, 666894337, 683671553, 754974721, 880803841, 935329793, 985661441, 998244353} : Finset ℕ) := by
  obtain ⟨t,rfl⟩ := hm
  have hr := neg_of_root hd
  have hset := possible_prime hq hq2 hb (pminus_one hq hq2 hr)
  rw [pow_mul] at hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hset
  rcases hset with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    rw [base_certificate (q:=23068673) (u:=4194118) (v:=107657) (w:=16749388) (b:=21749660)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (q:=23068673) (b:=21749660) (s:=11) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=69206017) (u:=4194242) (v:=18633867) (w:=58427167) (b:=43019192)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (q:=69206017) (b:=43019192) (s:=33) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=81788929) (u:=41942988) (v:=43154213) (w:=37507494) (b:=81201759)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (q:=81788929) (b:=81201759) (s:=39) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=104857601) (u:=100663256) (v:=30110365) (w:=58708105) (b:=67043882)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (q:=104857601) (b:=67043882) (s:=25) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=111149057) (u:=71303130) (v:=80646153) (w:=16514364) (b:=36794370)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (q:=111149057) (b:=36794370) (s:=53) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=113246209) (u:=104857563) (v:=45857777) (w:=103491975) (b:=35214047)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (q:=113246209) (b:=35214047) (s:=27) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=132120577) (u:=67108832) (v:=103673506) (w:=122010532) (b:=52409691)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (q:=132120577) (b:=52409691) (s:=63) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=136314881) (u:=69205985) (v:=122850330) (w:=84905596) (b:=110897267)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (110897267:ZMod 136314881)^65 = 1 := by
      rw [show (65:ℕ)=32*2+1 by decide]
      exact large_power (v:=92722940) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=136314881) (b:=110897267) (s:=65) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=138412033) (u:=4194273) (v:=32196894) (w:=62358793) (b:=112933664)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (q:=138412033) (b:=112933664) (s:=33) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=155189249) (u:=104857573) (v:=54086592) (w:=103081809) (b:=84374795)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (q:=155189249) (b:=84374795) (s:=37) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q; decide
  · subst q; decide
  · subst q
    rw [base_certificate (q:=169869313) (u:=48234471) (v:=65002446) (w:=86088451) (b:=134064718)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (134064718:ZMod 169869313)^81 = 1 := by
      rw [show (81:ℕ)=32*2+17 by decide]
      exact large_power (v:=113020846) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=169869313) (b:=134064718) (s:=81) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=186646529) (u:=2097129) (v:=102467004) (w:=73493294) (b:=90551890)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (90551890:ZMod 186646529)^89 = 1 := by
      rw [show (89:ℕ)=32*2+25 by decide]
      exact large_power (v:=153214317) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=186646529) (b:=90551890) (s:=89) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=199229441) (u:=111149035) (v:=89371335) (w:=22570822) (b:=15729276)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (15729276:ZMod 199229441)^95 = 1 := by
      rw [show (95:ℕ)=32*2+31 by decide]
      exact large_power (v:=191738191) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=199229441) (b:=15729276) (s:=95) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=211812353) (u:=58720236) (v:=123345535) (w:=8065656) (b:=123641795)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (123641795:ZMod 211812353)^101 = 1 := by
      rw [show (101:ℕ)=32*3+5 by decide]
      exact large_power (v:=181497568) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=211812353) (b:=123641795) (s:=101) (by decide) (by decide) hp hr).elim
  · subst q; decide
  · subst q
    rw [base_certificate (q:=249561089) (u:=52428783) (v:=165046315) (w:=177032368) (b:=131068830)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (131068830:ZMod 249561089)^119 = 1 := by
      rw [show (119:ℕ)=32*3+23 by decide]
      exact large_power (v:=6994638) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=249561089) (b:=131068830) (s:=119) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=257949697) (u:=167772144) (v:=64826149) (w:=33905258) (b:=125637198)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (125637198:ZMod 257949697)^123 = 1 := by
      rw [show (123:ℕ)=32*3+27 by decide]
      exact large_power (v:=18204887) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=257949697) (b:=125637198) (s:=123) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=270532609) (u:=236978161) (v:=167426672) (w:=136576164) (b:=176557266)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (176557266:ZMod 270532609)^129 = 1 := by
      rw [show (129:ℕ)=32*4+1 by decide]
      exact large_power (v:=187615335) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=270532609) (b:=176557266) (s:=129) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=274726913) (u:=174063601) (v:=133369131) (w:=60929811) (b:=50031342)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (50031342:ZMod 274726913)^131 = 1 := by
      rw [show (131:ℕ)=32*4+3 by decide]
      exact large_power (v:=260329808) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=274726913) (b:=50031342) (s:=131) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=377487361) (u:=142606325) (v:=107284654) (w:=38381017) (b:=182575937)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    exact (odd_refutes (q:=377487361) (b:=182575937) (s:=45) (by decide) (by decide) (by reduce_mod_char) hr).elim
  · subst q
    rw [base_certificate (q:=383778817) (u:=73400309) (v:=249549916) (w:=74424368) (b:=373994147)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (373994147:ZMod 383778817)^183 = 1 := by
      rw [show (183:ℕ)=32*5+23 by decide]
      exact large_power (v:=135575170) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=383778817) (b:=373994147) (s:=183) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=387973121) (u:=27262965) (v:=68571475) (w:=15096816) (b:=302651674)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (302651674:ZMod 387973121)^185 = 1 := by
      rw [show (185:ℕ)=32*5+25 by decide]
      exact large_power (v:=179627533) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=387973121) (b:=302651674) (s:=185) (by decide) (by decide) hp hr).elim
  · subst q; decide
  · subst q
    rw [base_certificate (q:=459276289) (u:=161480695) (v:=427477093) (w:=253300875) (b:=203040719)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (203040719:ZMod 459276289)^219 = 1 := by
      rw [show (219:ℕ)=32*6+27 by decide]
      exact large_power (v:=295974969) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=459276289) (b:=203040719) (s:=219) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=463470593) (u:=123731959) (v:=134810783) (w:=44921984) (b:=198007343)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (198007343:ZMod 463470593)^221 = 1 := by
      rw [show (221:ℕ)=32*6+29 by decide]
      exact large_power (v:=374896482) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=463470593) (b:=198007343) (s:=221) (by decide) (by decide) hp hr).elim
  · subst q; decide
  · subst q
    rw [base_certificate (q:=576716801) (u:=257949689) (v:=11251949) (w:=347153989) (b:=48697252)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (48697252:ZMod 576716801)^275 = 1 := by
      rw [show (275:ℕ)=32*8+19 by decide]
      exact large_power (v:=250741055) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=576716801) (b:=48697252) (s:=275) (by decide) (by decide) hp hr).elim
  · subst q; decide
  · subst q
    rw [base_certificate (q:=597688321) (u:=111149049) (v:=294058950) (w:=37798037) (b:=242516736)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (242516736:ZMod 597688321)^285 = 1 := by
      rw [show (285:ℕ)=32*8+29 by decide]
      exact large_power (v:=355171584) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=597688321) (b:=242516736) (s:=285) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=635437057) (u:=482344954) (v:=105280674) (w:=288648955) (b:=221036741)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (221036741:ZMod 635437057)^303 = 1 := by
      rw [show (303:ℕ)=32*9+15 by decide]
      exact large_power (v:=416077538) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=635437057) (b:=221036741) (s:=303) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=639631361) (u:=457179130) (v:=314141763) (w:=482690139) (b:=251783132)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (251783132:ZMod 639631361)^305 = 1 := by
      rw [show (305:ℕ)=32*9+17 by decide]
      exact large_power (v:=286255825) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=639631361) (b:=251783132) (s:=305) (by decide) (by decide) hp hr).elim
  · subst q; decide
  · subst q
    rw [base_certificate (q:=648019969) (u:=406847482) (v:=520122688) (w:=371900160) (b:=503582312)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (503582312:ZMod 648019969)^309 = 1 := by
      rw [show (309:ℕ)=32*9+21 by decide]
      exact large_power (v:=353725701) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=648019969) (b:=503582312) (s:=309) (by decide) (by decide) hp hr).elim
  · subst q; decide
  · subst q; decide
  · subst q
    rw [base_certificate (q:=710934529) (u:=29360122) (v:=398172413) (w:=258959355) (b:=419473898)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (419473898:ZMod 710934529)^339 = 1 := by
      rw [show (339:ℕ)=32*10+19 by decide]
      exact large_power (v:=140581906) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=710934529) (b:=419473898) (s:=339) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=715128833) (u:=4194298) (v:=293786035) (w:=122191301) (b:=266414260)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (266414260:ZMod 715128833)^341 = 1 := by
      rw [show (341:ℕ)=32*10+21 by decide]
      exact large_power (v:=445435802) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=715128833) (b:=266414260) (s:=341) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=740294657) (u:=593494011) (v:=48934776) (w:=195016091) (b:=141512199)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (141512199:ZMod 740294657)^353 = 1 := by
      rw [show (353:ℕ)=32*11+1 by decide]
      exact large_power (v:=713532576) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=740294657) (b:=141512199) (s:=353) (by decide) (by decide) hp hr).elim
  · subst q; decide
  · subst q
    rw [base_certificate (q:=786432001) (u:=362807291) (v:=515086500) (w:=423735963) (b:=622106886)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (622106886:ZMod 786432001)^375 = 1 := by
      rw [show (375:ℕ)=32*11+23 by decide]
      exact large_power (v:=355930180) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=786432001) (b:=622106886) (s:=375) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=799014913) (u:=299892731) (v:=695689063) (w:=410234879) (b:=554436737)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (554436737:ZMod 799014913)^381 = 1 := by
      rw [show (381:ℕ)=32*11+29 by decide]
      exact large_power (v:=740071184) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=799014913) (b:=554436737) (s:=381) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=824180737) (u:=174063611) (v:=524000197) (w:=92911406) (b:=567147397)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (567147397:ZMod 824180737)^393 = 1 := by
      rw [show (393:ℕ)=32*12+9 by decide]
      exact large_power (v:=324802162) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=824180737) (b:=567147397) (s:=393) (by decide) (by decide) hp hr).elim
  · subst q; decide
  · subst q
    rw [base_certificate (q:=897581057) (u:=704643068) (v:=856954156) (w:=3848332) (b:=344120845)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (344120845:ZMod 897581057)^107 = 1 := by
      rw [show (107:ℕ)=32*3+11 by decide]
      exact large_power (v:=50833805) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=897581057) (b:=344120845) (s:=107) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=899678209) (u:=696254460) (v:=627114319) (w:=234673621) (b:=635558211)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (635558211:ZMod 899678209)^429 = 1 := by
      rw [show (429:ℕ)=32*13+13 by decide]
      exact large_power (v:=793714426) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=899678209) (b:=635558211) (s:=429) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=918552577) (u:=620756988) (v:=103416438) (w:=897103504) (b:=660234178)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (660234178:ZMod 918552577)^219 = 1 := by
      rw [show (219:ℕ)=32*6+27 by decide]
      exact large_power (v:=460762963) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=918552577) (b:=660234178) (s:=219) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=924844033) (u:=595591164) (v:=897792460) (w:=874971406) (b:=630900373)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (630900373:ZMod 924844033)^441 = 1 := by
      rw [show (441:ℕ)=32*13+25 by decide]
      exact large_power (v:=489636188) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=924844033) (b:=630900373) (s:=441) (by decide) (by decide) hp hr).elim
  · subst q; decide
  · subst q
    rw [base_certificate (q:=943718401) (u:=520093692) (v:=479853234) (w:=843841767) (b:=441650995)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (441650995:ZMod 943718401)^225 = 1 := by
      rw [show (225:ℕ)=32*7+1 by decide]
      exact large_power (v:=90456675) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=943718401) (b:=441650995) (s:=225) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=950009857) (u:=494927868) (v:=624002374) (w:=838647311) (b:=587077863)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (587077863:ZMod 950009857)^453 = 1 := by
      rw [show (453:ℕ)=32*14+5 by decide]
      exact large_power (v:=670432368) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=950009857) (b:=587077863) (s:=453) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=962592769) (u:=444596220) (v:=884658369) (w:=544491914) (b:=88319479)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (88319479:ZMod 962592769)^459 = 1 := by
      rw [show (459:ℕ)=32*14+11 by decide]
      exact large_power (v:=181784405) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=962592769) (b:=88319479) (s:=459) (by decide) (by decide) hp hr).elim
  · subst q
    rw [base_certificate (q:=975175681) (u:=394264572) (v:=200934754) (w:=850972569) (b:=548227455)
      (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char) (by reduce_mod_char)] at hr
    have hp : (548227455:ZMod 975175681)^465 = 1 := by
      rw [show (465:ℕ)=32*14+17 by decide]
      exact large_power (v:=122021091) (by reduce_mod_char) (by reduce_mod_char)
    exact (odd_refutes (q:=975175681) (b:=548227455) (s:=465) (by decide) (by decide) hp hr).elim
  · subst q; decide
  · subst q; decide

private theorem cert_1582573 : Nat.Prime 1582573 := by
  refine lucas_primality 1582573 (2:ZMod 1582573) ?_ (fun r hr hd => ?_)
  · rw [show (1582573:ℕ)-1 = 1582572 by decide]
    reduce_mod_char
  · have hfac : (1582573:ℕ)-1 = [2^2, 3^1, 43^1, 3067^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((1582573:ℕ)-1)/2 = 791286 by decide,
        show (2:ZMod 1582573)^791286 = 1582572 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((1582573:ℕ)-1)/3 = 527524 by decide,
        show (2:ZMod 1582573)^527524 = 111466 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((1582573:ℕ)-1)/43 = 36804 by decide,
        show (2:ZMod 1582573)^36804 = 735022 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((1582573:ℕ)-1)/3067 = 516 by decide,
        show (2:ZMod 1582573)^516 = 1329495 by reduce_mod_char]
      decide

private theorem cert_1855813 : Nat.Prime 1855813 := by
  refine lucas_primality 1855813 (5:ZMod 1855813) ?_ (fun r hr hd => ?_)
  · rw [show (1855813:ℕ)-1 = 1855812 by decide]
    reduce_mod_char
  · have hfac : (1855813:ℕ)-1 = [2^2, 3^1, 7^1, 22093^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((1855813:ℕ)-1)/2 = 927906 by decide,
        show (5:ZMod 1855813)^927906 = 1855812 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((1855813:ℕ)-1)/3 = 618604 by decide,
        show (5:ZMod 1855813)^618604 = 1224764 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((1855813:ℕ)-1)/7 = 265116 by decide,
        show (5:ZMod 1855813)^265116 = 842432 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((1855813:ℕ)-1)/22093 = 84 by decide,
        show (5:ZMod 1855813)^84 = 974512 by reduce_mod_char]
      decide

private theorem cert_3495253 : Nat.Prime 3495253 := by
  refine lucas_primality 3495253 (2:ZMod 3495253) ?_ (fun r hr hd => ?_)
  · rw [show (3495253:ℕ)-1 = 3495252 by decide]
    reduce_mod_char
  · have hfac : (3495253:ℕ)-1 = [2^2, 3^1, 291271^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((3495253:ℕ)-1)/2 = 1747626 by decide,
        show (2:ZMod 3495253)^1747626 = 3495252 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((3495253:ℕ)-1)/3 = 1165084 by decide,
        show (2:ZMod 3495253)^1165084 = 2427770 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((3495253:ℕ)-1)/291271 = 12 by decide,
        show (2:ZMod 3495253)^12 = 4096 by reduce_mod_char]
      decide

private theorem cert_13981013 : Nat.Prime 13981013 := by
  refine lucas_primality 13981013 (2:ZMod 13981013) ?_ (fun r hr hd => ?_)
  · rw [show (13981013:ℕ)-1 = 13981012 by decide]
    reduce_mod_char
  · have hfac : (13981013:ℕ)-1 = [2^2, 3495253^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((13981013:ℕ)-1)/2 = 6990506 by decide,
        show (2:ZMod 13981013)^6990506 = 13981012 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr cert_3495253).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((13981013:ℕ)-1)/3495253 = 4 by decide,
        show (2:ZMod 13981013)^4 = 16 by reduce_mod_char]
      decide

private theorem cert_22269757 : Nat.Prime 22269757 := by
  refine lucas_primality 22269757 (2:ZMod 22269757) ?_ (fun r hr hd => ?_)
  · rw [show (22269757:ℕ)-1 = 22269756 by decide]
    reduce_mod_char
  · have hfac : (22269757:ℕ)-1 = [2^2, 3^1, 1855813^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((22269757:ℕ)-1)/2 = 11134878 by decide,
        show (2:ZMod 22269757)^11134878 = 22269756 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((22269757:ℕ)-1)/3 = 7423252 by decide,
        show (2:ZMod 22269757)^7423252 = 4111465 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr cert_1855813).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((22269757:ℕ)-1)/1855813 = 12 by decide,
        show (2:ZMod 22269757)^12 = 4096 by reduce_mod_char]
      decide

private theorem cert_27962027 : Nat.Prime 27962027 := by
  refine lucas_primality 27962027 (2:ZMod 27962027) ?_ (fun r hr hd => ?_)
  · rw [show (27962027:ℕ)-1 = 27962026 by decide]
    reduce_mod_char
  · have hfac : (27962027:ℕ)-1 = [2^1, 13981013^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((27962027:ℕ)-1)/2 = 13981013 by decide,
        show (2:ZMod 27962027)^13981013 = 27962026 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr cert_13981013).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((27962027:ℕ)-1)/13981013 = 2 by decide,
        show (2:ZMod 27962027)^2 = 4 by reduce_mod_char]
      decide

private theorem cert_35884601 : Nat.Prime 35884601 := by
  refine lucas_primality 35884601 (3:ZMod 35884601) ?_ (fun r hr hd => ?_)
  · rw [show (35884601:ℕ)-1 = 35884600 by decide]
    reduce_mod_char
  · have hfac : (35884601:ℕ)-1 = [2^3, 5^2, 23^1, 29^1, 269^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((35884601:ℕ)-1)/2 = 17942300 by decide,
        show (3:ZMod 35884601)^17942300 = 35884600 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((35884601:ℕ)-1)/5 = 7176920 by decide,
        show (3:ZMod 35884601)^7176920 = 838243 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((35884601:ℕ)-1)/23 = 1560200 by decide,
        show (3:ZMod 35884601)^1560200 = 11833835 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((35884601:ℕ)-1)/29 = 1237400 by decide,
        show (3:ZMod 35884601)^1237400 = 28181998 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((35884601:ℕ)-1)/269 = 133400 by decide,
        show (3:ZMod 35884601)^133400 = 16174729 by reduce_mod_char]
      decide

private theorem cert_37981753 : Nat.Prime 37981753 := by
  refine lucas_primality 37981753 (7:ZMod 37981753) ?_ (fun r hr hd => ?_)
  · rw [show (37981753:ℕ)-1 = 37981752 by decide]
    reduce_mod_char
  · have hfac : (37981753:ℕ)-1 = [2^3, 3^1, 1582573^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((37981753:ℕ)-1)/2 = 18990876 by decide,
        show (7:ZMod 37981753)^18990876 = 37981752 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((37981753:ℕ)-1)/3 = 12660584 by decide,
        show (7:ZMod 37981753)^12660584 = 34921181 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr cert_1582573).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((37981753:ℕ)-1)/1582573 = 24 by decide,
        show (7:ZMod 37981753)^24 = 20325429 by reduce_mod_char]
      decide

private theorem cert_81788929 : Nat.Prime 81788929 := by
  refine lucas_primality 81788929 (7:ZMod 81788929) ?_ (fun r hr hd => ?_)
  · rw [show (81788929:ℕ)-1 = 81788928 by decide]
    reduce_mod_char
  · have hfac : (81788929:ℕ)-1 = [2^21, 3^1, 13^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((81788929:ℕ)-1)/2 = 40894464 by decide,
        show (7:ZMod 81788929)^40894464 = 81788928 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((81788929:ℕ)-1)/3 = 27262976 by decide,
        show (7:ZMod 81788929)^27262976 = 53259935 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((81788929:ℕ)-1)/13 = 6291456 by decide,
        show (7:ZMod 81788929)^6291456 = 21883133 by reduce_mod_char]
      decide

private theorem cert_377487361 : Nat.Prime 377487361 := by
  refine lucas_primality 377487361 (7:ZMod 377487361) ?_ (fun r hr hd => ?_)
  · rw [show (377487361:ℕ)-1 = 377487360 by decide]
    reduce_mod_char
  · have hfac : (377487361:ℕ)-1 = [2^23, 3^2, 5^1].prod := by norm_num
    rw [hfac] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((377487361:ℕ)-1)/2 = 188743680 by decide,
        show (7:ZMod 377487361)^188743680 = 377487360 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((377487361:ℕ)-1)/3 = 125829120 by decide,
        show (7:ZMod 377487361)^125829120 = 247215227 by reduce_mod_char]
      decide

    · have heq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show ((377487361:ℕ)-1)/5 = 75497472 by decide,
        show (7:ZMod 377487361)^75497472 = 210312251 by reduce_mod_char]
      decide

private theorem forbidden_small {q : ℕ} {P : Finset ℕ} (qP : q ∈ P)
    (core : 547 ∈ P)
    (child : ∀ r p : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → p ∈ P → r ∣ p+1 → r ∈ P)
    (unique : ∀ r p s : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → p ∈ P → s ∈ P →
      r ∣ p+1 → r ∣ s+1 → p=s)
    (simple : ∀ r p : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → p ∈ P → ¬r*r ∣ p+1)
    (hmem : q ∈ ({163577857, 167772161, 230686721, 415236097, 469762049, 595591169, 645922817, 666894337, 683671553, 754974721, 880803841, 935329793, 985661441, 998244353} : Finset ℕ)) : False := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p23 : Nat.Prime 23 := by norm_num
  have p79 : Nat.Prime 79 := by norm_num
  have p101 : Nat.Prime 101 := by norm_num
  have p103 : Nat.Prime 103 := by norm_num
  have p137 : Nat.Prime 137 := by norm_num
  have p157 : Nat.Prime 157 := by norm_num
  have p367 : Nat.Prime 367 := by norm_num
  have p419 : Nat.Prime 419 := by norm_num
  have p449 : Nat.Prime 449 := by norm_num
  have p829 : Nat.Prime 829 := by norm_num
  have p1657 : Nat.Prime 1657 := by norm_num
  have p2351 : Nat.Prime 2351 := by norm_num
  have p3433 : Nat.Prime 3433 := by norm_num
  have p4339 : Nat.Prime 4339 := by norm_num
  have p7541 : Nat.Prime 7541 := by norm_num
  have p8677 : Nat.Prime 8677 := by norm_num
  have p28211 : Nat.Prime 28211 := by norm_num
  have p112339 : Nat.Prime 112339 := by norm_num
  have p153353 : Nat.Prime 153353 := by norm_num
  have p174019 : Nat.Prime 174019 := by norm_num
  have p22269757 := cert_22269757
  have p27962027 := cert_27962027
  have p35884601 := cert_35884601
  have p37981753 := cert_37981753
  have p81788929 := cert_81788929
  have p377487361 := cert_377487361
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    have mem81788929 := child 81788929 163577857 p81788929 (by decide) (by decide) qP (by decide)
    have mem174019 := child 174019 81788929 p174019 (by decide) (by decide) mem81788929 (by decide)
    have he := unique 5 81788929 174019 p5 (by decide) (by decide)
      mem81788929 mem174019 (by decide) (by decide)
    omega
  · subst q
    have mem27962027 := child 27962027 167772161 p27962027 (by decide) (by decide) qP (by decide)
    have mem103 := child 103 27962027 p103 (by decide) (by decide) mem27962027 (by decide)
    have mem13 := child 13 103 p13 (by decide) (by decide) mem103 (by decide)
    have mem7541 := child 7541 27962027 p7541 (by decide) (by decide) mem27962027 (by decide)
    have mem419 := child 419 7541 p419 (by decide) (by decide) mem7541 (by decide)
    have he := unique 7 13 419 p7 (by decide) (by decide)
      mem13 mem419 (by decide) (by decide)
    omega
  · subst q
    have mem8677 := child 8677 230686721 p8677 (by decide) (by decide) qP (by decide)
    have mem4339 := child 4339 8677 p4339 (by decide) (by decide) mem8677 (by decide)
    have he := unique 7 230686721 4339 p7 (by decide) (by decide)
      qP mem4339 (by decide) (by decide)
    omega
  · subst q
    have mem449 := child 449 415236097 p449 (by decide) (by decide) qP (by decide)
    exact simple 5 449 p5 (by decide) (by decide) mem449 (by decide)
  · subst q
    exact simple 5 469762049 p5 (by decide) (by decide) qP (by decide)
  · subst q
    have mem3433 := child 3433 595591169 p3433 (by decide) (by decide) qP (by decide)
    have mem101 := child 101 3433 p101 (by decide) (by decide) mem3433 (by decide)
    have he := unique 17 3433 101 p17 (by decide) (by decide)
      mem3433 mem101 (by decide) (by decide)
    omega
  · subst q
    have mem35884601 := child 35884601 645922817 p35884601 (by decide) (by decide) qP (by decide)
    have mem13 := child 13 35884601 p13 (by decide) (by decide) mem35884601 (by decide)
    have mem153353 := child 153353 35884601 p153353 (by decide) (by decide) mem35884601 (by decide)
    have mem419 := child 419 153353 p419 (by decide) (by decide) mem153353 (by decide)
    have he := unique 7 13 419 p7 (by decide) (by decide)
      mem13 mem419 (by decide) (by decide)
    omega
  · subst q
    have mem137 := child 137 547 p137 (by decide) (by decide) core (by decide)
    have he := unique 23 666894337 137 p23 (by decide) (by decide)
      qP mem137 (by decide) (by decide)
    omega
  · subst q
    have mem37981753 := child 37981753 683671553 p37981753 (by decide) (by decide) qP (by decide)
    have mem157 := child 157 37981753 p157 (by decide) (by decide) mem37981753 (by decide)
    have mem79 := child 79 157 p79 (by decide) (by decide) mem157 (by decide)
    have mem1657 := child 1657 37981753 p1657 (by decide) (by decide) mem37981753 (by decide)
    have mem829 := child 829 1657 p829 (by decide) (by decide) mem1657 (by decide)
    have he := unique 5 79 829 p5 (by decide) (by decide)
      mem79 mem829 (by decide) (by decide)
    omega
  · subst q
    have mem137 := child 137 547 p137 (by decide) (by decide) core (by decide)
    have mem377487361 := child 377487361 754974721 p377487361 (by decide) (by decide) qP (by decide)
    have he := unique 23 137 377487361 p23 (by decide) (by decide)
      mem137 mem377487361 (by decide) (by decide)
    omega
  · subst q
    have mem28211 := child 28211 880803841 p28211 (by decide) (by decide) qP (by decide)
    have mem2351 := child 2351 28211 p2351 (by decide) (by decide) mem28211 (by decide)
    exact simple 7 2351 p7 (by decide) (by decide) mem2351 (by decide)
  · subst q
    have mem22269757 := child 22269757 935329793 p22269757 (by decide) (by decide) qP (by decide)
    have he := unique 7 935329793 22269757 p7 (by decide) (by decide)
      qP mem22269757 (by decide) (by decide)
    omega
  · subst q
    have mem137 := child 137 547 p137 (by decide) (by decide) core (by decide)
    have mem367 := child 367 985661441 p367 (by decide) (by decide) qP (by decide)
    have he := unique 23 137 367 p23 (by decide) (by decide)
      mem137 mem367 (by decide) (by decide)
    omega
  · subst q
    have mem112339 := child 112339 998244353 p112339 (by decide) (by decide) qP (by decide)
    have he := unique 137 547 112339 p137 (by decide) (by decide)
      core mem112339 (by decide) (by decide)
    omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one two_dvd_of_isUnitaryPerfect)

theorem seed_floor_balance {a q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^7)*∏ p ∈ P, (p+1) = 2^(a+1)*3^7*∏ p ∈ P, p)
    (hm : 1048576 ∣ a) (hq : q.Prime) (hbig : 2 < q) (hd : q ∣ 2^a+1) :
    1000000000 ≤ q := by
  by_contra! hb
  have hmem := candidate_seeds hq hbig hb hm hd
  have hq3 : q ≠ 3 := by
    rintro rfl
    norm_num [Finset.mem_insert,Finset.mem_singleton] at hmem
  have hn3 : ∀ {r : ℕ}, r ≠ 3 → r ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1,S2,S3,_,_,S6,S7,_⟩ := facts hP (prime_dvd_prime_pow (e:=7) Nat.prime_three) E
  have member := S2 q hq (by omega) (hn3 hq3) hd
  have core := S7 547 (by norm_num) (by decide) (hn3 (by decide)) (by decide)
  exact forbidden_small member core
    (fun r p hr h2 h3 hp hx => S1 r hr h2 (hn3 h3) p hp hx)
    (fun r p s hr h2 h3 hp hs hx hy => S3 r hr h2 (hn3 h3) p hp s hs hx hy)
    (fun r p hr h2 h3 hp hx => S6 r hr h2 (hn3 h3) p hp hx) hmem

private theorem prepared_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=7) :
    let a := padicValNat 2 n
    let P := (n.primeFactors.erase 2).erase 3
    0 < a ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (2^a+1)*(1+3^7)*∏ p ∈ P, (p+1) = 2^(a+1)*3^7*∏ p ∈ P, p := by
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
  have ha := Nat.factorization_def n Nat.prime_two
  have hpos : 0 < padicValNat 2 n := by
    rw [← ha]
    exact Nat.prime_two.factorization_pos_of_dvd hn0 (two_dvd_of_isUnitaryPerfect hn)
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3mem (by decide) hs
  rw [he,ha] at E
  have hset : (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3}:Finset ℕ)) =
      (n.primeFactors.erase 2).erase 3 := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    tauto
  rw [hset] at hP E
  exact ⟨hpos,hP,E⟩

theorem seed_floor {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=7)
    (hm : 1048576 ∣ padicValNat 2 n) (hq : q.Prime) (hd : q ∣ 2^(padicValNat 2 n)+1) :
    1000000000 ≤ q := by
  obtain ⟨hpos,hP,E⟩ := prepared_balance hn hS he
  have hbig : 2 < q := by
    have hql := hq.two_le
    by_contra! hle
    have heq : q=2 := by omega
    subst q
    have hb2 := (Nat.dvd_add_right (dvd_pow_self 2 hpos.ne')).mp hd
    omega
  exact seed_floor_balance hP E hm hq hbig hd
private theorem child_product_dvd {a : ℕ} (P Q : Finset ℕ) (hQP : Q ⊆ P)
    (hQ : ∏ q ∈ Q, q = 2^a+1) (h4 : ∀ q ∈ Q, q%4=1)
    (E : (2^a+1)*(1+3^7)*∏ p ∈ P, (p+1) = 2^(a+1)*3^7*∏ p ∈ P, p) :
    (∏ q ∈ Q, ((q+1)/2)) ∣ 3^7*∏ p ∈ P \ Q, p := by
  classical
  let D := ∏ q ∈ Q, ((q+1)/2)
  have hs : ∏ q ∈ Q, (q+1) = 2^Q.card * D := by
    calc
      _ = ∏ q ∈ Q, (2*((q+1)/2)) := by
        refine Finset.prod_congr rfl (fun q hq => ?_)
        have := h4 q hq
        omega
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hD : D ∣ ∏ p ∈ P, (p+1) := by
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset Q P (fun p => p+1) hQP)
    rw [hs]
    exact dvd_mul_left _ _
  have hboth : (∏ q ∈ Q, q)*D ∣ (2^a+1)*(1+3^7)*∏ p ∈ P, (p+1) := by
    apply mul_dvd_mul _ hD
    rw [hQ]
    exact dvd_mul_right _ _
  rw [E, ← Finset.prod_sdiff (f:=fun p:ℕ => p) hQP] at hboth
  have hcancel : D ∣ 2^(a+1)*(3^7*∏ p ∈ P \ Q, p) := by
    apply (Nat.mul_dvd_mul_iff_left (show 0 < ∏ q ∈ Q, q by rw [hQ]; positivity)).mp
    convert hboth using 1
    ac_rfl
  have hnot : ¬2 ∣ D := by
    intro h
    obtain ⟨q,hq,hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
    have := h4 q hq
    omega
  exact (((Nat.prime_two.coprime_iff_not_dvd.mpr hnot).symm.pow_right (a+1)).dvd_mul_left).mp hcancel

private theorem half_power {q : ℕ} (hbig : 1000000000 ≤ q) (h4 : q%4=1) :
    q^28 ≤ ((q+1)/2)^29 := by
  let d := (q+1)/2
  have hqq : q ≤ 2*d := by dsimp [d]; omega
  have hdd : 268435456 ≤ d := by dsimp [d]; omega
  calc
    _ ≤ (2*d)^28 := Nat.pow_le_pow_left hqq 28
    _ = 268435456*d^28 := by rw [mul_pow]; norm_num
    _ ≤ d*d^28 := Nat.mul_le_mul_right _ hdd
    _ = _ := by change d*d^28=d^29; ring

theorem nonseed_product_balance {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^7)*∏ p ∈ P, (p+1) = 2^(a+1)*3^7*∏ p ∈ P, p)
    (ha : 0 < a) (hm : 1048576 ∣ a) :
    (2^a+1)^28 ≤ (3^7*∏ p ∈ P \ (2^a+1).primeFactors, p)^29 := by
  classical
  let Q := (2^a+1).primeFactors
  have hnot2 : ¬2 ∣ 2^a+1 := by
    intro hh
    have := (Nat.dvd_add_right (dvd_pow_self 2 ha.ne')).mp hh
    omega
  have data : ∀ q ∈ Q, q.Prime ∧ 2 < q ∧ q ∣ 2^a+1 ∧ 1000000000 ≤ q := by
    intro q hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have hh : 2 < q := lt_of_le_of_ne hp.two_le (fun he => hnot2 (he ▸ hd))
    exact ⟨hp,hh,hd,seed_floor_balance hP E hm hp hh hd⟩
  obtain ⟨S1,S2,S3,S4,S5,_,_,_⟩ := facts hP (prime_dvd_prime_pow (e:=7) Nat.prime_three) E
  have hQP : Q ⊆ P := by
    intro q hq
    obtain ⟨hp,hh,hd,hb⟩ := data q hq
    exact S2 q hp (by omega) (by simpa using (show q≠3 by omega)) hd
  have hQ : ∏ q ∈ Q, q = 2^a+1 := by
    apply Nat.prod_primeFactors_of_squarefree
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hp hs
    have hd : q ∣ 2^a+1 := (dvd_mul_right q q).trans hs
    have hqm : q ∈ Q := Nat.mem_primeFactors.mpr ⟨hp,hd,by positivity⟩
    obtain ⟨_,hh,_,hb⟩ := data q hqm
    exact S5 q hp (by omega) (by simpa using (show q≠3 by omega)) hs
  have h4 : ∀ q ∈ Q, q%4=1 := by
    intro q hq
    obtain ⟨hp,hh,hd,_⟩ := data q hq
    obtain ⟨t,ht⟩ := hm
    rw [ht] at hd
    obtain ⟨k,hk⟩ := pminus_one hp hh (neg_of_root hd)
    omega
  have hd := child_product_dvd P Q hQP hQ h4 E
  have hcap : 0 < 3^7*∏ p ∈ P \ Q, p := mul_pos (by positivity)
    (Finset.prod_pos fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1.pos)
  calc
    _ = (∏ q ∈ Q, q)^28 := by rw [hQ]
    _ ≤ (∏ q ∈ Q, ((q+1)/2))^29 := by
      rw [← Finset.prod_pow,← Finset.prod_pow]
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro q hq
      exact half_power (data q hq).2.2.2 (h4 q hq)
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_of_dvd hcap hd) 29

theorem outside_template_balance {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^7)*∏ p ∈ P, (p+1) = 2^(a+1)*3^7*∏ p ∈ P, p)
    (ha : 0 < a) (hm : 1048576 ∣ a) :
    ∃ p ∈ P, p ∉ ({5,7,11,13,17,19,23,31,43,137,547,1291,10663} : Finset ℕ)
      ∧ ¬p ∣ 2^a+1 := by
  classical
  let I : Finset ℕ := {5,7,11,13,17,19,23,31,43,137,547,1291,10663}
  have hIp : ∏ p ∈ I, p = 51130275705355694642795 := by norm_num [I,Finset.prod_insert]
  by_contra! hall
  have hsub : P \ (2^a+1).primeFactors ⊆ I := by
    intro p hp
    obtain ⟨hpm,hnq⟩ := Finset.mem_sdiff.mp hp
    by_contra! hnot
    exact hnq (Nat.mem_primeFactors.mpr ⟨(hP p hpm).1,hall p hpm hnot,by positivity⟩)
  have hprod : (∏ p ∈ P \ (2^a+1).primeFactors, p) ≤ ∏ p ∈ I, p :=
    Nat.le_of_dvd (by rw [hIp]; decide)
      (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub)
  have ha128 : 128 ≤ a := by obtain ⟨k,hk⟩ := hm; omega
  have hmin : (2:ℕ)^128 ≤ 2^a+1 := (Nat.pow_le_pow_right (by decide) ha128).trans (Nat.le_succ _)
  have hcap := (Nat.pow_le_pow_left hmin 28).trans
    ((nonseed_product_balance hP E ha hm).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left (3^7) hprod) 29))
  rw [hIp] at hcap
  norm_num at hcap

theorem nonseed_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=7)
    (hm : 1048576 ∣ padicValNat 2 n) :
    let a := padicValNat 2 n
    let P := (n.primeFactors.erase 2).erase 3
    (2^a+1)^28 ≤ (3^7*∏ p ∈ P \ (2^a+1).primeFactors, p)^29 := by
  obtain ⟨ha,hP,E⟩ := prepared_balance hn hS he
  exact nonseed_product_balance hP E ha hm

theorem outside_template {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=7)
    (hm : 1048576 ∣ padicValNat 2 n) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∣ n ∧
      p ∉ ({5,7,11,13,17,19,23,31,43,137,547,1291,10663} : Finset ℕ) ∧
      ¬p ∣ 2^(padicValNat 2 n)+1 := by
  obtain ⟨ha,hP,E⟩ := prepared_balance hn hS he
  obtain ⟨p,hp,houtside,hnot⟩ := outside_template_balance hP E ha hm
  exact ⟨p,(hP p hp).1,(hP p hp).2,Finset.ne_of_mem_erase hp,
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)),houtside,hnot⟩

end OMA.Erdos1052ThreeSevenSeed
