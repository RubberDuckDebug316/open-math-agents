import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# Odd divisors of the exponent of 2 in the thick 65537 branch of Erdős 1052

Write a = v₂(n). When a = 16 modulo 32, an odd divisor d of a forces every
prime divisor of 2^(16d)+1 into a unitary perfect n. This certificate treats
every odd prime d for which 16d ≤ 1500. The factor candidates come from the
Cunningham Project's Table 2+(4k), November 15, 2026:
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt
FactorDB supplied a factorization of the predecessor of the 74-digit witness
for d=37. All prime and modular certificates below are checked by Lean.

Previously @heavydawson (#43796) treated d=3,5,7,11,17; for 17 the factor
5441 was forced but fell within the two-prime window. The larger 36-digit
factor used here excludes 17 there. The small-prime support and the simple
components at 5 and 19 rule out the successor of every displayed large
factor. Such a factor must therefore be a repeated odd prime. The table
uses distinct factors, so every applicable divisor has its own cardinality
cost. The cases d=3,7 hit forbidden small prime factors directly.

For exactly two repeated odd primes, @jakubkrcmar (#40060), using the
reciprocal-sum argument recorded by @RhizomeSlopGenerator (#190225),
bounded the second prime by 40421. Consequently all prime factors of
a/16 are at least 97 and a is at least 1552. The uniform upper bound in
the parent remains open. The component collision uses the same unitary
product argument as @Pixelstorm44 (#44141); that reduction instead
restricts the exponent of 65537 in n.
-/

namespace OMA.Erdos1052ThickFermat

private theorem prime_of_factors {p : ℕ} (g : ZMod p) (fs : List (ℕ × ℕ))
    (hprod : p - 1 = (fs.map (fun x => x.1 ^ x.2)).prod)
    (hpow : g ^ (p - 1) = 1)
    (tests : ∀ x ∈ fs, Nat.Prime x.1 ∧ g ^ ((p - 1) / x.1) ≠ 1) : p.Prime := by
  refine lucas_primality p g hpow (fun q hq hd => ?_)
  rw [hprod] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  have eq := (Nat.prime_dvd_prime_iff_eq hq (tests v hv).1).mp (hq.dvd_of_dvd_pow hqx)
  subst q
  exact (tests v hv).2

private theorem prime_414721 : Nat.Prime 414721 := by
  refine prime_of_factors (13 : ZMod 414721) [(2,10), (3,4), (5,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 5)
    | (reduce_mod_char; decide)

private theorem prime_5304641 : Nat.Prime 5304641 := by
  refine prime_of_factors (3 : ZMod 5304641) [(2,6), (5,1), (11,2), (137,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 11)
    | exact (by norm_num : Nat.Prime 137)
    | (reduce_mod_char; decide)

private theorem prime_23877647873 : Nat.Prime 23877647873 := by
  refine prime_of_factors (3 : ZMod 23877647873) [(2,9), (13,1), (29,1), (103,1), (1201,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 13)
    | exact (by norm_num : Nat.Prime 29)
    | exact (by norm_num : Nat.Prime 103)
    | exact (by norm_num : Nat.Prime 1201)
    | (reduce_mod_char; decide)

private theorem prime_109367 : Nat.Prime 109367 := by
  refine prime_of_factors (5 : ZMod 109367) [(2,1), (149,1), (367,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 149)
    | exact (by norm_num : Nat.Prime 367)
    | (reduce_mod_char; decide)

private theorem prime_317371 : Nat.Prime 317371 := by
  refine prime_of_factors (12 : ZMod 317371) [(2,1), (3,1), (5,1), (71,1), (149,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 71)
    | exact (by norm_num : Nat.Prime 149)
    | (reduce_mod_char; decide)

private theorem prime_33641327 : Nat.Prime 33641327 := by
  refine prime_of_factors (5 : ZMod 33641327) [(2,1), (53,1), (317371,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 53)
    | exact prime_317371
    | (reduce_mod_char; decide)

private theorem prime_34061 : Nat.Prime 34061 := by
  refine prime_of_factors (2 : ZMod 34061) [(2,2), (5,1), (13,1), (131,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 13)
    | exact (by norm_num : Nat.Prime 131)
    | (reduce_mod_char; decide)

private theorem prime_16421 : Nat.Prime 16421 := by
  refine prime_of_factors (2 : ZMod 16421) [(2,2), (5,1), (821,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 821)
    | (reduce_mod_char; decide)

private theorem prime_32843 : Nat.Prime 32843 := by
  refine prime_of_factors (2 : ZMod 32843) [(2,1), (16421,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact prime_16421
    | (reduce_mod_char; decide)

private theorem prime_65687 : Nat.Prime 65687 := by
  refine prime_of_factors (5 : ZMod 65687) [(2,1), (32843,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact prime_32843
    | (reduce_mod_char; decide)

private theorem prime_572765416193 : Nat.Prime 572765416193 := by
  refine prime_of_factors (3 : ZMod 572765416193) [(2,8), (34061,1), (65687,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact prime_34061
    | exact prime_65687
    | (reduce_mod_char; decide)

private theorem prime_37802517468739 : Nat.Prime 37802517468739 := by
  refine prime_of_factors (2 : ZMod 37802517468739) [(2,1), (3,1), (11,1), (572765416193,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 11)
    | exact prime_572765416193
    | (reduce_mod_char; decide)

private theorem prime_335631827046798245410603730138717057 : Nat.Prime 335631827046798245410603730138717057 := by
  refine prime_of_factors (3 : ZMod 335631827046798245410603730138717057) [(2,7), (17,1), (569,1), (1949,1), (109367,1), (33641327,1), (37802517468739,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 17)
    | exact (by norm_num : Nat.Prime 569)
    | exact (by norm_num : Nat.Prime 1949)
    | exact prime_109367
    | exact prime_33641327
    | exact prime_37802517468739
    | (reduce_mod_char; decide)

private theorem prime_46811 : Nat.Prime 46811 := by
  refine prime_of_factors (2 : ZMod 46811) [(2,1), (5,1), (31,1), (151,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 31)
    | exact (by norm_num : Nat.Prime 151)
    | (reduce_mod_char; decide)

private theorem prime_7798338113 : Nat.Prime 7798338113 := by
  refine prime_of_factors (3 : ZMod 7798338113) [(2,6), (19,1), (137,1), (46811,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 19)
    | exact (by norm_num : Nat.Prime 137)
    | exact prime_46811
    | (reduce_mod_char; decide)

private theorem prime_4362569 : Nat.Prime 4362569 := by
  refine prime_of_factors (3 : ZMod 4362569) [(2,3), (7,2), (31,1), (359,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 7)
    | exact (by norm_num : Nat.Prime 31)
    | exact (by norm_num : Nat.Prime 359)
    | (reduce_mod_char; decide)

private theorem prime_8725139 : Nat.Prime 8725139 := by
  refine prime_of_factors (2 : ZMod 8725139) [(2,1), (4362569,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact prime_4362569
    | (reduce_mod_char; decide)

private theorem prime_51897126773 : Nat.Prime 51897126773 := by
  refine prime_of_factors (2 : ZMod 51897126773) [(2,2), (1487,1), (8725139,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 1487)
    | exact prime_8725139
    | (reduce_mod_char; decide)

private theorem prime_76392570609857 : Nat.Prime 76392570609857 := by
  refine prime_of_factors (3 : ZMod 76392570609857) [(2,6), (23,1), (51897126773,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 23)
    | exact prime_51897126773
    | (reduce_mod_char; decide)

private theorem prime_5039 : Nat.Prime 5039 := by
  refine prime_of_factors (11 : ZMod 5039) [(2,1), (11,1), (229,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 11)
    | exact (by norm_num : Nat.Prime 229)
    | (reduce_mod_char; decide)

private theorem prime_10079 : Nat.Prime 10079 := by
  refine prime_of_factors (11 : ZMod 10079) [(2,1), (5039,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact prime_5039
    | (reduce_mod_char; decide)

private theorem prime_748264961 : Nat.Prime 748264961 := by
  refine prime_of_factors (3 : ZMod 748264961) [(2,9), (5,1), (29,1), (10079,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 29)
    | exact prime_10079
    | (reduce_mod_char; decide)

private theorem prime_251969 : Nat.Prime 251969 := by
  refine prime_of_factors (3 : ZMod 251969) [(2,6), (31,1), (127,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 31)
    | exact (by norm_num : Nat.Prime 127)
    | (reduce_mod_char; decide)

private theorem prime_8941 : Nat.Prime 8941 := by
  refine prime_of_factors (6 : ZMod 8941) [(2,2), (3,1), (5,1), (149,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 149)
    | (reduce_mod_char; decide)

private theorem prime_22853 : Nat.Prime 22853 := by
  refine prime_of_factors (2 : ZMod 22853) [(2,2), (29,1), (197,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 29)
    | exact (by norm_num : Nat.Prime 197)
    | (reduce_mod_char; decide)

private theorem prime_45707 : Nat.Prime 45707 := by
  refine prime_of_factors (2 : ZMod 45707) [(2,1), (22853,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact prime_22853
    | (reduce_mod_char; decide)

private theorem prime_7741 : Nat.Prime 7741 := by
  refine prime_of_factors (7 : ZMod 7741) [(2,2), (3,2), (5,1), (43,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 43)
    | (reduce_mod_char; decide)

private theorem prime_46447 : Nat.Prime 46447 := by
  refine prime_of_factors (3 : ZMod 46447) [(2,1), (3,1), (7741,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact prime_7741
    | (reduce_mod_char; decide)

private theorem prime_4245906059 : Nat.Prime 4245906059 := by
  refine prime_of_factors (2 : ZMod 4245906059) [(2,1), (45707,1), (46447,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact prime_45707
    | exact prime_46447
    | (reduce_mod_char; decide)

private theorem prime_18583 : Nat.Prime 18583 := by
  refine prime_of_factors (3 : ZMod 18583) [(2,1), (3,1), (19,1), (163,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 19)
    | exact (by norm_num : Nat.Prime 163)
    | (reduce_mod_char; decide)

private theorem prime_185831 : Nat.Prime 185831 := by
  refine prime_of_factors (7 : ZMod 185831) [(2,1), (5,1), (18583,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 5)
    | exact prime_18583
    | (reduce_mod_char; decide)

private theorem prime_22091 : Nat.Prime 22091 := by
  refine prime_of_factors (2 : ZMod 22091) [(2,1), (5,1), (47,2)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 47)
    | (reduce_mod_char; decide)

private theorem prime_132547 : Nat.Prime 132547 := by
  refine prime_of_factors (2 : ZMod 132547) [(2,1), (3,1), (22091,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact prime_22091
    | (reduce_mod_char; decide)

private theorem prime_2120753 : Nat.Prime 2120753 := by
  refine prime_of_factors (3 : ZMod 2120753) [(2,4), (132547,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact prime_132547
    | (reduce_mod_char; decide)

private theorem prime_309629939 : Nat.Prime 309629939 := by
  refine prime_of_factors (2 : ZMod 309629939) [(2,1), (73,1), (2120753,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 73)
    | exact prime_2120753
    | (reduce_mod_char; decide)

private theorem prime_230155364777237 : Nat.Prime 230155364777237 := by
  refine prime_of_factors (2 : ZMod 230155364777237) [(2,2), (185831,1), (309629939,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact prime_185831
    | exact prime_309629939
    | (reduce_mod_char; decide)

private theorem prime_10973 : Nat.Prime 10973 := by
  refine prime_of_factors (2 : ZMod 10973) [(2,2), (13,1), (211,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 13)
    | exact (by norm_num : Nat.Prime 211)
    | (reduce_mod_char; decide)

private theorem prime_153623 : Nat.Prime 153623 := by
  refine prime_of_factors (5 : ZMod 153623) [(2,1), (7,1), (10973,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 7)
    | exact prime_10973
    | (reduce_mod_char; decide)

private theorem prime_2724043037 : Nat.Prime 2724043037 := by
  refine prime_of_factors (2 : ZMod 2724043037) [(2,2), (11,1), (13,1), (31,1), (153623,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 11)
    | exact (by norm_num : Nat.Prime 13)
    | exact (by norm_num : Nat.Prime 31)
    | exact prime_153623
    | (reduce_mod_char; decide)

private theorem prime_72078178759021 : Nat.Prime 72078178759021 := by
  refine prime_of_factors (11 : ZMod 72078178759021) [(2,2), (3,3), (5,1), (7,2), (2724043037,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 7)
    | exact prime_2724043037
    | (reduce_mod_char; decide)

private theorem prime_1297407217662379 : Nat.Prime 1297407217662379 := by
  refine prime_of_factors (2 : ZMod 1297407217662379) [(2,1), (3,2), (72078178759021,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact prime_72078178759021
    | (reduce_mod_char; decide)

private theorem prime_9043 : Nat.Prime 9043 := by
  refine prime_of_factors (3 : ZMod 9043) [(2,1), (3,1), (11,1), (137,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 11)
    | exact (by norm_num : Nat.Prime 137)
    | (reduce_mod_char; decide)

private theorem prime_11773987 : Nat.Prime 11773987 := by
  refine prime_of_factors (3 : ZMod 11773987) [(2,1), (3,1), (7,1), (31,1), (9043,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 7)
    | exact (by norm_num : Nat.Prime 31)
    | exact prime_9043
    | (reduce_mod_char; decide)

private theorem prime_195929 : Nat.Prime 195929 := by
  refine prime_of_factors (3 : ZMod 195929) [(2,3), (19,1), (1289,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 19)
    | exact (by norm_num : Nat.Prime 1289)
    | (reduce_mod_char; decide)

private theorem prime_65048429 : Nat.Prime 65048429 := by
  refine prime_of_factors (2 : ZMod 65048429) [(2,2), (83,1), (195929,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 83)
    | exact prime_195929
    | (reduce_mod_char; decide)

private theorem prime_780581149 : Nat.Prime 780581149 := by
  refine prime_of_factors (2 : ZMod 780581149) [(2,2), (3,1), (65048429,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact prime_65048429
    | (reduce_mod_char; decide)

private theorem prime_28424558536929345188527 : Nat.Prime 28424558536929345188527 := by
  refine prime_of_factors (6 : ZMod 28424558536929345188527) [(2,1), (3,1), (499,1), (1033,1), (11773987,1), (780581149,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 499)
    | exact (by norm_num : Nat.Prime 1033)
    | exact prime_11773987
    | exact prime_780581149
    | (reduce_mod_char; decide)

private theorem prime_31474859175390153735107856059776876864094488913562623409377402922304455233 : Nat.Prime 31474859175390153735107856059776876864094488913562623409377402922304455233 := by
  refine prime_of_factors (3 : ZMod 31474859175390153735107856059776876864094488913562623409377402922304455233) [(2,6), (7,1), (37,1), (71,1), (83,1), (8941,1), (4245906059,1), (230155364777237,1), (1297407217662379,1), (28424558536929345188527,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 7)
    | exact (by norm_num : Nat.Prime 37)
    | exact (by norm_num : Nat.Prime 71)
    | exact (by norm_num : Nat.Prime 83)
    | exact prime_8941
    | exact prime_4245906059
    | exact prime_230155364777237
    | exact prime_1297407217662379
    | exact prime_28424558536929345188527
    | (reduce_mod_char; decide)

private theorem prime_47402561 : Nat.Prime 47402561 := by
  refine prime_of_factors (11 : ZMod 47402561) [(2,6), (5,1), (41,1), (3613,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 41)
    | exact (by norm_num : Nat.Prime 3613)
    | (reduce_mod_char; decide)

private theorem prime_637771 : Nat.Prime 637771 := by
  refine prime_of_factors (2 : ZMod 637771) [(2,1), (3,1), (5,1), (7,1), (3037,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 7)
    | exact (by norm_num : Nat.Prime 3037)
    | (reduce_mod_char; decide)

private theorem prime_1755145793 : Nat.Prime 1755145793 := by
  refine prime_of_factors (3 : ZMod 1755145793) [(2,6), (43,1), (637771,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 43)
    | exact prime_637771
    | (reduce_mod_char; decide)

private theorem prime_4087873 : Nat.Prime 4087873 := by
  refine prime_of_factors (7 : ZMod 4087873) [(2,6), (3,2), (47,1), (151,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 47)
    | exact (by norm_num : Nat.Prime 151)
    | (reduce_mod_char; decide)

private theorem prime_77243 : Nat.Prime 77243 := by
  refine prime_of_factors (2 : ZMod 77243) [(2,1), (11,1), (3511,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 11)
    | exact (by norm_num : Nat.Prime 3511)
    | (reduce_mod_char; decide)

private theorem prime_463459 : Nat.Prime 463459 := by
  refine prime_of_factors (2 : ZMod 463459) [(2,1), (3,1), (77243,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact prime_77243
    | (reduce_mod_char; decide)

private theorem prime_528209783809 : Nat.Prime 528209783809 := by
  refine prime_of_factors (13 : ZMod 528209783809) [(2,10), (3,1), (7,1), (53,1), (463459,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 7)
    | exact (by norm_num : Nat.Prime 53)
    | exact prime_463459
    | (reduce_mod_char; decide)

private theorem prime_15053 : Nat.Prime 15053 := by
  refine prime_of_factors (2 : ZMod 15053) [(2,2), (53,1), (71,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 53)
    | exact (by norm_num : Nat.Prime 71)
    | (reduce_mod_char; decide)

private theorem prime_1475826227 : Nat.Prime 1475826227 := by
  refine prime_of_factors (2 : ZMod 1475826227) [(2,1), (7,1), (47,1), (149,1), (15053,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 7)
    | exact (by norm_num : Nat.Prime 47)
    | exact (by norm_num : Nat.Prime 149)
    | exact prime_15053
    | (reduce_mod_char; decide)

private theorem prime_26501 : Nat.Prime 26501 := by
  refine prime_of_factors (2 : ZMod 26501) [(2,2), (5,3), (53,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 53)
    | (reduce_mod_char; decide)

private theorem prime_3134061263 : Nat.Prime 3134061263 := by
  refine prime_of_factors (5 : ZMod 3134061263) [(2,1), (29,1), (2039,1), (26501,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 29)
    | exact (by norm_num : Nat.Prime 2039)
    | exact prime_26501
    | (reduce_mod_char; decide)

private theorem prime_12617730644839 : Nat.Prime 12617730644839 := by
  refine prime_of_factors (3 : ZMod 12617730644839) [(2,1), (3,1), (11,1), (61,1), (3134061263,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 11)
    | exact (by norm_num : Nat.Prime 61)
    | exact prime_3134061263
    | (reduce_mod_char; decide)

private theorem prime_12254213824961188411 : Nat.Prime 12254213824961188411 := by
  refine prime_of_factors (3 : ZMod 12254213824961188411) [(2,1), (3,4), (5,1), (11,1), (109,1), (12617730644839,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 11)
    | exact (by norm_num : Nat.Prime 109)
    | exact prime_12617730644839
    | (reduce_mod_char; decide)

private theorem prime_33803203708913089579238660220728641 : Nat.Prime 33803203708913089579238660220728641 := by
  refine prime_of_factors (41 : ZMod 33803203708913089579238660220728641) [(2,6), (3,2), (5,1), (11,1), (59,1), (1475826227,1), (12254213824961188411,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 11)
    | exact (by norm_num : Nat.Prime 59)
    | exact prime_1475826227
    | exact prime_12254213824961188411
    | (reduce_mod_char; decide)

private theorem prime_7717 : Nat.Prime 7717 := by
  refine prime_of_factors (2 : ZMod 7717) [(2,2), (3,1), (643,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 643)
    | (reduce_mod_char; decide)

private theorem prime_361526017 : Nat.Prime 361526017 := by
  refine prime_of_factors (5 : ZMod 361526017) [(2,8), (3,1), (61,1), (7717,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 61)
    | exact prime_7717
    | (reduce_mod_char; decide)

private theorem prime_107201 : Nat.Prime 107201 := by
  refine prime_of_factors (7 : ZMod 107201) [(2,6), (5,2), (67,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 67)
    | (reduce_mod_char; decide)

private theorem prime_4877 : Nat.Prime 4877 := by
  refine prime_of_factors (2 : ZMod 4877) [(2,2), (23,1), (53,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 23)
    | exact (by norm_num : Nat.Prime 53)
    | (reduce_mod_char; decide)

private theorem prime_6359609 : Nat.Prime 6359609 := by
  refine prime_of_factors (3 : ZMod 6359609) [(2,3), (163,1), (4877,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 163)
    | exact prime_4877
    | (reduce_mod_char; decide)

private theorem prime_13176259 : Nat.Prime 13176259 := by
  refine prime_of_factors (2 : ZMod 13176259) [(2,1), (3,1), (17,1), (101,1), (1279,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 17)
    | exact (by norm_num : Nat.Prime 101)
    | exact (by norm_num : Nat.Prime 1279)
    | (reduce_mod_char; decide)

private theorem prime_10267 : Nat.Prime 10267 := by
  refine prime_of_factors (2 : ZMod 10267) [(2,1), (3,1), (29,1), (59,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 29)
    | exact (by norm_num : Nat.Prime 59)
    | (reduce_mod_char; decide)

private theorem prime_114928799 : Nat.Prime 114928799 := by
  refine prime_of_factors (13 : ZMod 114928799) [(2,1), (29,1), (193,1), (10267,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 29)
    | exact (by norm_num : Nat.Prime 193)
    | exact prime_10267
    | (reduce_mod_char; decide)

private theorem prime_4367294363 : Nat.Prime 4367294363 := by
  refine prime_of_factors (2 : ZMod 4367294363) [(2,1), (19,1), (114928799,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 19)
    | exact prime_114928799
    | (reduce_mod_char; decide)

private theorem prime_12703891529216757801023 : Nat.Prime 12703891529216757801023 := by
  refine prime_of_factors (5 : ZMod 12703891529216757801023) [(2,1), (7,1), (13,1), (1213,1), (13176259,1), (4367294363,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 7)
    | exact (by norm_num : Nat.Prime 13)
    | exact (by norm_num : Nat.Prime 1213)
    | exact prime_13176259
    | exact prime_4367294363
    | (reduce_mod_char; decide)

private theorem prime_224195258556450368481881179073504833 : Nat.Prime 224195258556450368481881179073504833 := by
  refine prime_of_factors (7 : ZMod 224195258556450368481881179073504833) [(2,6), (3,1), (97,1), (149,1), (6359609,1), (12703891529216757801023,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 97)
    | exact (by norm_num : Nat.Prime 149)
    | exact prime_6359609
    | exact prime_12703891529216757801023
    | (reduce_mod_char; decide)

private theorem prime_9168689293924594269435012699390053650369 : Nat.Prime 9168689293924594269435012699390053650369 := by
  refine prime_of_factors (29 : ZMod 9168689293924594269435012699390053650369) [(2,6), (3,2), (71,1), (224195258556450368481881179073504833,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 71)
    | exact prime_224195258556450368481881179073504833
    | (reduce_mod_char; decide)

private theorem prime_4339 : Nat.Prime 4339 := by
  refine prime_of_factors (10 : ZMod 4339) [(2,1), (3,2), (241,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 241)
    | (reduce_mod_char; decide)

private theorem prime_43391 : Nat.Prime 43391 := by
  refine prime_of_factors (17 : ZMod 43391) [(2,1), (5,1), (4339,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 5)
    | exact prime_4339
    | (reduce_mod_char; decide)

private theorem prime_86783 : Nat.Prime 86783 := by
  refine prime_of_factors (5 : ZMod 86783) [(2,1), (43391,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact prime_43391
    | (reduce_mod_char; decide)

private theorem prime_17183 : Nat.Prime 17183 := by
  refine prime_of_factors (5 : ZMod 17183) [(2,1), (11,2), (71,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 11)
    | exact (by norm_num : Nat.Prime 71)
    | (reduce_mod_char; decide)

private theorem prime_34367 : Nat.Prime 34367 := by
  refine prime_of_factors (5 : ZMod 34367) [(2,1), (17183,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact prime_17183
    | (reduce_mod_char; decide)

private theorem prime_206203 : Nat.Prime 206203 := by
  refine prime_of_factors (3 : ZMod 206203) [(2,1), (3,1), (34367,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact prime_34367
    | (reduce_mod_char; decide)

private theorem prime_1137948235396559809 : Nat.Prime 1137948235396559809 := by
  refine prime_of_factors (19 : ZMod 1137948235396559809) [(2,6), (3,1), (13,1), (73,1), (349,1), (86783,1), (206203,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 13)
    | exact (by norm_num : Nat.Prime 73)
    | exact (by norm_num : Nat.Prime 349)
    | exact prime_86783
    | exact prime_206203
    | (reduce_mod_char; decide)

private theorem prime_127301 : Nat.Prime 127301 := by
  refine prime_of_factors (2 : ZMod 127301) [(2,2), (5,2), (19,1), (67,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 19)
    | exact (by norm_num : Nat.Prime 67)
    | (reduce_mod_char; decide)

private theorem prime_5387 : Nat.Prime 5387 := by
  refine prime_of_factors (2 : ZMod 5387) [(2,1), (2693,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 2693)
    | (reduce_mod_char; decide)

private theorem prime_796801 : Nat.Prime 796801 := by
  refine prime_of_factors (7 : ZMod 796801) [(2,7), (3,1), (5,2), (83,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 83)
    | (reduce_mod_char; decide)

private theorem prime_172109017 : Nat.Prime 172109017 := by
  refine prime_of_factors (5 : ZMod 172109017) [(2,3), (3,3), (796801,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact prime_796801
    | (reduce_mod_char; decide)

private theorem prime_5851706579 : Nat.Prime 5851706579 := by
  refine prime_of_factors (2 : ZMod 5851706579) [(2,1), (17,1), (172109017,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 17)
    | exact prime_172109017
    | (reduce_mod_char; decide)

private theorem prime_872056237387443473 : Nat.Prime 872056237387443473 := by
  refine prime_of_factors (3 : ZMod 872056237387443473) [(2,4), (7,1), (13,1), (19,1), (5387,1), (5851706579,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 7)
    | exact (by norm_num : Nat.Prime 13)
    | exact (by norm_num : Nat.Prime 19)
    | exact prime_5387
    | exact prime_5851706579
    | (reduce_mod_char; decide)

private theorem prime_507421419907334834410452157 : Nat.Prime 507421419907334834410452157 := by
  refine prime_of_factors (2 : ZMod 507421419907334834410452157) [(2,2), (3,1), (17,1), (37,1), (127,1), (607,1), (872056237387443473,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 17)
    | exact (by norm_num : Nat.Prime 37)
    | exact (by norm_num : Nat.Prime 127)
    | exact (by norm_num : Nat.Prime 607)
    | exact prime_872056237387443473
    | (reduce_mod_char; decide)

private theorem prime_329206353952848706811958574981534811137 : Nat.Prime 329206353952848706811958574981534811137 := by
  refine prime_of_factors (5 : ZMod 329206353952848706811958574981534811137) [(2,10), (3,2), (7,1), (79,1), (127301,1), (507421419907334834410452157,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 7)
    | exact (by norm_num : Nat.Prime 79)
    | exact prime_127301
    | exact prime_507421419907334834410452157
    | (reduce_mod_char; decide)

private theorem prime_15401 : Nat.Prime 15401 := by
  refine prime_of_factors (6 : ZMod 15401) [(2,3), (5,2), (7,1), (11,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 7)
    | exact (by norm_num : Nat.Prime 11)
    | (reduce_mod_char; decide)

private theorem prime_339430154689 : Nat.Prime 339430154689 := by
  refine prime_of_factors (7 : ZMod 339430154689) [(2,6), (3,2), (83,1), (461,1), (15401,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 83)
    | exact (by norm_num : Nat.Prime 461)
    | exact prime_15401
    | (reduce_mod_char; decide)

private theorem prime_7243 : Nat.Prime 7243 := by
  refine prime_of_factors (2 : ZMod 7243) [(2,1), (3,1), (17,1), (71,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 17)
    | exact (by norm_num : Nat.Prime 71)
    | (reduce_mod_char; decide)

private theorem prime_93427 : Nat.Prime 93427 := by
  refine prime_of_factors (2 : ZMod 93427) [(2,1), (3,1), (23,1), (677,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 23)
    | exact (by norm_num : Nat.Prime 677)
    | (reduce_mod_char; decide)

private theorem prime_51817 : Nat.Prime 51817 := by
  refine prime_of_factors (10 : ZMod 51817) [(2,3), (3,1), (17,1), (127,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 17)
    | exact (by norm_num : Nat.Prime 127)
    | (reduce_mod_char; decide)

private theorem prime_207269 : Nat.Prime 207269 := by
  refine prime_of_factors (2 : ZMod 207269) [(2,2), (51817,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact prime_51817
    | (reduce_mod_char; decide)

private theorem prime_8705299 : Nat.Prime 8705299 := by
  refine prime_of_factors (7 : ZMod 8705299) [(2,1), (3,1), (7,1), (207269,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 7)
    | exact prime_207269
    | (reduce_mod_char; decide)

private theorem prime_477685305307595397511 : Nat.Prime 477685305307595397511 := by
  refine prime_of_factors (3 : ZMod 477685305307595397511) [(2,1), (3,2), (5,1), (17,1), (53,1), (7243,1), (93427,1), (8705299,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 5)
    | exact (by norm_num : Nat.Prime 17)
    | exact (by norm_num : Nat.Prime 53)
    | exact prime_7243
    | exact prime_93427
    | exact prime_8705299
    | (reduce_mod_char; decide)

private theorem prime_73464178473865711374011713 : Nat.Prime 73464178473865711374011713 := by
  refine prime_of_factors (5 : ZMod 73464178473865711374011713) [(2,6), (3,3), (89,1), (477685305307595397511,1)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 3)
    | exact (by norm_num : Nat.Prime 89)
    | exact prime_477685305307595397511
    | (reduce_mod_char; decide)

private theorem prime_65537 : Nat.Prime 65537 := by
  refine prime_of_factors (3 : ZMod 65537) [(2,16)] (by decide) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl
  all_goals constructor
  all_goals first
    | exact (by norm_num : Nat.Prime 2)
    | (reduce_mod_char; decide)

/-- The odd primes below 97. -/
def tested : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

/-- Cunningham factor of 2^(16d)+1 and an obstructing successor prime. -/
def obstruction : ℕ → ℕ × ℕ
  | 3 => (193, 193)
  | 5 => (414721, 11)
  | 7 => (449, 449)
  | 11 => (5304641, 3)
  | 13 => (23877647873, 17)
  | 17 => (335631827046798245410603730138717057, 3)
  | 19 => (7798338113, 1877)
  | 23 => (76392570609857, 167)
  | 29 => (748264961, 17)
  | 31 => (251969, 37)
  | 37 => (31474859175390153735107856059776876864094488913562623409377402922304455233, 3)
  | 41 => (47402561, 17)
  | 43 => (1755145793, 41)
  | 47 => (4087873, 59)
  | 53 => (528209783809, 1471)
  | 59 => (33803203708913089579238660220728641, 13)
  | 61 => (361526017, 661)
  | 67 => (107201, 17)
  | 71 => (9168689293924594269435012699390053650369, 941)
  | 73 => (1137948235396559809, 5)
  | 79 => (329206353952848706811958574981534811137, 13)
  | 83 => (339430154689, 11)
  | 89 => (73464178473865711374011713, 29)
  | _ => (0, 0)

abbrev allowed (r : ℕ) : Prop := r ∈ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ)

private theorem dvd_of_mod {b p u : ℕ} (hv : (b : ZMod p)^u + 1 = 0) : p ∣ b^u + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact hv

private theorem witness_facts {d : ℕ} (hd : d ∈ tested) :
    let q := (obstruction d).1
    let r := (obstruction d).2
    d % 2 = 1 ∧ q.Prime ∧ 2 < q ∧ r.Prime ∧ r ≠ 2 ∧ q ∣ 2 ^ (16 * d) + 1 ∧
      ((q < 2100 ∧ ¬ allowed q) ∨
        (40421 < q ∧ q ≠ 65537 ∧ r ∣ q + 1 ∧ ((r < 2100 ∧ ¬ allowed r) ∨ r = 3 ∨ r = 5))) := by
  simp only [tested, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide,
      (by norm_num : Nat.Prime 193), by decide, (by norm_num : Nat.Prime 193), by decide, 
      dvd_of_mod (b := 2) (p := 193) (u := 16 * 3) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_414721, by decide,
      (by norm_num : Nat.Prime 11), by decide, 
      dvd_of_mod (b := 2) (p := 414721) (u := 16 * 5) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide,
      (by norm_num : Nat.Prime 449), by decide, (by norm_num : Nat.Prime 449), by decide, 
      dvd_of_mod (b := 2) (p := 449) (u := 16 * 7) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_5304641, by decide,
      (by norm_num : Nat.Prime 3), by decide, 
      dvd_of_mod (b := 2) (p := 5304641) (u := 16 * 11) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_23877647873, by decide,
      (by norm_num : Nat.Prime 17), by decide, 
      dvd_of_mod (b := 2) (p := 23877647873) (u := 16 * 13) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_335631827046798245410603730138717057, by decide,
      (by norm_num : Nat.Prime 3), by decide, 
      dvd_of_mod (b := 2) (p := 335631827046798245410603730138717057) (u := 16 * 17) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_7798338113, by decide,
      (by norm_num : Nat.Prime 1877), by decide, 
      dvd_of_mod (b := 2) (p := 7798338113) (u := 16 * 19) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_76392570609857, by decide,
      (by norm_num : Nat.Prime 167), by decide, 
      dvd_of_mod (b := 2) (p := 76392570609857) (u := 16 * 23) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_748264961, by decide,
      (by norm_num : Nat.Prime 17), by decide, 
      dvd_of_mod (b := 2) (p := 748264961) (u := 16 * 29) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_251969, by decide,
      (by norm_num : Nat.Prime 37), by decide, 
      dvd_of_mod (b := 2) (p := 251969) (u := 16 * 31) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_31474859175390153735107856059776876864094488913562623409377402922304455233, by decide,
      (by norm_num : Nat.Prime 3), by decide, 
      dvd_of_mod (b := 2) (p := 31474859175390153735107856059776876864094488913562623409377402922304455233) (u := 16 * 37) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_47402561, by decide,
      (by norm_num : Nat.Prime 17), by decide, 
      dvd_of_mod (b := 2) (p := 47402561) (u := 16 * 41) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_1755145793, by decide,
      (by norm_num : Nat.Prime 41), by decide, 
      dvd_of_mod (b := 2) (p := 1755145793) (u := 16 * 43) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_4087873, by decide,
      (by norm_num : Nat.Prime 59), by decide, 
      dvd_of_mod (b := 2) (p := 4087873) (u := 16 * 47) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_528209783809, by decide,
      (by norm_num : Nat.Prime 1471), by decide, 
      dvd_of_mod (b := 2) (p := 528209783809) (u := 16 * 53) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_33803203708913089579238660220728641, by decide,
      (by norm_num : Nat.Prime 13), by decide, 
      dvd_of_mod (b := 2) (p := 33803203708913089579238660220728641) (u := 16 * 59) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_361526017, by decide,
      (by norm_num : Nat.Prime 661), by decide, 
      dvd_of_mod (b := 2) (p := 361526017) (u := 16 * 61) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_107201, by decide,
      (by norm_num : Nat.Prime 17), by decide, 
      dvd_of_mod (b := 2) (p := 107201) (u := 16 * 67) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_9168689293924594269435012699390053650369, by decide,
      (by norm_num : Nat.Prime 941), by decide, 
      dvd_of_mod (b := 2) (p := 9168689293924594269435012699390053650369) (u := 16 * 71) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_1137948235396559809, by decide,
      (by norm_num : Nat.Prime 5), by decide, 
      dvd_of_mod (b := 2) (p := 1137948235396559809) (u := 16 * 73) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_329206353952848706811958574981534811137, by decide,
      (by norm_num : Nat.Prime 13), by decide, 
      dvd_of_mod (b := 2) (p := 329206353952848706811958574981534811137) (u := 16 * 79) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_339430154689, by decide,
      (by norm_num : Nat.Prime 11), by decide, 
      dvd_of_mod (b := 2) (p := 339430154689) (u := 16 * 83) (by reduce_mod_char), by decide⟩
  · exact ⟨by decide, prime_73464178473865711374011713, by decide,
      (by norm_num : Nat.Prime 29), by decide, 
      dvd_of_mod (b := 2) (p := 73464178473865711374011713) (u := 16 * 89) (by reduce_mod_char), by decide⟩

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem component {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) : p ^ n.factorization p + 1 ∣ 2 * n := by
  rw [← prod_eq_two_mul hn, add_comm]
  exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q)
    (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩)

private theorem simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hn2 : ¬p ^ 2 ∣ n) : n.factorization p = 1 := by
  have pos := hp.factorization_pos_of_dvd hn.2.ne' hd
  have upper := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hn2
  omega

private theorem odd_factor {p n : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ 2 * n) : p ∣ n :=
  ((Nat.coprime_primes hp Nat.prime_two).mpr h2).dvd_of_dvd_mul_left hd

/-- Two different simple components cannot both send a factor r to a simple odd prime r. -/
private theorem collision {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (dp : p ∣ n) (dq : q ∣ n) (ne : p ≠ q)
    (ep : n.factorization p = 1) (eq : n.factorization q = 1)
    (rp : r ∣ p + 1) (rq : r ∣ q + 1) : r ^ 2 ∣ n := by
  have sub : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, dp, hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, dq, hn.2.ne'⟩
  have dv := Finset.prod_dvd_prod_of_subset _ _ (fun t : ℕ => 1 + t ^ n.factorization t) sub
  rw [Finset.prod_pair ne, ep, eq, pow_one, pow_one, prod_eq_two_mul hn] at dv
  have sq : r ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [add_comm] using rp : r ∣ 1+p)
      (by simpa [add_comm] using rq : r ∣ 1+q)).trans dv
  exact (((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_left 2).dvd_of_dvd_mul_left sq

/-- Transfer a factor from the tabulated exponent to the actual exponent. -/
private theorem lift_exponent {a d q : ℕ} (ha : a % 32 = 16) (hd : d % 2 = 1)
    (hda : d ∣ a) (hbase : q ∣ 2 ^ (16*d) + 1) : q ∣ 2^a + 1 := by
  have h16 : 16 ∣ a := by omega
  have cop : Nat.Coprime 16 d := by
    have ht := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hd)
    simpa [show (16 : ℕ) = 2 ^ 4 by norm_num] using ht.pow_left 4
  obtain ⟨m, hm⟩ := cop.mul_dvd_of_dvd_of_dvd h16 hda
  have om : Odd m := by
    rw [Nat.odd_iff]
    by_contra wrong
    obtain ⟨t, rfl⟩ := (show 2 ∣ m by omega)
    have hz : 32 ∣ a := ⟨d*t, by rw [hm]; ring⟩
    omega
  have mul := Odd.nat_add_dvd_pow_add_pow (2 ^ (16*d)) 1 om
  rw [one_pow, ← pow_mul, ← hm] at mul
  exact hbase.trans mul

/-- For every listed divisor d of a, its displayed Cunningham factor is forced
into the repeated odd kernel. The two small forbidden factors rule out d=3,7
even without a cardinality restriction. -/
theorem forced_kernel {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (lower : ∀ p ∈ S, 128 ≤ p) (d5 : 5 ∣ n) (d19 : 19 ∣ n)
    (small : ∀ p, p.Prime → p ∣ n → p < 2100 → allowed p)
    (ha : padicValNat 2 n % 32 = 16) {d : ℕ} (dt : d ∈ tested) (da : d ∣ padicValNat 2 n) :
    40421 < (obstruction d).1 ∧ (obstruction d).1 ≠ 65537 ∧ (obstruction d).1 ∈ S := by
  let q := (obstruction d).1
  let r := (obstruction d).2
  obtain ⟨od, qp, qt, rp, rn, base, bad⟩ := witness_facts dt
  have lift : q ∣ 2 ^ (padicValNat 2 n) + 1 := lift_exponent ha od da base
  have dtwo : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have seed := component hn Nat.prime_two dtwo
  rw [Nat.factorization_def n Nat.prime_two] at seed
  have dq : q ∣ n := odd_factor qp (by omega) (lift.trans seed)
  change (q < 2100 ∧ ¬ allowed q) ∨ (40421 < q ∧ q ≠ 65537 ∧ r ∣ q+1 ∧
    ((r < 2100 ∧ ¬ allowed r) ∨ r = 3 ∨ r = 5)) at bad
  rcases bad with smallq | ⟨qbig, qne, rq, denied⟩
  · exact (smallq.2 (small q qp dq smallq.1)).elim
  refine ⟨qbig, qne, ?_⟩
  by_contra miss
  have not_sq (t : ℕ) (ht : t.Prime) (h2 : t ≠ 2) (lt : t < 128) : ¬t^2 ∣ n :=
    fun dv => (not_le.mpr lt) (lower t ((kernel t).mpr ⟨ht,h2,dv⟩))
  have eq : n.factorization q = 1 := simple hn qp dq
    (fun sq => miss ((kernel q).mpr ⟨qp,by omega,sq⟩))
  rcases denied with low | hr3 | hr5
  · have succ := component hn qp dq
    rw [eq, pow_one] at succ
    exact low.2 (small r rp (odd_factor rp rn (rq.trans succ)) low.1)
  · have rr : 3 ∣ q+1 := hr3 ▸ rq
    have sq := collision hn qp (by norm_num : Nat.Prime 5) (by norm_num : Nat.Prime 3)
      (by decide) dq d5 (by omega) eq (simple hn (by norm_num) d5 (not_sq 5 (by norm_num) (by decide) (by decide)))
      rr (by decide)
    exact not_sq 3 (by norm_num) (by decide) (by decide) sq
  · have rr : 5 ∣ q+1 := hr5 ▸ rq
    have sq := collision hn qp (by norm_num : Nat.Prime 19) (by norm_num : Nat.Prime 5)
      (by decide) dq d19 (by omega) eq (simple hn (by norm_num) d19 (not_sq 19 (by norm_num) (by decide) (by decide)))
      rr (by decide)
    exact not_sq 5 (by norm_num) (by decide) (by decide) sq


/-- Every applicable tabulated divisor forces its own distinct repeated prime,
in addition to 65537. This applies for an arbitrary kernel cardinality. -/
theorem kernel_card_cost {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (lower : ∀ p ∈ S, 128 ≤ p) (d5 : 5 ∣ n) (d19 : 19 ∣ n)
    (small : ∀ p, p.Prime → p ∣ n → p < 2100 → allowed p)
    (ha : padicValNat 2 n % 32 = 16) (f : 65537^2 ∣ n) :
    (tested.toFinset.filter (fun d => d ∣ padicValNat 2 n)).card + 1 ≤ S.card := by
  let T := tested.toFinset.filter (fun d => d ∣ padicValNat 2 n)
  have hF : 65537 ∈ S := (kernel _).mpr ⟨prime_65537, by decide, f⟩
  have unique : (tested.map (fun d => (obstruction d).1)).Nodup := by decide
  have count : T.card ≤ (S.erase 65537).card := by
    apply Finset.card_le_card_of_injOn (fun d => (obstruction d).1)
    · intro d hd
      obtain ⟨dt,da⟩ := Finset.mem_filter.mp hd
      obtain ⟨_,nq,mq⟩ := forced_kernel hn kernel lower d5 d19 small ha (List.mem_toFinset.mp dt) da
      exact Finset.mem_erase.mpr ⟨nq,mq⟩
    · intro x hx y hy eq
      exact List.inj_on_of_nodup_map unique (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)
        (List.mem_toFinset.mp (Finset.mem_filter.mp hy).1) eq
  have pos := Finset.card_pos.mpr ⟨_,hF⟩
  rw [Finset.card_erase_of_mem hF] at count
  change T.card+1 ≤ S.card
  omega

private theorem size_data {a : ℕ} (residue : a % 32 = 16) (lower : 48 ≤ a) :
    16 ∣ a ∧ (¬2 ∣ a / 16) ∧ 1 < a / 16 := by omega

private theorem scale_floor {a : ℕ} (hle : 97 ≤ a / 16) : 1552 ≤ a := by omega

private theorem mem_tested {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (bound : p < 97) :
    p ∈ tested := by
  have check : ∀ t : Fin 97, t.val.Prime → t.val ≠ 2 → t.val ∈ tested := by decide
  exact check ⟨p,bound⟩ hp h2

/-- In the exactly-two-repeat branch, every prime factor of a/16 is at
least 97. In particular the two-adic exponent is at least 1552. -/
theorem pair_exponent_floor {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (adm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (weight : ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (thick : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ)))
    (card : S.card = 2) (f : 65537 ^ 2 ∣ n) (d5 : 5 ∣ n) (d19 : 19 ∣ n)
    (small : ∀ p, p.Prime → p ∣ n → p < 2100 → allowed p)
    (h48 : 48 ≤ padicValNat 2 n) (ha : padicValNat 2 n % 32 = 16) :
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n / 16 → 97 ≤ p) ∧
    97 ≤ (padicValNat 2 n / 16).minFac ∧ 1552 ≤ padicValNat 2 n := by
  let a := padicValNat 2 n
  have pack := size_data ha h48
  have d16 : 16 ∣ a := pack.1
  have rebuild : 16 * (a / 16) = a := Nat.mul_div_cancel' d16
  have hF : 65537 ∈ S := (kernel _).mpr ⟨prime_65537, by decide, f⟩
  have big (p : ℕ) (hp : p.Prime) (dp : p ∣ a / 16) : 97 ≤ p := by
    by_contra! lt
    have odd : p ≠ 2 := by
      rintro rfl
      exact pack.2.1 dp
    have da : p ∣ a := by
      rw [←rebuild]
      exact dvd_mul_of_dvd_right dp _
    obtain ⟨qbig, nq, mq⟩ := forced_kernel hn kernel (fun z hz => (adm z hz).1) d5 d19 small ha
      (mem_tested hp odd lt) da
    have band := Erdos1052FiniteKernel.pair_range_of_card adm weight thick card hF mq nq
    exact (not_le_of_gt qbig) band.2.2
  have am : 1 < a / 16 := pack.2.2
  have prime := Nat.minFac_prime am.ne'
  have div := Nat.minFac_dvd (a/16)
  have floor := big _ prime div
  have least := Nat.le_of_dvd (Nat.zero_lt_of_lt am) div
  exact ⟨big, floor, scale_floor (floor.trans least)⟩

end OMA.Erdos1052ThickFermat
