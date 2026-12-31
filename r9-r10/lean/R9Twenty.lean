import R9Packing

/- Generated from weighted-experiments.jsonl by make_twenty.py.
   The kernel rechecks all masses and residue labels. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def seeds2 : Samples :=
  [(108,18), (1451,12), (2783,5), (379,4), (923,3), (2076,5), (2628,1),
   (655,2), (2340,1), (1673,4), (497,6), (1170,9), (2217,12), (1879,5),
   (2358,5), (783,6), (908,5), (1191,2), (594,6), (887,5), (1058,2),
   (1958,6), (1339,10), (1129,4), (858,4), (1437,6), (1868,3), (2428,1),
   (2138,11), (2143,3), (2738,12), (1920,2), (558,4), (2028,4), (971,7),
   (1761,5), (938,1)]

theorem check2 :
    checked 20 401 2 3000 22 18 seeds2 = true ∧ 11 * 18 < mass seeds2 := by
  decide +kernel
#print axioms check2

def seeds3 : Samples :=
  [(21,3), (476,25), (741,2), (945,1), (55,1), (1050,15), (449,3),
   (50,9), (226,3), (1274,1), (579,7), (1115,12), (79,7), (615,10),
   (1079,8), (1418,8), (854,9), (324,4), (1290,6), (1074,2), (710,3),
   (290,15), (146,8), (675,12), (1210,3), (700,17), (200,11), (1365,3),
   (1262,3), (762,9), (134,3), (236,15), (1407,5), (374,5), (182,2),
   (1317,5), (1027,10), (1182,5), (817,8), (1472,14), (407,2), (124,23),
   (317,3)]

theorem check3 :
    checked 20 401 3 500 16 29 seeds3 = true ∧ 11 * 29 < mass seeds3 := by
  decide +kernel
#print axioms check3

def seeds4 : Samples :=
  [(647,5), (947,3), (253,4), (398,2), (128,2), (674,1), (98,4),
   (374,3), (198,7), (338,2), (698,4), (562,4), (1075,5), (117,2),
   (482,2), (1022,2), (417,3), (182,1), (534,3), (144,6), (878,6),
   (434,1), (984,1), (1178,9), (278,3), (825,5), (1034,1), (788,4),
   (134,1), (684,3), (1112,1)]

theorem check4 :
    checked 20 401 4 300 11 9 seeds4 = true ∧ 11 * 9 < mass seeds4 := by
  decide +kernel
#print axioms check4

def seeds5 : Samples :=
  [(744,1), (316,6), (126,10), (910,1), (253,11), (63,7), (506,5),
   (36,5), (679,1), (536,4), (109,8), (651,3), (483,6), (461,6),
   (299,2), (841,3), (361,8), (588,3), (334,3), (801,2), (809,6),
   (778,8), (904,3), (171,7), (49,4), (611,4), (619,6), (25,1)]

theorem check5 :
    checked 20 401 5 190 8 12 seeds5 = true ∧ 11 * 12 < mass seeds5 := by
  decide +kernel
#print axioms check5

def seeds6 : Samples :=
  [(20,1), (877,1), (157,1), (265,1), (776,1), (445,1), (121,1),
   (85,1), (596,1), (659,1), (389,1), (569,1), (749,1)]

theorem check6 :
    checked 20 401 6 180 5 1 seeds6 = true ∧ 11 * 1 < mass seeds6 := by
  decide +kernel
#print axioms check6

def seeds7 : Samples :=
  [(411,7), (636,16), (1011,7), (186,18), (786,23), (561,3), (336,15),
   (936,17), (486,10), (861,1), (36,18), (522,9), (169,3), (354,1),
   (690,10), (877,9), (1032,6), (672,8), (319,8), (504,10), (132,11),
   (822,11), (469,10), (282,9), (972,14), (619,4), (804,4), (432,5),
   (72,16), (769,5), (954,3), (240,3), (582,9), (222,15), (919,5),
   (54,2), (732,4), (372,16), (204,5), (540,6)]

theorem check7 :
    checked 20 401 7 150 6 32 seeds7 = true ∧ 11 * 32 < mass seeds7 := by
  decide +kernel
#print axioms check7

def seeds8 : Samples :=
  [(18,1), (418,1), (338,1), (298,1), (698,1), (178,1), (98,1),
   (58,1), (626,1), (266,1), (866,1), (506,1)]

theorem check8 :
    checked 20 401 8 120 3 1 seeds8 = true ∧ 11 * 1 < mass seeds8 := by
  decide +kernel
#print axioms check8

def seeds9 : Samples :=
  [(405,1), (765,1), (315,1), (675,1), (225,1), (585,1), (135,1),
   (495,1), (45,1), (517,1), (472,1), (697,1), (382,1), (607,1),
   (22,1)]

theorem check9 :
    checked 20 401 9 90 3 1 seeds9 = true ∧ 11 * 1 < mass seeds9 := by
  decide +kernel
#print axioms check9

/-- Any of the certified denominator and height pairs suffices.
    Repeated signed classes and non-prime moduli are allowed. -/
theorem twenty_height (p w : ℕ) (v : Fin 19 → ℕ)
    (hp : 400 < p) (hw : w.Coprime p)
    (hm : (Finset.univ.filter (fun i => p ∣ v i)).card = 8)
    (h : ((∀ u ∈ divided p v, ¬ 2 ∣ u) ∧ HeightAt p w 22 v) ∨
         ((∀ u ∈ divided p v, ¬ 3 ∣ u) ∧ HeightAt p w 16 v) ∨
         ((∀ u ∈ divided p v, ¬ 4 ∣ u) ∧ HeightAt p w 11 v) ∨
         ((∀ u ∈ divided p v, ¬ 5 ∣ u) ∧ HeightAt p w 8 v) ∨
         ((∀ u ∈ divided p v, ¬ 6 ∣ u) ∧ HeightAt p w 5 v) ∨
         ((∀ u ∈ divided p v, ¬ 7 ∣ u) ∧ HeightAt p w 6 v) ∨
         ((∀ u ∈ divided p v, ¬ 8 ∣ u) ∧ HeightAt p w 3 v) ∨
         ((∀ u ∈ divided p v, ¬ 9 ∣ u) ∧ HeightAt p w 3 v)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / 20 < rho ((v i : ℝ)*t) := by
  rcases h with h | h | h | h | h | h | h | h
  · exact packed_twenty 2 3000 22 18 seeds2 p w v (by decide) (by decide) (by decide)
      check2.1 check2.2 hp hw h.1 hm h.2
  · exact packed_twenty 3 500 16 29 seeds3 p w v (by decide) (by decide) (by decide)
      check3.1 check3.2 hp hw h.1 hm h.2
  · exact packed_twenty 4 300 11 9 seeds4 p w v (by decide) (by decide) (by decide)
      check4.1 check4.2 hp hw h.1 hm h.2
  · exact packed_twenty 5 190 8 12 seeds5 p w v (by decide) (by decide) (by decide)
      check5.1 check5.2 hp hw h.1 hm h.2
  · exact packed_twenty 6 180 5 1 seeds6 p w v (by decide) (by decide) (by decide)
      check6.1 check6.2 hp hw h.1 hm h.2
  · exact packed_twenty 7 150 6 32 seeds7 p w v (by decide) (by decide) (by decide)
      check7.1 check7.2 hp hw h.1 hm h.2
  · exact packed_twenty 8 120 3 1 seeds8 p w v (by decide) (by decide) (by decide)
      check8.1 check8.2 hp hw h.1 hm h.2
  · exact packed_twenty 9 90 3 1 seeds9 p w v (by decide) (by decide) (by decide)
      check9.1 check9.2 hp hw h.1 hm h.2

#print axioms twenty_height
end R9Corank
