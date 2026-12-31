import R9Twenty

/- Generated from weighted-larger.jsonl by make_odd.py.
   The kernel rechecks all masses and residue labels. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def oddSeeds701 : Samples :=
  [(80,121), (2918,68), (1466,45), (2836,4), (162,31), (1415,22), (1583,10),
   (2733,2), (1683,15), (2627,102), (240,36), (2759,115), (2439,65), (1780,14),
   (658,28), (1123,9), (555,57), (857,77), (429,112), (1817,24), (1176,51),
   (1182,20), (739,30), (951,1), (1238,6), (625,62), (830,39), (2064,5),
   (1025,32), (1978,31), (720,2), (2169,2), (1142,32), (1337,25), (521,30),
   (595,2), (2200,74), (800,60), (2190,23), (402,2), (2598,28), (2093,3),
   (498,2), (1688,30), (1312,15), (2105,58), (2694,43), (305,38), (1535,75),
   (1944,10), (377,15), (2330,74), (1170,14), (1463,37), (1055,88), (670,46),
   (2038,18)]

theorem checkOdd701 :
    checked 20 701 2 3000 31 189 oddSeeds701 = true ∧ 11 * 189 < mass oddSeeds701 := by
  decide +kernel
#print axioms checkOdd701

def oddSeeds1601 : Samples :=
  [(62,14), (2937,7), (1473,9), (2791,1), (199,10), (2799,3), (1599,5),
   (1360,1), (354,5), (2646,3), (2732,4), (268,2), (856,13), (427,16),
   (497,12), (1331,6), (2746,7), (2437,2), (2278,2), (2110,4), (1140,1),
   (1625,6), (1629,1), (332,3), (563,6), (721,6), (890,6), (1860,2),
   (1261,1), (2528,5), (1262,6), (2212,4), (625,1), (2375,2), (1588,4),
   (480,1), (1186,2), (2294,1), (241,1), (1232,6), (777,8), (1085,3),
   (1222,1), (2761,2), (2381,1), (2222,1), (1915,10), (1777,8), (2686,4),
   (1194,3), (1047,3), (1347,11), (302,4), (452,3), (2694,4), (2544,1),
   (983,10), (1125,19), (140,3), (1605,2), (2041,5), (1755,1), (2188,3),
   (1177,7), (1022,6), (1312,1), (152,1), (2860,6), (1395,2), (800,4),
   (1835,9), (2412,4), (1822,1), (1688,3), (2552,1)]

theorem checkOdd1601 :
    checked 20 1601 2 3000 41 31 oddSeeds1601 = true ∧ 11 * 31 < mass oddSeeds1601 := by
  decide +kernel
#print axioms checkOdd1601

def oddSeeds3203 : Samples :=
  [(44,7), (2950,11), (2851,5), (1392,1), (1608,8), (2051,3), (269,6),
   (2731,1), (264,2), (1366,1), (2799,4), (333,4), (199,3), (893,1),
   (133,2), (833,4), (1334,1), (2742,3), (375,21), (1628,1), (253,4),
   (1687,5), (856,9), (487,2), (1221,4), (427,10), (551,6), (309,3),
   (2640,1), (2520,5), (723,7), (2166,3), (834,1), (1086,1), (363,1),
   (486,1), (1738,1), (1261,6), (778,4), (2695,9), (301,4), (473,5),
   (1178,6), (706,3), (826,1), (1059,3), (1651,1), (2527,2), (2413,4),
   (1236,2), (2294,5), (1941,8), (1389,4), (2423,2), (2192,5), (808,1),
   (1553,3), (1333,6), (1667,1), (1784,8), (1216,1), (1013,1), (334,6),
   (2608,2), (911,4), (2604,1), (448,6), (2262,1), (1924,1), (2486,4),
   (1987,7), (1640,1), (511,2), (1076,5), (1523,5), (1298,1), (1412,1),
   (2541,1), (2889,1), (176,2)]

theorem checkOdd3203 :
    checked 20 3203 2 3000 53 27 oddSeeds3203 = true ∧ 11 * 27 < mass oddSeeds3203 := by
  decide +kernel
#print axioms checkOdd3203

def oddSeeds10007 : Samples :=
  [(44,4), (2954,5), (147,1), (144,2), (2855,4), (973,2), (2799,6),
   (2047,1), (253,1), (2083,3), (917,2), (2753,1), (2284,1), (2696,3),
   (937,1), (237,3), (2647,1), (2062,1), (2763,2), (811,3), (2597,1),
   (176,5), (2489,3), (562,4), (2043,3), (1356,3), (456,2), (511,5),
   (1078,1), (2543,1), (1333,6), (1667,11), (1111,1), (889,1), (1222,2),
   (1833,2), (1167,1), (2390,8), (1059,1), (438,1), (649,1), (2294,1),
   (2187,3), (2562,1), (2351,3), (705,6), (1360,1), (167,1), (856,7),
   (427,6), (1176,1), (965,1), (1388,6), (374,14), (482,1), (1765,1),
   (2092,2), (269,2), (1263,6), (2101,1), (2311,1), (1791,3), (1784,2),
   (2211,2), (1579,4), (2158,3), (1737,6), (895,1), (689,2), (1522,4),
   (1421,1), (1651,1), (1348,3), (2483,5), (621,3), (2276,1), (1966,2),
   (101,2), (2899,3), (1399,2), (358,3), (882,2), (879,1), (1703,1),
   (1185,1), (1297,1), (1087,6), (983,1), (1913,2), (2017,2)]

theorem checkOdd10007 :
    checked 20 10007 2 3000 58 22 oddSeeds10007 = true ∧ 11 * 22 < mass oddSeeds10007 := by
  decide +kernel
#print axioms checkOdd10007

/-- Any of the certified modulus and height pairs suffices.
    Repeated signed classes and non-prime moduli are allowed. -/
theorem twenty_odd (p w : ℕ) (v : Fin 19 → ℕ)
    (hw : w.Coprime p) (hu : ∀ u ∈ divided p v, ¬ 2 ∣ u)
    (hm : (Finset.univ.filter (fun i => p ∣ v i)).card = 8)
    (h : (701 ≤ p ∧ HeightAt p w 31 v) ∨
         (1601 ≤ p ∧ HeightAt p w 41 v) ∨
         (3203 ≤ p ∧ HeightAt p w 53 v) ∨
         (10007 ≤ p ∧ HeightAt p w 58 v)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / 20 < rho ((v i : ℝ)*t) := by
  rcases h with h | h | h | h
  · obtain ⟨c,q,hf,hc⟩ := height_lift p w 31 v h.2
    have hh := weighted_unit 20 701 31 11 2 3000 189 oddSeeds701 p w v c q
      (by decide) (by decide) (by decide) (by decide) checkOdd701.1 checkOdd701.2 h.1 hw hu
      (remaining_bound 20 p v hm) hf hc
    norm_num at hh
    exact hh
  · obtain ⟨c,q,hf,hc⟩ := height_lift p w 41 v h.2
    have hh := weighted_unit 20 1601 41 11 2 3000 31 oddSeeds1601 p w v c q
      (by decide) (by decide) (by decide) (by decide) checkOdd1601.1 checkOdd1601.2 h.1 hw hu
      (remaining_bound 20 p v hm) hf hc
    norm_num at hh
    exact hh
  · obtain ⟨c,q,hf,hc⟩ := height_lift p w 53 v h.2
    have hh := weighted_unit 20 3203 53 11 2 3000 27 oddSeeds3203 p w v c q
      (by decide) (by decide) (by decide) (by decide) checkOdd3203.1 checkOdd3203.2 h.1 hw hu
      (remaining_bound 20 p v hm) hf hc
    norm_num at hh
    exact hh
  · obtain ⟨c,q,hf,hc⟩ := height_lift p w 58 v h.2
    have hh := weighted_unit 20 10007 58 11 2 3000 22 oddSeeds10007 p w v c q
      (by decide) (by decide) (by decide) (by decide) checkOdd10007.1 checkOdd10007.2 h.1 hw hu
      (remaining_bound 20 p v hm) hf hc
    norm_num at hh
    exact hh

#print axioms twenty_odd
end R9Corank
