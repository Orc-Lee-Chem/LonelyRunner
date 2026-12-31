import R9Odd

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

def squareChecked (N P d D H K T : ℕ) (L : Samples) : Bool :=
  (List.range H).all fun i =>
    (List.range d).all fun e => decide (charge (hit N P d D (i+1) e) L ≤ K + T*(i+1)^2)

/-- A quadratic budget can accommodate a few large coordinates in a normalized
cofactor vector. We charge each speed separately. -/
theorem square_unit {ι : Type} [Fintype ι] (N P H m d D K T S : ℕ) (L : Samples)
    (p w : ℕ) (v : ι → ℕ) (c : ℕ → ℕ) (q : ℕ → ℤ)
    (hP : 0 < P) (hd : 0 < d) (hD : 0 < D) (hN : d < N)
    (hcheck : squareChecked N P d D H K T L = true)
    (hcost : m*K + T*S < mass L) (hH : S < (H+1)^2)
    (hp : P ≤ p) (hw : w.Coprime p)
    (hu : ∀ u ∈ divided p v, ¬ d ∣ u)
    (hm : (remaining p v).card ≤ m)
    (hf : ∀ b ∈ remaining p v, Fold p w b (c b) (q b))
    (hc : ∀ b ∈ remaining p v, 0 < c b)
    (hsum : ∑ b ∈ remaining p v, (c b)^2 ≤ S) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  let e (b : ℕ) := (q b % (d : ℤ)).toNat
  let f (b : ℕ) := hit N P d D (c b) (e b)
  have he (b : ℕ) : e b < d := by
    have hh := Int.emod_lt_of_pos (q b) (show (0 : ℤ) < d by omega)
    unfold e
    omega
  have hb : ∀ b ∈ remaining p v, charge (f b) L ≤ K + T*(c b)^2 := by
    intro b hb'
    have h₀ := hc b hb'
    have h₁ : (c b)^2 < (H+1)^2 :=
      (Finset.single_le_sum (f := fun i => (c i)^2) (fun _ _ => Nat.zero_le _) hb').trans_lt
        (hsum.trans_lt hH)
    have h₂ : c b ≤ H := by nlinarith
    unfold squareChecked at hcheck
    rw [List.all_eq_true] at hcheck
    have h₃ := hcheck (c b-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel h₀,List.all_eq_true] at h₃
    exact of_decide_eq_true (h₃ (e b) (List.mem_range.mpr (he b)))
  have ha : ∃ a ∈ L, ∀ b ∈ remaining p v, f b a.1 ≠ true := by
    by_contra! h
    have hh := (cover_charge (remaining p v) f L h).trans (Finset.sum_le_sum hb)
    rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum] at hh
    exact hcost.not_ge (hh.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hm)
      (Nat.mul_le_mul_left _ hsum)))
  obtain ⟨a,_,ha'⟩ := ha
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hN' : (d : ℝ) < N := by exact_mod_cast hN
  have hs : safePhase N p v (1 / (d : ℝ)) := by
    refine ⟨div_pos one_pos hd',?_⟩
    intro u hu' n
    have h := rational_gap u d 1 hd (by simpa using hu u hu') n
    rw [Nat.cast_one] at h
    exact (one_div_lt_one_div_of_lt hd' hN').trans_le h
  apply target_transfer N p w v c q _ ((a.1 : ℝ) / ((d*D : ℕ) : ℝ))
    (hP.trans_le hp) hw hs hf
  intro b hb'
  exact clear_sample N P d D p (c b) a.1 (q b) (hd.trans hN) hP hd hD hp (ha' b hb')

set_option maxHeartbeats 0
set_option maxRecDepth 8192
def squareSeeds : Samples :=
  [(67,349), (1542,5079), (58,245), (832,2897), (1374,227), (140,5227),
   (420,2135), (173,1480), (1221,714), (378,1734), (460,717), (1300,3281),
   (300,2792), (574,2099), (1145,2251), (1188,183), (1024,394), (1186,886),
   (640,5148), (960,2331), (399,3657), (1044,6274), (556,169), (715,371),
   (884,6518), (164,2500), (1436,3159), (603,1011), (518,90), (997,3759),
   (916,4320), (844,1993), (756,4179), (707,1264), (228,1545), (1334,9709),
   (1099,1560), (934,856), (1486,2330), (1244,21), (1399,3617), (1556,1600),
   (1372,3848), (501,2035), (509,3176), (666,1059), (975,3509), (1124,3850),
   (114,2248), (356,5816), (200,1882), (44,940)]

theorem checkSquare :
    squareChecked 20 401 2 1600 38 8990 20 squareSeeds = true ∧
      11 * 8990 + 20 * 1507 < mass squareSeeds := by
  decide +kernel

theorem twenty_square (p w : ℕ) (v : Fin 19 → ℕ) (c : ℕ → ℕ) (q : ℕ → ℤ)
    (hp : 400 < p) (hw : w.Coprime p)
    (hu : ∀ u ∈ divided p v, ¬ 2 ∣ u)
    (hm : (Finset.univ.filter (fun i => p ∣ v i)).card = 8)
    (hf : ∀ b ∈ remaining p v, Fold p w b (c b) (q b))
    (hc : ∀ b ∈ remaining p v, 0 < c b)
    (hsum : ∑ b ∈ remaining p v, (c b)^2 ≤ 1507) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / 20 < rho ((v i : ℝ)*t) := by
  have h := square_unit 20 401 38 11 2 1600 8990 20 1507 squareSeeds p w v c q
    (by decide) (by decide) (by decide) (by decide) checkSquare.1 checkSquare.2 (by decide)
    hp hw hu (remaining_bound 20 p v hm) hf hc hsum
  norm_num at h
  exact h

#print axioms square_unit
#print axioms checkSquare
#print axioms twenty_square
end R9Corank
