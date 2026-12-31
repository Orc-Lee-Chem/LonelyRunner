import CellCost

noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Drift
set_option maxHeartbeats 2000000

abbrev Cells := List (ℕ × ℕ)

/-- (h,a) ends a segment at h/M. A pivot outside A charges the
entire segment to the exceptional set. -/
def checkCells (A : List ℕ) (M R : ℕ) : ℕ → Cells → Bool
  | l, [] => decide (l = M)
  | l, (h,a)::xs =>
    decide (l < h ∧ h-l < M) &&
    (if a ∈ A then A.all (pass M R l h a) else true) &&
    checkCells A M R h xs

def loss (A : List ℕ) : ℕ → Cells → ℕ
  | _, [] => 0
  | l, (h,a)::xs => (if a ∈ A then 0 else h-l) + loss A h xs

theorem plan_cost {M D Q R : ℕ} {A : List ℕ} (hm : 0 < M) (hr : R ≤ M)
    (hd : 0 < D) (hq : 0 < Q) (hcop : D.Coprime Q)
    (xs : Cells) (l : ℕ) (hcheck : checkCells A M R l xs = true) :
    ∃ F : Finset ℕ, (F.card:ℝ)*M ≤ (Q:ℝ)*(loss A l xs)+(xs.length:ℝ)*M ∧
      ∀ α ∈ range Q, α ∉ F → (l:ℝ) ≤ M*Int.fract (D*((α:ℝ)/Q)) →
        Vacant A (R/(M:ℝ)/2) (D*((α:ℝ)/Q)) := by
  have hM : (0:ℝ) < M := by exact_mod_cast hm
  induction xs generalizing l with
  | nil =>
    simp only [checkCells,decide_eq_true_eq] at hcheck
    refine ⟨∅,by simp [loss],?_⟩
    intro α _ _ hl
    subst l
    have h := mul_lt_mul_of_pos_left (Int.fract_lt_one ((D:ℝ)*(α/Q))) hM
    linarith only [hl,h]
  | cons cell xs ih =>
    obtain ⟨h,a⟩ := cell
    simp only [checkCells,Bool.and_eq_true,decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨hl,hh⟩,hp⟩,ht⟩ := hcheck
    obtain ⟨F,hF,hgood⟩ := ih h ht
    by_cases ha : a ∈ A
    · simp only [ha,ite_true] at hp
      refine ⟨F,?_,?_⟩
      · simp only [loss,ha,ite_true,zero_add,List.length_cons,Nat.cast_add,Nat.cast_one]
        linarith only [hM,hF]
      intro α hα hout he
      rcases le_total (M*Int.fract (D*((α:ℝ)/Q))) h with hle|hle
      · exact pass_vacant hm hr he hle hp
      · exact hgood _ hα hout hle
    obtain ⟨E,hE,hmem⟩ := miss_block hm hd hq hcop hl hh
    refine ⟨F ∪ E,?_,?_⟩
    · simp only [loss,ite_eq_right ha,List.length_cons,Nat.cast_add,Nat.cast_one]
      have hu : ((F ∪ E).card:ℝ) ≤ F.card + E.card := by exact_mod_cast card_union_le F E
      linarith only [hF,hE,mul_le_mul_of_nonneg_right hu hM.le]
    intro α hα hout he
    obtain ⟨hf,he'⟩ := not_or.mp (mt mem_union.mpr hout)
    exact hgood _ hα hf (le_of_not_ge (fun hv => he' (hmem _ hα he hv)))

#check plan_cost
#print axioms plan_cost

end GB18.Drift
