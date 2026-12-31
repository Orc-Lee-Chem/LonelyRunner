import FibreGrid
noncomputable section
namespace GB18.Harmonic
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 2100000
variable {I : Type} [DecidableEq I] {U : Finset I} {p : ℕ} 


def triples (U : Finset I) (F : I → I → I → ℝ) :=
  ∑ i ∈ U, ∑ k ∈ U.erase i, ∑ l ∈ (U.erase i).erase k, F i k l

theorem triples_full (U : Finset I) (F : I → I → I → ℝ) :
    triples U F = ∑ i ∈ U, ∑ k ∈ U, ∑ l ∈ U,
      if k≠i ∧ l≠k ∧ i≠l then F i k l else 0 := by
  unfold triples
  apply sum_congr rfl
  intro i _
  have he : U.erase i = U.filter (fun k => k≠i) := by ext; simp [and_comm]
  conv_lhs =>
    arg 1
    rw [he]
  rw [sum_filter]
  apply sum_congr rfl
  intro k _
  have hh : (U.erase i).erase k = U.filter (fun l => l≠k ∧ i≠l) := by
    ext l
    simp only [mem_erase,mem_filter]
    rw [show (i≠l) ↔ l≠i from ne_comm]
    tauto
  rw [hh,sum_filter]
  split
  · apply sum_congr rfl
    intro l _
    split_ifs <;> tauto
  · symm
    apply sum_eq_zero
    intro l _
    split <;> tauto

theorem triples_cycle (U : Finset I) (F : I → I → I → ℝ) :
    triples U (fun i k l => F k l i) = triples U F := by
  rw [triples_full,triples_full,sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro i _
  split_ifs <;> tauto

theorem pairs_const (U : Finset I) (hm : 3≤U.card) (c : ℝ) :
    (∑ i ∈ U, ∑ _k ∈ U.erase i, c) = (U.card:ℝ)*(U.card-1)*c := by
  have h (i : I) (hi : i ∈ U) : (∑ _k ∈ U.erase i, c) = ((U.card:ℝ)-1)*c := by
    rw [sum_const,card_erase_of_mem hi,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_one]
  rw [sum_congr (s₂:=U) rfl h,sum_const,nsmul_eq_mul,mul_assoc]

theorem triples_const (U : Finset I) (hm : 3≤U.card) (c : ℝ) :
    triples U (fun _ _ _ => c) = (U.card:ℝ)*(U.card-1)*(U.card-2)*c := by
  rw [mul_assoc,← pairs_const U hm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro k hk
  rw [sum_const,card_erase_of_mem hk,card_erase_of_mem hi,nsmul_eq_mul,Nat.sub_sub,
    Nat.cast_sub (by omega)]
  norm_num

theorem triples_score (U : Finset I) (hm : 3≤U.card) (B : I → I → I → ℝ) :
    triples U (fun i k l => 38+23*(B i k l+B k l i+B l i k)) =
      (U.card:ℝ)*(U.card-1)*(38*(U.card-2))+69*triples U B := by
  have he : triples U (fun i k l => 38+23*(B i k l+B k l i+B l i k)) =
      triples U (fun _ _ _ => 38) + 23*(triples U B +
        triples U (fun i k l => B k l i)+triples U (fun i k l => B l i k)) := by
    simp only [triples,sum_add_distrib,← mul_sum]
  rw [he,triples_const U hm,triples_cycle U (fun i k l => B k l i),triples_cycle U B]
  ring

theorem triples_budget (U : Finset I) (hm : 3≤U.card) (B : I → I → I → ℝ)
    (hb : ∀ i ∈ U, ∀ k ∈ U.erase i, ∑ l ∈ (U.erase i).erase k, B i k l ≤ 2) :
    triples U B ≤ (U.card:ℝ)*(U.card-1)*2 := by
  rw [← pairs_const U hm]
  exact sum_le_sum (fun i hi => sum_le_sum (hb i hi))

end GB18.Harmonic
