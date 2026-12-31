import SparseRankCore
import ProductCore

/-! Twenty runners. Only the relations on at most three indices are used. -/
noncomputable section
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools Module
open scoped Classical
set_option maxHeartbeats 850000

theorem six_quadratic {a : ℕ} (ha : a ≤ 6) : ∃ f, approx a 2 (1/2) f := by
  let P : Polynomial ℝ := (Polynomial.X-3)*(Polynomial.X-4)*Polynomial.C (1/12)
  have hd : P.natDegree ≤ 2 := by
    unfold P
    apply le_trans Polynomial.natDegree_mul_le
    rw [Polynomial.natDegree_C,add_zero]
    apply le_trans Polynomial.natDegree_mul_le
    have hg (x : ℕ) : (Polynomial.X-(x:Polynomial ℝ)).natDegree ≤ 1 := by
      apply le_trans (Polynomial.natDegree_sub_le ..)
      simp
    simpa using Nat.add_le_add (hg 3) (hg 4)
  refine ⟨fun x => P.eval x,?_,?_,fun m hm => diff_zero P m (hd.trans_lt hm)⟩
  · norm_num [P]
  · intro k hk hk'
    have h : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [P]

variable {p : ℕ} {v : Fin 19 → ℕ} {A B E : Finset (Fin 19)}

theorem twenty_three_cut (hp : p.Prime) (hp' : 400 ≤ p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hs : A ∪ B = units (N:=20) p v) (hd : Disjoint A B)
    (ha : 2 ≤ A.card) (hb : A.card ≤ 6)
    (ht : ∀ i ∈ B, sparseAway p 400 400 2 v A (v i)) :
    lonely 20 v := by
  have h : ArcMesh 400 40 20 := by
    refine ⟨by decide,by decide,by decide,?_⟩
    norm_num
  have hc : A.card+B.card=11 := (unit_cut_totals (N:=20) (by decide) hp hm hs hd 0).1
  by_contra hl
  have ho {f : ℕ → ℝ} {ε : ℝ} (hf : approx A.card 2 ε f) (he : 0 ≤ ε) :
      ((400:ℝ)-A.card*40)*(400-B.card*41) ≤ A.card*400+ε*A.card*40*B.card*41 := by
    have hg := sparse_mask_obstruction (N:=20) (E:=∅) (by decide) hp hv hm (by simpa using hs)
      h h hp' hp' ht hf he (by omega) hl
    norm_num at hg
    exact hg
  by_cases he : A.card ≤ 3
  · obtain ⟨f,hf⟩ := cheb_approx (n:=1) ha he
    have hh := ho hf (by norm_num)
    have hu : A.card=2 ∨ A.card=3 := by omega
    rcases hu with hu|hu <;> rw [hu,show B.card=11-A.card by omega,hu] at hh <;> norm_num at hh
  · obtain ⟨f,hf⟩ := six_quadratic hb
    have hh := ho hf (by norm_num)
    have hu : A.card=4 ∨ A.card=5 ∨ A.card=6 := by omega
    rcases hu with hu|hu|hu <;> rw [hu,show B.card=11-A.card by omega,hu] at hh <;> norm_num at hh

theorem twenty_pair_cut (hp : p.Prime) (hp' : 400 ≤ p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hs : A ∪ B ∪ E = units (N:=20) p v)
    (ha : A.card = 2) (hb : 7 ≤ B.card) (hc : B.card + E.card = 9)
    (ht : ∀ i ∈ B, away p 400 400 v A (v i)) :
    lonely 20 v := by
  have h : ArcMesh 400 40 20 := by
    refine ⟨by decide,by decide,by decide,?_⟩
    norm_num
  by_contra hl
  have hg := obstruction (N:=20) (by decide) hp hv hm hs h h hp' hp' ht (by omega) hl
  rw [ha] at hg
  push_cast at hg
  have he : (B.card:ℝ)+E.card = 9 := by exact_mod_cast hc
  have hu : (7:ℝ) ≤ B.card := by exact_mod_cast hb
  linarith

end GB18.Multi

