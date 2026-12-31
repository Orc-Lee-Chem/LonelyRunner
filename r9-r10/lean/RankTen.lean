import PairRank

namespace GB18.Modular
open Finset Module GB18.Mesh GB18.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime] {r : V p} {v : I → ℕ} {e : I → J}

def allRows (r : V p) : Submodule (ZMod p) (V p) where
  carrier := {y | ∑ i, y i * r i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∑ i, x i * r i = 0 at hx
    change ∑ i, y i * r i = 0 at hy
    simp [add_mul,sum_add_distrib,hx,hy]
  smul_mem' := by
    intro c x hx
    change ∑ i, x i * r i = 0 at hx
    simp [mul_assoc,← mul_sum,hx]

theorem short_le_rows (r : V p) : shortSpace r ≤ allRows r := by
  apply Submodule.span_le.mpr
  rintro x ⟨a,_,_,he,hx⟩
  change ∑ i, x i * r i = 0
  simp only [hx,he]

theorem rows_upper {j : J} (h : r j ≠ 0) : finrank (ZMod p) (allRows r) ≤ 10 := by
  have hw : allRows r ≠ ⊤ := by
    intro ht
    have hm : axis p j ∈ allRows r := by rw [ht]; exact Submodule.mem_top
    change ∑ i, axis p j i * r i = 0 at hm
    apply h
    simpa [axis,Pi.single_apply,ite_mul] using hm
  have hb := Submodule.finrank_lt hw
  rw [show finrank (ZMod p) (V p) = 11 by simp [V,J]] at hb
  exact Nat.le_of_lt_succ hb

theorem failure_forces_pairs (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hin : Set.InjOn e ↑(units (N:=20) p v))
    (hr : ∀ i ∈ units (N:=20) p v, r (e i) = (v i : ZMod p))
    (hl : ¬ lonely 20 v) :
    finrank (ZMod p) (pairSpace r) = 10 ∧
      pairSpace r = shortSpace r ∧ shortSpace r = allRows r := by
  have hL : 10 ≤ finrank (ZMod p) (pairSpace r) := by
    by_contra! h
    exact hl (any_numbering_rank_nine hp hv hm hin hr (by omega))
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (units (N:=20) p v).card by
    rw [units_card (N:=20) (by decide) hm]; decide)
  have hn : r (e i) ≠ 0 := by
    rw [hr i hi, Ne, ZMod.natCast_eq_zero_iff]
    exact (mem_filter.mp hi).2
  have hu := rows_upper hn
  have h1 := Submodule.finrank_mono (pair_le_short r)
  have h2 := Submodule.finrank_mono (short_le_rows r)
  exact ⟨by omega, Submodule.eq_of_le_of_finrank_le (pair_le_short r) (by omega),
    Submodule.eq_of_le_of_finrank_le (short_le_rows r) (by omega)⟩

#check allRows
#print axioms allRows
#check short_le_rows
#print axioms short_le_rows
#check rows_upper
#print axioms rows_upper
#check failure_forces_pairs
#print axioms failure_forces_pairs
end
end GB18.Modular
