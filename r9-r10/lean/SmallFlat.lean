import FlatExists

/-! A sharper alternative allowing a large set of zero evaluation maps. -/
noncomputable section
namespace GB18.Label
open Finset Module
open scoped Classical
set_option maxHeartbeats 850000

variable {ι : Type} [Fintype ι] {U A : Finset ι} {V : Submodule ℚ (ι → ℚ)}

theorem small_flat {k H : ℕ} (hm : U.card+k ≤ 2*H+2)
    (hu : ∀ f ∈ V, ∀ i, i ∉ U → f i = 0)
    (hd : k < finrank ℚ V) (hz : (hull U V ∅).card ≤ H) :
    ∃ A, flat U V A ∧ k ≤ A.card ∧ A.card ≤ H := by
  by_contra! h
  let F := U.powerset.filter fun A => flat U V A ∧ A.card < k
  have h₀ : (hull U V ∅).card < k := by
    by_contra! hh
    exact (h _ (hull_flat U V ∅) hh).not_ge hz
  have hn : F.Nonempty := ⟨_,mem_filter.mpr
    ⟨mem_powerset.mpr (hull_flat U V ∅).1,hull_flat U V ∅,h₀⟩⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image F card hn
  obtain ⟨ha,hk'⟩ := (mem_filter.mp hA).2
  have grow : ∀ i ∈ U, i ∉ A → H < (hull U V (insert i A)).card := by
    intro i hi hi'
    have hsub : insert i A ⊆ hull U V (insert i A) := by
      intro x hx
      exact mem_hull.mpr ⟨insert_subset hi ha.1 hx,fun _ _ hz => hz _ hx⟩
    have hl := card_le_card hsub
    rw [card_insert_of_notMem hi'] at hl
    apply h _ (hull_flat U V _)
    by_contra! hlt
    have := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (hull_flat U V _).1,hull_flat U V _,hlt⟩)
    omega
  have aux : ∀ f ∈ V, f ≠ 0 → ∃ i ∈ U, f i ≠ 0 := by
    intro f hf hne
    by_contra! he
    exact hne (funext fun i => if hi : i ∈ U then he i hi else hu _ hf i hi)
  obtain ⟨w,hw,hwz,hw'⟩ := nonzero_zeroOn (V:=V) (A:=A) (by omega)
  obtain ⟨i,hi,hwi⟩ := aux w hw hw'
  have hi' : i ∉ A := fun hm' => hwi (hwz i hm')
  obtain ⟨f,hf,hz',hf'⟩ := nonzero_zeroOn (V:=V) (A:=insert i A)
    (by rw [card_insert_of_notMem hi']; omega)
  obtain ⟨j,hj,hfj⟩ := aux f hf hf'
  have hj' : j ∉ A := fun hm' => hfj (hz' j (mem_insert_of_mem hm'))
  let X := hull U V (insert i A)
  let Y := hull U V (insert j A)
  have he : X ∩ Y ⊆ A := by
    intro l hl
    by_contra hn'
    exact hfj (exchange_zero ha (mem_inter.mp hl).1 (mem_inter.mp hl).2 hn' hf hz')
  have hx : H < X.card := grow i hi hi'
  have hy : H < Y.card := grow j hj hj'
  have hu' : X ∪ Y ⊆ U := union_subset (hull_flat U V _).1 (hull_flat U V _).1
  have := card_union_add_card_inter X Y
  have := card_le_card he
  have := card_le_card hu'
  omega

end GB18.Label

