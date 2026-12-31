import TraceIsolated
namespace GB18.ForestFlat
open Finset Module GB18.Mesh GB18.Multi GB18.Blend GB18.Label GB18.ForestField
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
variable {N M p : ℕ} [Fact p.Prime] {U A S : Finset I} {v : I → ℕ}
variable {e : I → J} {r : J → ZMod p}


theorem even_isolated {u : Fin (22-1) → ℕ}
    (hp : p.Prime) (hp' : 440 ≤ p) (hv : ∀ i, 0 < u i) (h : Function.Injective u)
    (hm : (univ.filter (fun i => p ∣ u i)).card = 8)
    (hd : finrank (ZMod p) (shortSpace 440 (sorted (N:=22) (by decide) h hm)) ≤ 10)
    (hl : ¬ lonely 22 u) : ∃ i ∈ units (N:=22) p u, isolated 22 p u i := by
  let U := units (N:=22) p u
  obtain ⟨B,hB,hB',hcard,hb⟩ := even_reduction hp hp' hv h hm hd hl
  obtain ⟨i,hi⟩ := hB'
  refine ⟨i,hB hi,?_⟩
  by_contra hf
  unfold isolated sparseAway away avoids at hf
  push Not at hf
  obtain ⟨T,ht,ht',b,hb₀,hb',c,hc,he⟩ := hf
  have hn : ¬ T ⊆ U \ B := fun h => hb i hi T h ht' b hb₀ hb' c hc he
  change ¬∀ j ∈ T, j ∈ U \ B at hn
  push Not at hn
  obtain ⟨j,hj,hj'⟩ := hn
  have hjB : j ∈ B := by
    by_contra h
    exact hj' (mem_sdiff.mpr ⟨(mem_erase.mp (ht hj)).2,h⟩)
  have hji := (mem_erase.mp (ht hj)).1
  have hsub : ({i,j} : Finset (Fin (22-1))) ⊆ B := insert_subset hi (singleton_subset_iff.mpr hjB)
  have htwo : ({i,j} : Finset (Fin (22-1))).card=2 := by simp [hji.symm]
  have hB₂ : B.card=2 := by
    have := card_le_card hsub
    norm_num at hcard
    omega
  have hB₀ := eq_of_subset_of_card_le hsub (by omega)
  have hs : B ⊆ insert i T := by
    rw [← hB₀]
    exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hj))
  let d := fun j => if j=i then b else c j
  have hS : insert i T ⊆ U := insert_subset (hB hi) (ht.trans (erase_subset _ _))
  have hi' : i ∉ T := fun h => (mem_erase.mp (ht h)).1 rfl
  have hD : ∀ j ∈ insert i T, |d j| < (440:ℤ) := by
    intro l hl
    rcases mem_insert.mp hl with rfl|hl
    · simpa [d] using hb'
    simpa [d,(mem_erase.mp (ht hl)).1] using hc l hl
  have hE : (p:ℤ) ∣ ∑ j ∈ insert i T, d j*u j := by
    rw [sum_insert hi',show d i=b by simp [d],sum_congr (s₂:=T)
       (g:=fun j => c j*(u j:ℤ)) rfl (fun j hj => by simp [d,(mem_erase.mp (ht hj)).1])]
    exact he
  have hu : U.card=13 := units_card (N:=22) (by decide) hm
  obtain ⟨A,hA,hSA,hs',d',hd',he',hn'⟩ :=
    pad_three (M:=440) hS (by omega) ((card_insert_le ..).trans (by omega)) (by decide)
      hD hE (mem_insert_self i T) (by simpa [d] using hb₀)
  obtain ⟨g,hin,hr⟩ := numbering (N:=22) (by decide) h hm
  have h₀ : finrank (ZMod p) (shortSpace 440 (sorted (N:=22) (by decide) h hm))+3 ≤ 13 :=
    by omega
  obtain ⟨C,hC,hC',hc',hdis,hcaway⟩ :=
    rank_split (N:=22) (by decide) (by decide) hp hp' hv hm hin hr
      (Fintype.card_fin _) h₀ hl hA hs' hd' he' (hSA (mem_insert_self _ _)) hn'
  have hbc := Disjoint.mono_left (hs.trans hSA) hdis
  have := card_pos.mpr hC'
  norm_num at hc'
  exact hl (disjoint_blocks (N:=22) (by decide) (by decide) hp hp' hv hm
    hB hC hbc hb hcaway (by omega) (by omega))

end
end GB18.ForestFlat
