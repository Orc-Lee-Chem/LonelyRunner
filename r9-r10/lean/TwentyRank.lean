import TwentyTriples
import TwoPins
import SmallFlat

/-! Twenty runners. The threshold is corank three for all rows of support ≤ 3,
without any cut or pairwise assumption. -/
noncomputable section
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools Module
open scoped Classical
set_option maxHeartbeats 850000

variable {p : ℕ} {v : Fin 19 → ℕ}

theorem twenty_three_rank (hp : p.Prime) (hp' : 400 ≤ p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hd : 3 ≤ sparseCorank (N:=20) p 400 3 v) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(20:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  let U := units (N:=20) p v
  let V := sparseLabels p 400 3 v U
  let Z := hull U V ∅
  have hc : U.card = 11 := units_card (N:=20) (by decide) hm
  have hdim : 2 < finrank ℚ V := hd
  change lonely 20 v
  by_cases hz : Z.card ≤ 6
  · obtain ⟨A,hf,ha,hb⟩ := small_flat (k:=2) (U:=U) (V:=V) (H:=6)
      (by omega) (fun _ hf => hf.1) hdim hz
    exact twenty_three_cut hp hp' hv hm (union_sdiff_of_subset hf.1)
      (disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx)) ha hb
      (sparse_flat_away (d:=2) hf)
  · have hu : ∀ i ∈ U, (v i).Coprime p := by
      exact fun _ hi => (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2).symm
    obtain ⟨A,ha,hc',hd',hf⟩ := pins_away (d:=2) hp' hu hdim.le
    change Disjoint A Z at hd'
    have hsub : A ∪ Z ⊆ U := union_subset ha (hull_flat U V ∅).1
    let E := U \ (A ∪ Z)
    have he : Z.card + E.card = 9 := by
      have h := card_le_card hsub
      rw [card_union_of_disjoint hd'] at h
      unfold E
      rw [card_sdiff_of_subset hsub,card_union_of_disjoint hd']
      omega
    exact twenty_pair_cut hp hp' hv hm (union_sdiff_of_subset hsub) hc' (by omega) he hf

end GB18.Multi

