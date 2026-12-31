import PairCut
import AnyCut

namespace GB18.Modular
open Finset Module GB18.Mesh GB18.Multi GB18.Assembly
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

variable {p : ℕ} [Fact p.Prime] {r : V p} {v : I → ℕ} {e : I → J}

theorem any_numbering_rank_nine (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hin : Set.InjOn e ↑(units (N:=20) p v))
    (hr : ∀ i ∈ units (N:=20) p v, r (e i) = (v i : ZMod p))
    (hd : finrank (ZMod p) (pairSpace r) ≤ 9) :
    lonely 20 v := by
  obtain ⟨A,B,hU,hD,ha,hb,h⟩ := pair_cut hp hm hin hr hd
  exact any_cut hp hv hm hU hD ha hb h

theorem sorted_pairs_nine (hp : p.Prime) (h : Function.Injective v)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hd : finrank (ZMod p) (pairSpace (sorted h hm)) ≤ 9) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(20:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  obtain ⟨e,hin,hr⟩ := numbering h hm
  exact any_numbering_rank_nine hp hv hm hin hr hd

theorem sorted_rank_nine (hp : p.Prime) (h : Function.Injective v)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hd : finrank (ZMod p) (shortSpace (sorted h hm)) ≤ 9) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(20:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) :=
  sorted_pairs_nine hp h hv hm ((Submodule.finrank_mono (pair_le_short _)).trans hd)

#check any_numbering_rank_nine
#print axioms any_numbering_rank_nine
#check sorted_pairs_nine
#print axioms sorted_pairs_nine
#check sorted_rank_nine
#print axioms sorted_rank_nine
end
end GB18.Modular
