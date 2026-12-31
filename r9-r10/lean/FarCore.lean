import FarUpper
import UniformCore

/-! Twenty runners with complete pairwise separation, no rank assumption. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Band PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000

variable {p : ℕ} {v : Fin 19 → ℕ}

theorem twenty_far_shift (hp : p.Prime)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (h : far p v (units (N:=20) p v)) (s : ℝ) :
    ∃ j < p, hits (units (N:=20) p v) (grid 20 p v s) j = 0 := by
  let S := units (N:=20) p v
  have hc : S.card = 11 := units_card (N:=20) (by decide) hm
  obtain ⟨i,hi,k,hk,hik⟩ := one_lt_card.mp (show 1<S.card by omega)
  have hp' : 160000 ≤ p := square_pack hp.pos (h i hi k hk hik)
  have h₁ := grid_first (N:=20) (by decide) hp (v:=v) s S (fun _ hi => (mem_filter.mp hi).2)
  rw [hc] at h₁
  have h₂ := far_pair_lower hp.pos h hc s
  have h₃ := far_triple_upper hp.pos h hc s
  by_contra! hh
  have h₄ := eleven_lower S _ (grid_sub 20 p v s) (fun j hj => Nat.one_le_iff_ne_zero.mpr (hh j hj))
  change 160000*mixedTriples S S (grid 20 p v s) ≤
    1404700*p+320000*pairs S (grid 20 p v s) at h₃
  change 2090*p ≤ 2000*pairs S (grid 20 p v s) at h₂
  linarith only [hp',h₁,h₂,h₃,h₄]

theorem twenty_far_core (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (h : far p v (units (N:=20) p v)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(20:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  obtain ⟨s,hz⟩ := safe_phase_for_block 20 p (by decide) v hv hm
  obtain ⟨j,hj,hz'⟩ := twenty_far_shift hp hm h s
  change lonely 20 v
  by_contra hf
  have hh := shift_cover hp.pos hz (A:=units (N:=20) p v) (B:=∅) (by simp) hf j hj
  rw [hz'] at hh
  simp [hits] at hh

end GB18.Multi

