import PhaseCover
import Mathlib.Data.Nat.Prime.Infinite

open Finset PrimeBlockTools
open scoped Classical
noncomputable section
namespace GB18.Phase

theorem many_safe {p : ℕ} {v : Fin 19 → ℕ}
    (hv : ∀ i, 0 < v i) (hm : (univ.filter (fun i => p ∣ v i)).card = 8) (M : ℕ) :
    ∃ Q : ℕ, ∃ S : Finset ℕ, Q.Prime ∧ 1000000 ≤ Q ∧ M < Q ∧ S ⊆ range Q ∧
       234*Q ≤ 1000*S.card ∧ ∀ α ∈ S, safePhase 20 p v ((α:ℝ) / Q) := by
  let D := divided p v
  have hn : D.Nonempty := (card_pos.mp (show 0 < (univ.filter (fun i => p ∣ v i)).card by
    rw [hm]; decide)).image _
  have hc : D.card ≤ 8 := card_image_le.trans hm.le
  obtain ⟨Q,hmin,hQ⟩ := Nat.exists_infinite_primes (1000000 + M + D.max' hn)
  have hd : ∀ a ∈ D, a.Coprime Q := by
    intro a ha
    have hlt : a < Q := by have := le_max' D a ha; omega
    have hp : 0 < a := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact Nat.pos_of_mul_pos_left (show 0 < p * (v i / p) by
        rw [Nat.mul_div_cancel' (mem_filter.mp hi).2]; exact hv i)
    exact (hQ.coprime_iff_not_dvd.mpr (fun h => hlt.not_ge (Nat.le_of_dvd hp h))).symm
  let F := D.biUnion (fun a => bad a Q)
  have hw : 200*F.card ≤ 153*Q+3000 := upper_block hQ.pos hn hc hd
  have h0 : 0 ∈ F := by
    obtain ⟨a,ha⟩ := hn
    refine mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_range.mpr hQ.pos, (0:ℤ), ?_⟩⟩
    norm_num
  refine ⟨Q, range Q \ F, hQ, by omega, by omega, sdiff_subset, ?_, ?_⟩
  · have hh := le_card_sdiff F (range Q)
    rw [card_range] at hh
    omega
  intro α hα
  obtain ⟨hr,hout⟩ := mem_sdiff.mp hα
  have hα' : 0 < α := Nat.pos_of_ne_zero (fun h => hout (h ▸ h0))
  refine ⟨div_pos (by exact_mod_cast hα') (by exact_mod_cast hQ.pos),?_⟩
  intro d hmem k
  by_contra! hab
  apply hout
  refine mem_biUnion.mpr ⟨d,hmem,mem_filter.mpr ⟨hr,k,?_⟩⟩
  simpa using hab

#check many_safe
#print axioms many_safe
end GB18.Phase
