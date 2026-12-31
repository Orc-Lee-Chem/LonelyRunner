import KernCount
import KernAlgebra
import SixGrid
noncomputable section
namespace GB18.Wide
open GB18.Incidence Finset GB18.Mesh GB18.Multi GB18.Harmonic
open scoped Classical
set_option maxHeartbeats 2200000
variable {I : Type} [DecidableEq I] {U : Finset I} {N p : ℕ} {v : I → ℕ}


theorem wide_escape (hN : 20≤N) (hm : 3≤U.card) (hs : 5*U.card≤3*N)
    (hp : p.Prime) (hu : ∀i ∈ U, ¬p ∣ v i)
    (hf : ∀ i ∈ U, ∀ k ∈ U.erase i, free2 p (20*N) (v i) (v k))
    (hq : 5*blocked N p v U≤2*(U.card:ℝ)^2) (s : ℝ) :
    ∃ j ∈ range p, ∀ i ∈ U, j ∉ arc N p s (v i) := by
  let E := fun i => arc N p s (v i)
  by_contra! hc
  have hsub : ∀ i ∈ U, E i ⊆ range p := fun _ _ => filter_subset _ _
  have h := ordered_moment hsub hc
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<U.card by omega)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0<(U.erase i).card by rw [card_erase_of_mem hi];omega)
  have hp' := square_pack hp.pos (hf i hi k hk)
  have hp'' : 400*(N:ℝ)^2 ≤ p := by
    rw [show (20*N)^2 = 400*N^2 by ring] at hp'
    exact_mod_cast hp'
  have hx := sum_le_sum (s:=U) (fun i hi => single_limit hN hp (hu i hi) s)
  rw [← mul_sum,sum_const,nsmul_eq_mul] at hx
  have hy := pair_total hN hm hp.pos s v
  have ha : pairCount N p v U=0 :=
    sum_eq_zero (fun i hi => sum_eq_zero (fun k hk => ite_eq_left (hf i hi k hk)))
  rw [ha,sub_zero] at hy
  exact weighted_gap (by exact_mod_cast hN) (by exact_mod_cast hm)
    (by exact_mod_cast hs) (by exact_mod_cast hp.pos) hp'' hq hx hy
    (GB18.Wide.triple_total hN hm hp.pos hf s) h

variable {w : Fin (N-1) → ℕ}

theorem wide_lift (hN : 20≤N) (hp : p.Prime) (hw : ∀ i, 0<w i)
    (hm : (univ.filter (fun i => p ∣ w i)).card=2*N/5)
    (hf : ∀ i ∈ units p w, ∀ k ∈ (units p w).erase i, free2 p (20*N) (w i) (w k))
    (hq : 5*blocked N p w (units p w) ≤ 2*((units p w).card:ℝ)^2) :
    ∃ t : ℝ, 0<t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((w i:ℝ)*t)) (1-Int.fract ((w i:ℝ)*t)) := by
  change lonely N w
  by_contra hl
  obtain ⟨s,hs⟩ := PrimeBlockTools.safe_phase_for_block N p hN w hw hm
  have hc : (units p w).card = N-1-2*N/5 := by
    have h := card_filter_add_card_filter_not (s:=univ) (fun i => p ∣ w i)
    rw [hm,card_univ,Fintype.card_fin] at h
    unfold units
    omega
  obtain ⟨j,hj,hg⟩ := wide_escape hN (U:=units p w) (by omega) (by omega) hp
    (fun i hi => (mem_filter.mp hi).2) hf hq s
  have hcov := shift_cover hp.pos hs (union_empty (units p w)) hl j (mem_range.mp hj)
  have h₁ : hits (units p w) (grid N p w s) j=0 := by
    unfold hits
    rw [card_eq_zero,filter_eq_empty_iff]
    exact hg
  have h₂ : hits ∅ (grid N p w s) j=0 := by simp [hits]
  omega

end GB18.Wide
