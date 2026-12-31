import LinearObstruction
import LinearQuadratic
import TwentyTriples

/-! Quadratic certificates on every two-sided cut except the singleton cases. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000

variable {p : ℕ} {v : Fin 19 → ℕ} {A B : Finset (Fin 19)}

theorem twenty_linear {s c r β : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hp' : 400 ≤ p)
    (hz : safePhase 20 p v s)
    (hs : A ∪ B = units (N:=20) p v)
    (ht : ∀ i ∈ B, sparseAway p 400 400 2 v A (v i))
    (hf : linearTest A.card 2 r c β f) (hr : r = B.card*(41/400:ℝ))
    (hl : ¬ lonely 20 v) :
    (1-β)*(∑ j ∈ range p, weight 400 40 20 p s v A j) ≤
      p*(A.card/400+c*A.card*(40/400:ℝ)+r-β) := by
  have hc : ∀ j ∈ range p, ∃ i ∈ A ∪ B, j ∈ arc 20 p s (v i) := by
    intro j hj
    have hh := shift_cover hp.pos hz hs hl j (mem_range.mp hj)
    by_contra! h'
    have h₁ : hits A (grid 20 p v s) j = 0 := by
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun i hi => h' i (mem_union_left _ hi)))
    have h₂ : hits B (grid 20 p v s) j = 0 := by
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun i hi => h' i (mem_union_right _ hi)))
    omega
  have hu : ∀ i ∈ A, (v i).Coprime p := by
    intro i hi
    have hi' : i ∈ units (N:=20) p v := hs ▸ (mem_union_left B hi)
    exact (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi').2).symm
  have h : ArcMesh 400 40 20 := by
    refine ⟨by decide,by decide,by decide,?_⟩
    norm_num
  have he := linear_total s hp.pos h h hp' hu ht hf (by norm_num; linarith) (by simpa only [Finset.mem_union] using hc)
  norm_num only [Nat.cast_ofNat] at he
  simpa only [show (40:ℝ)/400=1/10 by norm_num] using he

theorem twenty_all_cuts (hp : p.Prime) (hp' : 400 ≤ p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hs : A ∪ B = units (N:=20) p v) (hd : Disjoint A B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (ht : ∀ i ∈ B, sparseAway p 400 400 2 v A (v i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(20:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  have hc : A.card+B.card=11 := (unit_cut_totals (N:=20) (by decide) hp hm hs hd 0).1
  by_cases hh : A.card ≤ 6
  · exact twenty_three_cut hp hp' hv hm hs hd ha hh ht
  change lonely 20 v
  by_contra hl
  obtain ⟨s,hz⟩ := safe_phase_for_block 20 p (by decide) v hv hm
  let c : ℝ := if A.card=7 then 73/100 else 80/100
  let r : ℝ := B.card*(41/400:ℝ)
  have he : A.card=7 ∨ A.card=8 ∨ A.card=9 := by omega
  have test : ∃ f, linearTest A.card 2 r c 1 f := by
    apply parabola_cases
    unfold r c
    rcases he with he|he|he <;> rw [show B.card=11-A.card by omega,he] <;> norm_num
  obtain ⟨f,hf⟩ := test
  have ho := twenty_linear hp hp' hz hs ht hf rfl hl
  have hu : (A.card:ℝ)/400+c*A.card*(40/400:ℝ)+r-1 < 0 := by
    unfold r c
    rcases he with he|he|he <;> rw [show B.card=11-A.card by omega,he] <;> norm_num
  have hn := mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hp.pos) hu
  linarith only [ho,hn]

end GB18.Multi

