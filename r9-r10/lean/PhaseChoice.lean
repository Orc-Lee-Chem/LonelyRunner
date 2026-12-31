import PhaseReturn
import PhaseSafe

noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Drift
set_option maxHeartbeats 2000000

theorem many_good {Q D : ℕ} (hQ : Q.Prime) (_hQ' : 1000000 ≤ Q)
    (hD : 0 < D) (hq : 11*D < Q) :
    ∃ F : Finset ℕ, 1000*F.card ≤ 206*Q+4000 ∧
      ∀ α ∈ range Q, α ∉ F → Good (D*((α:ℝ)/Q)) := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hq' : (0:ℝ) < Q := by exact_mod_cast hQ.pos
  have hcop (a : ℕ) (ha : 0 < a) (ha' : a < Q) : a.Coprime Q :=
    (hQ.coprime_iff_not_dvd.mpr (fun h => ha'.not_ge (Nat.le_of_dvd ha h))).symm
  let Z : ℝ := 96/1000*Q/D
  let A := eligibleGrid (10*D) Q (25/1000) 0
  let B := eligibleGrid (11*D) Q (64/1000) 0
  let C := eligibleGrid D Q (7/1000) (-Z)
  let E := eligibleGrid D Q (7/1000) Z
  have h₁ : (A.card:ℝ) ≤ 2*(Q:ℝ)*(25/1000)+1 :=
    (eligibleGrid_card_bounds _ Q (hcop (10*D) (by omega) (by omega)) hQ.pos
      (by norm_num) (by norm_num) _).2
  have h₂ : (B.card:ℝ) ≤ 2*(Q:ℝ)*(64/1000)+1 :=
    (eligibleGrid_card_bounds _ Q (hcop (11*D) (by omega) hq) hQ.pos
      (by norm_num) (by norm_num) _).2
  have h₃ : (C.card:ℝ) ≤ 2*(Q:ℝ)*(7/1000)+1 :=
    (eligibleGrid_card_bounds _ Q (hcop _ hD (by omega)) hQ.pos
      (by norm_num) (by norm_num) _).2
  have h₄ : (E.card:ℝ) ≤ 2*(Q:ℝ)*(7/1000)+1 :=
    (eligibleGrid_card_bounds _ Q (hcop _ hD (by omega)) hQ.pos
      (by norm_num) (by norm_num) _).2
  refine ⟨A∪B∪(C∪E),?_,?_⟩
  · have hle : (A∪B∪(C∪E)).card ≤ A.card+B.card+(C.card+E.card) :=
      (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))
    have hr : (1000:ℝ)*(A.card+B.card+(C.card+E.card)) ≤ 206*Q+4000 := by
      linarith only [h₁,h₂,h₃,h₄]
    exact (Nat.mul_le_mul_left _ hle).trans (by exact_mod_cast hr)
  intro α ha hout
  rw [mem_union,mem_union,mem_union,not_or,not_or,not_or] at hout
  refine ⟨?_,?_,?_,?_⟩
  · intro n
    by_contra! h
    apply hout.1.1
    refine mem_filter.mpr ⟨ha,n,?_⟩
    push_cast
    simpa only [add_zero,mul_assoc] using h
  · intro n
    by_contra! h
    apply hout.1.2
    refine mem_filter.mpr ⟨ha,n,?_⟩
    push_cast
    simpa only [add_zero,mul_assoc] using h
  · intro n
    by_contra! h
    apply hout.2.1
    refine mem_filter.mpr ⟨ha,n,?_⟩
    convert h using 2
    unfold Z
    field_simp <;> ring
  · intro n
    by_contra! h
    apply hout.2.2
    refine mem_filter.mpr ⟨ha,n,?_⟩
    convert h using 2
    unfold Z
    field_simp <;> ring

theorem choose_common {p D : ℕ} {v : Fin 19 → ℕ} (hD : 0 < D)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8) :
    ∃ s : ℝ, safePhase 20 p v s ∧ Good (D*s) := by
  obtain ⟨Q,S,hQ,hQ',hq,hS,hsize,hs⟩ := GB18.Phase.many_safe hv hm (11*D)
  obtain ⟨F,hsmall,hgood⟩ := many_good hQ hQ' hD hq
  obtain ⟨α,hα,hout⟩ := exists_mem_notMem_of_card_lt_card (show F.card < S.card by omega)
  exact ⟨_,hs _ hα,hgood _ (hS hα) hout⟩

#check many_good
#print axioms many_good
#check choose_common
#print axioms choose_common

end GB18.Drift
