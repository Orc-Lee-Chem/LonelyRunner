import ForestCore
import FarCore
import TwentyRank

/-! Any remaining obstruction of short corank at least two must be a
ten-point flat plus one isolated column, with fewer than six free forest edges. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Band GB18.Label PrimeBlockTools Module
open scoped Classical
set_option maxHeartbeats 850000

variable {p : ℕ} {v : Fin 19 → ℕ} {A : Finset (Fin 19)}

def loneColumn (p : ℕ) (v : Fin 19 → ℕ) (i : Fin 19) :=
  i ∈ units (N:=20) p v ∧
  sparseAway p 400 400 2 v ((units (N:=20) p v).erase i) (v i)

theorem singleton_free (hp : p.Prime) (hp' : 400 ≤ p)
    (h : ∀ i ∈ units (N:=20) p v,
      flat (units (N:=20) p v) (sparseLabels p 400 3 v (units (N:=20) p v)) {i}) :
    far p v (units (N:=20) p v) := by
  intro i hi k hk hne a b ha hb he
  have hu := (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2).symm
  have hh : b = 0 := by
    by_contra hb'
    have hki : k ∉ ({i} : Finset (Fin 19)) := by simpa using Ne.symm hne
    have hg := sparse_flat_away (d:=2) (h i hi) k (mem_sdiff.mpr ⟨hk,hki⟩)
    exact hg {i} (Subset.refl _) (by simp) b hb' hb (fun _ => a) (fun _ _ => ha)
      (by simpa [add_comm] using he)
  rw [hh,zero_mul,add_zero] at he
  exact ⟨unit_coeff hp' hu ha he,hh⟩

theorem rank_two_reduction (hp : p.Prime) (hp' : 400 ≤ p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hd : 2 ≤ sparseCorank (N:=20) p 400 3 v) (hl : ¬ lonely 20 v) :
    sparseCorank (N:=20) p 400 3 v = 2 ∧
      ∃ i, loneColumn p v i ∧ ¬sixForest p v ((units (N:=20) p v).erase i) := by
  let U := units (N:=20) p v
  let V := sparseLabels p 400 3 v U
  have hc : U.card = 11 := units_card (N:=20) (by decide) hm
  constructor
  · have hh : ¬3 ≤ sparseCorank (N:=20) p 400 3 v :=
      fun h => hl (twenty_three_rank hp hp' hv hm h)
    omega
  have hn : ¬ ∀ i ∈ U, flat U V {i} := fun h =>
    hl (twenty_far_core hp hv hm (singleton_free hp hp' h))
  push Not at hn
  obtain ⟨i,hi,hi'⟩ := hn
  let A := hull U V {i}
  have hA : flat U V A := hull_flat U V {i}
  have hsub : ({i} : Finset (Fin 19)) ⊆ A := by
    intro k hk
    have he := mem_singleton.mp hk
    subst k
    exact mem_hull.mpr ⟨hi,fun _ _ hz => hz i (mem_singleton_self _)⟩
  have ha : 2 ≤ A.card := by
    by_contra! h
    have he := eq_of_subset_of_card_le hsub (by simpa using (show A.card ≤ 1 by omega))
    exact hi' (he.symm ▸ hA)
  have ht := sparse_flat_away (d:=2) hA
  have hb : (U \ A).Nonempty := by
    obtain ⟨f,hf,hz,hn'⟩ := nonzero_zeroOn (V:=V) (A:={i})
      (by rw [card_singleton]; exact hd)
    by_contra he
    apply hn'
    funext j
    by_cases hj : j ∈ U
    · have hja : j ∈ A := by
        by_contra hja
        exact he ⟨j,mem_sdiff.mpr ⟨hj,hja⟩⟩
      exact (mem_hull.mp hja).2 _ hf hz
    · exact hf.1 j hj
  have hus : A ∪ (U \ A) = U := union_sdiff_of_subset hA.1
  have hdis : Disjoint A (U \ A) := disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx)
  have h₁ : (U \ A).card = 1 := by
    have hpos := card_pos.mpr hb
    by_contra hn'
    exact hl (twenty_all_cuts hp hp' hv hm hus hdis ha (by omega) ht)
  have h₂ : A.card = 10 := by
    rw [card_sdiff_of_subset hA.1] at h₁
    omega
  obtain ⟨l,h₃⟩ := card_eq_one.mp h₁
  have h₄ : l ∈ U \ A := h₃.symm ▸ mem_singleton_self l
  have h₅ : U.erase l = A := by
    ext x
    have hxa : x ∈ U ∧ x ∉ A ↔ x=l := by rw [← mem_sdiff,h₃,mem_singleton]
    have hxu : x ∈ A → x ∈ U := fun h => hA.1 h
    rw [mem_erase]
    tauto
  refine ⟨l,⟨(mem_sdiff.mp h₄).1,?_⟩,?_⟩
  · change sparseAway p 400 400 2 v (U.erase l) (v l)
    rw [h₅]
    exact ht l h₄
  · intro hg
    change sixForest p v (U.erase l) at hg
    rw [h₅] at hg
    exact hl (twenty_forest hp hp' hv hm hus h₂ h₁ ht hg)

theorem rank_two_core (hp : p.Prime) (hp' : 400 ≤ p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hd : 2 ≤ sparseCorank (N:=20) p 400 3 v)
    (hg : ∀ i, loneColumn p v i → sixForest p v ((units (N:=20) p v).erase i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(20:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  change lonely 20 v
  by_contra hl
  obtain ⟨_,i,hi,hn⟩ := rank_two_reduction hp hp' hv hm hd hl
  exact hn (hg i hi)

end GB18.Multi

