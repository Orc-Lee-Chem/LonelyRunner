import TraceMask
namespace GB18.ForestFlat
open Finset Module GB18.Mesh GB18.Multi GB18.Blend GB18.Label GB18.ForestField
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
variable {N M p : ℕ} [Fact p.Prime] {U A S : Finset I} {v : I → ℕ}
variable {e : I → J} {r : J → ZMod p}


theorem flagged_axis {i : I} {c : I → ℤ}
    (hM : 0<M) (hp' : M ≤ p) (hS : S ⊆ U) (hi : i ∈ S)
    (hin : Set.InjOn e ↑U) (hr : ∀ j ∈ U, r (e j)=(v j:ZMod p))
    (ht : S.card ≤ 3) (hc : ∀ j ∈ S, |c j| < M)
    (he : (p:ℤ) ∣ ∑ j ∈ S, c j*v j) (hne : c i ≠ 0) :
    S ⊆ trace U e (expand (shortSpace M r) e (S.erase i)) := by
  let P := expand (shortSpace M r) e (S.erase i)
  have hw := row_mem (e:=e) (r:=r) hM (fun _ hj _ hk => hin (hS hj) (hS hk))
    (fun j hj => hr j (hS hj)) ht hc he
  intro j hj
  refine mem_filter.mpr ⟨hS hj,?_⟩
  by_cases hji : j=i
  · subst j
    by_contra hn
    apply hne
    rw [← add_sum_erase S _ hi] at hw
    have hm : (∑ j ∈ S.erase i, (c j:ZMod p) • axis p (e j)) ∈ P :=
      P.sum_mem (fun j hj => P.smul_mem _ (axis_mem hj))
    exact coeff_zero hp' (hc i hi) hn hm (Submodule.mem_sup_left hw)
  exact axis_mem (mem_erase.mpr ⟨hji,hj⟩)

theorem nearby_admissible {a b : ℕ}
    (hN : N=21 ∨ N=22 ∨ N=23) (hm : a+b=N-1-2*N/5)
    (ha : (if N=22 then 3 else 2) ≤ a) (hb : (if N=22 then 3 else 2) ≤ b) :
    admissible N (a+b) (a*b) := by
  have hs (c : ℕ) (hc : c≤a) (hd : c≤b) : c*(a+b) ≤ a*b+c^2 := by nlinarith
  have hy := hs _ ha hb
  rw [hm] at hy ⊢
  rcases hN with rfl|rfl|rfl <;> norm_num [admissible,crest] at hy ⊢ <;> omega

variable {w : Fin (N-1) → ℕ} {A₀ : Finset (Fin (N-1))} {g : Fin (N-1) → J}

theorem rank_split (hN : 20 ≤ N) (hc : N=21 ∨ N=22 ∨ N=23)
    (hp : p.Prime) (hp' : 20*N ≤ p) (hv : ∀ i, 0 < w i)
    (hm : (univ.filter (fun i => p ∣ w i)).card = 2*N/5)
    (hin : Set.InjOn g ↑(units p w)) (hr : ∀ j ∈ units p w, r (g j)=(w j:ZMod p))
    (hj : Fintype.card J=N-1-2*N/5)
    (hd : finrank (ZMod p) (shortSpace (20*N) r) + (if N=22 then 3 else 2) ≤ N-1-2*N/5)
    (hl : ¬ lonely N w)
    (ha : A₀ ⊆ units p w) (ht : A₀.card=(if N=22 then 3 else 2))
    {c : Fin (N-1) → ℤ} (hb : ∀ j ∈ A₀, |c j| < ((20*N:ℕ):ℤ))
    (he : (p:ℤ) ∣ ∑ j ∈ A₀, c j*w j)
    {i : Fin (N-1)} (hi : i ∈ A₀) (hne : c i ≠ 0) :
    ∃ B ⊆ units p w, B.Nonempty ∧ B.card < (if N=22 then 3 else 2) ∧
      Disjoint A₀ B ∧ ∀ y ∈ B, sparseAway p (20*N) (20*N) 2 w (units p w \ B) (w y) := by
  let U := units p w
  let P := expand (shortSpace (20*N) r) g (A₀.erase i)
  let A := trace U g P
  let B := U \ A
  have hu : U.card=N-1-2*N/5 := units_card hN hm
  have him : U.image g=univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn hin,card_univ,hu,hj]
  have honto : ∀ j, ∃ i ∈ U, g i=j :=
    fun j => mem_image.mp (show j ∈ U.image g from him.symm ▸ mem_univ _)
  have hs : A₀ ⊆ A := flagged_axis (by omega) hp' ha hi hin hr
    (by split at ht <;> omega) hb he hne
  have h₀ : 0 < (if N=22 then 3 else 2 : ℕ) := by split <;> omega
  have hpos : B.Nonempty := trace_proper honto (by
    rw [hj,card_erase_of_mem hi,ht]
    omega)
  have hsub : A ⊆ U := filter_subset _ _
  have hAB : A ∪ B=U := union_sdiff_of_subset hsub
  have hD : Disjoint A B := disjoint_sdiff_self_right
  have hab : A.card+B.card=N-1-2*N/5 := by rwa [← hAB,card_union_of_disjoint hD] at hu
  have hAway : ∀ y ∈ B, sparseAway p (20*N) (20*N) 2 w A (w y) :=
    trace_away (by omega) hp' hin hr le_sup_left
  refine ⟨B,sdiff_subset,hpos,?_,Disjoint.mono_left hs hD,?_⟩
  · by_contra! hB
    have hA := card_le_card hs
    rw [ht] at hA
    apply hl
    exact quad_core hN hp hp' hv hm hAB (by omega)
      (card_pos.mpr hpos) (nearby_admissible hc hab hA hB) hAway
  · change ∀ y ∈ B, sparseAway p _ _ _ w (U \ (U \ A)) (w y)
    rw [Finset.sdiff_sdiff_eq_self hsub]
    exact hAway

end
end GB18.ForestFlat
