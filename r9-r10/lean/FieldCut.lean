import FieldRows

namespace GB18.Modular
open Finset Module GB18.Multi GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {p : ℕ} [Fact p.Prime] {v : I → ℕ} {r : V p} {e : I → J} {U : Finset I}

def cell (U : Finset I) (r : V p) (e : I → J) (i : I) : Finset I :=
  U.filter fun k => axis p (e k) ∈ shortSpace r ⊔ Submodule.span (ZMod p) {axis p (e i)}

theorem self_cell {i : I} (hi : i ∈ U) : i ∈ cell U r e i := by
  exact mem_filter.mpr ⟨hi,Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩

theorem cell_separates (hp' : 400 ≤ p)
    (hin : Set.InjOn e ↑U) (hr : ∀ i ∈ U, r (e i) = (v i : ZMod p)) (i : I) :
    ∀ k ∈ U \ cell U r e i, sparseAway p 400 400 2 v (cell U r e i) (v k) := by
  intro k hk T hT ht b hb hb' c hc he
  let P := shortSpace r ⊔ Submodule.span (ZMod p) {axis p (e i)}
  obtain ⟨hku,hkn⟩ := mem_sdiff.mp hk
  have hkt : k ∉ T := fun h => hkn (hT h)
  have hsub : insert k T ⊆ U :=
    insert_subset hku (Subset.trans hT (filter_subset _ _))
  let g (l : I) := if l=k then b else c l
  have hg : ∀ l ∈ insert k T, |g l| < (400:ℤ) := by
    intro l hl
    by_cases h : l=k
    · simpa [g,h] using hb'
    · simpa [g,h] using hc l ((mem_insert.mp hl).resolve_left h)
  have heq (l : I) (hl : l ∈ T) : g l = c l := ite_eq_right (by rintro rfl; contradiction)
  have hd : (p:ℤ) ∣ ∑ l ∈ insert k T, g l * v l := by
    rw [sum_insert hkt,show g k = b by simp [g],
      sum_congr (s₂:=T) (g:=fun l => c l * (v l:ℤ)) rfl (fun l hl => by rw [heq l hl])]
    exact he
  have hrow := row_mem (r:=r) (e:=e) (v:=v) (fun _ hl _ hj => hin (hsub hl) (hsub hj))
    (fun l hl => hr l (hsub hl)) (by rw [card_insert_of_notMem hkt]; omega) hg hd
  rw [sum_insert hkt,show g k = b by simp [g]] at hrow
  have hm : (∑ l ∈ T, (g l : ZMod p) • axis p (e l)) ∈ P :=
    P.sum_mem fun l hl => P.smul_mem _ (mem_filter.mp (hT hl)).2
  have h0 : (b:ZMod p) ≠ 0 := by
    intro hz
    have hw := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hz
    have hw' : (p : ℤ) ∣ |b| := by
      rcases le_total 0 b with h|h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h,dvd_neg]
    have hu := Int.le_of_dvd (abs_pos.mpr hb) hw'
    have hv' : (400:ℤ) ≤ p := by exact_mod_cast hp'
    exact (not_lt_of_ge (hv'.trans hu)) (by simpa using hb')
  have hx : (b:ZMod p) • axis p (e k) ∈ P := by
    simpa only [add_sub_cancel_right] using P.sub_mem (Submodule.mem_sup_left hrow) hm
  exact hkn (mem_filter.mpr ⟨hku,(P.smul_mem_iff h0).mp hx⟩)

theorem mod_reduction (hp : p.Prime) (hp' : 400 ≤ p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hin : Set.InjOn e ↑(units (N:=20) p v))
    (hr : ∀ i ∈ units (N:=20) p v, r (e i) = (v i : ZMod p))
    (hd : finrank (ZMod p) (shortSpace r) ≤ 9)
    (hl : ¬ lonely 20 v) : finrank (ZMod p) (shortSpace r) = 9 ∧ ∃ i, loneColumn p v i := by
  let S := units (N:=20) p v
  have hs : S.card = 11 := units_card (N:=20) (by decide) hm
  have hall : S.image e = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_image_of_injOn hin,hs];simp [J])
  have hex : ∃ i ∈ S, cell S r e i ≠ {i} := by
    by_contra! hc
    apply hl
    apply twenty_far_core hp hv hm
    intro i hi k hk hne a b ha hb he
    have hu := (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2).symm
    have hh : b = 0 := by
      by_contra hb'
      have hki : k ∈ S \ cell S r e i := by
        rw [hc i hi]
        exact mem_sdiff.mpr ⟨hk,by simpa using Ne.symm hne⟩
      have hw := cell_separates hp' hin hr i k hki
      rw [show cell (units (N:=20) p v) r e i = {i} from hc i hi] at hw
      exact hw {i} (Subset.refl _) (by simp) b hb' hb (fun _ => a) (fun _ _ => ha)
        (by simpa [add_comm] using he)
    rw [hh,zero_mul,add_zero] at he
    exact ⟨unit_coeff hp' hu ha he,hh⟩
  obtain ⟨i,hi,hne⟩ := hex
  let A := cell S r e i
  have ha : 2 ≤ A.card := by
    have hsub : ({i} : Finset I) ⊆ A := singleton_subset_iff.mpr (self_cell hi)
    by_contra! h
    exact hne (eq_of_subset_of_card_le hsub (by rw [card_singleton]; omega)).symm
  have hu : A ⊆ S := filter_subset _ _
  have hb : (S \ A).Nonempty := by
    obtain ⟨j,hj⟩ := not_all hd (e i)
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (show j ∈ S.image e by rw [hall];simp)
    exact ⟨k,mem_sdiff.mpr ⟨hk,fun h => hj (mem_filter.mp h).2⟩⟩
  have ht : ∀ k ∈ S \ A, sparseAway p 400 400 2 v A (v k) :=
    cell_separates hp' hin hr i
  have h₁ : (S \ A).card = 1 := by
    have hpos := card_pos.mpr hb
    by_contra hn'
    exact hl (twenty_all_cuts hp hp' hv hm (union_sdiff_of_subset hu)
      (disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx)) ha (by change 2 ≤ (S \ A).card; omega) ht)
  obtain ⟨l,h₃⟩ := card_eq_one.mp h₁
  have h₄ : l ∈ S \ A := h₃.symm ▸ mem_singleton_self l
  have h₅ : S.erase l = A := by
    ext x
    have hxa : x ∈ S ∧ x ∉ A ↔ x=l := by rw [← mem_sdiff,h₃,mem_singleton]
    have hxu : x ∈ A → x ∈ S := fun h => hu h
    rw [mem_erase]
    tauto
  constructor
  · by_contra hh
    let P := shortSpace r ⊔ Submodule.span (ZMod p) {axis p (e i)}
    have hc : finrank (ZMod p) P ≤ 9 := (span_cost _ _).trans (by omega)
    obtain ⟨j,hj⟩ := not_all hc (e l)
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (show j ∈ S.image e by rw [hall];simp)
    apply hj
    by_cases he : k=l
    · subst k
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    · have hkm : k ∈ A := h₅ ▸ (mem_erase.mpr ⟨he,hk⟩ : k ∈ S.erase l)
      exact Submodule.mem_sup_left (mem_filter.mp hkm).2
  refine ⟨l,(mem_sdiff.mp h₄).1,?_⟩
  change sparseAway p 400 400 2 v (S.erase l) (v l)
  rw [h₅]
  exact ht l h₄

end
end GB18.Modular
