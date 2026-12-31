import PinRank
import QuadCore

/-! Any subset cut out by a subspace containing the short rows yields
the two-pin sparse-away test of the R9 quadratic criterion. -/
namespace GB18.ForestFlat
open Finset Module GB18.Mesh GB18.Multi GB18.Blend GB18.Label GB18.ForestField
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
variable {N M p : ℕ} [Fact p.Prime] {U A S : Finset I} {v : I → ℕ}
variable {e : I → J} {r : J → ZMod p}


def trace (U : Finset I) (e : I → J) (P : Submodule (ZMod p) (J → ZMod p)) :=
  U.filter fun i => axis p (e i) ∈ P

theorem trace_away {P : Submodule (ZMod p) (J → ZMod p)} (hM : 0<M) (hp' : M ≤ p)
    (hin : Set.InjOn e ↑U) (hr : ∀ i ∈ U, r (e i)=(v i:ZMod p))
    (hW : shortSpace M r ≤ P) :
    ∀ k ∈ U \ trace U e P, sparseAway p M M 2 v (trace U e P) (v k) := by
  intro k hk T hT ht b hb hb' c hc he
  obtain ⟨hku,hkn⟩ := mem_sdiff.mp hk
  have hkt : k ∉ T := fun h => hkn (hT h)
  have hsub : insert k T ⊆ U :=
    insert_subset hku (Subset.trans hT (filter_subset _ _))
  let g (l : I) := if l=k then b else c l
  have hg : ∀ l ∈ insert k T, |g l| < (M:ℤ) := by
    intro l hl
    by_cases h : l=k
    · simpa [g,h] using hb'
    · simpa [g,h] using hc l ((mem_insert.mp hl).resolve_left h)
  have heq (l : I) (hl : l ∈ T) : g l = c l := ite_eq_right (by rintro rfl; contradiction)
  have hd : (p:ℤ) ∣ ∑ l ∈ insert k T, g l * v l := by
    rw [sum_insert hkt,show g k = b by simp [g],
      sum_congr (s₂:=T) (g:=fun l => c l * (v l:ℤ)) rfl (fun l hl => by rw [heq l hl])]
    exact he
  have hrow := row_mem (r:=r) (e:=e) (v:=v) hM (fun _ hl _ hj => hin (hsub hl) (hsub hj))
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
    have hv' : (M:ℤ) ≤ p := by exact_mod_cast hp'
    exact (not_lt_of_ge (hv'.trans hu)) (by simpa using hb')
  have hx : (b:ZMod p) • axis p (e k) ∈ P := by
    simpa only [add_sub_cancel_right] using P.sub_mem ((hW hrow)) hm
  exact hkn (mem_filter.mpr ⟨hku,(P.smul_mem_iff h0).mp hx⟩)


theorem trace_proper {W : Submodule (ZMod p) (J → ZMod p)}
    (he : ∀ j, ∃ i ∈ U, e i=j)
    (hd : finrank (ZMod p) W+S.card < Fintype.card J) :
    (U \ trace U e (expand W e S)).Nonempty := by
  by_contra hn
  have hh : expand W e S=⊤ := by
    apply top_unique
    intro x _
    have hx : (∑ j : J, x j • axis p j) = x := by
      funext j
      simp [axis,Finset.sum_apply,Pi.single_apply]
    rw [← hx]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    obtain ⟨i,hi,rfl⟩ := he j
    have hc : i ∈ trace U e (expand W e S) := by
      by_contra h
      exact hn ⟨i,mem_sdiff.mpr ⟨hi,h⟩⟩
    exact (mem_filter.mp hc).2
  exact hd.not_ge (expand_card hh)

end
end GB18.ForestFlat
