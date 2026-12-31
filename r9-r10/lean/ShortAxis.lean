import ShortScale
import FoldedCore

/-! In the remaining corank-two case, the ten units lift to a single axis.
The centered coefficients permit a common scale independent of p. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {p : ℕ}


variable {v : Fin 19 → ℕ} {A : Finset (Fin 19)}

theorem short_hub (hn : 2 < A.card) (hh : atMostOnePair p v A) :
    ∃ a ∈ A, ∀ i ∈ A, ¬ free2 p 30 (v a) (v i) := by
  have hne {a b} (h : free2 p 30 (v a) (v b)) : a ≠ b := by
    intro he
    subst b
    have := (h 1 (-1) (by norm_num) (by norm_num) (by simp)).1
    omega
  by_contra! h
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b,hb,h₁⟩ := h a ha
  have hle : A ⊆ ({a,b} : Finset (Fin 19)) := by
    intro c hc
    obtain ⟨d,hd,h₂⟩ := h c hc
    rw [hh a ha b hb c hc d hd (hne h₁) (hne h₂) h₁ h₂]
    exact mem_insert_self _ _
  have := card_le_card hle
  rw [show ({a,b} : Finset (Fin 19)).card = 2 by simp [hne h₁]] at this
  omega

theorem short_axis (hp : p.Prime) (hp' : 160000 ≤ p)
    (hn : 2 < A.card) (hh : atMostOnePair p v A)
    (hu : ∀ i ∈ A, (v i).Coprime p) :
    ∃ a ∈ A, ∃ (g : ℤ) (x : Fin 19 → ℤ), x a = scale29 ∧
      ∀ i ∈ A, shortLift g p (v i) (x i) := by
  obtain ⟨a,ha,h₀⟩ := short_hub hn hh
  let g := Nat.gcdA scale29 p * (v a:ℤ)
  have hg : (p:ℤ) ∣ (v a:ℤ)-scale29*g := by
    have he := Nat.gcd_eq_gcd_ab scale29 p
    rw [(scale_unit hp hp').gcd_eq_one,Int.natCast_one] at he
    refine ⟨Nat.gcdB scale29 p*v a,?_⟩
    unfold g
    linear_combination (v a:ℤ)*he
  have hex (i : Fin 19) :
      ∃ x, (i=a → x=(scale29:ℤ)) ∧ (i ∈ A → shortLift g p (v i) x) := by
    by_cases hia : i=a
    · subst i
      refine ⟨scale29,fun _ => rfl,fun _ => ?_⟩
      exact ⟨by norm_num [scale29],by norm_num [scale29],hg,1,1,
        by norm_num,by norm_num,by norm_num,by norm_num,rfl⟩
    by_cases hi : i ∈ A
    · obtain ⟨x,hx⟩ := lift_nonfree hp hp' (hu a ha) (hu i hi) hg (h₀ i hi)
      exact ⟨x,fun h => (hia h).elim,fun _ => hx⟩
    exact ⟨0,fun h => (hia h).elim,fun h => (hi h).elim⟩
  exact ⟨a,ha,g,fun i => (hex i).choose,(hex a).choose_spec.1 rfl,
    fun i hi => (hex i).choose_spec.2 hi⟩

theorem rank_two_axis (hp : p.Prime) (hp' : 400 ≤ p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hd : 2 ≤ sparseCorank (N:=20) p 400 3 v) (hl : ¬ lonely 20 v) :
    sparseCorank (N:=20) p 400 3 v = 2 ∧
      ∃ z, loneColumn p v z ∧
        ∃ a ∈ (units (N:=20) p v).erase z, ∃ (g : ℤ) (x : Fin 19 → ℤ), x a = scale29 ∧
        (∀ i ∈ (units (N:=20) p v).erase z, shortLift g p (v i) (x i)) ∧
        ∃ b ∈ (units (N:=20) p v).erase z, ¬ sameFold p (v a) (v b) ∧ |x b| ≠ scale29 := by
  let A := (units (N:=20) p v)
  obtain ⟨he,z,hz,hh,hf,_⟩ := rank_two_fold hp hp' hv hm hd hl
  have hn : 2 < (A.erase z).card := by
    unfold A
    rw [card_erase_of_mem hz.1,units_card (N:=20) (by decide) hm]
    decide
  have hu : ∀ i ∈ A.erase z, (v i).Coprime p :=
    fun _ hi => (hp.coprime_iff_not_dvd.mpr (mem_filter.mp (mem_erase.mp hi).2).2).symm
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (A.erase z).card by omega)
  have hp₀ : 160000 ≤ p := square_pack hp.pos (lone_column_pair hp hp' hz hi)
  obtain ⟨a,ha,g,x,hx,hx'⟩ := short_axis hp hp₀ hn hh hu
  obtain ⟨b,hb,hb'⟩ := hf a ha
  refine ⟨he,z,hz,a,ha,g,x,hx,hx',b,hb,hb',?_⟩
  intro h
  have h₁ := (hx' a ha).2.2.1
  have h₂ := (hx' b hb).2.2.1
  apply hb'
  rcases le_total 0 (x b) with hh|hh
  · rw [abs_of_nonneg hh] at h
    rw [h,← hx] at h₂
    exact Or.inl (by convert dvd_sub h₂ h₁ using 1; ring)
  · rw [abs_of_nonpos hh] at h
    rw [show x b = -x a by omega] at h₂
    exact Or.inr (by convert dvd_add h₂ h₁ using 1; ring)

end GB18.Multi
