import PinCone
namespace GB18.ForestField
open Finset Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000

variable {I J : Type} [Fintype J] [DecidableEq J] {M p : ℕ} [Fact p.Prime]

open GB18.Mesh GB18.Label GB18.Forest
variable [DecidableEq I] {U A : Finset I} {v : I → ℕ} {r : J → ZMod p} {e : I → J}

theorem prime_lower (hp : p.Prime) (hu : ∀ y ∈ U, ¬p ∣ v y)
    (hin : Set.InjOn e ↑U) (hr : ∀ x ∈ U, r (e x)=(v x:ZMod p))
    (hA : A ⊆ U) (hs : 3 ≤ A.card)
    (hpin : ∀ i ∈ A, axis p (e i) ∉ expand (shortSpace M r) e (A.erase i)) :
    M ≤ p := by
  by_contra! hm
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<A.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<(A.erase i).card by rw [card_erase_of_mem hi];omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<((A.erase i).erase j).card by
    rw [card_erase_of_mem hj,card_erase_of_mem hi];omega)
  let a : ℤ := (v j%p:ℕ)
  let b : ℤ := -((v i%p:ℕ):ℤ)
  have hac : (a:ZMod p) = v j := by simp [a]
  have hbc : (b:ZMod p) = -(v i:ZMod p) := by simp [b]
  have ha : |a| < (M:ℤ) := by
    have := Nat.mod_lt (v j) hp.pos
    unfold a
    rw [abs_of_nonneg (by positivity)]
    omega
  have hb : |b| < (M:ℤ) := by
    have := Nat.mod_lt (v i) hp.pos
    unfold b
    rw [abs_neg,abs_of_nonneg (by positivity)]
    omega
  have he : (p:ℤ) ∣ a*v i+b*v j+0*v y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hac,hbc]
    ring
  have hjA := (mem_erase.mp hj).2
  obtain ⟨hyj,hy⟩ := mem_erase.mp hy
  obtain ⟨hyi,hyA⟩ := mem_erase.mp hy
  have h := three_row hin hr (hA hi) (hA hjA) (hA hyA) (mem_erase.mp hj).1.symm
    hyi hyj ha hb (by rw [abs_zero];omega) he
  let W := expand (shortSpace M r) e (A.erase i)
  have h₀ : (v j:ZMod p) ≠ 0 := fun h => hu j (hA hjA) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hh := W.sub_mem (Submodule.mem_sup_left h) (W.smul_mem (b:ZMod p) (axis_mem hj))
  apply hpin i hi
  apply (W.smul_mem_iff h₀).mp
  simpa [hac] using hh

theorem all_cones (hp : p.Prime) (hu : ∀ y ∈ U, ¬p ∣ v y)
    (hin : Set.InjOn e ↑U) (hr : ∀ x ∈ U, r (e x)=(v x:ZMod p))
    (hA : A ⊆ U) (hs : 3 ≤ A.card)
    (hpin : ∀ i ∈ A, axis p (e i) ∉ expand (shortSpace M r) e (A.erase i)) :
    ∃ S : I → Finset I, (∀ y ∈ A, S y=A.erase y) ∧
      ∀ y ∈ U, S y ⊆ A ∧ (S y).card=A.card-1 ∧ cone p M v y (S y) := by
  have hM := prime_lower hp hu hin hr hA hs hpin
  have he (y : I) : ∃ T : Finset I, (y ∈ A → T=A.erase y) ∧
      (y ∈ U → T ⊆ A ∧ T.card=A.card-1 ∧ cone p M v y T) := by
    by_cases hy : y ∈ U
    · have he := fun {t : I} => eligible (t:=t) hM (hp.coprime_iff_not_dvd.mpr (hu y hy)).symm hin hr hA hy
      by_cases hy' : y ∈ A
      · exact ⟨A.erase y,fun _ => rfl,fun _ =>
          ⟨erase_subset _ _,card_erase_of_mem hy',he (notMem_erase _ _) hpin (Or.inl (hpin y hy'))⟩⟩
      by_cases hh : ∃ i ∈ A, axis p (e y) ∉ expand (shortSpace M r) e (A.erase i)
      · obtain ⟨i,hi,hh⟩ := hh
        exact ⟨A.erase i,fun h => (hy' h).elim,fun _ =>
          ⟨erase_subset _ _,card_erase_of_mem hi,
           he (fun h => hy' (erase_subset _ _ h)) hpin (Or.inl hh)⟩⟩
      push Not at hh
      obtain ⟨i,hi⟩ := card_pos.mp (show 0<A.card by omega)
      exact ⟨A.erase i,fun h => (hy' h).elim,fun _ =>
        ⟨erase_subset _ _,card_erase_of_mem hi,
         he (fun h => hy' (erase_subset _ _ h)) hpin (Or.inr hh)⟩⟩
    · exact ⟨A.erase y,fun _ => rfl,fun h => (hy h).elim⟩
  exact ⟨fun y => (he y).choose,fun y => (he y).choose_spec.1,fun y => (he y).choose_spec.2⟩

end
end GB18.ForestField
