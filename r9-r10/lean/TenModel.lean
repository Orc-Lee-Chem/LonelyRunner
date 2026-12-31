import R9Doubling

/-! Recover a centred coefficient for a single exceptional index; the ten
other non-divisible indices generate at most ten distinct drifts. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {p w b : ℕ} {D : ℤ} {v : Fin 19 → ℕ}

theorem centered {c : ℕ} (hp : 0<p) (hw : w.Coprime p) (hc : ¬p ∣ c) :
    ∃ b : ℕ, ∃ D : ℤ, 0<b ∧ 2*b≤p ∧ Fold p w c b D := by
  let j := gridResidue w p c
  obtain ⟨k,hk⟩ := gridResidue_solution w p hw hp c
  have hj : j<p := gridResidue_lt w p hp c
  have he : (w:ℤ)*j-(p:ℤ)*k=c := hk
  have hpos : 0<j := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh] at he
    apply hc
    have hd : (p:ℤ) ∣ (c:ℤ) := ⟨-k,by rw [← he]; push_cast; ring⟩
    exact_mod_cast hd
  by_cases h : 2*j≤p
  · exact ⟨j,-k,hpos,h,Or.inl (by rw [← he]; ring)⟩
  · refine ⟨p-j,k-w,by omega,by omega,Or.inr ?_⟩
    rw [Nat.cast_sub hj.le,← he]
    ring

theorem drift_list {e : Fin 19} (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (he : ¬p ∣ v e) (hf : ∀ i, i≠e → ¬p ∣ v i → ∃ d : ℤ, Fold p w (v i) 1 d)
    (hx : Fold p w (v e) b D) :
    ∃ A : Finset ℤ, A.Nonempty ∧ A.card ≤ 10 ∧
      ∀ c∈remaining p v, (∃ i∈A, Fold p w c 1 i) ∨ Fold p w c b D := by
  let S := univ.filter (fun i => ¬p ∣ v i)
  have hs : S.card=11 := by
    have hh := card_filter_add_card_filter_not (s:=univ) (p:=fun i => p ∣ v i)
    rw [hm,card_univ,Fintype.card_fin] at hh
    unfold S
    omega
  have hmem : e∈S := mem_filter.mpr ⟨mem_univ _,he⟩
  have hc : (S.erase e).card=10 := by rw [card_erase_of_mem hmem,hs]
  have hn := card_pos.mp (show 0<(S.erase e).card by omega)
  have hfold (i : Fin 19) (hi : i∈S.erase e) : ∃ d : ℤ, Fold p w (v i) 1 d :=
    hf i (mem_erase.mp hi).1 (mem_filter.mp (mem_erase.mp hi).2).2
  choose! d hd using hfold
  refine ⟨(S.erase e).image d, hn.image _,card_image_le.trans hc.le,?_⟩
  intro c h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  by_cases heq : i=e
  · exact Or.inr (heq.symm ▸ hx)
  · have hi' : i∈S.erase e := mem_erase.mpr ⟨heq,hi⟩
    exact Or.inl ⟨d i,mem_image_of_mem d hi',hd i hi'⟩

#check centered
#print axioms centered
#check drift_list
#print axioms drift_list

end GB18.Ten
