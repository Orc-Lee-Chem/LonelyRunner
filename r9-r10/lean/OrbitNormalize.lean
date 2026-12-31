import R9Doubling
import Mathlib.Algebra.GCDMonoid.Finset

/-! A single gcd normalizes all drift differences, including repeated values.
For the constant family one harmless extra coordinate is permitted. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Orbit
set_option maxHeartbeats 2000000

theorem primitive_offsets {B : Finset ℕ} (hz : 0∈B) (hc : B.card≤11) :
    ∃ g : ℕ, ∃ A : Finset ℕ, 0<g ∧ 0∈A ∧ A.card≤11 ∧ A.gcd id=1 ∧
      ∀ b∈B, ∃ i∈A, b=i*g := by
  by_cases h : ∃ b∈B, b≠0
  · obtain ⟨b,hb,hn⟩ := h
    let g := B.gcd id
    have hg : 0<g := by
      by_contra! h₀
      exact hn ((Finset.gcd_eq_zero_iff.mp (show B.gcd id=0 from Nat.eq_zero_of_le_zero h₀)) b hb)
    refine ⟨g,B.image (fun i => i/g),hg,mem_image.mpr ⟨0,hz,Nat.zero_div _⟩,
      card_image_le.trans hc,?_,?_⟩
    · rw [Finset.gcd_image]
      exact Finset.gcd_div_id_eq_one hb hn
    · intro i hi
      have hd : g ∣ i := Finset.gcd_dvd hi
      exact ⟨i/g,mem_image.mpr ⟨i,hi,rfl⟩,(Nat.div_mul_cancel hd).symm⟩
  · refine ⟨1,{0,1},by decide,by simp,by decide,?_,?_⟩
    · exact Nat.eq_one_of_dvd_one (Finset.gcd_dvd (f:=id) (show 1∈({0,1}:Finset ℕ) by simp))
    · push Not at h
      intro b hb
      exact ⟨0,by simp,by simpa using h b hb⟩

theorem normalize_fold {p w : ℕ} {v : Fin 19 → ℕ}
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hf : ∀ b∈remaining p v, ∃ d : ℤ, Fold p w b 1 d) :
    ∃ g : ℕ, ∃ A : Finset ℕ, ∃ d₀ : ℤ, 0<g ∧ 0∈A ∧ A.card≤11 ∧ A.gcd id=1 ∧
      ∀ b∈remaining p v, ∃ i∈A, Fold p w b 1 (d₀+i*(g:ℤ)) := by
  let S := univ.filter (fun i => ¬p ∣ v i)
  have hs : S.card=11 := by
    have hh := card_filter_add_card_filter_not (s:=univ) (p:=fun i => p ∣ v i)
    rw [hm,card_univ,Fintype.card_fin] at hh
    unfold S
    omega
  have hr : (remaining p v).card ≤ 11 := by
    unfold remaining
    exact card_image_le.trans hs.le
  have hn : (remaining p v).Nonempty := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<S.card by omega)
    exact ⟨v i,mem_image_of_mem v hi⟩
  choose! d hd using hf
  let T := (remaining p v).image d
  have ht : T.Nonempty := hn.image d
  let d₀ := T.min' ht
  let u (b : ℕ) := (d b-d₀).toNat
  let B := (remaining p v).image u
  have hz : 0∈B := by
    obtain ⟨b,hb,he⟩ := mem_image.mp (show d₀∈T from min'_mem T ht)
    exact mem_image.mpr ⟨b,hb,by simp [u,he]⟩
  obtain ⟨g,A,hg,h₀,hc,hgcd,hAB⟩ := primitive_offsets hz (card_image_le.trans hr)
  refine ⟨g,A,d₀,hg,h₀,hc,hgcd,?_⟩
  intro b hb
  obtain ⟨i,hi,he⟩ := hAB (u b) (mem_image_of_mem u hb)
  have hle : d₀ ≤ d b := min'_le T _ (mem_image_of_mem d hb)
  have hu : (u b:ℤ)=d b-d₀ := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
  rw [he,Nat.cast_mul] at hu
  refine ⟨i,hi,?_⟩
  rw [show d₀+i*(g:ℤ)=d b by omega]
  exact hd b hb

#check primitive_offsets
#print axioms primitive_offsets
#check normalize_fold
#print axioms normalize_fold

end GB18.Orbit
