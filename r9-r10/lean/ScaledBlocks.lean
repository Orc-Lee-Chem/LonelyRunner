import ScaledLines

/-! A common count for anchor blocks. Within each complete block of b integers,
for each possible label at the first coordinate we round once within the block.
Only the last block using a given label can fail. -/
namespace GB18.Multi.Scaled
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 1200000
variable {N K p u v a b : ℕ} {V x y r σ : ℤ} {s : ℝ}

theorem slope_integer_point (hp : 0<p) (hu : u.Coprime p) (hb : b.Coprime p)
    (he : (p:ℤ) ∣ (b:ℤ)*V-a*u) (hr : (a:ℤ)*x-b*y=p*r)
    (hx : |(x:ℝ)+u*s| ≤ (p:ℝ)/(N:ℝ)) (hy : |(y:ℝ)+V*s| ≤ (p:ℝ)/(N:ℝ)) :
    badPoint N p s u (gridResidue u p x) x ∧ badPoint N p s V (gridResidue u p x) y := by
  obtain ⟨d,hd⟩ := gridResidue_solution u p hu hp x
  obtain ⟨e,he⟩ := he
  refine ⟨⟨gridResidue_lt _ _ hp _,⟨d,by omega⟩,by simpa using hx⟩,
    gridResidue_lt _ _ hp _,?_,hy⟩
  apply cancel_integer hb
  refine ⟨(a:ℤ)*d+e*gridResidue u p x+r,?_⟩
  linear_combination (a:ℤ)*hd+(gridResidue u p x:ℤ)*he+hr

theorem slope_box_count (hN : 20 ≤ N) (hK : 2*(a+b)<K*N) {ι : Type} {I : Finset ι} {X R : ι → ℤ}
    (hp : 0<p) (hu : u.Coprime p) (hc : a.Coprime b) (hb : 0<b) (hb' : b.Coprime p)
    (hσ : |σ|=1) (hs : (p:ℤ) ∣ (b:ℤ)*σ*v-a*u)
    (hx : ∀ i ∈ I, ∀ t : ℕ, t<b → |((X i+(t:ℤ):ℤ):ℝ)+u*s| ≤ (p:ℝ)/(N:ℝ))
    (hr : ∀ i ∈ I, |(a:ℝ)*X i-p*R i+b*((σ*v:ℤ):ℝ)*s| ≤ (b:ℝ)*p/(N:ℝ))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, X i < X j → X i+b ≤ X j)
    (hinj : ∀ i ∈ I, ∀ j ∈ I, X i = X j → R i = R j → i=j) :
    I.card ≤ (arc N p s u ∩ arc N p s v).card + (K) := by
  let V := σ*v
  let T := fun i => gridResidue a b (p*R i-(a:ℤ)*X i)
  let A := fun i => X i+(T i:ℤ)
  let Y := fun i => (slope_round hc hb p (X i) (R i)).choose
  let F := fun i => gridResidue u p (A i)
  let ok := fun i => |(Y i:ℝ)+V*s| ≤ (p:ℝ)/(N:ℝ)
  have he : (p:ℤ) ∣ (b:ℤ)*V-a*u := by simpa [V,mul_assoc] using hs
  have ht (i) : T i < b := gridResidue_lt _ _ hb _
  have ha (i) : X i ≤ A i ∧ A i < X i+b := by
    unfold A
    have := ht i
    omega
  have hy (i) : (a:ℤ)*A i-b*Y i=p*R i := (slope_round hc hb p (X i) (R i)).choose_spec
  have hpt (i) (hi : i ∈ I) (ho : ok i) :
      badPoint N p s u (F i) (A i) ∧ badPoint N p s V (F i) (Y i) :=
    slope_integer_point hp hu hb' he (hy i) (hx i hi (T i) (ht i)) ho
  have hgood : (I.filter ok).card ≤ (arc N p s u ∩ arc N p s v).card := by
    apply card_le_card_of_injOn F
    · intro i hi
      obtain ⟨hi,ho⟩ := mem_filter.mp hi
      obtain ⟨hx,hy⟩ := hpt i hi ho
      exact mem_inter.mpr ⟨(bad_point_iff hp).mpr ⟨_,hx⟩,(signed_bad_iff hp hσ).mpr ⟨_,hy⟩⟩
    · intro i hi j hj hf
      obtain ⟨hi,ho⟩ := mem_filter.mp hi
      obtain ⟨hj,ho'⟩ := mem_filter.mp hj
      obtain ⟨hxi,hyi⟩ := hpt i hi ho
      obtain ⟨hxj,hyj⟩ := hpt j hj ho'
      rw [hf] at hxi hyi
      have hA := bad_unique hN hxi hxj
      have hY := bad_unique hN hyi hyj
      apply hinj i hi j hj
      · have := ha i
        have := ha j
        rcases lt_trichotomy (X i) (X j) with h|h|h
        · have := hsep i hi j hj h
          omega
        · exact h
        · have := hsep j hj i hi h
          omega
      · apply mul_left_cancel₀ (show (p:ℤ)≠0 by omega)
        rw [← hy i,← hy j,hA,hY]
  have hpR : (0:ℝ)<p := by positivity
  have hbR : (0:ℝ)<b := by positivity
  have hr' (i) (hi : i ∈ I) :
      |(a:ℝ)*X i-(p:ℝ)*R i+(b:ℝ)*V*s| ≤ (b:ℝ)*p/(N:ℝ) := hr i hi
  have hfail (i) (hi : i ∈ I) (ho : ¬ok i) (j) (hj : j ∈ I)
      (h : X i < X j) (hR : R i = R j) : False := by
    have h₁ := (abs_le.mp (hr' i hi)).1
    have h₂ := (abs_le.mp (hr' j hj)).2
    rw [← hR] at h₂
    have h₃ : (a:ℝ)*A i-b*Y i=(p:ℝ)*R i := by exact_mod_cast hy i
    have h₄ : (X i:ℝ) ≤ A i := by exact_mod_cast (ha i).1
    have h₅ : (A i:ℝ) ≤ X j := by exact_mod_cast (ha i).2.le.trans (hsep i hi j hj h)
    rw [mul_div_assoc] at h₁ h₂
    apply ho
    unfold ok
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_left _ hbR
      linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg a)]
    · apply le_of_mul_le_mul_left _ hbR
      linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg a)]
  let B := I.filter (fun i => ¬ok i)
  have hiR : Set.InjOn R (B:Set ι) := by
    intro i hi j hj h
    obtain ⟨hi,ho⟩ := mem_filter.mp hi
    obtain ⟨hj,ho'⟩ := mem_filter.mp hj
    rcases lt_trichotomy (X i) (X j) with h'|h'|h'
    · exact (hfail i hi ho j hj h' h).elim
    · exact hinj i hi j hj h' h
    · exact (hfail j hj ho' i hi h' h.symm).elim
  have hbound (i) (hi : i ∈ I) :
      |(X i:ℝ)+u*s| ≤ (p:ℝ)/(N:ℝ) := by simpa using hx i hi 0 hb
  have hbad : B.card ≤ K := by
    rw [← card_image_of_injOn hiR]
    apply labels_card hK
    intro r hr t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have hi' := (mem_filter.mp hi).1
    have hj' := (mem_filter.mp hj).1
    have h₁ := abs_le.mp (hbound i hi')
    have h₂ := abs_le.mp (hbound j hj')
    have h₃ := abs_le.mp (hr' i hi')
    have h₄ := abs_le.mp (hr' j hj')
    have hN' : (0:ℝ)<N := by positivity
    have hh : (N:ℝ)*|(R i:ℝ)-R j| ≤ 2*((a:ℝ)+b) := by
      have h₅ := mul_le_mul_of_nonneg_left (show (X i:ℝ)-X j ≤ 2*((p:ℝ)/N) by
        linarith only [h₁.2,h₂.1]) (Nat.cast_nonneg a)
      have h₆ := mul_le_mul_of_nonneg_left (show (X j:ℝ)-X i ≤ 2*((p:ℝ)/N) by
        linarith only [h₂.2,h₁.1]) (Nat.cast_nonneg a)
      have h₇ : |(R i:ℝ)-R j| ≤ 2*((a:ℝ)+b)/N := by
        rw [abs_le, mul_div_assoc, add_div]
        simp only [mul_div_assoc] at h₃ h₄
        constructor <;> apply le_of_mul_le_mul_left _ hpR <;>
          linarith only [h₃.1,h₃.2,h₄.1,h₄.2,h₅,h₆,
            show (a:ℝ)*(p/N) = p*((a:ℝ)/N) by ring,
            show (b:ℝ)*(p/N) = p*((b:ℝ)/N) by ring]
      rw [mul_comm]
      exact (le_div_iff₀ hN').mp h₇
    exact_mod_cast hh
  have := card_filter_add_card_filter_not (s:=I) ok
  unfold B at hbad
  omega

end GB18.Multi.Scaled
