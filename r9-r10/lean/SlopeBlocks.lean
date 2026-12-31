import JointBound

/-! A common count for anchor blocks. Within each complete block of b integers,
for each possible label at the first coordinate we round once within the block.
Only the last block using a given label can fail. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 1200000
variable {p u v a b : ℕ} {V x y r σ : ℤ} {s : ℝ}

theorem slope_integer_point (hp : 0<p) (hu : u.Coprime p) (hb : b.Coprime p)
    (he : (p:ℤ) ∣ (b:ℤ)*V-a*u) (hr : (a:ℤ)*x-b*y=p*r)
    (hx : |(x:ℝ)+u*s| ≤ (p:ℝ)/20) (hy : |(y:ℝ)+V*s| ≤ (p:ℝ)/20) :
    badPoint p s u (gridResidue u p x) x ∧ badPoint p s V (gridResidue u p x) y := by
  obtain ⟨d,hd⟩ := gridResidue_solution u p hu hp x
  obtain ⟨e,he⟩ := he
  refine ⟨⟨gridResidue_lt _ _ hp _,⟨d,by omega⟩,by simpa using hx⟩,
    gridResidue_lt _ _ hp _,?_,hy⟩
  apply cancel_integer hb
  refine ⟨(a:ℤ)*d+e*gridResidue u p x+r,?_⟩
  linear_combination (a:ℤ)*hd+(gridResidue u p x:ℤ)*he+hr

theorem slope_round (hc : a.Coprime b) (hb : 0<b) (p : ℕ) (x r : ℤ) :
    ∃ y : ℤ, (a:ℤ)*(x+gridResidue a b (p*r-(a:ℤ)*x))-b*y=p*r := by
  obtain ⟨y,hy⟩ := gridResidue_solution a b hc hb ((p:ℤ)*r-a*x)
  exact ⟨y,by linear_combination hy⟩

theorem slope_box_count {ι : Type} {I : Finset ι} {X R : ι → ℤ}
    (hp : 0<p) (hu : u.Coprime p) (hc : a.Coprime b) (hb : 0<b) (hb' : b.Coprime p)
    (hσ : |σ|=1) (hs : (p:ℤ) ∣ (b:ℤ)*σ*v-a*u)
    (hx : ∀ i ∈ I, ∀ t : ℕ, t<b → |((X i+(t:ℤ):ℤ):ℝ)+u*s| ≤ (p:ℝ)/20)
    (hr : ∀ i ∈ I, |(a:ℝ)*X i-p*R i+b*((σ*v:ℤ):ℝ)*s| ≤ (b:ℝ)*p/20)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, X i < X j → X i+b ≤ X j)
    (hinj : ∀ i ∈ I, ∀ j ∈ I, X i = X j → R i = R j → i=j) :
    I.card ≤ (arc 20 p s u ∩ arc 20 p s v).card + ((a+b)/10+1) := by
  let V := σ*v
  let T := fun i => gridResidue a b (p*R i-(a:ℤ)*X i)
  let A := fun i => X i+(T i:ℤ)
  let Y := fun i => (slope_round hc hb p (X i) (R i)).choose
  let F := fun i => gridResidue u p (A i)
  let ok := fun i => |(Y i:ℝ)+V*s| ≤ (p:ℝ)/20
  have he : (p:ℤ) ∣ (b:ℤ)*V-a*u := by simpa [V,mul_assoc] using hs
  have ht (i) : T i < b := gridResidue_lt _ _ hb _
  have ha (i) : X i ≤ A i ∧ A i < X i+b := by
    unfold A
    have := ht i
    omega
  have hy (i) : (a:ℤ)*A i-b*Y i=p*R i := (slope_round hc hb p (X i) (R i)).choose_spec
  have hpt (i) (hi : i ∈ I) (ho : ok i) :
      badPoint p s u (F i) (A i) ∧ badPoint p s V (F i) (Y i) :=
    slope_integer_point hp hu hb' he (hy i) (hx i hi (T i) (ht i)) ho
  have hgood : (I.filter ok).card ≤ (arc 20 p s u ∩ arc 20 p s v).card := by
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
      have hA := bad_unique hxi hxj
      have hY := bad_unique hyi hyj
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
      |(a:ℝ)*X i-(p:ℝ)*R i+(b:ℝ)*V*s| ≤ (b:ℝ)*p/20 := hr i hi
  have hfail (i) (hi : i ∈ I) (ho : ¬ok i) (j) (hj : j ∈ I)
      (h : X i < X j) (hR : R i = R j) : False := by
    have h₁ := (abs_le.mp (hr' i hi)).1
    have h₂ := (abs_le.mp (hr' j hj)).2
    rw [← hR] at h₂
    have h₃ : (a:ℝ)*A i-b*Y i=(p:ℝ)*R i := by exact_mod_cast hy i
    have h₄ : (X i:ℝ) ≤ A i := by exact_mod_cast (ha i).1
    have h₅ : (A i:ℝ) ≤ X j := by exact_mod_cast (ha i).2.le.trans (hsep i hi j hj h)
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
      |(X i:ℝ)+u*s| ≤ (p:ℝ)/20 := by simpa using hx i hi 0 hb
  have hbad : B.card ≤ (a+b)/10+1 := by
    rw [← card_image_of_injOn hiR]
    apply labels_card
    intro r hr t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have hi' := (mem_filter.mp hi).1
    have hj' := (mem_filter.mp hj).1
    have h₁ := abs_le.mp (hbound i hi')
    have h₂ := abs_le.mp (hbound j hj')
    have h₃ := abs_le.mp (hr' i hi')
    have h₄ := abs_le.mp (hr' j hj')
    have hh : |10*((R i:ℝ)-R j)| ≤ (a:ℝ)+b := by
      have h₅ := mul_le_mul_of_nonneg_left (show (X i:ℝ)-X j ≤ (p:ℝ)/10 by
        linarith only [h₁.2,h₂.1]) (Nat.cast_nonneg a)
      have h₆ := mul_le_mul_of_nonneg_left (show (X j:ℝ)-X i ≤ (p:ℝ)/10 by
        linarith only [h₂.2,h₁.1]) (Nat.cast_nonneg a)
      rw [abs_le]
      constructor <;> apply le_of_mul_le_mul_left _ hpR <;>
        linarith only [h₃.1,h₃.2,h₄.1,h₄.2,h₅,h₆]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10)] at hh
    exact_mod_cast hh
  have := card_filter_add_card_filter_not (s:=I) ok
  unfold B at hbad
  omega

#check slope_integer_point
#print axioms slope_integer_point
#check slope_round
#print axioms slope_round
#check slope_box_count
#print axioms slope_box_count

end GB18.Multi
