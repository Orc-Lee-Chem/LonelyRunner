import SlopeMark
import SlopeShift
import SlopeBlocks

/-! A depth l in the outer strip can be charged against l points of the
corresponding inner side, unless the other bad arc has an endpoint nearby. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 1200000
variable {p u v w a b j l h : ℕ} {σ e V x y r d : ℤ} {s : ℝ}

theorem slope_signed_step (hp : 0<p) (hu : u.Coprime p)
    (he : |e|=1) (hn : ∀ z : ℤ, 10*|z| ≤ p → ¬ (p:ℤ) ∣ z*u-(b:ℤ)*w*h)
    (hx : gridResidue u p (e*x) ∈ arc 20 p s w)
    (hy : gridResidue u p (e*(x-(b:ℤ)*h)) ∈ arc 20 p s w) : False := by
  have hh (m : ℤ) (hm : gridResidue u p m ∈ arc 20 p s w)
      (hm' : gridResidue u p (m+(b:ℤ)*h) ∈ arc 20 p s w) : False :=
    slope_no_repeat hp hu hn (m:=m) (s:=s) 0 (by simpa using hm) (by simpa using hm')
  rcases slope_sign he with rfl|rfl
  · apply hh (1*(x-(b:ℤ)*h)) hy
    rwa [show (1:ℤ)*(x-(b:ℤ)*h)+(b:ℤ)*h=1*x by ring]
  · apply hh (-1*x) hx
    rwa [show (-1:ℤ)*x+(b:ℤ)*h=(-1)*(x-(b:ℤ)*h) by ring]

theorem slope_inner_series (hp : 0<p) (hu : u.Coprime p) (hb : 0<b)
    (he : |e|=1) (hn : ∀ z : ℤ, 10*|z| ≤ p → ¬ (p:ℤ) ∣ z*u-(b:ℤ)*w*h)
    (x : ℤ)
    (hh : ∀ i : ℕ, i<2*l+h →
      let X := e*(x-(b:ℤ)*i)
      let F := gridResidue u p X
      badPoint p s u F X ∧ 0 < (e:ℝ)*((X:ℝ)+u*s) ∧ F ∈ arc 20 p s v) :
    l ≤ (innerSide p s u v w e).card := by
  let X := fun i : ℕ => e*(x-(b:ℤ)*i)
  let F := fun i => gridResidue u p (X i)
  let Z := fun i => F i ∈ arc 20 p s w
  let I := range (2*l+h)
  have hbad : 2*(I.filter Z).card ≤ 2*l+h+h := by
    apply slope_crowding (filter_subset ..)
    intro i hi hi'
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hi').2
    apply slope_signed_step hp hu he hn (x:=x-(b:ℤ)*i) (s:=s) h₁
    rw [show x-(b:ℤ)*i-b*h=x-(b:ℤ)*(i+h:ℕ) by push_cast; ring]
    exact h₂
  have hgood : (I.filter (fun i => ¬Z i)).card ≤ (innerSide p s u v w e).card := by
    apply card_le_card_of_injOn F
    · intro i hi
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      obtain ⟨hx,hi',hv⟩ := hh i (mem_range.mp hi)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨(bad_point_iff hp).mpr ⟨_,hx⟩,hv⟩,
        hz⟩,X i,hx,hi'⟩
    · intro i hi j hj hf
      have h₁ : badPoint p s u (F i) (X i) := (hh i (mem_range.mp (mem_filter.mp hi).1)).1
      have h₂ : badPoint p s u (F j) (X j) := (hh j (mem_range.mp (mem_filter.mp hj).1)).1
      rw [hf] at h₁
      have h₃ := mul_left_cancel₀ (show e ≠ 0 by intro h; simp [h] at he)
        (show e*(x-(b:ℤ)*i) = e*(x-(b:ℤ)*j) from bad_unique h₁ h₂)
      have := mul_left_cancel₀ (show (b:ℤ) ≠ 0 by omega)
        (show (b:ℤ)*i=b*(j:ℤ) by omega)
      omega
  have hs := card_filter_add_card_filter_not (s:=I) Z
  have hI : I.card=2*l+h := card_range _
  omega

theorem slope_inner_room (hp : 160000 ≤ p) (hb : b≤9) (hl : 100*b*l ≤ p) :
    (b:ℝ)*(2*l+((p/4000+1:ℕ):ℝ)) < (p:ℝ)/20 := by
  have hh := Nat.mul_le_mul_right (p/4000+1) hb
  have h' : 20*(b*(2*l+(p/4000+1))) < p := by
    rw [mul_add b]
    have h₁ : b*(2*l)=2*b*l := by ring
    have h₂ : 100*b*l=50*(2*b*l) := by ring
    omega
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<20),mul_comm _ 20]
  exact_mod_cast h'

theorem slope_signed_inside (hp : 0<p) (hu : u.Coprime p) (hb : b.Coprime p)
    (hσ : |σ|=1) (hs : (p:ℤ) ∣ (b:ℤ)*σ*v-a*u) (he : |e|=1)
    (hr : (a:ℤ)*x-b*y=p*r)
    (hx : 0 < (x:ℝ)+(e:ℝ)*u*s)
    (hx' : (x:ℝ)+(e:ℝ)*u*s ≤ (p:ℝ)/20)
    (hy : |(y:ℝ)+(e:ℝ)*((σ*v:ℤ):ℝ)*s| ≤ (p:ℝ)/20) :
    let F := gridResidue u p (e*x)
    badPoint p s u F (e*x) ∧ 0 < (e:ℝ)*(((e*x:ℤ):ℝ)+u*s) ∧ F ∈ arc 20 p s v := by
  have heR : (e:ℝ)*e=1 := by exact_mod_cast slope_sign_sq he
  have hh : (a:ℤ)*(e*x)-b*(e*y)=p*(e*r) := by linear_combination e*hr
  have h₁ : (e:ℝ)*(((e*x:ℤ):ℝ)+u*s) = (x:ℝ)+(e:ℝ)*u*s := by
    rw [Int.cast_mul]
    linear_combination (x:ℝ)*heR
  have h₂ : |((e*x:ℤ):ℝ)+u*s| ≤ (p:ℝ)/20 := by
    rw [← one_mul |((e*x:ℤ):ℝ)+u*s|,← show |(e:ℝ)|=1 by exact_mod_cast he,
      ← abs_mul,h₁,abs_of_pos hx]
    exact hx'
  have h₃ : |((e*y:ℤ):ℝ)+((σ*v:ℤ):ℝ)*s| ≤ (p:ℝ)/20 := by
    rw [← one_mul |((e*y:ℤ):ℝ)+((σ*v:ℤ):ℝ)*s|,← show |(e:ℝ)|=1 by exact_mod_cast he,
      ← abs_mul]
    rw [show (e:ℝ)*(((e*y:ℤ):ℝ)+((σ*v:ℤ):ℝ)*s)=(y:ℝ)+(e:ℝ)*((σ*v:ℤ):ℝ)*s by
      rw [Int.cast_mul]
      linear_combination (y:ℝ)*heR]
    exact hy
  obtain ⟨hu',hv'⟩ := slope_integer_point hp hu hb (a:=a) (by simpa [mul_assoc] using hs) hh h₂ h₃
  exact ⟨hu',by rw [h₁]; exact hx,(signed_bad_iff hp hσ).mpr ⟨_,hv'⟩⟩

#check slope_signed_step
#print axioms slope_signed_step
#check slope_inner_series
#print axioms slope_inner_series
#check slope_inner_room
#print axioms slope_inner_room
#check slope_signed_inside
#print axioms slope_signed_inside

end GB18.Multi
