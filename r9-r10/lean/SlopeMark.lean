import SlopeSides
import Mathlib.Tactic.Choose

/-! Each hit in an outer strip gets an integer label and a depth index.
The pair determines the original shift. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 900000
variable {p u v a b j j' l l' : ℕ} {σ e V x y r x' y' r' : ℤ} {s : ℝ}

structure SlopeMark (p u a b : ℕ) (s : ℝ) (e V : ℤ) (j : ℕ) (x y r : ℤ) (l : ℕ) : Prop where
  sol : gridResidue u p (e*x) = j
  det : (a:ℤ)*x-b*y=p*r
  left : (p:ℝ)/20 < x+(e:ℝ)*u*s
  right : (x:ℝ)+(e:ℝ)*u*s ≤ 3*(p:ℝ)/50
  good : |(y:ℝ)+(e:ℝ)*V*s| ≤ (p:ℝ)/20
  lo : (p:ℝ)/20+b*(l:ℝ) ≤ x+(e:ℝ)*u*s
  hi : (x:ℝ)+(e:ℝ)*u*s < (p:ℝ)/20+b*((l:ℝ)+1)

theorem slope_mark (hp : 0<p) (hu : u.Coprime p) (hb : 0<b) (he : |e|=1)
    (hσ : |σ|=1) (hs : (p:ℤ) ∣ (b:ℤ)*σ*v-a*u) (hj : j ∈ outerSide p s u v e) :
    ∃ x y r l, SlopeMark p u a b s e (σ*v) j x y r l := by
  obtain ⟨hj,x,⟨k,hk⟩,hL,hU⟩ := mem_filter.mp hj
  obtain ⟨z,hz⟩ := (signed_bad_iff hp hσ).mp hj
  obtain ⟨m,hm⟩ := hz.2.1
  obtain ⟨d,hd⟩ := hs
  have hdet : (a:ℤ)*x-b*(e*z)=p*(e*((b:ℤ)*m-a*k-d*j)) := by
    linear_combination (e:ℤ)*((b:ℤ)*hm-(a:ℤ)*hk-(j:ℤ)*hd) - (a:ℤ)*x*slope_sign_sq he
  let L := ((x:ℝ)+(e:ℝ)*u*s-(p:ℝ)/20)/b
  have hbR : (0:ℝ)<b := by positivity
  have h₁ := (le_div_iff₀ hbR).mp (Nat.floor_le
    (show 0≤L by unfold L; exact div_nonneg (sub_nonneg.mpr hL.le) hbR.le))
  have h₂ := (div_lt_iff₀ hbR).mp (Nat.lt_floor_add_one L)
  refine ⟨x,e*z,_,⌊L⌋₊,solution_gridResidue u p hu hz.1 (e*x) k (by omega),hdet,hL,hU,
    ?_,by linarith only [h₁],by linarith only [h₂]⟩
  have h : ((e*z:ℤ):ℝ)+(e:ℝ)*((σ*v:ℤ):ℝ)*s =
      (e:ℝ)*((z:ℝ)+((σ*v:ℤ):ℝ)*s) := by push_cast; ring
  rw [h,abs_mul,show |(e:ℝ)|=1 by exact_mod_cast he,one_mul]
  exact hz.2.2

theorem slope_mark_all (hp : 0<p) (hu : u.Coprime p) (hb : 0<b) (he : |e|=1)
    (hσ : |σ|=1) (hs : (p:ℤ) ∣ (b:ℤ)*σ*v-a*u) (s : ℝ) :
    ∃ (X Y R : ℕ → ℤ) (L : ℕ → ℕ), ∀ j ∈ outerSide p s u v e,
      SlopeMark p u a b s e (σ*v) j (X j) (Y j) (R j) (L j) := by
  have h (j) : ∃ x y r l, j ∈ outerSide p s u v e →
      SlopeMark p u a b s e (σ*v) j x y r l := by
    by_cases hj : j ∈ outerSide p s u v e
    · obtain ⟨x,y,r,l,hm⟩ := slope_mark hp hu hb he hσ hs hj
      exact ⟨x,y,r,l,fun _ => hm⟩
    · exact ⟨0,0,0,0,fun h => (hj h).elim⟩
  choose X Y R L hh using h
  exact ⟨X,Y,R,L,hh⟩

theorem SlopeMark.bound (h : SlopeMark p u a b s e V j x y r l) : 100*b*l ≤ p := by
  have h' : 100*(b:ℝ)*l ≤ p := by linarith only [h.lo,h.right]
  exact_mod_cast h'

theorem SlopeMark.identify (hc : a.Coprime b)
    (h : SlopeMark p u a b s e V j x y r l)
    (h' : SlopeMark p u a b s e V j' x' y' r' l') (hr : r=r') (hl : l=l') : j=j' := by
  subst r' l'
  have hd : (b:ℤ) ∣ x-x' := by
    apply cancel_integer hc
    exact ⟨y-y',by linear_combination h.det-h'.det⟩
  have h₁ : |(x:ℝ)-x'| < (b:ℝ) := by
    rw [abs_lt]
    constructor <;> linarith only [h.lo,h.hi,h'.lo,h'.hi]
  have hx := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd (by exact_mod_cast h₁))
  rw [← h.sol,← h'.sol,hx]

theorem SlopeMark.span (hp : 0<p)
    (h : SlopeMark p u a b s e V j x y r l)
    (h' : SlopeMark p u a b s e V j' x' y' r' l') :
    100*|r-r'| ≤ (a:ℤ)+10*b := by
  have h₁ : 100*|x-x'| ≤ (p:ℤ) := by
    have h₁' : |100*((x:ℝ)-x')| ≤ p := by
      rw [abs_le]
      constructor <;> linarith only [h.left,h.right,h'.left,h'.right]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<100)] at h₁'
    exact_mod_cast h₁'
  have h₂ : 10*|y-y'| ≤ (p:ℤ) := by
    have h₂' : |10*((y:ℝ)-y')| ≤ p := by
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp h.good).1,(abs_le.mp h.good).2,
        (abs_le.mp h'.good).1,(abs_le.mp h'.good).2]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10)] at h₂'
    exact_mod_cast h₂'
  have ht := abs_sub ((a:ℤ)*(x-x')) ((b:ℤ)*(y-y'))
  rw [show (a:ℤ)*(x-x')-b*(y-y')=p*(r-r') by linear_combination h.det-h'.det,
    abs_mul,abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg p),
    abs_of_nonneg (Int.natCast_nonneg a),abs_of_nonneg (Int.natCast_nonneg b)] at ht
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<p by omega)
  linarith only [ht,mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg a),
    mul_le_mul_of_nonneg_left h₂ (Int.natCast_nonneg b)]

#check slope_mark
#print axioms slope_mark
#check slope_mark_all
#print axioms slope_mark_all
#check SlopeMark.bound
#print axioms SlopeMark.bound
#check SlopeMark.identify
#print axioms SlopeMark.identify
#check SlopeMark.span
#print axioms SlopeMark.span

end GB18.Multi
