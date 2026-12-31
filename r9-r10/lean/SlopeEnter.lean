import SlopeInner

/-! The only excess over the available inner points is a short interval
in drift phase for each outer depth. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 1200000
variable {p u v w a b j l h : ℕ} {σ e x y r d : ℤ} {s : ℝ}

def slopeEntry (p a b : ℕ) (e d : ℤ) (s : ℝ) (l : ℕ) : Prop :=
  ∃ r : ℤ,
    -(a:ℝ)*b*(l+1) ≤ (p:ℝ)*(((a:ℝ)+b)/20+(e:ℝ)*d*s-r) ∧
    (p:ℝ)*(((a:ℝ)+b)/20+(e:ℝ)*d*s-r) ≤
      (a:ℝ)*b*(2*l+((p/4000+1:ℕ):ℝ))

theorem slope_entry_or_depth
    (hb : 0<b) (hs : (b:ℤ)*σ*v=(a:ℤ)*u+p*d)
    (hm : SlopeMark p u a b s e (σ*v) j x y r l) :
    slopeEntry p a b e d s l ∨
    (a:ℝ)*(3*l+((p/4000+1:ℕ):ℝ))-(p:ℝ)/20 ≤ (y:ℝ)+(e:ℝ)*((σ*v:ℤ):ℝ)*s := by
  have he : (b:ℝ)*((σ*v:ℤ):ℝ)=(a:ℝ)*u+(p:ℝ)*d := by
    rw [mul_assoc] at hs
    exact_mod_cast hs
  have hr : (a:ℝ)*x-(b:ℝ)*y=(p:ℝ)*r := by exact_mod_cast hm.det
  have ht : (p:ℝ)*(((a:ℝ)+b)/20+(e:ℝ)*d*s-r) =
      (b:ℝ)*((y:ℝ)+(e:ℝ)*((σ*v:ℤ):ℝ)*s+(p:ℝ)/20) -
      (a:ℝ)*((x:ℝ)+(e:ℝ)*u*s-(p:ℝ)/20) := by
    linear_combination hr - ((e:ℝ)*s)*he
  by_cases h : (p:ℝ)*(((a:ℝ)+b)/20+(e:ℝ)*d*s-r) ≤
      (a:ℝ)*b*(2*l+((p/4000+1:ℕ):ℝ))
  · left
    refine ⟨r,?_,h⟩
    linarith only [ht,mul_le_mul_of_nonneg_left hm.hi.le (Nat.cast_nonneg a),
      mul_le_mul_of_nonneg_left (abs_le.mp hm.good).1 (Nat.cast_nonneg b)]
  · right
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<b by positivity)
    linarith only [ht,not_le.mp h,mul_le_mul_of_nonneg_left hm.lo (Nat.cast_nonneg a)]

theorem slope_charge (hp : p.Prime) (hp' : 160000 ≤ p) (hu : u.Coprime p)
    (hf : free2 p 400 u w) (hb : 0<b) (hb' : b≤9) (he : |e|=1) (hσ : |σ|=1)
    (hs : (b:ℤ)*σ*v=(a:ℤ)*u+p*d) (hm : SlopeMark p u a b s e (σ*v) j x y r l) :
    l ≤ (innerSide p s u v w e).card ∨ slopeEntry p a b e d s l := by
  rcases slope_entry_or_depth hb hs hm with h|h
  · exact Or.inr h
  left
  obtain ⟨h₀,hh₀,hn⟩ := slope_missing_shift hp.pos hu hf hb (by omega)
  have hbp : b.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hb hd; omega)).symm
  have hs' : (p:ℤ) ∣ (b:ℤ)*σ*v-a*u := ⟨d,by omega⟩
  apply slope_inner_series hp.pos hu hb he hn (x-(b:ℤ)*(l+1))
  intro i hi
  let X := x-(b:ℤ)*(l+1)-b*i
  let Y := y-(a:ℤ)*(l+1)-a*i
  have hR : (a:ℤ)*X-b*Y=p*r := by
    unfold X Y
    linear_combination hm.det
  apply slope_signed_inside hp.pos hu hbp hσ hs' he hR
  · have hi' : (i:ℝ)+1 ≤ 2*l + ((p/4000+1:ℕ):ℝ) := by
      exact_mod_cast (show i+1 ≤ 2*l + (p/4000+1) by omega)
    unfold X
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_one]
    linarith only [hm.lo,slope_inner_room hp' hb' hm.bound,
      mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg b)]
  · unfold X
    push_cast
    linarith only [hm.hi,mul_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b) (Nat.cast_nonneg i)]
  · rw [abs_le]
    unfold Y
    push_cast at h ⊢
    have hi' : (i:ℝ)+1 ≤ 2*l + ((p/4000 : ℕ):ℝ)+1 := by
      exact_mod_cast (show i+1 ≤ 2*l + p/4000+1 by omega)
    constructor
    · linarith only [h,mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg a)]
    · have h₁ : (0:ℝ) ≤ (a:ℝ)*((l:ℝ)+1+i) := by positivity
      have h₂ := (abs_le.mp hm.good).2
      push_cast at h₂
      linarith only [h₁,h₂]

theorem slope_outer_small (hp : p.Prime) (hp' : 160000 ≤ p) (hu : u.Coprime p)
    (hf : free2 p 400 u w) (hc : a.Coprime b) (hab : a≤b) (hb : 0<b) (hb' : b≤9)
    (he : |e|=1) (hσ : |σ|=1) (hs : (b:ℤ)*σ*v=(a:ℤ)*u+p*d) (s : ℝ) :
    (outerSide p s u v e).card ≤ (innerSide p s u v w e).card+1+
      ((range (p/(100*b))).filter (fun i => slopeEntry p a b e d s (i+1))).card := by
  let A := outerSide p s u v e
  let M := (innerSide p s u v w e).card
  let Z := (range (p/(100*b))).filter (fun i => slopeEntry p a b e d s (i+1))
  obtain ⟨X,Y,R,L,h⟩ := slope_mark_all hp.pos hu hb he hσ (show (p:ℤ) ∣ (b:ℤ)*σ*v-a*u from
    ⟨d,by omega⟩) s
  have hi : Set.InjOn L (A:Set ℕ) := by
    intro i hi j hj hij
    apply (h i hi).identify hc (h j hj) _ hij
    have hR := (h i hi).span hp.pos (h j hj)
    have hR' : |R i - R j| < 1 := by omega
    rw [abs_lt] at hR'
    omega
  have h₁ : (A.filter (fun i => L i ≤ M)).card ≤ M+1 := by
    rw [← card_range (M+1)]
    apply card_le_card_of_injOn L
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
    · exact fun _ hi' _ hj' => hi (mem_filter.mp hi').1 (mem_filter.mp hj').1
  have h₂ : (A.filter (fun i => ¬ L i ≤ M)).card ≤ Z.card := by
    apply card_le_card_of_injOn (fun i => L i-1)
    · intro i hi
      obtain ⟨hi,hM⟩ := mem_filter.mp hi
      have hl := (Nat.le_div_iff_mul_le (by positivity : 0<100*b)).mpr
        (show L i*(100*b) ≤ p by rw [mul_comm]; exact (h i hi).bound)
      have hh := (slope_charge hp hp' hu hf hb hb' he hσ hs (h i hi)).resolve_left hM
      change L i-1 ∈ Z
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [show L i-1+1=L i by omega]⟩
    · intro i hi' j hj' hij
      obtain ⟨hi',hM⟩ := mem_filter.mp hi'
      obtain ⟨hj',hM'⟩ := mem_filter.mp hj'
      change L i-1=L j-1 at hij
      exact hi hi' hj' (by omega)
  exact (card_filter_add_card_filter_not (s:=A) (fun i => L i ≤ M)).symm.le.trans
    (Nat.add_le_add h₁ h₂)

#check slopeEntry
#print axioms slopeEntry
#check slope_entry_or_depth
#print axioms slope_entry_or_depth
#check slope_charge
#print axioms slope_charge
#check slope_outer_small
#print axioms slope_outer_small

end GB18.Multi
