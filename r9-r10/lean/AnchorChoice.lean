import AnchorGraph
import PrimitiveSlope

/-! Choose a maximum among the absolute slopes from a common origin.
All ratios, signs and integer drifts are chosen before the phase. -/
namespace GB18.Anchor
open Finset GB18.Mesh GB18.Multi GB18.DoubleStar PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 800000
variable {p u v w : ℕ}

def fraction (p u v a b : ℕ) : Prop :=
  0 < a ∧ a ≤ 9 ∧ 0 < b ∧ b ≤ 9 ∧
    ∃ σ : ℤ, |σ|=1 ∧ (p:ℤ) ∣ (b:ℤ)*σ*v-a*u

theorem small_fraction (hp : 10 ≤ p) (hu : u.Coprime p) (hv : v.Coprime p)
    (h : ¬free2 p 10 u v) :
    ∃ a b : ℕ, fraction p u v a b := by
  unfold free2 at h
  push Not at h
  obtain ⟨α,β,ha,hb,he,hn⟩ := h
  have ha' : α ≠ 0 := by
    intro h'
    rw [h',zero_mul,zero_add] at he
    have := GB18.Label.unit_coeff hp hv hb he
    tauto
  have hb' : β ≠ 0 := by
    intro h'
    rw [h',zero_mul,add_zero] at he
    have := GB18.Label.unit_coeff hp hu ha he
    tauto
  rw [← Int.natCast_natAbs] at ha hb
  exact ⟨α.natAbs,β.natAbs,by omega,by omega,by omega,by omega,axis_signed he⟩

theorem compare_fraction (hp : p.Prime) (hp' : 81 < p) {a b c d : ℕ}
    (hv : fraction p u v a b) (hw : fraction p u w c d)
    (hle : (c:ℝ)/d ≤ (a:ℝ)/b) :
    ∃ A B : ℕ, ∃ σ l : ℤ, 0<A ∧ A≤B ∧ B≤81 ∧ A.Coprime B ∧
      |σ|=1 ∧ (B:ℤ)*σ*w=(A:ℤ)*v+p*l := by
  obtain ⟨ha,ha',hb,hb',σ,hσ,hs⟩ := hv
  obtain ⟨hc,hc',hd,hd',τ,hτ,ht⟩ := hw
  have h₁ : c*b ≤ a*d := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hle
    exact_mod_cast hle
  have h₂ : a*d ≤ 81 := Nat.mul_le_mul ha' hd'
  have hσ₂ : σ*σ=1 := by
    have hh := sq_abs σ
    rw [hσ,one_pow,pow_two] at hh
    exact hh.symm
  have he : (p:ℤ) ∣ ((a*d:ℕ):ℤ)*(σ*τ)*w-((c*b:ℕ):ℤ)*v := by
    obtain ⟨s,hs⟩ := hs
    obtain ⟨t,ht⟩ := ht
    refine ⟨σ*(a*t-c*s),?_⟩
    push_cast
    linear_combination (σ*(a:ℤ))*ht - (σ*(c:ℤ))*hs + ((c:ℤ)*b*v)*hσ₂
  obtain ⟨A,B,hA,hAB,hB,hc,l,hl⟩ :=
    primitive_relation hp (by positivity) h₁ (h₂.trans_lt hp') he
  exact ⟨A,B,σ*τ,l,hA,hAB,hB.trans h₂,hc,by rw [abs_mul,hσ,hτ,mul_one],by omega⟩

variable {A : Finset (Fin 19)} {V : Fin 19 → ℕ} {z : Fin 19}

def shortSlopes (p : ℕ) (V : Fin 19 → ℕ) (A : Finset (Fin 19)) (o : Fin 19) :=
  ∀ i ∈ A.erase o, ∃ a b : ℕ, ∃ σ d : ℤ, 0<a ∧ a≤b ∧ b≤81 ∧ a.Coprime b ∧ |σ|=1 ∧
    (b:ℤ)*σ*V i=(a:ℤ)*V o+p*d

theorem choose_anchor (hp : p.Prime) (hp' : 81 < p) (hv : ∀ i ∈ A, ¬p ∣ V i)
    {x : Fin 19} (hx : x ∈ A) (hi : ∀ i ∈ A.erase x, ¬free2 p 10 (V x) (V i)) :
    ∃ o ∈ A, shortSlopes p V A o := by
  have hfr (i) (h : i ∈ A) : ∃ a b : ℕ, fraction p (V x) (V i) a b := by
    by_cases ht : i=x
    · subst i
      exact ⟨1,1,by decide,by decide,by decide,by decide,1,by norm_num,by simp⟩
    exact small_fraction (by omega) (hp.coprime_iff_not_dvd.mpr (hv x hx)).symm
      (hp.coprime_iff_not_dvd.mpr (hv i h)).symm (hi i (mem_erase.mpr ⟨ht,h⟩))
  choose! a b hf using hfr
  obtain ⟨o,ho,hmax⟩ := exists_max_image A (fun i => (a i:ℝ)/b i) ⟨x,hx⟩
  refine ⟨o,ho,?_⟩
  intro i hi'
  have hiA := (mem_erase.mp hi').2
  exact compare_fraction hp hp' (hf o ho) (hf i hiA) (hmax i hiA)


theorem anchor_slopes (hp : p.Prime) (hv : ∀ i, 0 < V i)
    (hm : (univ.filter (fun i => p ∣ V i)).card = 8)
    (hU : A ∪ {z} = units (N:=20) p V) (hd : Disjoint A {z})
    (h : separated (N:=20) p V A {z}) (htri : ThreeArc p) (hl : ¬ lonely 20 V) :
    ∃ o ∈ A, ∀ i ∈ A.erase o, ∃ a b : ℕ, ∃ σ d : ℤ, 0<a ∧ a≤b ∧ b≤81 ∧
      a.Coprime b ∧ |σ|=1 ∧ (b:ℤ)*σ*V i=(a:ℤ)*V o+p*d := by
  obtain ⟨x,hx,hi⟩ := isolated_vertex hp hv hm hU hd h htri hl
  have hp' : 160000 < p := h.large hp ⟨x,hx⟩ (singleton_nonempty z)
  exact choose_anchor hp (by omega) (fun _ hi' => nondiv_left hU hi') hx hi

#check small_fraction
#print axioms small_fraction
#check compare_fraction
#print axioms compare_fraction
#check choose_anchor
#print axioms choose_anchor
#check anchor_slopes
#print axioms anchor_slopes

end GB18.Anchor
