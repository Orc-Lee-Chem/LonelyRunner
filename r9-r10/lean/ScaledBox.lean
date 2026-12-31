import UnitResonance

/-! Open boxes in aligned coordinates measured in mesh steps.
A signed integer height makes the same linear estimate valid for an
empty box, which lets the two sides share a single rounding error. -/
noncomputable section
namespace GB18.GeneralArc
open Finset GB18.Mesh GB18.Triangle
open scoped Classical
set_option maxHeartbeats 1400000

variable {p M u v z j K : ℕ} {a b c : ℤ} {s d t g : ℝ}

def strip (p u z : ℕ) (s : ℝ) (a c : ℤ) (g L t : ℝ) (k : ℤ) :=
  (range p).filter (fun j =>
    between a (ph p u s j) (L*g) ((L+5)*g) ∧
    between c (ph p z s j) t (t+(L+k)*g))

theorem center_strip {e : ℤ} {l : ℝ} (hg : g = 1/(M:ℝ)) (he : |e|=1)
    (h : j ∈ centerOpen p M K u
      ((e:ℝ)*(l+(K:ℝ)*g/2)-(u:ℝ)*s/p)) :
    between e (ph p u s j) l (l+(K:ℝ)*g) := by
  obtain ⟨_,n,hn⟩ := mem_filter.mp h
  rw [show (K:ℝ)/(2*M) = (K:ℝ)*g/2 by rw [hg];ring] at hn
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hn
  have hx : ph p u s j = (u:ℝ)*j/p+u*s/p := by unfold ph; ring
  rcases sign_cases he with rfl|rfl
  · refine ⟨n,?_⟩
    push_cast at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂,hx]
  · refine ⟨-n,?_⟩
    push_cast at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂,hx]

theorem strip_lower (hp : 0 < p) (hM : 400 ≤ M) (hg : g = 1/(M:ℝ))
    (hu : free2 p M u z) (ha : |a|=1) (hc : |c|=1) (s t : ℝ)
    (L k : ℤ) (hL : L+k ≤ 40) :
    (4*((L:ℝ)+k)-5)*p ≤ (M:ℝ)^2*(strip p u z s a c g L t k).card := by
  by_cases hk : 2 ≤ L+k
  · let H := (L+k).toNat
    have hH : (H:ℝ) = L+(k:ℝ) := by
      have h₀ : (H:ℤ) = L+k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h₀
    have hH' : 2 ≤ H := by unfold H;omega
    have hHm : H < M := by unfold H;omega
    let x := (a:ℝ)*((L:ℝ)*g+5*g/2)-(u:ℝ)*s/p
    let y := (c:ℝ)*(t+(H:ℝ)*g/2)-(z:ℝ)*s/p
    have hr := open_pair (K:=5) hp (by decide) (by omega) hH' hHm hu x y
    have hsub : centerOpen p M 5 u x ∩ centerOpen p M H z y ⊆ strip p u z s a c g L t k := by
      intro j hj
      obtain ⟨hju,hjz⟩ := mem_inter.mp hj
      have hj' : j ∈ centerOpen p M 5 u ((a:ℝ)*(L*g+(5:ℕ)*g/2)-(u:ℝ)*s/p) := by
        simpa only [x,Nat.cast_ofNat] using hju
      obtain ⟨n,hn,hn'⟩ := center_strip (s:=s) (l:=L*g) hg ha hj'
      obtain ⟨i,hi,hi'⟩ := center_strip (s:=s) (l:=t) hg hc hjz
      rw [hH] at hi'
      refine mem_filter.mpr ⟨(mem_filter.mp hju).1,⟨n,hn,?_⟩,⟨i,hi,hi'⟩⟩
      push_cast at hn'
      linarith only [hn']
    have hcard := mul_le_mul_of_nonneg_left
      (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub)) (sq_nonneg (M:ℝ))
    apply le_trans _ (hr.trans hcard)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    push_cast
    linarith only [hH,show 0 ≤ 1/(H:ℝ) by positivity]
  · have hh : L+k ≤ 1 := by omega
    have hh' : (L:ℝ)+k ≤ 1 := by exact_mod_cast hh
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hh']) (by positivity))
      (by positivity)

theorem strip_disjoint {L L' : ℝ} {k : ℤ}
    (hg : 0<g) (hg' : 20*g ≤ 1/20) (hL : 0 ≤ L) (hL' : L'+5 ≤ 20)
    (h : L+5 ≤ L') :
    Disjoint (strip p u z s a c g L t k) (strip p u z s a c g L' t k) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨_,⟨n,hn,hn'⟩,_⟩ := mem_filter.mp hi
  obtain ⟨_,⟨m,hm,hm'⟩,_⟩ := mem_filter.mp hj
  have h₁ : (m:ℝ)<n := by linarith only [hn',hm,mul_le_mul_of_nonneg_right h hg.le]
  have h₂ : (n:ℝ)<m+1 := by
    linarith only [hn,hm',hg',mul_nonneg hL hg.le,mul_le_mul_of_nonneg_right hL' hg.le]
  have h₃ : m<n := by exact_mod_cast h₁
  have h₄ : n<m+1 := by exact_mod_cast h₂
  omega

end GB18.GeneralArc
