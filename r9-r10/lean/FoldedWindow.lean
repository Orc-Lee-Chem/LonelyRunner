import Consecutive
import CircularSpacing

/-! The center preceding any target angle is at distance ≤ 181/1800. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {p : ℕ}


variable {u w : ℕ} {s : ℝ}
theorem escape_near (hp : 40000 ≤ p) (hu : u.Coprime p)
    (hf : free2 p 200 u w) (s y : ℝ) :
    ∃ m : ℤ, gridResidue u p m ∉ arc 20 p s w ∧
      y-91/1800 ≤ ((m:ℝ)+u*s)/p ∧ ((m:ℝ)+u*s)/p < y-1/20 := by
  let q := p/2000+1
  let x := (y-1/20)*p-u*s
  let m := ⌈x⌉-1-(q:ℤ)
  obtain ⟨i,hi,hout⟩ := consecutive_escape (by omega) hu hf s m
  refine ⟨m+i,hout,?_⟩
  have hr : (40000:ℝ) ≤ p := by exact_mod_cast hp
  have hp' : (0:ℝ) < p := by linarith
  have hq : 2000*(q:ℝ) ≤ p+2000 := by
    exact_mod_cast (show 2000*q ≤ p+2000 by unfold q; omega)
  have hi' : (i:ℝ) ≤ q := by exact_mod_cast (show i ≤ q from hi)
  have h₁ := Int.le_ceil x
  have h₂ := Int.ceil_lt_add_one x
  unfold x at h₁ h₂
  unfold m x
  push_cast
  rw [le_div_iff₀ hp',div_lt_iff₀ hp']
  constructor <;> linarith [Nat.cast_nonneg i (α:=ℝ)]

def drift (p u v : ℕ) (d : ℤ) :=
  (v:ℤ) = u+p*d ∨ -(v:ℤ) = u+p*d

theorem near_center (hp : 0 < p) (hu : u.Coprime p)
    {v : ℕ} {d m : ℤ} (hd : drift p u v d)
    (hv : gridResidue u p m ∈ arc 20 p s v) :
    ∃ l : ℤ, |((m:ℝ)+u*s)/p+d*s-l| ≤ 1/20 := by
  let j := gridResidue u p m
  obtain ⟨k,hk⟩ := gridResidue_solution u p hu hp m
  have hk' : (u:ℝ)*j-p*k=m := by exact_mod_cast hk
  obtain ⟨_,l,hl⟩ := mem_filter.mp hv
  have hl' : |(v:ℝ)*((j+s)/p)-l| ≤ 1/20 := by simpa [j] using hl
  have hp' : (0:ℝ) < p := by positivity
  have he : (u+p*(d:ℝ))*((j+s)/p) =
      ((m:ℝ)+u*s)/p+d*s + k + d*j := by
    field_simp
    linear_combination hk'
  rcases hd with hd|hd
  · have hv' : (v:ℝ) = u+p*(d:ℝ) := by exact_mod_cast hd
    rw [hv',he] at hl'
    refine ⟨l-k-d*j,?_⟩
    push_cast
    convert hl' using 2
    ring
  · have hv' : -(v:ℝ) = u+p*(d:ℝ) := by exact_mod_cast hd
    rw [← hv',neg_mul] at he
    refine ⟨-l-k-d*j,?_⟩
    push_cast
    rw [← abs_neg]
    convert hl' using 2
    linarith only [he]

variable {v : Fin 19 → ℕ} {A : Finset (Fin 19)} {z : Fin 19}
theorem covered_tight (hp : p.Prime) (hu : u.Coprime p)
    (hf : free2 p 200 u (v z)) (hs : safePhase 20 p v s)
    (hA : A ∪ {z} = units (N:=20) p v) (hl : ¬ lonely 20 v)
    (d : Fin 19 → ℤ) (hd : ∀ i ∈ A, drift p u (v i) (d i))
    (h₀ : ∃ i ∈ A, d i=0) :
    tight (A.image (fun i => Int.fract (-(d i:ℝ)*s))) := by
  intro y hy hy'
  by_cases h : y ≤ 181/1800
  · obtain ⟨i,hi,hz⟩ := h₀
    exact ⟨0,mem_image.mpr ⟨i,hi,by simp [hz]⟩,hy,by linarith⟩
  obtain ⟨m,hw,h₁,h₂⟩ := escape_near (square_pack hp.pos hf) hu hf s y
  let j := gridResidue u p m
  have ht := shift_cover hp.pos hs hA hl j (gridResidue_lt _ _ hp.pos _)
  have he : hits {z} (grid 20 p v s) j = 0 := by
    rw [hits,card_filter,sum_singleton,ite_eq_right (show j ∉ grid 20 p v s z from hw)]
  have hn : 0 < hits A (grid 20 p v s) j := by omega
  obtain ⟨i,hi⟩ := card_pos.mp hn
  obtain ⟨hi,hj⟩ := mem_filter.mp hi
  obtain ⟨l,hl'⟩ := near_center hp.pos hu (hd i hi) hj
  rw [abs_le] at hl'
  have hx : 0 ≤ -(d i:ℝ)*s+l := by linarith
  have hy₁ : -(d i:ℝ)*s+l < y := by linarith
  have hf' : Int.fract (-(d i:ℝ)*s) = -(d i:ℝ)*s+l := by
    rw [← Int.fract_add_intCast (-(d i:ℝ)*s) l,Int.fract_eq_self.mpr ⟨hx,hy₁.trans_le hy'⟩]
  exact ⟨_,mem_image.mpr ⟨i,hi,hf'⟩,hy₁,by linarith⟩

end GB18.Multi
