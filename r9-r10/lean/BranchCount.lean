import AxisOrder
import BranchWidth

/-! A progression of congruence labels inside one branch is counted directly.
The first coordinate has exact span q/p, even when q = 0. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {p : ℕ}


variable {u w a b M q : ℕ} {T m : ℤ} {s : ℝ}

theorem branch_frequency (hu : u.Coprime p) (b w : ℕ) :
    ∃ T : ℤ, (p:ℤ) ∣ (u:ℤ)*T-b*w := by
  have he := Nat.gcd_eq_gcd_ab u p
  rw [hu.gcd_eq_one,Int.natCast_one] at he
  refine ⟨Nat.gcdA u p*b*w,-Nat.gcdB u p*b*w,?_⟩
  linear_combination -((b:ℤ)*w)*he

theorem branch_hit (hp : 0<p) (hu : u.Coprime p) (ht : (p:ℤ) ∣ (u:ℤ)*T-b*w)
    (j : ℕ) (hj : gridResidue u p (m+(b:ℤ)*j) ∈ arc 20 p s w) :
    ∃ k : ℤ, 0 ≤ loc p T (w*((gridResidue u p m+s)/p)+1/20) j-k ∧
        loc p T (w*((gridResidue u p m+s)/p)+1/20) j-k ≤ (40:ℝ)/400 := by
  let r := gridResidue u p m
  let n := gridResidue u p (m+(b:ℤ)*j)
  have hd : (p:ℤ) ∣ (w:ℤ)*n-T*j-w*r := by
    apply cancel_integer hu
    obtain ⟨l,hl⟩ := gridResidue_solution u p hu hp m
    obtain ⟨l',hl'⟩ := gridResidue_solution u p hu hp (m+(b:ℤ)*j)
    obtain ⟨K,hK⟩ := ht
    refine ⟨w*(l'-l)-K*j,?_⟩
    unfold n r
    linear_combination (w:ℤ)*hl'-(w:ℤ)*hl-(j:ℤ)*hK
  obtain ⟨d,hd⟩ := hd
  obtain ⟨_,k,hk⟩ := mem_filter.mp hj
  have h₁ : |(w:ℝ)*((n+s)/p)-k| ≤ 1/20 := by simpa [n] using hk
  have h₂ : (w:ℝ)*n-T*j-w*r=(p:ℝ)*d := by exact_mod_cast hd
  have he : loc p T (w*((r+s)/p)+1/20) j-((k-d:ℤ):ℝ) =
      (w:ℝ)*((n+s)/p)-k+1/20 := by
    unfold loc
    rw [Int.cast_sub]
    have hp₀ : (0:ℝ)<p := by positivity
    field_simp
    linarith only [h₂]
  refine ⟨k-d,?_⟩
  rw [he]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2]

theorem branch_count (hp : 0<p) (hu : u.Coprime p) (ht : (p:ℤ) ∣ (u:ℤ)*T-b*w)
    (hm : 2 ≤ M) (hf : freeRect p M 400 1 T) (hq : 10*q ≤ p)
    {S : Finset ℕ} (hs : S ⊆ range (q+1))
    (hh : ∀ j ∈ S, gridResidue u p (m+(b:ℤ)*j) ∈ arc 20 p s w) :
    (S.card:ℝ) ≤ (41/400:ℝ)*(q+2*p/M) := by
  have hp₀ : (0:ℝ)<p := by positivity
  have hl : (q:ℝ)/p ≤ 1/10 := by
    rw [div_le_div_iff₀ hp₀ (by norm_num)]
    have h : 10*(q:ℝ) ≤ p := by exact_mod_cast hq
    linarith
  have hs' : S ⊆ range p := fun i hi => mem_range.mpr
    (by have := mem_range.mp (hs hi); omega)
  have hc := rect_real hp hm hf (by positivity) hl 0
    (w*((gridResidue u p m+s)/p)+1/20) hs'
    (fun i hi => by
      have he : (i:ℝ) ≤ q := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp (hs hi)))
      refine ⟨0,?_⟩
      simp only [loc,Int.cast_one,Int.cast_zero,one_mul,add_zero,sub_zero]
      exact ⟨by positivity,div_le_div_of_nonneg_right he hp₀.le⟩)
    (fun i hi => branch_hit hp hu ht i (hh i hi))
  convert hc using 1
  field_simp

end GB18.Multi
