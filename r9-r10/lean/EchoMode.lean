import FibreGrid
noncomputable section
namespace GB18.Harmonic
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 1600000
variable {N p M K H : ℕ}

open Complex
variable {u v w : ℤ}

/-- No resonance whose last coefficient is nonzero and strictly below H. -/
def quiet (p M H : ℕ) (u v w : ℤ) : Prop :=
  ∀ a b c : ℤ, |a| < M → |b| < M → |c| < H →
    (p:ℤ) ∣ a*u+b*v+c*w → c=0

def low (H p : ℕ) (s : ℝ) (w j : ℕ) :=
  mass H (loc p w ((w:ℝ)*s/p) j) 0

theorem low_mean (H p : ℕ) (s : ℝ) (w : ℕ) :
    exactMean p H w (low H p s w) H := by
  intro W t h
  unfold low
  conv_lhs =>
    rw [mode]
    arg 2
    ext j
    rw [mul_right_comm]
  rw [mode_mass h]
  push_cast
  rfl

theorem quiet_mode {f g : ℕ → ℝ} {μ ν : ℝ} (hp : 0 < p) (hm : 0 < M)
    (h : quiet p M H u v w) (hf : exactMean p M u f μ) (hg : exactMean p M v g ν) :
    freeAt p H (fun j => 1 * (f j:ℂ) * (g j:ℂ)) w 0 := by
  intro n hn k hk hkn
  apply hg.silent _ _ _ hm
  intro b hb
  apply hf.silent _ _ _ hm
  intro a ha
  apply constant_zero hp
  intro hd
  have := h a b ((n:ℤ)-k) ha hb (by rw [abs_lt]; constructor <;> omega)
    (by simpa only [zero_add,add_zero,add_comm,add_assoc,add_left_comm] using hd)
  omega

theorem quiet_product {f g r : ℕ → ℝ} {μ ν ξ : ℝ} (hp : 0 < p) (hm : 0 < M)
    (h₂ : free2 p M u v) (h : quiet p M H u v w)
    (hf : exactMean p M u f μ) (hg : exactMean p M v g ν)
    (hr : exactMean p H w r ξ) :
    ∑ j ∈ range p, f j * g j * r j = (p:ℝ)*μ*ν*ξ := by
  have he := hr _ _ (quiet_mode hp hm h hf hg)
  rw [hg _ _ (h₂.next hp hm hf),hf _ _ (h₂.initial hp hm), mode_zero, mode_zero] at he
  apply Complex.ofReal_injective
  simpa only [one_mul,sum_const,card_range,nsmul_eq_mul,mul_one,ofReal_sum,
    ofReal_mul,ofReal_natCast] using he

theorem quiet_cap {A : ℝ} (h : ArcMesh M K N) (hp : 0 < p) (s : ℝ) (u v w : ℕ)
    (he : free2 p M u v) (hq : quiet p M H u v w)
    (ha : 0 ≤ A) (hA : ∀ j ∈ arc N p s w, A ≤ low H p s w j) :
    (M:ℝ)^2*A*(arc N p s u ∩ arc N p s v ∩ arc N p s w).card ≤ ((K:ℝ)+1)^2*H*p := by
  let F := upper M K N p s
  let S := arc N p s u ∩ arc N p s v ∩ arc N p s w
  have hs : S ⊆ range p := fun _ hj => (mem_filter.mp (mem_inter.mp hj).2).1
  have ht : ∀ j ∈ range p, (if j ∈ S then (M:ℝ)^4*A else 0) ≤ F u j * F v j * low H p s w j := by
    intro j _
    split
    · rename_i hj
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
      obtain ⟨h₃,h₄⟩ := mem_inter.mp h₁
      rw [show (M:ℝ)^4 = (M:ℝ)^2*M^2 by ring]
      exact mul_le_mul
        (mul_le_mul (arc_lower h h₃) (arc_lower h h₄) (sq_nonneg _) (upper_nonneg ..))
        (hA j h₂) ha (mul_nonneg (upper_nonneg ..) (upper_nonneg ..))
    · exact mul_nonneg (mul_nonneg (upper_nonneg ..) (upper_nonneg ..)) (C_nonneg ..)
  have hc := sum_le_sum ht
  have hm : 0 < M := lt_of_lt_of_le (by decide) h.hm
  unfold F at hc
  rw [sum_inter S hs,quiet_product hp hm he hq (upper_mean h.hm K N p s u)
    (upper_mean h.hm K N p s v) (low_mean H p s w)] at hc
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<M^2 by positivity)
  unfold S at hc
  linarith only [hc]

end GB18.Harmonic
