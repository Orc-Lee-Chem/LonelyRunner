import BernoulliMask
import ProductBound

/-! Spectral averaging needs the absence of short relations with just a bounded
number of mask coordinates, even if the mask block is arbitrarily large. -/
noncomputable section
namespace GB18.Blend
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 850000

variable {ι : Type} {S : Finset ι} {v : ι → ℕ} {u p M K L R d N : ℕ}
    {f : ℕ → ℝ} {ε : ℝ}

def sparseAway (p M L d : ℕ) (v : ι → ℕ) (S : Finset ι) (u : ℕ) :=
  ∀ T ⊆ S, T.card ≤ d → away p M L v T u

theorem lift_average (hp : 0 < p) (hm : 0 < M) (F : ι → ℕ → ℝ) (μ : ι → ℝ)
    (hF : ∀ i, exactMean p M (v i) (F i) (μ i))
    {G : ℕ → ℝ} {ν : ℝ} (hG : exactMean p L u G ν)
    (ha : sparseAway p M L d v S u) (hf : ∀ n, d < n → diff f n 0 = 0) :
    (∑ j ∈ range p, liftMask S (fun i => F i j) f * G j) =
      (∑ j ∈ range p, liftMask S (fun i => F i j) f) * ν := by
  let W := fun (T : Finset ι) j => ∏ i ∈ T, (1-F i j)
  have he : ∀ T ∈ S.powerset, (∑ j ∈ range p, diff f T.card 0*W T j*G j) =
      (∑ j ∈ range p, diff f T.card 0*W T j)*ν := by
    intro T ht
    by_cases h : T.card ≤ d
    · have hq := hG.weighted (W T) ((ha T (mem_powerset.mp ht) h).weighted hp hm _ _
        (fun i => (exactMean.one p M (v i)).sub (hF i)))
      simp only [mul_assoc,← mul_sum,hq]
    · simp [hf _ (lt_of_not_ge h)]
  unfold liftMask
  conv_lhs =>
    arg 2
    ext j
    rw [sum_mul]
  rw [sum_comm,sum_comm (s:=range p),sum_mul]
  exact sum_congr rfl he

theorem sparse_cap_cost (s : ℝ) (hp : 0 < p)
    (h : ArcMesh M K N) (g : ArcMesh L R N)
    (ha : sparseAway p M L d v S u)
    (hf : approx S.card d ε f) :
    let W := weight M K N p s v S
    (∑ j ∈ range p, W j * cap L R N p s u j) ≤
      ((1-ε)*(∑ j ∈ range p, W j)+p*ε)*((R+1:ℝ)/L) := by
  let F := fun i => mask M K N p s (v i)
  let W := weight M K N p s v S
  let P := fun j => liftMask S (fun i => F i j) f
  have hh : ∀ j, W j ≤ P j ∧ P j ≤ (1-ε)*W j+ε := fun j =>
    lift_product (fun i => mask_bounds h p s (v i) j) hf.1 hf.2.1
  have he : (∑ j ∈ range p, P j * cap L R N p s u j) =
      (∑ j ∈ range p, P j)*((R+1:ℝ)/L) := by
    exact lift_average hp (lt_of_lt_of_le (by decide) h.hm) F _
      (fun i => mask_mean h.hm K N p s (v i)) (cap_mean g.hm R N p s u) ha hf.2.2
  apply le_trans (sum_le_sum (s:=range p) (fun j _ =>
    mul_le_mul_of_nonneg_right (hh j).1 (cap_nonneg L R N p s u j)))
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht := sum_le_sum (s:=range p) (fun j _ => (hh j).2)
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at ht
  exact ht

end GB18.Blend

