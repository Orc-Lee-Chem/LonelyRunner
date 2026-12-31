import ProductBand

/-! Exact products for a general finite system of independent resonances. -/
noncomputable section
namespace GB18.Mesh
open Finset
open scoped Classical
set_option maxHeartbeats 600000

variable {ι : Type} {v : ι → ℕ} {S : Finset ι} {p M : ℕ}

def independentBox (p M : ℕ) (v : ι → ℕ) (S : Finset ι) : Prop :=
  ∀ c : ι → ℤ, (∀ i ∈ S, |c i| < M) →
    (p:ℤ) ∣ ∑ i ∈ S, c i*v i → ∀ i ∈ S, c i = 0

theorem independentBox.reduce (hm : 0 < M) {i : ι} (hi : i ∉ S)
    (h : independentBox p M v (insert i S)) :
    independentBox p M v S ∧ away p M M v S (v i) := by
  have hh (c : ι → ℤ) (hc : ∀ k ∈ S, |c k| < M) (b : ℤ) (hb : |b| < M)
      (hd : (p:ℤ) ∣ b*v i + ∑ k ∈ S, c k*v k) :
      b=0 ∧ ∀ k ∈ S, c k=0 := by
    let d := fun k => if k=i then b else c k
    have hu : ∀ k ∈ insert i S, |d k| < M := by
      intro k hk
      by_cases hki : k = i
      · simpa [d,hki] using hb
      · simpa [d,hki] using hc k ((mem_insert.mp hk).resolve_left hki)
    have he : ∑ k ∈ S, d k * v k = ∑ k ∈ S, c k * v k := by
      apply sum_congr rfl
      intro k hk
      have hki : k ≠ i := fun e => hi (e ▸ hk)
      simp [d,hki]
    have ht := h d hu (by rw [sum_insert hi,he,show d i = b by simp [d]]; exact hd)
    refine ⟨by simpa [d] using ht i (mem_insert_self ..),?_⟩
    intro k hk
    have hki : k ≠ i := fun e => hi (e ▸ hk)
    simpa [d,hki] using ht k (mem_insert_of_mem hk)
  constructor
  · intro c hc hd
    exact (hh c hc 0 (by simpa) (by simpa using hd)).2
  · intro b hb hb' c hc hd
    exact hb (hh c hc b hb' hd).1

theorem box_product (hp : 0 < p) (hm : 0 < M) (h : independentBox p M v S)
    (F : ι → ℕ → ℝ) (μ : ι → ℝ)
    (hf : ∀ i, exactMean p M (v i) (F i) (μ i)) :
    (∑ j ∈ range p, ∏ i ∈ S, F i j) = p * ∏ i ∈ S, μ i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    obtain ⟨hs,ha⟩ := h.reduce hm hi
    let W := fun j => ∏ k ∈ T, F k j
    have ht := (hf i).weighted W (ha.weighted hp hm F μ hf)
    unfold W at ht
    rw [ih hs] at ht
    simp only [prod_insert hi]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using ht

def center (M K p : ℕ) (z : ℝ) (u j : ℕ) :=
  loc p u ((u:ℝ)*z/p+K/(2*M:ℝ)) j

def glow (M K p : ℕ) (z : ℝ) (u j : ℕ) :=
  let x := center M K p z u j
  (major M K x-(mass M x 0+mass M x K)*(1/2))*(1/(M:ℝ)^2)

def rim (M K p : ℕ) (z : ℝ) (u j : ℕ) :=
  let x := center M K p z u j
  (mass M x 0+mass M x K)*(1/(2*(M:ℝ)^2))

theorem center_error (M K p : ℕ) (z : ℝ) (u : ℕ) :
    exactMean p M u
      (fun j => mass M (center M K p z u j) 0 + mass M (center M K p z u j) K) (2*M) :=
  endpoint_mean _ _ _ _ _

theorem glow_mean (hm : 2 ≤ M) (K p : ℕ) (z : ℝ) (u : ℕ) :
    exactMean p M u (glow M K p z u) ((K:ℝ)/M) := by
  have hp : (0:ℝ)<M := by positivity
  have hh := ((major_mean hm u p K ((u:ℝ)*z/p+K/(2*M:ℝ))).sub
    ((center_error M K p z u).scale (1/2))).scale (1/(M:ℝ)^2)
  rw [show (((K:ℝ)+1)*M-2*M*(1/2))*(1/(M:ℝ)^2) = K/M by field_simp; ring] at hh
  exact hh

theorem rim_mean (hm : 2 ≤ M) (K p : ℕ) (z : ℝ) (u : ℕ) :
    exactMean p M u (rim M K p z u) (1/M) := by
  have hp : (0:ℝ)<M := by positivity
  have h := (center_error M K p z u).scale (1/(2*(M:ℝ)^2))
  rw [show (2*(M:ℝ))*(1/(2*(M:ℝ)^2)) = 1/M by field_simp] at h
  exact h

theorem glow_nonneg (M K p : ℕ) (z : ℝ) (u j : ℕ) : 0 ≤ glow M K p z u j := by
  unfold glow
  exact mul_nonneg (by linarith only [major_positive M K (center M K p z u j)]) (by positivity)

theorem rim_nonneg (M K p : ℕ) (z : ℝ) (u j : ℕ) : 0 ≤ rim M K p z u j :=
  mul_nonneg (add_nonneg (C_nonneg _ _) (C_nonneg _ _)) (by positivity)

theorem glow_outside {K u j : ℕ} {z : ℝ} (hm : 2 ≤ M) (hj : j ∈ range p)
    (ho : j ∉ PrimeBlockTools.eligibleGrid u p (K/(2*M:ℝ)) z) :
    glow M K p z u j ≤ rim M K p z u j := by
  let x := center M K p z u j
  have hx : x = (u:ℝ)*((j+z)/p)+K/(2*M:ℝ) := by unfold x center loc; push_cast; ring
  have hw : (K:ℝ)/M < Int.fract x := by
    by_contra! h'
    have h₀ := Int.fract_nonneg x
    rw [Int.fract,show (K:ℝ)/M=K/(2*M:ℝ)+K/(2*M:ℝ) by ring] at h'
    rw [Int.fract] at h₀
    apply ho
    exact mem_filter.mpr ⟨hj,⌊x⌋,abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have he := major_outside hm hw (Int.fract_lt_one x)
  rw [Int.fract,sub_eq_add_neg,← Int.cast_neg,major_period,mass_period,mass_period] at he
  unfold glow rim
  have hp : (0:ℝ)<M := by positivity
  dsimp only
  field_simp
  unfold x at he
  linarith only [he]

end GB18.Mesh
