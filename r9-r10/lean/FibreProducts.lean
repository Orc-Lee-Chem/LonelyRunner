import FibreQuadrature

/-! Quadrature for products under bounded independence. -/
noncomputable section
namespace GB18.Mesh
open Finset Complex
set_option maxHeartbeats 600000

variable {p M : ℕ} {u v w : ℤ}

def free2 (p M : ℕ) (u v : ℤ) : Prop :=
  ∀ a b : ℤ, |a| < M → |b| < M → (p:ℤ) ∣ a*u+b*v → a=0 ∧ b=0

def free3 (p M : ℕ) (u v w : ℤ) : Prop :=
  ∀ a b c : ℤ, |a| < M → |b| < M → |c| < M →
    (p:ℤ) ∣ a*u+b*v+c*w → a=0 ∧ b=0 ∧ c=0

theorem free3.first_two (hm : 0 < M) (h : free3 p M u v w) : free2 p M u v := by
  intro a b ha hb he
  obtain ⟨h₁,h₂,_⟩ := h a b 0 ha hb (by rw [abs_lt]; constructor <;> omega) (by simpa using he)
  exact ⟨h₁,h₂⟩

def exactMean (p M : ℕ) (v : ℤ) (f : ℕ → ℝ) (μ : ℝ) : Prop :=
  ∀ (W : ℕ → ℂ) (t : ℤ), freeAt p M W v t →
    mode p (fun j => W j * (f j:ℂ)) t = mode p W t * (μ:ℂ)

theorem major_mean (hm : 2 ≤ M) (v : ℤ) (p K : ℕ) (x : ℝ) :
    exactMean p M v (fun j => major M K (loc p v x j)) (((K:ℝ)+1)*M) := by
  intro W t h
  push_cast
  exact mode_major h hm x K

theorem endpoint_mean (M : ℕ) (v : ℤ) (p K : ℕ) (x : ℝ) :
    exactMean p M v (fun j => mass M (loc p v x j) 0 + mass M (loc p v x j) K) (2*M) := by
  intro W t h
  conv_lhs =>
    rw [mode]
    arg 2
    ext j
    rw [mul_right_comm,ofReal_add,mul_add]
  rw [sum_add_distrib,mode_mass h,mode_mass h]
  push_cast
  ring

theorem exactMean.silent {f : ℕ → ℝ} {μ : ℝ} (hf : exactMean p M v f μ)
    (W : ℕ → ℂ) (t : ℤ) (h : ∀ a : ℤ, |a| < M → mode p W (t+a*v) = 0)
    (hm : 0 < M) : mode p (fun j => W j * (f j:ℂ)) t = 0 := by
  have he : freeAt p M W v t := by
    intro n hn k hk _
    exact h _ (by rw [abs_lt]; constructor <;> omega)
  rw [hf W t he, show mode p W t = 0 by simpa using h 0 (by rw [abs_lt]; constructor <;> omega),zero_mul]

theorem constant_zero (hp : 0 < p) (t : ℤ) (h : ¬(p:ℤ) ∣ t) :
    mode p (fun _ => 1) t = 0 := by rw [mode_const hp]; simp [h]

theorem free2.initial (hp : 0 < p) (hm : 0 < M) (h : free2 p M u v) :
    freeAt p M (fun _ => 1) u 0 := by
  intro n hn k hk hkn
  apply constant_zero hp
  intro hd
  have := (h ((n:ℤ)-k) 0 (by rw [abs_lt]; constructor <;> omega) (by rw [abs_lt]; constructor <;> omega) (by simpa using hd)).1
  omega

theorem free2.next {f : ℕ → ℝ} {μ : ℝ} (hp : 0 < p) (hm : 0 < M)
    (h : free2 p M u v) (hf : exactMean p M u f μ) :
    freeAt p M (fun j => 1 * (f j:ℂ)) v 0 := by
  intro n hn k hk hkn
  apply hf.silent _ _ _ hm
  intro a ha
  apply constant_zero hp
  intro hd
  have := (h a ((n:ℤ)-k) ha (by rw [abs_lt]; constructor <;> omega) (by simpa only [zero_add,add_zero,add_comm] using hd)).2
  omega

theorem free3.last {f g : ℕ → ℝ} {μ ν : ℝ} (hp : 0 < p) (hm : 0 < M)
    (h : free3 p M u v w) (hf : exactMean p M u f μ) (hg : exactMean p M v g ν) :
    freeAt p M (fun j => 1 * (f j:ℂ) * (g j:ℂ)) w 0 := by
  intro n hn k hk hkn
  apply hg.silent _ _ _ hm
  intro b hb
  apply hf.silent _ _ _ hm
  intro a ha
  apply constant_zero hp
  intro hd
  have := (h a b ((n:ℤ)-k) ha hb (by rw [abs_lt]; constructor <;> omega)
    (by simpa only [zero_add,add_zero,add_comm,add_assoc,add_left_comm] using hd)).2.2
  omega

theorem product_two {f g : ℕ → ℝ} {μ ν : ℝ} (hp : 0 < p) (hm : 0 < M)
    (h : free2 p M u v) (hf : exactMean p M u f μ) (hg : exactMean p M v g ν) :
    ∑ j ∈ range p, f j * g j = (p:ℝ)*μ*ν := by
  have he := hg _ _ (h.next hp hm hf)
  rw [hf _ _ (h.initial hp hm), mode_zero, mode_zero] at he
  apply Complex.ofReal_injective
  simpa only [one_mul,sum_const,card_range,nsmul_eq_mul,mul_one,ofReal_sum,
    ofReal_mul,ofReal_natCast] using he

theorem product_three {f g r : ℕ → ℝ} {μ ν ξ : ℝ} (hp : 0 < p) (hm : 0 < M)
    (h : free3 p M u v w) (hf : exactMean p M u f μ) (hg : exactMean p M v g ν)
    (hr : exactMean p M w r ξ) :
    ∑ j ∈ range p, f j * g j * r j = (p:ℝ)*μ*ν*ξ := by
  have h₂ := h.first_two hm
  have he := hr _ _ (h.last hp hm hf hg)
  rw [hg _ _ (h₂.next hp hm hf),hf _ _ (h₂.initial hp hm), mode_zero, mode_zero] at he
  apply Complex.ofReal_injective
  simpa only [one_mul,sum_const,card_range,nsmul_eq_mul,mul_one,ofReal_sum,
    ofReal_mul,ofReal_natCast] using he

end GB18.Mesh
