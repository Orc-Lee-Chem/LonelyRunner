import PairProbe

/-! Exact grid averages and an annihilation condition for the first harmonic
of a third velocity, weighted by two adjacent-kernel probes. -/
noncomputable section
namespace GB18.Band
open Finset GB18.Mesh Complex
open scoped Real
set_option maxHeartbeats 850000

variable {p u v w : ℕ}

def phase (p : ℕ) (s : ℝ) (u j : ℕ) := loc p u (u*s/p) j
def G (p : ℕ) (s : ℝ) (u j : ℕ) := soft (phase p s u j)
def H (p : ℕ) (s : ℝ) (u j : ℕ) := hard (phase p s u j)
def W (p : ℕ) (s : ℝ) (u v j : ℕ) := G p s u j * G p s v j

theorem phase_eq (p : ℕ) (s : ℝ) (u j : ℕ) :
    phase p s u j = (u:ℝ)*((j+s)/p) := by
  unfold phase loc
  push_cast
  ring

theorem phase_add (p : ℕ) (s : ℝ) (u j : ℕ) (x : ℝ) :
    phase p s u j+x = loc p u (u*s/p+x) j := by unfold phase loc; ring

theorem G_mean (p u : ℕ) (s : ℝ) : exactMean p 20 u (G p s u) (1/10) := by
  have he := (endpoint_mean 20 u p 1 ((u:ℝ)*s/p+1/40)).scale (1/400)
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*20*(1/400)=1/10 by norm_num] at he
  unfold G soft
  simp only [phase_add]
  exact he

theorem H_mean (p u : ℕ) (s : ℝ) : exactMean p 380 u (H p s u) (39/380) := by
  have he := cap_mean (M:=380) (by decide) 38 20 p s u
  rw [show (((38:ℕ):ℝ)+1)/(380:ℕ)=39/(380:ℝ) by norm_num] at he
  unfold cap upper shift at he
  unfold H hard
  simp only [phase_add]
  norm_num only [Nat.cast_ofNat] at he ⊢
  exact he

theorem HG_mean (p u : ℕ) (s : ℝ) :
    exactMean p 400 u (fun j => H p s u j * G p s u j) lowerMean :=
  joint_band.mean (q:=400) (by decide) le_rfl p u ((u:ℝ)*s/p) (-1/20)

theorem H_hit (s : ℝ) {j : ℕ} (hj : j ∈ arc 20 p s u) : 1 ≤ H p s u j := by
  have hm : ArcMesh 380 38 20 := by
    refine ⟨by decide,by decide,by decide,?_⟩
    norm_num
  have he := cap_hit hm hj
  unfold cap upper shift at he
  unfold H hard
  rw [phase_add]
  norm_num only [Nat.cast_ofNat] at he ⊢
  exact he

theorem H_nonneg (p u : ℕ) (s : ℝ) (j : ℕ) : 0 ≤ H p s u j := hard_nonneg _

theorem W_bounds (p u v : ℕ) (s : ℝ) (j : ℕ) : 0 ≤ W p s u v j ∧ W p s u v j ≤ 1 :=
  ⟨mul_nonneg (soft_bounds _).1 (soft_bounds _).1,
    (mul_le_of_le_one_left (soft_bounds _).1 (soft_bounds _).2).trans (soft_bounds _).2⟩

theorem free_weaken {M L : ℕ} (h : free2 p M u v) (hl : L ≤ M) : free2 p L u v :=
  fun a b ha hb => h a b (by omega) (by omega)

theorem W_total (hp : 0 < p) (h : free2 p 400 u v) (s : ℝ) :
    ∑ j ∈ range p, W p s u v j = (p:ℝ)/100 := by
  change (∑ j ∈ range p, G p s u j * G p s v j) = _
  rw [product_two hp (show 0<20 by decide) (free_weaken h (by decide)) (G_mean p u s) (G_mean p v s)]
  ring

theorem W_loss (hp : 0 < p) (h : free2 p 400 u v) (s : ℝ) :
    (∑ j ∈ range p, H p s u j * H p s v j * (1-W p s u v j)) ≤
      p * ((39/380:ℝ)^2-(858/10000:ℝ)^2) := by
  have hh := product_two hp (show 0<380 by decide) (free_weaken h (by decide)) (H_mean p u s) (H_mean p v s)
  have hg := product_two hp (show 0<400 by decide) h (HG_mean p u s) (HG_mean p v s)
  have hu : (858/10000:ℝ)^2 ≤ lowerMean^2 :=
    pow_le_pow_left₀ (by norm_num) mean_bound _
  have hx : (∑ j ∈ range p, H p s u j * H p s v j * (1-W p s u v j)) =
      (∑ j ∈ range p, H p s u j * H p s v j) -
      (∑ j ∈ range p, H p s u j*G p s u j*(H p s v j*G p s v j)) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold W
    ring
  rw [hx,hh,hg]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg p)]

def smallCombo (p u v w : ℕ) :=
  ∃ a b : ℤ, |a| < 20 ∧ |b| < 20 ∧ (p:ℤ) ∣ a*u+b*v+w

theorem W_silent (hp : 0 < p) (hc : ¬smallCombo p u v w) (s : ℝ) :
    ∑ j ∈ range p, (W p s u v j:ℂ)*e (phase p s w j) = 0 := by
  have hg : mode p (fun j => 1 * (G p s u j:ℂ) * (G p s v j:ℂ)) w = 0 := by
    apply (G_mean p v s).silent
    · intro b hb
      apply (G_mean p u s).silent
      · intro a ha
        apply constant_zero hp
        intro he
        exact hc ⟨a,b,by simpa using ha,by simpa using hb,
          by simpa only [add_comm,add_assoc,add_left_comm] using he⟩
      · decide
    · decide
  rw [← zero_mul (e (w*s/p)),← hg,mode,sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [W,ofReal_mul,one_mul,mul_assoc,← e_add,phase,loc]

end GB18.Band

