import EchoMode
import EchoArith
import EchoLine
noncomputable section
namespace GB18.Harmonic
open Finset Module GB18.ForestField
open scoped Classical
set_option maxHeartbeats 1800000
variable {N p M H : ℕ} [Fact p.Prime]
variable {J : Type} 
variable {W : Submodule (ZMod p) (J → ZMod p)}
variable {X Y Z T : J → ZMod p}

variable {u v w : ℤ}

def recognizes (W : Submodule (ZMod p) (J → ZMod p)) (M : ℕ)
    (u v w : ℤ) (X Y Z : J → ZMod p) : Prop :=
  ∀ a b c : ℤ, |a| < M → |b| < M → |c| < M → (p:ℤ) ∣ a*u+b*v+c*w →
    (a:ZMod p) • X + (b:ZMod p) • Y + (c:ZMod p) • Z ∈ W

theorem blocked_score (hM : 4≤M) (hp : M^2≤p)
    (hxy : independent W X Y) (hyz : independent W Y Z)
    (hr : recognizes W M u v w X Y Z) (hH : H≤3)
    (hz : ¬quiet p M H u v w) (hx : ¬quiet p M H v w u) (hy : ¬quiet p M H w u v) :
    1 ≤ score W X Y Z + score W Y Z X + score W Z X Y ∧
    (H=2 → 3 ≤ score W X Y Z + score W Y Z X + score W Z X Y) := by
  unfold quiet at hz hx hy
  push Not at hz hx hy
  obtain ⟨a,b,c,ha,hb,hc,r₁,hc'⟩ := hz
  obtain ⟨e,f,d,he,hf,hd,r₂,hd'⟩ := hx
  obtain ⟨i,g,h,hi,hg,hh,r₃,hh'⟩ := hy
  have h₁ := hr a b c ha hb (by omega) r₁
  have h₂ := hr d e f (by omega) he hf (by rwa [show d*u+e*v+f*w=e*v+f*w+d*u by ring])
  have h₃ := hr g h i hg (by omega) hi (by rwa [show g*u+h*v+i*w=i*w+g*u+h*v by ring])
  have rotate {x y z : J → ZMod p} (h : x+y+z ∈ W) : y+z+x ∈ W := by
    rwa [add_comm,← add_assoc]
  have h₄ := rotate h₁
  have h₅ := rotate h₄
  have hd₀ : |d| ≤ 2 := by omega
  have hh₀ : |h| ≤ 2 := by omega
  have hc₀ : |c| ≤ 2 := by omega
  have hm₁ := small_minor hM hp hc₀ (b:=d) (by omega) ha hf (minors hxy h₁ h₂).1.symm
  have hm₂ := small_minor hM hp hc₀ (b:=h) (by omega) hb hi (minors hxy h₁ h₃).2.symm
  have hm₃ := small_minor hM hp hd₀ hb ha he (by rw [mul_comm]; exact (minors hyz h₄ (rotate h₂)).1)
  have hm₄ := small_minor hM hp hh₀ ha hb hg (by rw [mul_comm]; exact (minors hyz h₄ (rotate h₃)).1.symm)
  have hc₁ : 1≤ |c| := by have := abs_pos.mpr hc'; omega
  have hd₁ : 1≤ |d| := by have := abs_pos.mpr hd'; omega
  have hh₁ : 1≤ |h| := by have := abs_pos.mpr hh'; omega
  obtain ⟨hpair,hall⟩ := small_ratio (abs_nonneg _) (abs_nonneg _) hc₁ hd₁ hh₁
    hc₀ hd₀ hh₀ hm₁ hm₂ hm₃ hm₄
  have hp' : (M:ℤ)≤p := by exact_mod_cast (show M≤p by nlinarith)
  have hxy' (hx : |a| = |b|) : 1 ≤ score W X Y Z := by
    have hpos : 0 < |a| := by
      by_contra! h
      rw [show |a|=0 by linarith [abs_nonneg a]] at hm₁
      nlinarith
    exact score_positive hpos (ha.trans_le hp') hx h₁
  have hyz' (hy : |b| = |c|) : 1 ≤ score W Y Z X :=
    score_positive (by omega) (hb.trans_le hp') hy h₄
  have hzx' (hz : |c| = |a|) : 1 ≤ score W Z X Y :=
    score_positive (by omega) (by omega) hz h₅
  constructor
  · rcases hpair with hx|hy|hz
    · have := hxy' hx
      omega
    · have := hyz' hy
      omega
    · have := hzx' hz
      omega
  · intro hH'
    obtain ⟨hx,hy,hz⟩ := hall (by omega) (by omega) (by omega)
    have h₆ := hxy' hx
    have h₇ := hyz' hy
    have h₈ := hzx' hz
    omega

end GB18.Harmonic
