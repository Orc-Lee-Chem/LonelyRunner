import PinRows
noncomputable section
namespace GB18.Harmonic
open Finset Module GB18.ForestField
open scoped Classical
set_option maxHeartbeats 1800000
variable {N p M H : ℕ} [Fact p.Prime]
variable {J : Type} 
variable {W : Submodule (ZMod p) (J → ZMod p)}
variable {X Y Z T : J → ZMod p}


def independent (W : Submodule (ZMod p) (J → ZMod p)) (X Y : J → ZMod p) : Prop :=
  ∀ a b : ZMod p, a • X + b • Y ∈ W → a=0 ∧ b=0

def aligned (W : Submodule (ZMod p) (J → ZMod p)) (X Z : J → ZMod p) : Prop :=
  ∃ c : ZMod p, X + c • Z ∈ W

def score (W : Submodule (ZMod p) (J → ZMod p)) (X Y Z : J → ZMod p) : ℕ :=
  (if aligned W (X+Y) Z then 1 else 0) + (if aligned W (X-Y) Z then 1 else 0)

theorem independent.outside (h : independent W X Y) : X+Y ∉ W ∧ X-Y ∉ W := by
  constructor
  · intro hm
    exact one_ne_zero (h 1 1 (by simpa using hm)).1
  · intro hm
    exact one_ne_zero (h 1 (-1) (by simpa [sub_eq_add_neg] using hm)).1

theorem aligned_unique (h : independent W Z T) (hX : X ∉ W)
    (hz : aligned W X Z) (ht : aligned W X T) : False := by
  obtain ⟨a,ha⟩ := hz
  obtain ⟨b,hb⟩ := ht
  have he : a • Z + (-b) • T ∈ W := by
    rw [neg_smul, ← sub_eq_add_neg]
    simpa only [add_sub_add_left_eq_sub] using W.sub_mem ha hb
  have ha' := (h a (-b) he).1
  exact hX (by simpa [ha'] using ha)

theorem minors {a b c d e f : ZMod p}
    (h : independent W X Y)
    (hx : a • X + b • Y + c • Z ∈ W)
    (hy : d • X + e • Y + f • Z ∈ W) :
    a*f=c*d ∧ b*f=c*e := by
  have hs := W.sub_mem (W.smul_mem f hx) (W.smul_mem c hy)
  simp only [smul_add,smul_smul,mul_comm f c,add_sub_add_right_eq_sub] at hs
  rw [add_sub_add_comm,← sub_smul,← sub_smul] at hs
  obtain ⟨h₁,h₂⟩ := h _ _ hs
  exact ⟨by rw [mul_comm]; exact sub_eq_zero.mp h₁,by rw [mul_comm];exact sub_eq_zero.mp h₂⟩

theorem score_positive {a b c : ℤ} (ha : 0 < |a|) (ha' : |a| < (p:ℤ))
    (hab : |a| = |b|) (hw : (a:ZMod p) • X + (b:ZMod p) • Y + (c:ZMod p) • Z ∈ W) :
    1 ≤ score W X Y Z := by
  have hn : (a:ZMod p)≠0 := by
    intro hh
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
    have hv : (p:ℤ) ∣ |a| := by
      rcases le_total 0 a with h'|h'
      · rwa [abs_of_nonneg h']
      · rwa [abs_of_nonpos h',dvd_neg]
    exact ha'.not_ge (Int.le_of_dvd ha hv)
  have he := W.smul_mem ((a:ZMod p)⁻¹) hw
  simp only [smul_add,smul_smul,inv_mul_cancel₀ hn,one_smul] at he
  rcases abs_eq_abs.mp hab.symm with hb|hb
  · rw [hb,inv_mul_cancel₀ hn,one_smul] at he
    have hl : aligned W (X+Y) Z := ⟨_,he⟩
    simp only [score,if_pos hl]
    omega
  · rw [hb,Int.cast_neg,mul_neg,inv_mul_cancel₀ hn,neg_one_smul,← sub_eq_add_neg] at he
    have hl : aligned W (X-Y) Z := ⟨_,he⟩
    simp only [score,if_pos hl]
    omega

end GB18.Harmonic
