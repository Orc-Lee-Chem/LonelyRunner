import EchoMode
import Mathlib.Data.ZMod.Basic
noncomputable section
namespace GB18.Wide
open Finset GB18.Mesh
open scoped Classical Real ComplexConjugate
set_option maxHeartbeats 1900000
variable {N H p : ℕ}

open GB18.Harmonic
variable {u v w : ℕ} {a b c d : ℤ}

/-- A bounded relation on a single ordered triple. -/
def localRow (p R u v w : ℕ) (a b c : ℤ) : Prop :=
  |a| < R ∧ |b| < R ∧ |c| < R ∧ (p:ℤ) ∣ a*u+b*v+c*w

/-- The residue-field rank of the rows of this triple is at most one. -/
def localRankOne (p R u v w : ℕ) : Prop :=
  ∀ a b c d e f : ℤ, localRow p R u v w a b c → localRow p R u v w d e f →
    (a:ZMod p)*f=(c:ZMod p)*d ∧ (b:ZMod p)*f=(c:ZMod p)*e ∧ (a:ZMod p)*e=(b:ZMod p)*d

theorem local_minor (hN : 20≤N) (hp : (20*N)^2 ≤ p)
    (ha : |a| < ((19*N:ℕ):ℤ)) (hb : |b| < ((19*N:ℕ):ℤ))
    (hc : |c| < (N:ℤ)) (hd : |d| < (N:ℤ))
    (he : (a:ZMod p)*b = (c:ZMod p)*d) : |a| * |b| = |c| * |d| := by
  have hv : (p:ℤ) ∣ a*b-c*d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact sub_eq_zero.mpr he
  have hu : |a*b-c*d| < (p:ℤ) := by
    apply lt_of_le_of_lt (abs_sub _ _)
    simp only [abs_mul]
    have h₁ := mul_le_mul ha.le hb.le (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul hc.le hd.le (abs_nonneg _) (by positivity)
    have hp' : (20*(N:ℤ))^2 ≤ p := by exact_mod_cast hp
    push_cast at h₁
    have hn : (20:ℤ)≤N := by exact_mod_cast hN
    nlinarith
  have h₀ : a*b-c*d=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv
    (by rw [← Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (Int.natCast_nonneg p)]
        exact hu)
  rw [← abs_mul, ← abs_mul, sub_eq_zero.mp h₀]

theorem local_quiet (hN : 20≤N) (hp : (20*N)^2≤p) (hh : H≤N)
    (hr : localRankOne p (19*N) u v w) (hf : free3 p H u v w) :
    quiet p (19*N) H u v w ∨ quiet p (19*N) H v w u ∨ quiet p (19*N) H w u v := by
  by_contra! h
  obtain ⟨h₁,h₂,h₃⟩ := h
  unfold quiet at h₁ h₂ h₃
  push Not at h₁ h₂ h₃
  obtain ⟨a₀,b₀,c₀,ha₀,hb₀,hc₀,he₀,hn₀⟩ := h₁
  obtain ⟨e,f,d,he,hf',hd,r₂,hd'⟩ := h₂
  obtain ⟨i,g,h,hi,hg,hh',r₃,hh₀⟩ := h₃
  let P (n : ℕ) := ∃ a b c : ℤ, localRow p (19*N) u v w a b c ∧ c≠0 ∧ c.natAbs=n
  have hw : P c₀.natAbs := ⟨a₀,b₀,c₀,⟨ha₀,hb₀,by omega,he₀⟩,hn₀,rfl⟩
  have hne : ∃ n, P n := ⟨_,hw⟩
  obtain ⟨a,b,c,r₁,hc',hcm⟩ := Nat.find_spec hne
  have hmin (x y z : ℤ) (hrow : localRow p (19*N) u v w x y z) (hz : z≠0) : |c| ≤ |z| := by
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs,hcm]
    exact_mod_cast Nat.find_min' hne (show P z.natAbs from ⟨x,y,z,hrow,hz,rfl⟩)
  have hc : |c| < H := (hmin a₀ b₀ c₀ ⟨ha₀,hb₀,by omega,he₀⟩ hn₀).trans_lt hc₀
  have rs : localRow p (19*N) u v w d e f :=
    ⟨by omega,he,hf',by rwa [show d*u+e*v+f*w=e*v+f*w+d*u by ring]⟩
  have rt : localRow p (19*N) u v w g h i :=
    ⟨hg,by omega,hi,by rwa [show g*u+h*v+i*w=i*w+g*u+h*v by ring]⟩
  have hx := local_minor hN hp r₁.1 hf' (c:=c) (by omega) (d:=d) (by omega) (hr a b c d e f r₁ rs).1
  have hy := local_minor hN hp r₁.2.1 hi (c:=c) (by omega) (d:=h) (by omega) (hr a b c g h i r₁ rt).2.1
  have hn : f≠0 := by
    intro h
    rw [h,abs_zero,mul_zero] at hx
    exact (mul_pos (abs_pos.mpr hc') (abs_pos.mpr hd')).ne hx
  have hm : i≠0 := by
    intro h
    rw [h,abs_zero,mul_zero] at hy
    exact (mul_pos (abs_pos.mpr hc') (abs_pos.mpr hh₀)).ne hy
  have ha : |a| ≤ |d| := by
    apply le_of_mul_le_mul_right _ (abs_pos.mpr hn)
    rw [hx,mul_comm |d|]
    exact mul_le_mul_of_nonneg_right (hmin _ _ _ rs hn) (abs_nonneg _)
  have hb : |b| ≤ |h| := by
    apply le_of_mul_le_mul_right _ (abs_pos.mpr hm)
    rw [hy,mul_comm |h|]
    exact mul_le_mul_of_nonneg_right (hmin _ _ _ rt hm) (abs_nonneg _)
  exact hc' (hf a b c (ha.trans_lt hd) (hb.trans_lt hh') hc r₁.2.2.2).2.2

end GB18.Wide
