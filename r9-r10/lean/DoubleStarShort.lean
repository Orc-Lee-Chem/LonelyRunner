import DoubleStarRect
import DoubleStarBudget

/-! Same-side relations of height at most 19 are impossible at a safe
covered phase. The argument only uses crossing pairs of height below 400. -/
namespace GB18.DoubleStar
open Finset GB18.Mesh GB18.Multi PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000

variable {p u v w b : ℕ} {T : ℤ} {s : ℝ}

theorem cross_rect (h : free2 p 400 u w) (hb : 0 < b) (hb' : b < 20)
    (ht : (p:ℤ) ∣ (u:ℤ)*T-b*w) :
    freeRect p 400 20 1 T := by
  intro a c ha hc hd
  have hm : |c*(b:ℤ)| < 400 := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg b)]
    have he : |c| * (b:ℤ) ≤ 19*19 :=
      mul_le_mul (by omega) (by omega) (Int.natCast_nonneg b) (by norm_num)
    omega
  have he : (p:ℤ) ∣ a*u+(c*b)*w := by
    convert dvd_sub (dvd_mul_of_dvd_right hd (u:ℤ)) (dvd_mul_of_dvd_right ht c) using 1
    ring
  obtain ⟨ha',hc'⟩ := h a (c*b) ha hm he
  exact ⟨ha', (mul_eq_zero.mp hc').resolve_right (by omega)⟩

/-- A fixed numerical contradiction with a margin of 20 in the scaled
inequality. The finite sets are the joint pair event and the opposite arc. -/
theorem short_incompatible {D Z : Finset ℕ} (hp : 0 < p)
    (h₁ : 709*p ≤ 160000*(D ∩ Z).card) (h₂ : 160000*(D \ Z).card ≤ 811*p)
    (h₃ : ((D ∩ Z).card:ℝ) ≤ (3/20:ℝ)*(D.card+4*(2*p/400))) : False := by
  have hh := card_sdiff_add_card_inter D Z
  have h₁' : 709*(p:ℝ) ≤ 160000*(D ∩ Z).card := by exact_mod_cast h₁
  have h₂' : 160000*((D \ Z).card:ℝ) ≤ 811*p := by exact_mod_cast h₂
  have he : ((D \ Z).card:ℝ)+(D ∩ Z).card = D.card := by exact_mod_cast hh
  have ht : (0:ℝ) < p := by positivity
  linarith only [h₁',h₂',he,h₃,ht]

theorem no_ordered_short (hp : p.Prime) (hu : u.Coprime p) (hv : v.Coprime p)
    (hw : free2 p 400 u w) {α β : ℤ}
    (hle : |α| ≤ |β|) (hb : |β| < 20)
    (he : (p:ℤ) ∣ α*u+β*v)
    (h₁ : 709*p ≤ 160000*((arc 20 p s u ∩ arc 20 p s v) ∩ arc 20 p s w).card)
    (h₂ : 160000*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s w).card ≤ 811*p) :
    α=0 ∧ β=0 := by
  have hp' := square_pack hp.pos hw
  by_cases hα : α = 0
  · rw [hα,zero_mul,zero_add] at he
    exact ⟨hα,GB18.Label.unit_coeff (M:=20) (by omega) hv (by omega) he⟩
  exfalso
  obtain ⟨σ,hσ,hs⟩ := axis_signed he
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at hle
  rw [← Int.natCast_natAbs] at hb
  obtain ⟨a,b,ha,hab,hb',hc,hd⟩ :=
    primitive_relation hp (A:=α.natAbs) (B:=β.natAbs) (by omega) (by omega) (by omega) hs
  obtain ⟨T,ht⟩ := branch_frequency hu b w
  have hf := cross_rect hw (by omega : 0 < b) (by omega) ht
  apply short_incompatible hp.pos h₁ h₂
  apply (joint_upper_twenty hp.pos hu hc (by omega) hσ hd ht (by decide) hf s).trans
  have hk : (((a+b)/10+1:ℕ):ℝ) ≤ 4 := by exact_mod_cast (show (a+b)/10+1 ≤ 4 by omega)
  norm_num only [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_right hk (by positivity)) _) (by norm_num)

variable {A B : Finset (Fin 19)} {V : Fin 19 → ℕ} {i k z : Fin 19}

theorem within_free (hp : p.Prime)
    (hm : (univ.filter (fun i => p ∣ V i)).card = 8)
    (hU : A ∪ B = units (N:=20) p V) (hd : Disjoint A B)
    (h : separated (N:=20) p V A B) (hs : safePhase 20 p V s)
    (hl : ¬ lonely 20 V) (hb : 2 ≤ B.card)
    (hi : i ∈ A) (hk : k ∈ A.erase i) :
    free2 p 20 (V i) (V k) := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < B.card by omega)
  have hka := (mem_erase.mp hk).2
  have hci := (hp.coprime_iff_not_dvd.mpr (nondiv_left hU hi)).symm
  have hck := (hp.coprime_iff_not_dvd.mpr (nondiv_left hU hka)).symm
  intro α β ha hβ he
  rcases le_total |α| |β| with hle|hle
  · have ht := triple_constraints hp hm hU hd h hs hl hb hi hz hk
    exact no_ordered_short hp hci hck (h i hi z hz) hle (by omega) he ht.1 ht.2
  · have ht := triple_constraints hp hm hU hd h hs hl hb hka hz
      (mem_erase.mpr ⟨(mem_erase.mp hk).1.symm,hi⟩)
    exact (no_ordered_short hp hck hci (h k hka z hz) hle (by omega)
      (by rw [add_comm]; exact he) ht.1 ht.2).symm

#check cross_rect
#print axioms cross_rect
#check short_incompatible
#print axioms short_incompatible
#check no_ordered_short
#print axioms no_ordered_short
#check within_free
#print axioms within_free

end GB18.DoubleStar
