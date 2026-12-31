import ForestGain
import LinearVelocity

/-! The singleton case if the ten other indices contain six independent forest edges. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000

variable {p : ℕ} {v : Fin 19 → ℕ} {A B : Finset (Fin 19)}

def sixForest (p : ℕ) (v : Fin 19 → ℕ) (A : Finset (Fin 19)) :=
  ∃ S ⊆ A, 6 ≤ S.card ∧ ∃ (u : Fin 19 → Fin 19) (d : Fin 19 → ℕ),
    ∀ i ∈ S, u i ∈ A ∧ d (u i) < d i ∧ free2 p 400 (v i) (v (u i))

theorem twenty_forest (hp : p.Prime) (hp' : 400 ≤ p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hs : A ∪ B = units (N:=20) p v)
    (ha : A.card=10) (hb : B.card=1)
    (ht : ∀ i ∈ B, sparseAway p 400 400 2 v A (v i))
    (hf : sixForest p v A) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(20:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  obtain ⟨S,hsub,hc,u,d,hg⟩ := hf
  obtain ⟨s,hz⟩ := safe_phase_for_block 20 p (by decide) v hv hm
  obtain ⟨f,he⟩ := parabola_cases (a:=A.card) (r:=41/400) (c:=164/400) (β:=205/400)
    (Or.inr (Or.inr (Or.inr ⟨ha,rfl,rfl,rfl⟩)))
  have hu : ∀ i ∈ A, (v i).Coprime p := by
    intro i hi
    have hi' : i ∈ units (N:=20) p v := by rw [← hs]; exact mem_union_left _ hi
    exact (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi').2).symm
  have h : ArcMesh 400 40 20 := by
    refine ⟨by decide,by decide,by decide,?_⟩
    norm_num
  have h₀ := forest_total s hp.pos h hp' hu hsub hg
  change lonely 20 v
  by_contra hl
  have ho := twenty_linear hp hp' hz hs ht he (by rw [hb]; norm_num) hl
  rw [ha] at h₀ ho
  norm_num only [Nat.cast_ofNat] at h₀ ho
  have hs' : (6:ℝ) ≤ S.card := by exact_mod_cast hc
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  linarith only [h₀,ho,mul_le_mul_of_nonneg_left hs' hp₀.le,hp₀]

end GB18.Multi

