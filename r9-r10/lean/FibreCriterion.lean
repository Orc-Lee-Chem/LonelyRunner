import FibreGrid
import MixedTriple
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Prod

/-! No external overlap assumption is needed in the final theorems. -/
namespace GB18.Multi
open Finset PrimeBlockTools GB18.Mesh
open scoped Classical
set_option maxHeartbeats 800000

variable {N p M : ℕ}

theorem square_pack {u v : ℤ} (hp : 0 < p) (h : free2 p M u v) : M^2 ≤ p := by
  let f (z : ℕ × ℕ) : ℤ := z.1*u+z.2*v
  let g (z : ℕ × ℕ) : ℕ := (f z % p).toNat
  have hp' : (0:ℤ)<p := by exact_mod_cast hp
  have hg (z) : (g z:ℤ) = f z % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  have hc : ((range M) ×ˢ (range M)).card ≤ (range p).card := by
    apply card_le_card_of_injOn g
    · intro z _
      apply mem_range.mpr
      have hh := Int.emod_lt_of_pos (f z) hp'
      rw [← hg z] at hh
      exact_mod_cast hh
    · intro z hz y hy he
      simp only [mem_coe,mem_product,mem_range] at hz hy
      have hd : (p:ℤ) ∣ f z - f y := by
        apply Int.modEq_iff_dvd.mp
        change f y % p = f z % p
        rw [← hg,← hg,he]
      have ht : (p:ℤ) ∣ ((z.1:ℤ)-y.1)*u + ((z.2:ℤ)-y.2)*v := by
        convert hd using 1
        unfold f
        ring
      obtain ⟨h₁,h₂⟩ := h _ _ (by rw [abs_lt]; constructor <;> omega)
        (by rw [abs_lt]; constructor <;> omega) ht
      exact Prod.ext (by omega) (by omega)
  simpa only [card_product,card_range,pow_two] using hc

theorem pair_floor (hN : 20 ≤ N) (hp : 0 < p) (s : ℝ) (u v : ℕ)
    (h : free2 p (20*N) u v) :
    19*p ≤ 5*N^2*(arc N p s u ∩ arc N p s v).card := by
  have hmesh : ArcMesh (20*N) 40 N := by
    refine ⟨by omega,by omega,by omega,?_⟩
    push_cast
    ring
  have hh := grid_pair_bound hmesh hp s u v h
  push_cast at hh
  have h' : (19:ℝ)*p ≤ 5*N^2*(arc N p s u ∩ arc N p s v).card := by
    linarith only [hh]
  exact_mod_cast h'

theorem triple_cap (hN : 20 ≤ N) (hp : 0 < p) (s : ℝ) (u v w : ℕ)
    (h : free3 p (7*N) u v w) :
    N^3*(arc N p s u ∩ arc N p s v ∩ arc N p s w).card ≤ 10*p := by
  have hmesh : ArcMesh (7*N) 14 N := by
    refine ⟨by omega,by omega,by omega,?_⟩
    push_cast
    ring
  have hh := grid_triple_bound hmesh hp s u v w h
  push_cast at hh
  have h' : (N:ℝ)^3*(arc N p s u ∩ arc N p s v ∩ arc N p s w).card ≤ 10*p := by
    linarith only [hh, Nat.cast_nonneg p (α:=ℝ)]
  exact_mod_cast h'

variable {v : Fin (N-1) → ℕ} {s : ℝ} {A B : Finset (Fin (N-1))}

def separated (p : ℕ) (v : Fin (N-1) → ℕ) (A B : Finset (Fin (N-1))) : Prop :=
  ∀ i ∈ A, ∀ k ∈ B, free2 p (20*N) (v i) (v k)

def mixedFree (p : ℕ) (v : Fin (N-1) → ℕ) (A B : Finset (Fin (N-1))) : Prop :=
  ∀ i ∈ A, ∀ k ∈ A.erase i, ∀ l ∈ B, free3 p (7*N) (v i) (v k) (v l)

theorem separated.large (h : separated p v A B) (hp : p.Prime)
    (ha : A.Nonempty) (hb : B.Nonempty) : 400*N^2 < p := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨k,hk⟩ := hb
  have hu := square_pack hp.pos (h i hi k hk)
  rw [show (20*N)^2=400*N^2 by ring] at hu
  refine lt_of_le_of_ne hu ?_
  intro he
  have h₂ : 2 ∣ p := by rw [← he]; exact dvd_mul_of_dvd_left (by decide) _
  have hh := (Nat.dvd_prime hp).mp h₂
  omega

theorem separated.floor (h : separated p v A B) (hp : p.Prime)
    (hN : 20 ≤ N) (s : ℝ) : CrossFloor N p v s A B :=
  fun i hi k hk => pair_floor hN hp.pos s _ _ (h i hi k hk)

/-- Balanced separated cuts force many genuinely mixed sixfold shifts at every safe phase. -/
theorem separated_six (hN : 20 ≤ N) (hp : p.Prime)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B)
    (ha : N ≤ 5*A.card) (hb : N ≤ 5*B.card)
    (h : separated p v A B) (hz : safePhase N p v s) (hf : ¬ lonely N v) :
    let E := grid N p v s
    let H := heavy p (hits A E) (hits B E)
    p < 20*N^2*H.card ∧ 21 ≤ H.card ∧ H ⊆ six p (hits A E) (hits B E) := by
  have hp' := h.large hp (card_pos.mp (by omega)) (card_pos.mp (by omega))
  exact vertical_heavy hN hp hp' hm hU hd ha hb hz (h.floor hp hN s) hf

/-- Sufficient condition in terms of speeds and congruences alone.
The three-term test also excludes a short relation involving just the two A indices. -/
theorem mixed_free_core (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B)
    (ha : 3*N ≤ 20*A.card) (hb : A.card ≤ B.card)
    (h : separated p v A B) (ht : mixedFree p v A B) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  have hp' := h.large hp (card_pos.mp (by omega)) (card_pos.mp (by omega))
  obtain ⟨s,hz⟩ := safe_phase_for_block N p hN v hv hm
  change lonely N v
  by_contra hf
  obtain ⟨_,i,hi,k,hk,l,hl,hbig⟩ :=
    vertical_triple hN hp hp' hm hU hd ha hb hz (h.floor hp hN s) hf
  exact not_lt_of_ge (triple_cap hN hp.pos s _ _ _ (ht i hi k hk l hl)) hbig

end GB18.Multi
