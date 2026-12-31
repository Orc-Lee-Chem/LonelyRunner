import FibreCriterion

/-! A real family for which every phase has too many sixfold shifts for the
proposed phase-search shortcut, although the family admits a lonely time. -/
noncomputable section
namespace GB18.Multi
open Finset PrimeBlockTools GB18.Mesh
open scoped Classical
set_option maxHeartbeats 800000

theorem arc_multiple {N p j u m : ℕ} {s : ℝ} (hN : 0 < N) (hm : m ≤ 3)
    (hj : j ∈ arc (3*N) p s u) : j ∈ arc N p s (m*u) := by
  obtain ⟨hr,k,hk⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hr,(m:ℤ)*k,?_⟩
  push_cast at hk ⊢
  rw [mul_assoc, ← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have hu : (m:ℝ) ≤ 3 := by exact_mod_cast hm
  have hn : (0:ℝ) < N := by positivity
  exact le_trans (mul_le_mul hu hk (abs_nonneg _) (by norm_num)) (by field_simp; norm_num)

def sixMultiples (N p u v : ℕ) (s : ℝ) :=
  (range p).filter (fun j => ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
    j ∈ arc N p s (m*u) ∧ j ∈ arc N p s (m*v))

theorem all_phases_lower {N p u v : ℕ} (hN : 20 ≤ N) (hp : 0 < p)
    (h : free2 p (60*N) u v) (s : ℝ) :
    19*p ≤ 45*N^2*(sixMultiples N p u v s).card := by
  have hu : arc (3*N) p s u ∩ arc (3*N) p s v ⊆ sixMultiples N p u v s := by
    intro j hj
    obtain ⟨ha,hb⟩ := mem_inter.mp hj
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,fun m _ hm =>
      ⟨arc_multiple (by omega) hm ha,arc_multiple (by omega) hm hb⟩⟩
  have he := pair_floor (N:=3*N) (by omega) hp s u v (by rwa [show 20*(3*N)=60*N by ring])
  rw [show 5*(3*N)^2=45*N^2 by ring] at he
  exact he.trans (Nat.mul_le_mul_left _ (card_le_card hu))

theorem concrete_six (s : ℝ) :
    35974 ≤ (sixMultiples 20 34080001 1 4000 s).card := by
  have h : free2 34080001 (60*20) 1 4000 := by
    intro a b ha hb he
    rw [abs_lt] at ha hb
    have hh := Int.eq_zero_of_abs_lt_dvd he (by rw [abs_lt]; constructor <;> omega)
    omega
  have hh := all_phases_lower (N:=20) (u:=1) (v:=4000) (p:=34080001) (by decide)
    (by decide) h s
  omega

end GB18.Multi
