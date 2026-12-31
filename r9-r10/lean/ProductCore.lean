import ProductBound
import SixGrid

/-! Sufficient conditions without any graph assumption, and with arbitrary exceptions. -/
namespace GB18.Multi
open Finset PrimeBlockTools GB18.Mesh
open scoped Classical
set_option maxHeartbeats 1000000

variable {N p M K L R : ℕ} {v : Fin (N-1) → ℕ} {A B E : Finset (Fin (N-1))}

theorem obstruction (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hs : A ∪ B ∪ E = units p v)
    (h : ArcMesh M K N) (g : ArcMesh L R N) (hM : M ≤ p) (hL : L ≤ p)
    (hb : ∀ i ∈ B, away p M L v A (v i))
    (hsize : B.card*(R+1) ≤ L) (hf : ¬ lonely N v) :
    ((M:ℝ)-A.card*K)*(L-B.card*(R+1:ℝ)) ≤ A.card*L+E.card*M*(R+1:ℝ) := by
  obtain ⟨s,hz⟩ := safe_phase_for_block N p hN v hv hm
  have hu : ∀ i ∈ A ∪ B ∪ E, (v i).Coprime p := by
    rw [hs]
    exact fun _ hi => (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2).symm
  have hc : ∀ j ∈ range p, ∃ i ∈ A ∪ B ∪ E, j ∈ arc N p s (v i) := by
    intro j hj
    have hh := shift_cover hp.pos hz hs hf j (mem_range.mp hj)
    by_contra! h'
    have h₁ : hits (A ∪ B) (grid N p v s) j = 0 := by
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun i hi => h' i (mem_union_left _ hi)))
    have h₂ : hits E (grid N p v s) j = 0 := by
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun i hi => h' i (mem_union_right _ hi)))
    omega
  exact product_obstruction s hp.pos h g hM hL
    (fun i hi => hu i (mem_union_left _ (mem_union_left _ hi)))
    (fun i hi => hu i (mem_union_right _ hi)) hb (by simpa only [Finset.mem_union] using hc) hsize

theorem product_budget {a b e : ℕ} (hN : 20 ≤ N) (hm : 5*(a+b+e) ≤ 3*N)
    (ha : 10*a ≤ 3*N) (he : (N ≤ 5*a ∧ 9*e ≤ N) ∨ (N ≤ 8*a ∧ 40*e ≤ N)) :
    (a:ℝ)*(20*N)+e*(20*N)*(40+1:ℝ) <
      (20*N-a*(40:ℝ))*(20*N-b*(40+1:ℝ)) := by
  have hn : (0:ℝ)<N := by positivity
  have hu : (10:ℝ)*a ≤ 3*N := by exact_mod_cast ha
  have hl : (5:ℝ)*(a+b+e) ≤ 3*N := by exact_mod_cast hm
  have hf := mul_le_mul_of_nonneg_right hl (show 0 ≤ 20*N-a*(40:ℝ) by linarith)
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hq : (N:ℝ) ≤ 5*a := by exact_mod_cast h₁
    have hr : 9*(e:ℝ) ≤ N := by exact_mod_cast h₂
    have ht := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hu)
    have hd := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg a : (0:ℝ)≤a)
    linarith only [hf,ht,hd,mul_le_mul_of_nonneg_right hu hn.le,sq_pos_of_pos hn]
  · have hq : (N:ℝ) ≤ 8*a := by exact_mod_cast h₁
    have hr : 40*(e:ℝ) ≤ N := by exact_mod_cast h₂
    have ht := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hu)
    have hd := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg a : (0:ℝ)≤a)
    linarith only [hf,ht,hd,mul_le_mul_of_nonneg_right hq hn.le,sq_pos_of_pos hn]

/-- Every equation in the exclusion test has a nonzero coefficient at its B index.
There may be arbitrary relations and collisions inside A, and also inside B. -/
theorem product_core (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hp' : 20*N ≤ p)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hs : A ∪ B ∪ E = units p v) (hc : 5*(A.card+B.card+E.card) ≤ 3*N)
    (ha : 10*A.card ≤ 3*N)
    (he : (N ≤ 5*A.card ∧ 9*E.card ≤ N) ∨ (N ≤ 8*A.card ∧ 40*E.card ≤ N))
    (hb : ∀ i ∈ B, away p (20*N) (20*N) v A (v i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  have h : ArcMesh (20*N) 40 N := by
    refine ⟨by omega,by omega,by omega,?_⟩
    push_cast
    ring
  change lonely N v
  by_contra hf
  have ho := obstruction hN hp hv hm hs h h hp' hp' hb (by omega) hf
  have hu := product_budget hN hc ha he
  push_cast at ho
  exact not_lt_of_ge ho hu

theorem narrow_budget {a b : ℕ} (hN : 20 ≤ N) (hm : 5*(a+b) ≤ 3*N)
    (ha : 3*N ≤ 20*a) (hb : 100*a ≤ 41*N) :
    (a:ℝ)*(10*N) < (4*N-a*(8:ℝ))*(10*N-b*(20+1:ℝ)) := by
  have hn : (0:ℝ)<N := by positivity
  have hu : (100:ℝ)*a ≤ 41*N := by exact_mod_cast hb
  have hq : 3*(N:ℝ) ≤ 20*a := by exact_mod_cast ha
  have hl : (5:ℝ)*(a+b) ≤ 3*N := by exact_mod_cast hm
  have hf := mul_le_mul_of_nonneg_right hl (show 0 ≤ 4*N-a*(8:ℝ) by linarith)
  have ht := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hu)
  linarith only [hf,ht,mul_le_mul_of_nonneg_right hq hn.le,sq_pos_of_pos hn]

theorem narrow_core (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hp' : 10*N ≤ p)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hs : A ∪ B = units p v) (hd : Disjoint A B)
    (ha : 3*N ≤ 20*A.card) (hA : 100*A.card ≤ 41*N)
    (hb : ∀ i ∈ B, away p (4*N) (10*N) v A (v i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  have h : ArcMesh (4*N) 8 N := by
    refine ⟨by omega,by omega,by omega,?_⟩
    push_cast
    ring
  have g : ArcMesh (10*N) 20 N := by
    refine ⟨by omega,by omega,by omega,?_⟩
    push_cast
    ring
  have hc := (unit_cut_totals hN hp hm hs hd 0).1
  change lonely N v
  by_contra hf
  have ho := obstruction (E:=∅) hN hp hv hm (by simpa using hs)
    h g (by omega) hp' hb (by omega) hf
  have hu := narrow_budget (b:=B.card) hN (by omega) ha hA
  simp only [card_empty,Nat.cast_zero,zero_mul,add_zero] at ho
  push_cast at ho
  exact not_lt_of_ge ho hu

end GB18.Multi
