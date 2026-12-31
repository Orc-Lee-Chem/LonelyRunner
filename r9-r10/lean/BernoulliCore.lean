import BernoulliBound
import ChebyshevMask
import SixGrid

/-! A sparse-relation test on the actual velocity family.
A triple relation does not suffice in general: this test is for up to 2t+1 indices. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 1200000

variable {N p M K L R d t : ℕ} {v : Fin (N-1) → ℕ} {A B E : Finset (Fin (N-1))}
    {f : ℕ → ℝ} {ε : ℝ}

theorem sparse_mask_obstruction (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hs : A ∪ B ∪ E = units p v)
    (h : ArcMesh M K N) (g : ArcMesh L R N) (hM : M ≤ p) (hL : L ≤ p)
    (hb : ∀ i ∈ B, sparseAway p M L d v A (v i))
    (hf : approx A.card d ε f) (hε : 0 ≤ ε)
    (hsize : B.card*(R+1) ≤ L) (hl : ¬ lonely N v) :
    ((M:ℝ)-A.card*K)*(L-B.card*(R+1:ℝ)) ≤ A.card*L+E.card*M*(R+1:ℝ)+
      ε*A.card*K*B.card*(R+1:ℝ) := by
  obtain ⟨s,hz⟩ := safe_phase_for_block N p hN v hv hm
  have hu : ∀ i ∈ A ∪ B ∪ E, (v i).Coprime p := by
    rw [hs]
    exact fun _ hi => (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2).symm
  have hc : ∀ j ∈ range p, ∃ i ∈ A ∪ B ∪ E, j ∈ arc N p s (v i) := by
    intro j hj
    have hh := shift_cover hp.pos hz hs hl j (mem_range.mp hj)
    by_contra! h'
    have h₁ : hits (A ∪ B) (grid N p v s) j = 0 := by
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun i hi => h' i (mem_union_left _ hi)))
    have h₂ : hits E (grid N p v s) j = 0 := by
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr (fun i hi => h' i (mem_union_right _ hi)))
    omega
  exact sparse_obstruction s hp.pos h g hM hL
    (fun i hi => hu i (mem_union_left _ (mem_union_left _ hi)))
    (fun i hi => hu i (mem_union_right _ hi)) hb hf hε
    (by simpa only [Finset.mem_union] using hc) hsize

theorem sparse_mask_budget {a b e : ℕ} (hN : 20 ≤ N) (hm : 5*(a+b+e) ≤ 3*N)
    (ha : 50*a ≤ 21*N) (hb : 50*b ≤ 21*N) (he : 525*e ≤ N) :
    (a:ℝ)*(20*N)+e*(20*N)*(40+1:ℝ)+1/4*a*40*b*(40+1:ℝ) <
      (20*N-a*(40:ℝ))*(20*N-b*(40+1:ℝ)) := by
  have hn : (0:ℝ)<N := by positivity
  have hu : (50:ℝ)*a ≤ 21*N := by exact_mod_cast ha
  have hv : (50:ℝ)*b ≤ 21*N := by exact_mod_cast hb
  have hw : (525:ℝ)*e ≤ N := by exact_mod_cast he
  have hl : (5:ℝ)*(a+b+e) ≤ 3*N := by exact_mod_cast hm
  have hf := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  linarith only [hf,mul_le_mul_of_nonneg_right hl hn.le,mul_le_mul_of_nonneg_right hw hn.le,
    sq_pos_of_pos hn]

theorem cheb_core (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hp' : 20*N ≤ p)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hs : A ∪ B ∪ E = units p v) (hc : 5*(A.card+B.card+E.card) ≤ 3*N)
    (ha : 50*A.card ≤ 21*N) (hb : 50*B.card ≤ 21*N) (he : 525*E.card ≤ N)
    (ht : A.card ≤ 2*t^2+1)
    (hw : ∀ i ∈ B, sparseAway p (20*N) (20*N) (2*t) v A (v i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  have hu : (units p v).card = N-1-2*N/5 := by
    have h' := card_filter_add_card_filter_not (s:=univ) (fun i => p ∣ v i)
    rw [hm, card_univ, Fintype.card_fin] at h'
    unfold units
    omega
  have ha' : 2 ≤ A.card := by
    have he' := (card_union_le (A ∪ B) E).trans (Nat.add_le_add_right (card_union_le A B) _)
    rw [hs] at he'
    omega
  obtain ⟨f,hf⟩ := cheb_approx ha' ht
  have h : ArcMesh (20*N) 40 N := by
    refine ⟨by omega,by omega,by omega,?_⟩
    push_cast
    ring
  change lonely N v
  by_contra hl
  have ho := sparse_mask_obstruction hN hp hv hm hs h h hp' hp' hw hf
    (by norm_num) (by omega) hl
  have hn := sparse_mask_budget hN hc ha hb he
  push_cast at ho
  exact not_lt_of_ge ho hn

end GB18.Multi

