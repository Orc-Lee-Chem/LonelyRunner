import FibreCriterion
import AxisWindow

/-! A quantitative lower bound on short relations, with repeated velocities retained. -/
noncomputable section
namespace GB18.Multi
open Finset PrimeBlockTools GB18.Mesh GB18.Axis
open scoped Classical
set_option maxHeartbeats 850000

variable {N p : ℕ}

theorem mixed_upper (hN : 20 ≤ N) (hp : 0 < p) (s : ℝ) (u v w : ℕ)
    (h : free2 p (20*N) u w) :
    8000*N^3*(arc N p s u ∩ arc N p s v ∩ arc N p s w).card ≤
      68921*p + (if free3 p (20*N) u v w then 0 else 33620*N-68921)*p := by
  split
  · rename_i he
    have hmesh : ArcMesh (20*N) 40 N := by
      refine ⟨by omega,by omega,by omega,?_⟩
      push_cast
      ring
    have ht := grid_triple_bound hmesh hp s u v w he
    push_cast at ht
    rw [zero_mul,add_zero]
    have ht' : 8000*(N:ℝ)^3*(arc N p s u ∩ arc N p s v ∩ arc N p s w).card ≤
        68921*p := by linarith only [ht]
    exact_mod_cast ht'
  · have hh := window_upper (K:=40) hN hp (by decide) (by omega) u w s s h
    have hw : (40:ℝ)/(40*N:ℝ) = 1/N := by ring
    push_cast at hh
    rw [hw] at hh
    have ht : 400*N^2*(arc N p s u ∩ arc N p s w).card ≤ 1681*p := by
      unfold arc at *
      exact_mod_cast (show 400*(N:ℝ)^2*(eligibleGrid u p (1/N) s ∩ eligibleGrid w p (1/N) s).card ≤
        1681*p by linarith only [hh])
    have he : arc N p s u ∩ arc N p s v ∩ arc N p s w ⊆ arc N p s u ∩ arc N p s w :=
      fun _ hi => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hi).1).1,(mem_inter.mp hi).2⟩
    have hg : 68921+(33620*N-68921) = 33620*N := by omega
    rw [← add_mul,hg]
    exact le_trans (Nat.mul_le_mul_left _ (card_le_card he))
      (show 8000*N^3*(arc N p s u ∩ arc N p s w).card ≤ 33620*N*p by
        linarith only [Nat.mul_le_mul_left (20*N) ht])

variable {v : Fin (N-1) → ℕ} {A B : Finset (Fin (N-1))}

def shortTriples (p : ℕ) (v : Fin (N-1) → ℕ) (A B : Finset (Fin (N-1))) :=
  ∑ i ∈ A, ∑ k ∈ A.erase i, ∑ l ∈ B,
    (if free3 p (20*N) (v i) (v k) (v l) then 0 else 1 : ℕ)

theorem sparse_cap (hN : 20 ≤ N) (hp : 0 < p) (s : ℝ) (h : separated p v A B) :
    8000*N^3*mixedTriples A B (grid N p v s) ≤
    68921*p*(A.card*(A.card-1)*B.card)+(33620*N-68921)*p*shortTriples p v A B := by
  let T := 33620*N-68921
  let D := fun i k l => if free3 p (20*N) (v i) (v k) (v l) then 0 else 1
  let F := fun i k l => (arc N p s (v i) ∩ arc N p s (v k) ∩ arc N p s (v l)).card
  have hc : ∀ i ∈ A, ∀ k ∈ A.erase i, ∀ l ∈ B,
      8000*N^3*F i k l ≤ 68921*p+T*p*D i k l := by
    intro i hi k _ l hl
    have ht := mixed_upper hN hp s (v i) (v k) (v l) (h i hi l hl)
    unfold D T F
    split <;> rename_i hh <;> simp only [hh,↓reduceIte,mul_zero,zero_mul,mul_one] at * <;> exact ht
  have ht := sum_le_sum (s:=A) (fun i hi =>
    sum_le_sum (s:=A.erase i) (fun k hk =>
      sum_le_sum (s:=B) (fun l hl => hc i hi k hk l hl)))
  have he : (∑ i ∈ A, ∑ _k ∈ A.erase i, ∑ _l ∈ B, 68921*p) =
      68921*p*(A.card*(A.card-1)*B.card) := by
    calc
      _ = ∑ _i ∈ A, (A.card-1)*(B.card*(68921*p)) := by
        apply sum_congr rfl
        intro i hi
        rw [sum_const,sum_const,card_erase_of_mem hi]
        simp
      _ = _ := by simp; ring
  simp only [sum_add_distrib,← mul_sum] at ht he
  rw [he] at ht
  exact ht

/-- R counts ordered triples. Relations with a zero coefficient on the B index
are included; the pairwise cross-cut hypothesis excludes all other two-point cases. -/
theorem many_short (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B)
    (ha : 3*N ≤ 20*A.card) (hb : A.card ≤ B.card)
    (h : separated p v A B) (hf : ¬ lonely N v) :
    11079*A.card^2*B.card+68921*A.card*B.card < (33620*N-68921)*shortTriples p v A B := by
  have hp' := h.large hp (card_pos.mp (by omega)) (card_pos.mp (by omega))
  obtain ⟨s,hz⟩ := safe_phase_for_block N p hN v hv hm
  have ht := (vertical_triple hN hp hp' hm hU hd ha hb hz (h.floor hp hN s) hf).1
  have hu := sparse_cap hN hp.pos s h
  have he : A.card*(A.card-1)+A.card=A.card^2 := by
    linarith only [congrArg (fun x => A.card*x) (show A.card-1+1=A.card by omega)]
  apply lt_of_mul_lt_mul_left _ hp.pos.le
  linarith only [hu,Nat.mul_lt_mul_of_pos_left ht (show 0<8000 by decide),
    congrArg (fun x => 68921*p*x*B.card) he]

theorem sparse_core (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hU : A ∪ B = units p v) (hd : Disjoint A B)
    (ha : 3*N ≤ 20*A.card) (hb : A.card ≤ B.card)
    (h : separated p v A B)
    (hs : (33620*N-68921)*shortTriples p v A B ≤ 11079*A.card^2*B.card+68921*A.card*B.card) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  change lonely N v
  by_contra hf
  exact not_lt_of_ge hs (many_short hN hp hv hm hU hd ha hb h hf)

end GB18.Multi
