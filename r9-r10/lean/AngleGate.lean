import AngleExcess
import TwoPins
import SixGrid
noncomputable section
namespace GB18.AngleGram
open Finset Mesh
open scoped Classical ComplexConjugate Real
set_option maxHeartbeats 1400000


open PrimeBlockTools Multi
variable {I : Type*} {N p : ℕ}

def test (p M : ℕ) (U J : Finset I) (v : I → ℕ) (a : I → ℤ) : Prop :=
  J ⊆ U ∧ (∀ i ∈ J, a i = (v i:ℤ) ∨ a i = -(v i:ℤ)) ∧
    (∀ i ∈ J, ∀ k ∈ U, k ≠ i → ∀ b : ℤ, |b| < M → ¬ (p:ℤ) ∣ a i+b*v k) ∧
    ∀ i ∈ J, ∀ k ∈ J, i ≠ k → clean p M U v (a i-a k)

theorem angle_escape (hN : 20 ≤ N) (hp : 0 < p) (hbig : (20*N)^2 ≤ p)
    (U J : Finset I) (v : I → ℕ) (a : I → ℤ)
    (hc : ∀ k ∈ U, (v k).Coprime p) (ht : test p (20*N) U J v a)
    (hk : (41*(U.card:ℝ)-20*N)^2 < 36.99^2*(J.card:ℝ))
    (s : ℝ) : ∃ j ∈ range p, ∀ i ∈ U, j ∉ arc N p s (v i) := by
  by_contra! h
  have hne : J.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,mul_zero] at hk
    exact hk.not_ge (sq_nonneg _)
  have hm : 20*N ≤ p := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (20*N)).trans hbig
  have hb : ∀ k ∈ U, ∀ b : ℤ, |b| < (↑(20*N:ℕ):ℤ) → (p:ℤ) ∣ b*v k → b=0 :=
    fun k hku _ => GB18.Label.unit_coeff hm (hc k hku)
  have hq := orthogonal_bound J (excess N p U v s) (fun i => character p s (a i))
    (p:=p) (fun j hj => nonnegative hN (h j hj))
    (fun i hi k hk hne' => excess_cross hN hp U v s (a i) (a k)
      (hne.mono ht.1) (ht.2.2.2 i hi k hk hne'))
    (fun _ _ => character_unit _ _ _)
    (B:=36.99*(p:ℝ)*(20*N)) (by positivity)
    (fun i hi => excess_diagonal hN hp hbig U v s _ i (ht.1 hi) (ht.2.1 i hi)
      (hc i (ht.1 hi)) (hb i (ht.1 hi)) (ht.2.2.1 i hi))
  rw [excess_sum hN hp U v s hb] at hq
  have hn : 0 < N := by omega
  have hh := mul_lt_mul_of_pos_left hk (show 0 < ((p:ℝ)*(20*N))^2 by positivity)
  linarith only [hh,hq]

theorem signed_gate (hN : 20 ≤ N) (hp : p.Prime) (hbig : (20*N)^2 ≤ p)
    (v : Fin (N-1) → ℕ) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (J : Finset (Fin (N-1))) (a : Fin (N-1) → ℤ)
    (ht : test p (20*N) (units p v) J v a)
    (hk : (41*((units p v).card:ℝ)-20*N)^2 < 36.99^2*(J.card:ℝ)) :
    lonely N v := by
  by_contra hf
  obtain ⟨s,hs⟩ := safe_phase_for_block N p hN v hv hm
  obtain ⟨j,hj,hj'⟩ := angle_escape hN hp.pos hbig (units p v) J v a
    (fun i hi => (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2).symm) ht hk s
  have he := shift_cover hp.pos hs (A:=units p v) (B:=∅) (union_empty _) hf j (mem_range.mp hj)
  have hx : 0 < ((units p v).filter (fun i => j ∈ grid N p v s i)).card := by
    simpa only [hits,filter_empty,card_empty,add_zero,Nat.one_le_iff_ne_zero,
      Nat.pos_iff_ne_zero] using he
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hx
  exact hj' i (mem_filter.mp hi).1 (mem_filter.mp hi).2


#check test
#print axioms test
#check angle_escape
#print axioms angle_escape
#check signed_gate
#print axioms signed_gate
end GB18.AngleGram
