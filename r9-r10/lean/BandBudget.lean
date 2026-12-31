import BandCount
import ForestSparseR10

/-! Explicit prime-independent mixed-height criterion. -/
noncomputable section
namespace GB18.ForestBands
open Finset GB18.Mesh GB18.Label GB18.Multi GB18.Forest Module
open scoped Classical
set_option maxHeartbeats 2200000

variable {N p q Q k : ℕ} {ι : Type} [DecidableEq ι] {A B : Finset ι} {v : ι → ℕ}

def budget (N Q q m k : ℕ) : Prop :=
  4*Q^4*(2*q+1)^3*(k-1)*(k-2)*(3*m-2*k)+48*Q^4*q^3*N^2*m+24*Q^2*q^3*N*m <
    3*numer Q*q^3*N*(k-1)*(2*m-k)+24*Q^4*q^3*N^3

theorem excess_bound {R : ι → Finset ι} {s : ℝ} (hp : 0<p) (hN : 20 ≤ N)
    (hQ : 0<Q) (hq : 0<q) (hp' : Q^2*N^2 ≤ p)
    (hs : ∀ y ∈ B, R y ⊆ A) (hR : ∀ y ∈ A, R y=A.erase y)
    (hC : ∀ y ∈ A ∪ B, (R y).card=A.card-1 ∧ pairCone p (Q*N) v y (R y) ∧
        cone p (q*N) v y (R y))
    (ht : N*(∑ j ∈ range p, (hits A (grid N p v s) j+hits B (grid N p v s) j)) ≤
          (A.card+B.card)*(2*p+N))
    (hh : ∀ j < p, 1 ≤ hits A (grid N p v s) j+hits B (grid N p v s) j) :
    ¬budget N Q q (A.card+B.card) A.card := by
  have h := charge_total hs hR hh
  have ca := fun y (hy : y ∈ A) => hC y (mem_union_left _ hy)
  have cb := fun y (hy : y ∈ B) => hC y (mem_union_right _ hy)
  have e₁ := edge_sum hN hQ hp (B:=A) (R:=R) (v:=v) (k:=A.card)
    (fun y hy => ⟨(ca y hy).1,(ca y hy).2.1⟩) s
  have e₂ := edge_sum hN hQ hp (B:=B) (R:=R) (v:=v) (k:=A.card)
    (fun y hy => ⟨(cb y hy).1,(cb y hy).2.1⟩) s
  have w₁ := wedge_sum hN hq hp (B:=A) (R:=R) (v:=v) (k:=A.card)
    (fun y hy => ⟨(ca y hy).1,(ca y hy).2.2⟩) s
  have w₂ := wedge_sum hN hq hp (B:=B) (R:=R) (v:=v) (k:=A.card)
    (fun y hy => ⟨(cb y hy).1,(cb y hy).2.2⟩) s
  unfold budget
  rw [show 2*(A.card+B.card)-A.card=A.card+2*B.card by omega,
    show 3*(A.card+B.card)-2*A.card=A.card+3*B.card by omega]
  intro hu
  linarith only [Nat.mul_lt_mul_of_pos_right hu hp,
    Nat.mul_le_mul_left (4*Q^4*q^3*N^3) h,Nat.mul_le_mul_left (24*Q^4*q^3*N^2) ht,
    Nat.mul_le_mul_left (24*Q^2*q^3*(A.card+B.card)*N) hp',
    Nat.mul_le_mul_left (q^3*N) e₁,Nat.mul_le_mul_left (q^3*N) e₂,
    Nat.mul_le_mul_left (Q^4) w₁,Nat.mul_le_mul_left (Q^4) w₂]

variable {w : Fin (N-1) → ℕ} {P D : Finset (Fin (N-1))}
variable {R : Fin (N-1) → Finset (Fin (N-1))}

theorem local_core (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < w i)
    (hm : (univ.filter (fun i => p ∣ w i)).card = 2*N/5)
    (hU : P ∪ D = units p w) (hd : Disjoint P D)
    (hQ : 0<Q) (hq : 0<q) (hk : 3 ≤ P.card) (hs : ∀ y ∈ D, R y ⊆ P) (hR : ∀ y ∈ P, R y=P.erase y)
    (hC : ∀ y ∈ P ∪ D, (R y).card=P.card-1 ∧ pairCone p (Q*N) w y (R y) ∧
        cone p (q*N) w y (R y))
    (hc : budget N Q q (N-1-2*N/5) P.card) : lonely N w := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<P.card by omega)
  obtain ⟨hr,hf⟩ := hC i (mem_union_left _ hi)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<(R i).card by omega)
  have hpp := square_pack hp.pos (hf.1 j hj)
  rw [mul_pow Q N 2] at hpp
  obtain ⟨s,hz⟩ := PrimeBlockTools.safe_phase_for_block N p hN w hv hm
  obtain ⟨ht,hx⟩ := unit_cut_totals hN hp hm hU hd s
  rw [← ht] at hc
  by_contra hn
  exact excess_bound hp.pos hN hQ hq hpp hs hR hC hx (shift_cover hp.pos hz hU hn) hc

end GB18.ForestBands
