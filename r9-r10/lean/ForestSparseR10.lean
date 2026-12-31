import ForestBudget

/-! The rank criterion uses only short relations supported on at most
three coordinates of the set of units. -/
noncomputable section
namespace GB18.Forest
open Finset GB18.Mesh GB18.Label GB18.Multi Module
open scoped Classical
set_option maxHeartbeats 1350000

variable {ι : Type} [DecidableEq ι] {N p M k : ℕ} {U A B S : Finset ι} {v : ι → ℕ}


theorem pinSet.prime_bound (h : pinSet p M v U A) (hp : 0<p)
    (hA : A.Nonempty) : M ≤ p := by
  obtain ⟨i,hi⟩ := hA
  obtain ⟨f,hf,_,hne⟩ := h.2 i hi
  by_contra! hn
  have he := sparse_coordinate (A:=∅) (d:=2) (c:=fun _ => 0) (b:=(p:ℤ))
    (empty_subset U) (h.1 hi) (by simp) (by simp) (by simpa using hn)
    (by simp) (by simp) hf
  have : (p:ℚ)*f i=0 := by simpa using he
  exact (mul_ne_zero (by positivity) hne) this

variable {w : Fin (N-1) → ℕ} {P Q : Finset (Fin (N-1))}
variable {R : Fin (N-1) → Finset (Fin (N-1))}

theorem local_core (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < w i)
    (hm : (univ.filter (fun i => p ∣ w i)).card = 2*N/5)
    (hU : P ∪ Q = units p w) (hd : Disjoint P Q)
    (hk : 3 ≤ P.card) (hs : ∀ y ∈ Q, R y ⊆ P) (hR : ∀ y ∈ P, R y=P.erase y)
    (hC : ∀ y ∈ P ∪ Q, (R y).card=P.card-1 ∧ cone p (20*N) w y (R y))
    (hc : budget N (N-1-2*N/5) P.card) : lonely N w := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<P.card by omega)
  obtain ⟨hr,hf⟩ := hC i (mem_union_left _ hi)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<(R i).card by omega)
  have hpp := square_pack hp.pos (hf.edge (by omega) (by omega) hj)
  rw [show (20*N)^2=400*N^2 by ring] at hpp
  obtain ⟨s,hz⟩ := PrimeBlockTools.safe_phase_for_block N p hN w hv hm
  obtain ⟨ht,hx⟩ := unit_cut_totals hN hp hm hU hd s
  rw [← ht] at hc
  by_contra hn
  exact excess_bound hp.pos hN hk hpp hs hR hC hx (shift_cover hp.pos hz hU hn) hc

theorem sparse_core (hN : 20 ≤ N) (hp : p.Prime) (hv : ∀ i, 0 < w i)
    (hm : (univ.filter (fun i => p ∣ w i)).card = 2*N/5)
    (hk : 3 ≤ k) (hd : k ≤ sparseCorank p (20*N) 3 w)
    (hc : budget N (N-1-2*N/5) k) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((w i:ℝ)*t)) (1-Int.fract ((w i:ℝ)*t)) := by
  obtain ⟨P,hP,hpin⟩ := select_pins (U:=units p w) (v:=w) hd
  have ha : 0<P.card := by omega
  have hm' := hpin.prime_bound hp.pos (card_pos.mp ha)
  have hu : ∀ i ∈ units p w, (w i).Coprime p :=
    fun _ hi => (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2).symm
  obtain ⟨R,hR,hS⟩ := hpin.neighbours hm' hu ha
  have he : P ∪ (units p w \ P) = units p w := union_sdiff_of_subset hpin.1
  apply local_core (R:=R) hN hp hv hm he disjoint_sdiff_self_right (by omega)
    (fun y hy => (hS y (mem_sdiff.mp hy).1).1) hR
  · rw [he]
    exact fun y hy => (hS y hy).2
  · rwa [hP]

end GB18.Forest
