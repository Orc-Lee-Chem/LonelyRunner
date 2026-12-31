import HalfCut
import UniformLabels

/-! No graph assumption. Corank refers to rows of arbitrary support
and entries bounded in absolute value by the displayed strict threshold. -/
noncomputable section
namespace GB18.Multi
open Finset PrimeBlockTools GB18.Mesh GB18.Label Module
open scoped Classical
set_option maxHeartbeats 850000

variable {N p q k : ℕ} {v : Fin (N-1) → ℕ} {A B : Finset (Fin (N-1))}

def corank (p M : ℕ) (v : Fin (N-1) → ℕ) := finrank ℚ (labels p M v (units p v))

theorem units_card (hN : 20 ≤ N)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5) :
    (units p v).card = N-1-2*N/5 := by
  have hc := card_filter_add_card_filter_not (s:=univ) (fun i => p ∣ v i)
  rw [hm, card_univ, Fintype.card_fin] at hc
  unfold units
  omega

theorem interval_budget {a b : ℕ} (h : 2*(a+b-k) < N) (ha : k ≤ a) (hb : k ≤ b)
    (hc : N^2 < (2*q+1)*(N-2*k)*(N-2*(a+b-k))) :
    N^2 < (2*q+1)*(N-2*a)*(N-2*b) := by
  have h₁ : 2*k ≤ N := by omega
  have h₂ : 2*a ≤ N := by omega
  have h₃ : 2*b ≤ N := by omega
  have he : (N-2*k)*(N-2*(a+b-k)) ≤ (N-2*a)*(N-2*b) := by
    zify [h₁,h.le,h₂,h₃,show k ≤ a+b by omega]
    have h₄ : (k:ℤ) ≤ a := by omega
    have h₅ : (k:ℤ) ≤ b := by omega
    nlinarith
  exact hc.trans_le (by simpa only [mul_assoc] using Nat.mul_le_mul_left (2*q+1) he)

theorem corank_core (hN : 20 ≤ N) (hp : p.Prime) (hq : 0 < q) (hp' : q*N ≤ p)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hk : 0 < k) (hm' : k ≤ ((units p v).card+2-2*k)*(corank p (q*N) v-k))
    (h : 2*((units p v).card-k) < N)
    (hc : N^2 < (2*q+1)*(N-2*k)*(N-2*((units p v).card-k)))
    (hd : k < corank p (q*N) v) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  obtain ⟨A,B,hU,hAB,ha,hb,hf⟩ := dimension_cut hk hm' hd
  rw [← hU,card_union_of_disjoint hAB] at h hc
  exact spectral_core hN hp hq hp' hv hm hU (by omega) (by omega) (interval_budget h ha hb hc) hf

theorem corank_half_core (hN : 20 ≤ N) (hp : p.Prime) (hq : 5*N ≤ 8*q) (hp' : q*N ≤ p)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hd : (units p v).card - (N-1)/2 < corank p (q*N) v) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  have hu := units_card hN hm
  let k := (units p v).card - (N-1)/2
  have hh : k ≤ ((units p v).card+2-2*k)*(corank p (q*N) v-k) := by
    have hg : k ≤ (units p v).card+2-2*k := by unfold k; omega
    exact hg.trans (Nat.le_mul_of_pos_right _ (by unfold k; omega))
  obtain ⟨A,B,hU,hAB,ha,hb,hf⟩ := dimension_cut (by unfold k; omega) hh hd
  unfold k at ha hb
  rw [← hU,card_union_of_disjoint hAB] at hu ha hb
  exact half_cut_core hN hp hq hp' hv hm hU hAB (by omega) (by omega) hf

theorem small_q_budget {m d : ℕ} (hN : 20 ≤ N) (hm : m = N-1-2*N/5)
    (h : (q=20 ∧ k=m-121*N/250 ∧ k<d) ∨ (q=4 ∧ k=m-2*N/5 ∧ k<d) ∨
      (q=3 ∧ k=m-31*N/85 ∧ k+1<d)) :
    0 < k ∧ k ≤ (m+2-2*k)*(d-k) ∧ k < d ∧ 2*(m-k) < N ∧
      N^2 < (2*q+1)*(N-2*k)*(N-2*(m-k)) := by
  rcases h with ⟨rfl,hk,hd⟩|⟨rfl,hk,hd⟩|⟨rfl,hk,hd⟩
  · have hb : k ≤ m+2-2*k := by omega
    refine ⟨by omega,hb.trans (Nat.le_mul_of_pos_right _ (by omega)),hd,by omega,?_⟩
    let x := N-2*k
    let y := N-2*(m-k)
    have h₁ : 125*(x+y) > 100*N := by unfold x y; omega
    have h₂ : 4*N ≤ 125*x := by unfold x; omega
    have h₃ : 4*N ≤ 125*y := by unfold y; omega
    have h₄ : 15625*(x*y) ≥ 384*N^2 := by
      nlinarith [Nat.mul_le_mul_left N h₁.le]
    change N^2 < 41*x*y
    nlinarith
  · have hb : k ≤ m+2-2*k := by omega
    refine ⟨by omega,hb.trans (Nat.le_mul_of_pos_right _ (by omega)),hd,by omega,?_⟩
    let x := N-2*k
    let y := N-2*(m-k)
    have h₁ : 5*(x+y) > 4*N := by unfold x y; omega
    have h₂ : N ≤ 5*x := by unfold x; omega
    have h₃ : N ≤ 5*y := by unfold y; omega
    have h₄ : 25*(x*y) ≥ 3*N^2 := by
      nlinarith [Nat.mul_le_mul_left N h₁.le]
    change N^2 < 9*x*y
    nlinarith
  · have hb : k ≤ (m+2-2*k)*2 := by omega
    refine ⟨by omega,hb.trans (Nat.mul_le_mul_left _ (by omega)),by omega,by omega,?_⟩
    let x := N-2*k
    let y := N-2*(m-k)
    have h₁ : 85*(x+y) > 68*N := by unfold x y; omega
    have h₂ : 23*N ≤ 85*x := by unfold x; omega
    have h₃ : 23*N ≤ 85*y := by unfold y; omega
    have h₄ : 7225*(x*y) ≥ 1035*N^2 := by
      nlinarith [Nat.mul_le_mul_left N h₁.le]
    change N^2 < 7*x*y
    nlinarith

theorem corank_linear_core (hN : 20 ≤ N) (hp : p.Prime) (hp' : q*N ≤ p)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (h : let m := (units p v).card
         let d := corank p (q*N) v
         (q=20 ∧ m-121*N/250 < d) ∨ (q=4 ∧ m-2*N/5 < d) ∨ (q=3 ∧ m-31*N/85+1 < d)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  let m := (units p v).card
  let d := corank p (q*N) v
  obtain ⟨k,hk⟩ : ∃ k, (q=20 ∧ k=m-121*N/250 ∧ k<d) ∨ (q=4 ∧ k=m-2*N/5 ∧ k<d) ∨
      (q=3 ∧ k=m-31*N/85 ∧ k+1<d) := by
    rcases h with ⟨hq,he⟩|⟨hq,he⟩|⟨hq,he⟩
    · exact ⟨_,Or.inl ⟨hq,rfl,he⟩⟩
    · exact ⟨_,Or.inr (Or.inl ⟨hq,rfl,he⟩)⟩
    · exact ⟨_,Or.inr (Or.inr ⟨hq,rfl,he⟩)⟩
  obtain ⟨hk',hm',hd,h',hc⟩ := small_q_budget hN (units_card hN hm) hk
  exact corank_core hN hp (by omega) hp' hv hm hk' hm' h' hc hd

end GB18.Multi

