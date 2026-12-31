import ProductCore

/-! Exact two-block spectral test, including all cuts with each side strictly below N/2.
No within-side independence is assumed. -/
namespace GB18.Multi
open Finset PrimeBlockTools GB18.Mesh
open scoped Classical
set_option maxHeartbeats 900000

variable {N p q : ℕ} {v : Fin (N-1) → ℕ} {A B : Finset (Fin (N-1))}

theorem spectral_budget {a b : ℕ} (hN : 20 ≤ N) (hq : 0 < q)
    (ha : 2*a < N) (hb : 2*b < N)
    (hc : N^2 < (2*q+1)*(N-2*a)*(N-2*b)) :
    b*(2*q+1) ≤ q*N ∧
    (a:ℝ)*(q*N:ℝ) < (q*N-a*(2*q:ℝ))*(q*N-b*(2*q+1:ℝ)) := by
  have hn : (0:ℝ) < N := by positivity
  have hu : (0:ℝ) < q := by positivity
  have hy : (0:ℝ) ≤ (N:ℝ)-2*b := by exact sub_nonneg.mpr (by exact_mod_cast hb.le)
  have ht : (N:ℝ)^2 < (2*q+1:ℝ)*(N-2*a)*(N-2*b) := by
    have h' : (N:ℝ)^2 < ((2*q+1:ℕ):ℝ)*((N-2*a:ℕ):ℝ)*((N-2*b:ℕ):ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub ha.le,Nat.cast_sub hb.le] at h'
    push_cast at h'
    exact h'
  constructor
  · have hs : (b:ℝ)*(2*q+1:ℝ) < q*N := by
      apply lt_of_mul_lt_mul_left _ hn.le
      linarith only [ht,mul_nonneg (show (0:ℝ)≤(2*q+1:ℝ)*a by positivity) hy]
    exact_mod_cast hs.le
  · linarith only [mul_lt_mul_of_pos_left ht hu]

theorem half_budget {a b : ℕ} (hN : 20 ≤ N) (hm : 5*(a+b) < 3*N)
    (ha : 2*a < N) (hb : 2*b < N) (hq : 5*N ≤ 8*q) :
    N^2 < (2*q+1)*(N-2*a)*(N-2*b) := by
  let x := N-2*a
  let y := N-2*b
  have hx : 1 ≤ x := by unfold x; omega
  have hy : 1 ≤ y := by unfold y; omega
  have hxy : 4*N ≤ 5*(x*y)+3 := by
    have hu : 4*N+2 ≤ 5*(x+y) := by unfold x y; omega
    nlinarith
  change N^2 < (2*q+1)*x*y
  linarith only [hN,Nat.mul_le_mul_right (x*y) hq,Nat.mul_le_mul_left N hxy,hxy]

theorem spectral_core (hN : 20 ≤ N) (hp : p.Prime) (hq : 0 < q) (hp' : q*N ≤ p)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hs : A ∪ B = units p v)
    (ha : 2*A.card < N) (hb : 2*B.card < N)
    (hc : N^2 < (2*q+1)*(N-2*A.card)*(N-2*B.card))
    (hf : ∀ i ∈ B, away p (q*N) (q*N) v A (v i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  obtain ⟨hl,hu⟩ := spectral_budget hN hq ha hb hc
  have h : ArcMesh (q*N) (2*q) N := by
    refine ⟨by nlinarith,by omega,by nlinarith,?_⟩
    push_cast
    field_simp
    ring
  change lonely N v
  by_contra ht
  have ho := obstruction (E:=∅) hN hp hv hm (by simpa using hs) h h hp' hp' hf hl ht
  simp only [card_empty,Nat.cast_zero,zero_mul,add_zero] at ho
  push_cast at ho
  exact not_lt_of_ge ho hu

theorem half_cut_core (hN : 20 ≤ N) (hp : p.Prime)
    (hq : 5*N ≤ 8*q) (hp' : q*N ≤ p)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 2*N/5)
    (hs : A ∪ B = units p v) (hd : Disjoint A B)
    (ha : 2*A.card < N) (hb : 2*B.card < N)
    (hf : ∀ i ∈ B, away p (q*N) (q*N) v A (v i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  have hc := (unit_cut_totals hN hp hm hs hd 0).1
  exact spectral_core hN hp (by omega) hp' hv hm hs ha hb (half_budget hN (by omega) ha hb hq) hf

end GB18.Multi

