import BandSpace

/-! Recover the exact discrete mean of a product at one frequency
from its values on a separate, equally spaced test grid. -/
noncomputable section
namespace GB18.Band
open Finset GB18.Mesh Complex
set_option maxHeartbeats 850000

variable {p q M : ℕ} {u t : ℤ}

def ordinate (q : ℕ) (x : ℝ) (j : ℕ) := (j:ℝ)/q+x

def sampled (q : ℕ) (x : ℝ) (f : ℝ → ℝ) :=
  (∑ j ∈ range q, f (ordinate q x j))/(q:ℝ)

theorem agree_loc {W : ℕ → ℂ} (ht : freeAt p M W u t)
    (x : ℝ) (n : ℤ) (hn : |n| < M) :
    avg (range p) (loc p u x) (fun j => W j*e (t*j/p)) (test n) =
      if n=0 then mode p W t else 0 := by
  have he : avg (range p) (loc p u x) (fun j => W j*e (t*j/p)) (test n) =
      mode p W (t+n*u)*e (n*x) := by
    rw [avg,mode,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [test,mul_assoc,← e_add,mul_assoc,← e_add,loc]
    push_cast
    ring_nf
  rw [he]
  split
  · rename_i h; simp [h,e_zero]
  · rename_i h
    obtain ⟨a,ha,b,hb,hab,he⟩ : ∃ a : ℕ, a < M ∧ ∃ b : ℕ, b < M ∧ a ≠ b ∧ n=(a:ℤ)-b := by
      rw [abs_lt] at hn
      by_cases hp : 0 ≤ n
      · exact ⟨n.toNat,by omega,0,by omega,by omega,by omega⟩
      · exact ⟨0,by omega,(-n).toNat,by omega,by omega,by omega⟩
    rw [he,ht a ha b hb hab,zero_mul]

theorem agree_grid (hq : 0 < q) (y : ℝ) (c : ℂ) (n : ℤ) (hn : |n| < q) :
    avg (range q) (ordinate q y) (fun _ => c/q) (test n) = if n=0 then c else 0 := by
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold avg
  split
  · rename_i h
    simp [h,test,e_zero]
    field_simp
  · rename_i h
    have hh : ¬(q:ℤ) ∣ n := fun hd => h (Int.eq_zero_of_abs_lt_dvd hd hn)
    have hg := D_grid hq n
    simp only [hh,↓reduceIte,Nat.cast_zero] at hg
    calc
      _ = c/q*(D q (n/q)*e (n*y)) := by
        rw [D,sum_mul,mul_sum]
        apply sum_congr rfl
        intro j _
        rw [test,← e_add,ordinate]
        ring_nf
      _ = 0 := by rw [hg,zero_mul,mul_zero]

theorem band.mean {f : ℝ → ℝ} (h : band M (fun x => (f x:ℂ))) (hq : 0 < q)
    (hm : M ≤ q) (p : ℕ) (u : ℤ) (x y : ℝ) :
    exactMean p M u (fun j => f (loc p u x j)) (sampled q y f) := by
  intro W t ht
  have he := h (range p) (range q) (loc p u x) (ordinate q y)
    (fun j => W j*e (t*j/p)) (fun _ => mode p W t/q)
    (fun n hn => (agree_loc ht x n hn).trans
      (agree_grid hq y (mode p W t) n (by omega)).symm)
  simp only [avg,← mul_sum] at he
  rw [mode,sampled,ofReal_div,ofReal_sum,ofReal_natCast]
  rw [show (∑ j ∈ range p, W j*(f (loc p u x j):ℂ)*e (t*j/p)) =
      (∑ j ∈ range p, W j*e (t*j/p)*(f (loc p u x j):ℂ)) by
      exact sum_congr rfl fun _ _ => mul_right_comm ..,he]
  ring

end GB18.Band

