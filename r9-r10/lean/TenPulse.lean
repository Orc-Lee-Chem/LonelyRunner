import R9Doubling

/-! Half-open semicircle signs and their exact finite-grid discrepancy.
Every denominator is allowed.  The two endpoints are assigned opposite
signs, including when they are sampled exactly. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


def Pulse (x : ℝ) : Prop := ∃ n : ℤ, -1/4 ≤ x-n ∧ x-n < 1/4

def sign (x : ℝ) : ℤ := if Pulse x then 1 else -1

theorem sign_int (x : ℝ) (k : ℤ) : sign (x+k)=sign x := by
  have he : Pulse (x+k) ↔ Pulse x := by
    constructor
    · rintro ⟨n,h₁,h₂⟩
      refine ⟨n-k,?_⟩
      push_cast
      constructor <;> linarith
    · rintro ⟨n,h₁,h₂⟩
      refine ⟨n+k,?_⟩
      push_cast
      constructor <;> linarith
  simp only [sign,he]

theorem sign_half (x : ℝ) : sign (x+1/2) = -sign x := by
  have he : Pulse (x+1/2) ↔ ¬Pulse x := by
    constructor
    · rintro ⟨n,h₁,h₂⟩ ⟨m,h₃,h₄⟩
      have hlo : (m:ℝ)<n := by linarith
      have hhi : (n:ℝ)<m+1 := by linarith
      have hlo' : m<n := by exact_mod_cast hlo
      have hhi' : n<m+1 := by exact_mod_cast hhi
      omega
    intro hn
    let n := ⌊x+1/4⌋
    have hl : (n:ℝ)≤x+1/4 := Int.floor_le _
    have hu : x+1/4<(n:ℝ)+1 := Int.lt_floor_add_one _
    have hh : 1/4 ≤ x-n := by
      by_contra! h
      exact hn ⟨n,by linarith,h⟩
    refine ⟨n+1,?_⟩
    push_cast
    constructor <;> linarith
  simp only [sign,he]
  by_cases h : Pulse x <;> simp [h]

theorem sign_odd_shift (x : ℝ) (m : ℕ) :
    sign (x+(m:ℝ)/2) = if m%2=0 then sign x else -sign x := by
  let k := m/2
  by_cases h : m%2=0
  · have he : (m:ℝ)=2*(k:ℝ) := by exact_mod_cast (show m=2*k by unfold k; omega)
    rw [ite_eq_left h,show x+(m:ℝ)/2=x+((k:ℤ):ℝ) by push_cast; linarith,sign_int]
  have he : (m:ℝ)=2*(k:ℝ)+1 := by exact_mod_cast (show m=2*k+1 by unfold k; omega)
  rw [ite_eq_right h,show x+(m:ℝ)/2=x+1/2+((k:ℤ):ℝ) by push_cast; linarith,sign_int,sign_half]

def signedCount (m n : ℕ) (x : ℝ) : ℤ :=
  ∑ j∈range n, sign (x+(m:ℝ)*j/n)

theorem signed_upper {m n : ℕ} (hn : 0<n) (hc : m.Coprime n) (x : ℝ) :
    signedCount m n x ≤ (n%2:ℕ) := by
  let S := (range n).filter (fun j : ℕ => Pulse (x+(m:ℝ)*j/n))
  have he (j : ℕ) (hj : j∈S) : ∃ k : ℤ,
      -1/4 ≤ x+(m:ℝ)*j/n-k ∧ x+(m:ℝ)*j/n-k < 1/4 := (mem_filter.mp hj).2
  choose! k hk using he
  let r (j : ℕ) : ℤ := (m:ℤ)*j-(n:ℤ)*k j
  let C := ⌈(n:ℝ)*(-1/4-x)⌉
  let f (j : ℕ) := (r j-C).toNat
  have hr (j : ℕ) (hj : j∈S) : C≤r j ∧ 2*(r j-C)<(n:ℤ) := by
    obtain ⟨hl,hu⟩ := hk _ hj
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    have hlo := mul_le_mul_of_nonneg_left hl hn'.le
    have hup := mul_lt_mul_of_pos_left hu hn'
    have he' : (n:ℝ)*((m:ℝ)*j/n)=(m:ℝ)*j := by field_simp
    have h₁ : (n:ℝ)*(-1/4-x) ≤ r j := by
      unfold r
      push_cast
      linarith only [hlo,he']
    have h₂ : (r j:ℝ)<(n:ℝ)*(1/4-x) := by
      unfold r
      push_cast
      linarith only [hup,he']
    have h₃ : (n:ℝ)*(-1/4-x) ≤ C := Int.le_ceil _
    refine ⟨Int.ceil_le.mpr h₁,?_⟩
    have h₄ : 2*((r j:ℝ)-C)<n := by linarith only [h₂,h₃]
    exact_mod_cast h₄
  have hm : Set.MapsTo f S (range ((n+1)/2)) := by
    intro j hj
    apply mem_range.mpr
    have := hr _ hj
    unfold f
    omega
  have hi : Set.InjOn f S := by
    intro i hi j hj heq
    have h₁ := hr i hi
    have h₂ := hr j hj
    have h₃ : r i=r j := by unfold f at heq; omega
    have h₄ : Nat.ModEq n (m*i) (m*j) := by
      rw [Nat.modEq_iff_dvd]
      refine ⟨k j-k i,?_⟩
      unfold r at h₃
      push_cast
      linarith only [h₃]
    have hh := Nat.ModEq.cancel_left_of_coprime hc.symm h₄
    exact hh.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
  have hcard := (card_le_card_of_injOn f hm hi).trans (card_range _).le
  have hs : signedCount m n x = 2*(S.card:ℤ)-n := by
    unfold signedCount S
    rw [card_filter,Nat.cast_sum]
    have hs' (j : ℕ) : sign (x+(m:ℝ)*j/n) =
        2*((if Pulse (x+(m:ℝ)*j/n) then 1 else 0 : ℕ):ℤ)-1 := by
      unfold sign
      split <;> norm_num
    simp_rw [hs']
    rw [sum_sub_distrib,← mul_sum,sum_const,card_range]
    simp
  rw [hs]
  omega

theorem signed_bound {m n : ℕ} (hn : 0<n) (hc : m.Coprime n) (x : ℝ) :
    |signedCount m n x| ≤ (n%2:ℕ) := by
  have hh : signedCount m n (x+1/2)= -signedCount m n x := by
    unfold signedCount
    rw [← sum_neg_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    rw [add_right_comm,sign_half]
  rw [abs_le]
  have h := signed_upper hn hc (x+1/2)
  rw [hh] at h
  exact ⟨by omega,signed_upper hn hc x⟩

#check Pulse
#print axioms Pulse
#check sign
#print axioms sign
#check sign_int
#print axioms sign_int
#check sign_half
#print axioms sign_half
#check sign_odd_shift
#print axioms sign_odd_shift
#check signedCount
#print axioms signedCount
#check signed_upper
#print axioms signed_upper
#check signed_bound
#print axioms signed_bound

end GB18.Ten
