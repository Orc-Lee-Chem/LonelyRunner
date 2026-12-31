import R9Doubling

/-! Eleven positive steps of length strictly below one tenth. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Orbit
set_option maxHeartbeats 2000000

variable {A : Finset ℕ} {f : ℕ → ℝ} {a : ℕ}

def Packed (A : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ i∈A, ∃ j∈A, ∃ n : ℤ, 0 < f j-f i-n ∧ f j-f i-n < 1/10

structure Walk (A : Finset ℕ) (f : ℕ → ℝ) (a : ℕ) where
  w : ℕ → ℕ
  z : ℕ → ℤ
  mem : ∀ i, w i ∈ A
  start : w 0 = a
  base : z 0 = 0
  inc : ∀ i, 0 < (f (w (i+1))-z (i+1)) - (f (w i)-z i) ∧
    (f (w (i+1))-z (i+1)) - (f (w i)-z i) < 1/10

theorem walk_exists (ha : a ∈ A) (h : Packed A f) : Nonempty (Walk A f a) := by
  have hx (i : ℕ) (_hi : i∈A) :
      ∃ u : ℕ × ℤ, u.1∈A ∧ 0 < f u.1-f i-u.2 ∧ f u.1-f i-u.2 < 1/10 := by
    obtain ⟨j,hj,n,h₁,h₂⟩ := h i _hi
    exact ⟨(j,n),hj,h₁,h₂⟩
  choose! next hn using hx
  let run : ℕ → ℕ × ℤ := Nat.rec (motive:=fun _ => ℕ × ℤ) (a,0)
    (fun _ u => ((next u.1).1,u.2+(next u.1).2))
  have hmem (i : ℕ) : (run i).1∈A := by
    induction i with
    | zero => exact ha
    | succ i ih => exact (hn _ ih).1
  refine ⟨fun i => (run i).1,fun i => (run i).2,hmem,rfl,rfl,?_⟩
  intro i
  have hr : run (i+1) = ((next (run i).1).1,(run i).2+(next (run i).1).2) := rfl
  rw [hr]
  dsimp only
  push_cast
  obtain ⟨_,h₁,h₂⟩ := hn _ (hmem i)
  constructor <;> linarith only [h₁,h₂]

def lengthAt (W : Walk A f a) (i : ℕ) : ℝ := f (W.w i)-W.z i-f a

def debt (W : Walk A f a) (i : ℕ) : ℝ := i - 10*lengthAt W i

theorem length_inc (W : Walk A f a) : StrictMono (lengthAt W) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold lengthAt
  linarith only [(W.inc i).1]

theorem debt_inc (W : Walk A f a) : StrictMono (debt W) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold debt lengthAt
  push_cast
  linarith only [(W.inc i).2]

theorem no_repeat (W : Walk A f a) {i j : ℕ} (hi : i<j) (hj : j ≤ i + 10) :
    W.w i ≠ W.w j := by
  intro he
  have hl := length_inc W hi
  have hd := debt_inc W hi
  have hb : (j:ℝ) ≤ i+10 := by exact_mod_cast hj
  unfold debt lengthAt at hd
  unfold lengthAt at hl
  rw [he] at hd hl
  have hu : (0:ℝ) < (W.z i:ℝ)-W.z j := by linarith only [hl]
  have hv : (W.z i:ℝ)-W.z j < 1 := by linarith only [hd,hb]
  have hu' : 0 < W.z i-W.z j := by exact_mod_cast hu
  have hv' : W.z i-W.z j < 1 := by exact_mod_cast hv
  omega

theorem visits (W : Walk A f a) (hc : A.card ≤ 11) :
    (range 11).image W.w = A := by
  have hi : Set.InjOn W.w (range 11) := by
    intro i hi j hj he
    have h₁ := mem_range.mp hi
    have h₂ := mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact (no_repeat W h (by omega) he).elim
    · exact h
    · exact (no_repeat W h (by omega) he.symm).elim
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact W.mem _
  · rw [card_image_iff.mpr hi,card_range]
    exact hc

theorem debt_unit (W : Walk A f a) (hc : A.card ≤ 11) {i : ℕ} (hi : i < 11) :
    0 ≤ debt W i ∧ debt W i < 1 := by
  have he : W.w 11 ∈ (range 11).image W.w := (visits W hc).symm ▸ W.mem 11
  obtain ⟨j,hj,hj'⟩ := mem_image.mp he
  have hj'': j<11 := mem_range.mp hj
  have hj₀ : j=0 := by
    by_contra h
    exact no_repeat W hj'' (by omega) hj'
  rw [hj₀,W.start] at hj'
  have hl := length_inc W (show 0<11 by decide)
  have hu := debt_inc W (show 0<11 by decide)
  simp only [debt,lengthAt,W.start,W.base,Int.cast_zero,← hj'] at hl hu
  push_cast at hu
  have hz : W.z 11 = -1 := by
    have h₁ : (W.z 11:ℝ) < 0 := by linarith
    have h₂ : (-2:ℝ) < W.z 11 := by linarith
    have h₁' : W.z 11 < 0 := by exact_mod_cast h₁
    have h₂' : -2 < W.z 11 := by exact_mod_cast h₂
    omega
  have hd₀ : debt W 0 = 0 := by simp [debt,lengthAt,W.start,W.base]
  have hd₁ : debt W 11 = 1 := by
    rw [debt,lengthAt,hz,← hj']
    push_cast
    ring
  exact ⟨hd₀ ▸ (debt_inc W).monotone (Nat.zero_le i),hd₁ ▸ debt_inc W hi⟩

#check Packed
#print axioms Packed
#check walk_exists
#print axioms walk_exists
#check lengthAt
#print axioms lengthAt
#check debt
#print axioms debt
#check length_inc
#print axioms length_inc
#check debt_inc
#print axioms debt_inc
#check no_repeat
#print axioms no_repeat
#check visits
#print axioms visits
#check debt_unit
#print axioms debt_unit

end GB18.Orbit
