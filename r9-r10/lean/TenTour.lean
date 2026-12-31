import TenMoves

/-! Follow a deterministic successor and retain a simple cycle. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {A : Finset ℤ} {b : ℕ} {s : ℝ} {D : ℤ}

structure Tour (A : Finset ℤ) (b : ℕ) (D : ℤ) (s : ℝ) where
  N : ℕ
  pos : 0<N
  w : ℕ → ℤ
  z : ℕ → ℤ
  zero : z 0=0
  mem : ∀ i, w i∈A
  move : ∀ i, Next b D s (w i) (w (i+1)) (z (i+1)-z i)
  inj : Set.InjOn w (range N)
  repW : ∀ i, w (N+i)=w i
  repZ : ∀ i, z (N+i)=z N+z i

theorem tour_exists (hn : A.Nonempty) (hc : A.card≤10)
    (hb : 2≤b) (hb' : b≤38) (h : Covered A b D s) (hl : Clear A b D s) :
    Nonempty (Tour A b D s) := by
  have hex (a : ℤ) (ha : a∈A) := next_exists hb hb' h hl ha
  choose! f hf using hex
  obtain ⟨a,ha⟩ := hn
  let run : ℕ → ℤ := Nat.rec (motive:=fun _ => ℤ) a (fun _ d => (f d).1)
  have hr (i : ℕ) : run i∈A := by
    induction i with
    | zero => exact ha
    | succ i hi => exact (hf _ hi).1
  have hn₁ : A.card<(range 11).card := by rw [card_range]; omega
  obtain ⟨i,_,j,_,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hn₁
    (f:=run) (fun i _ => hr i)
  let P (n : ℕ) := 0<n ∧ ∃ i, run i=run (i+n)
  have hp : ∃ n, P n := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨j-i,by omega,i,by rwa [Nat.add_sub_of_le h.le]⟩
    · exact ⟨i-j,by omega,j,by rw [Nat.add_sub_of_le h.le]; exact he.symm⟩
  let N := Nat.find hp
  obtain ⟨hN,r,hrep⟩ := (show P N from Nat.find_spec hp)
  let w (i : ℕ) := run (r+i)
  let z : ℕ → ℤ := Nat.rec (motive:=fun _ => ℤ) 0 (fun i u => u+(f (w i)).2)
  have hw (i : ℕ) : w (i+1)=(f (w i)).1 := rfl
  have hz (i : ℕ) : z (i+1)=z i+(f (w i)).2 := rfl
  have hwrep (i : ℕ) : w (N+i)=w i := by
    induction i with
    | zero => exact hrep.symm
    | succ i ih => rw [← Nat.add_assoc,hw,hw,ih]
  have hdiff {i j : ℕ} (hi : i<j) (hj : j<N) : w i≠w j := by
    intro heq
    refine Nat.find_min hp (show j-i < N by omega) ?_
    refine ⟨by omega,r+i,?_⟩
    rw [show r+i+(j-i)=r+j by omega]
    exact heq
  refine ⟨N,hN,w,z,rfl,fun i => hr _,?_,?_,hwrep,?_⟩
  · intro i
    rw [hz,hw,add_sub_cancel_left]
    exact (hf _ (hr _)).2
  · intro i hi j hj heq
    rcases lt_trichotomy i j with h|h|h
    · exact (hdiff h (mem_range.mp hj) heq).elim
    · exact h
    · exact (hdiff h (mem_range.mp hi) heq.symm).elim
  · intro i
    induction i with
    | zero => exact (add_zero (z N)).symm
    | succ i ih => rw [← Nat.add_assoc,hz,hz,hwrep,ih,add_assoc]

def height (T : Tour A b D s) (i : ℕ) : ℝ := score b D s (T.w i) (T.z i) i
def pay (T : Tour A b D s) (i : ℕ) : ℤ := ∑ j∈range i, cost b D (T.w j)

theorem pay_step (T : Tour A b D s) (i : ℕ) :
    pay T (i+1)=pay T i+cost b D (T.w i) := sum_range_succ _ _

theorem pay_mono (T : Tour A b D s) : Monotone (pay T) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [pay_step]
  unfold cost
  split <;> omega

theorem height_step (T : Tour A b D s) (i : ℕ) :
    ⌈height T (i+1)⌉ ≤ ⌈height T i⌉ + cost b D (T.w i) ∧
      (b≠19 → height T (i+1) < ⌈height T i⌉ ∧
        (height T i ≤ height T (i+1) → (10:ℤ) ∣ ⌈height T i⌉+(b:ℤ)*i)) := by
  have h := next_bound (T.move i) (T.z i) i
  simp only [show T.z i+(T.z (i+1)-T.z i)=T.z (i+1) by ring] at h
  exact h

#check tour_exists
#print axioms tour_exists
#check height
#print axioms height
#check pay
#print axioms pay
#check pay_step
#print axioms pay_step
#check pay_mono
#print axioms pay_mono
#check height_step
#print axioms height_step

end GB18.Ten
