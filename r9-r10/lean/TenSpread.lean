import R9Doubling

/-! The prescribed relative gap of two fixed drifts when all ten positions
have a positive successor within 0.10258 of a turn. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {A : Finset ℤ} {f : ℤ → ℝ} {a b : ℤ}

def Close (A : Finset ℤ) (f : ℤ → ℝ) : Prop :=
  ∀ i∈A, ∃ j∈A, ∃ n : ℤ, 0 < f j-f i-n ∧ f j-f i-n < 0.10258

theorem ten_spread (ha : a ∈ A) (hc : A.card≤10) (hp : Close A f) :
    A.card = 10 ∧ ∀ b∈A, a≠b → ∃ k∈range 9, ∃ n : ℤ,
      |f b - f a - n - ((k+1:ℝ)*0.10258-0.0129)| < 0.0129 := by
  have hx (i : ℤ) (_hi : i∈A) :
      ∃ u : ℤ × ℤ, u.1∈A ∧ 0 < f u.1-f i-u.2 ∧ f u.1-f i-u.2 < 0.10258 := by
    obtain ⟨j,hj,n,h₁,h₂⟩ := hp i _hi
    exact ⟨(j,n),hj,h₁,h₂⟩
  choose! next hn using hx
  let run : ℕ → ℤ × ℤ := Nat.rec (motive:=fun _ => ℤ × ℤ) (a,0)
    (fun _ u => ((next u.1).1,u.2+(next u.1).2))
  let w (i : ℕ) := (run i).1
  let z (i : ℕ) := (run i).2
  let L (i : ℕ) : ℝ := f (w i)-z i
  let C (i : ℕ) : ℝ := 0.10258*i-L i
  have hw : w 0=a := rfl
  have hz : z 0=0 := rfl
  have hmem (i : ℕ) : w i∈A := by
    induction i with
    | zero => exact ha
    | succ i ih => exact (hn _ ih).1
  have hstep (i : ℕ) : L i<L (i+1) ∧ C i<C (i+1) := by
    have hr : run (i+1) = ((next (run i).1).1,(run i).2+(next (run i).1).2) := rfl
    obtain ⟨_,h₁,h₂⟩ := hn _ (hmem i)
    unfold C L w z
    unfold w at h₁ h₂
    rw [hr]
    dsimp only
    push_cast
    constructor <;> linarith only [h₁,h₂]
  have hl : StrictMono L := strictMono_nat_of_lt_succ (fun i => (hstep i).1)
  have hu : StrictMono C := strictMono_nat_of_lt_succ (fun i => (hstep i).2)
  have hnr {i j : ℕ} (hi : i<j) (hj : j ≤ i + 9) : w i ≠ w j := by
    intro he
    have h₁ := hl hi
    have h₂ := hu hi
    have hb : (j:ℝ) ≤ i+9 := by exact_mod_cast hj
    unfold C L at h₂
    unfold L at h₁
    rw [he] at h₁ h₂
    have hp₁ : (0:ℝ)<(z i:ℝ)-z j := by linarith
    have hp₂ : (z i:ℝ)-z j<1 := by linarith
    have hp₁' : 0<z i-z j := by exact_mod_cast hp₁
    have hp₂' : z i-z j<1 := by exact_mod_cast hp₂
    omega
  have hi : Set.InjOn w (range 10) := by
    intro i hi j hj he
    have h₁ := mem_range.mp hi
    have h₂ := mem_range.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact (hnr h (by omega) he).elim
    · exact h
    · exact (hnr h (by omega) he.symm).elim
  have hv : (range 10).image w=A := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact hmem _
    · rw [card_image_iff.mpr hi,card_range]
      exact hc
  refine ⟨by rw [← hv,card_image_iff.mpr hi,card_range],?_⟩
  have he : w 10 ∈ (range 10).image w := hv.symm ▸ hmem 10
  obtain ⟨j,hj,hj'⟩ := mem_image.mp he
  have hj'': j<10 := mem_range.mp hj
  have hj₀ : j=0 := by
    by_contra h
    exact hnr hj'' (by omega) hj'
  rw [hj₀,hw] at hj'
  have hfirst : L 0=f a := by simp [L,hw,hz]
  have hlast : f a+1 ≤ L 10 := by
    have hh := hl (show 0<10 by decide)
    rw [hfirst] at hh
    unfold L at hh ⊢
    rw [← hj'] at hh ⊢
    have hneg : (z 10:ℝ)<0 := by linarith
    have hneg' : z 10<0 := by exact_mod_cast hneg
    have hle : (z 10:ℝ)≤-1 := by exact_mod_cast (show z 10≤-1 by omega)
    linarith
  intro b hb hne
  obtain ⟨i,hi,he⟩ := mem_image.mp (hv.symm ▸ hb : b ∈ (range 10).image w)
  have hi' := mem_range.mp hi
  have hi₀ : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; exact hne (hw.symm.trans he))
  have h₁ := hu hi₀
  have h₂ := hu hi'
  refine ⟨i-1,mem_range.mpr (by omega),z i,?_⟩
  unfold C at h₁ h₂
  rw [hfirst] at h₁
  have hi₁ : ((i-1:ℕ):ℝ)+1=i := by exact_mod_cast Nat.sub_add_cancel hi₀
  have hrep : L i=f b-z i := by simp [L,he]
  push_cast at h₁ h₂
  rw [abs_lt]
  constructor <;> linarith only [hi₁,hrep,h₁,h₂,hlast]

#check Close
#print axioms Close
#check ten_spread
#print axioms ten_spread

end GB18.Ten
