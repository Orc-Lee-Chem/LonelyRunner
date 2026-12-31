import TwoPins
import SparseRankCore

/-! A sparse rank k yields a k-element family of pins. Each outside
coordinate has a set of k-1 eligible pins. No two eligible pins
participate with it in any short relation. -/
noncomputable section
namespace GB18.Forest
open Finset GB18.Mesh GB18.Label GB18.Multi Module
open scoped Classical
set_option maxHeartbeats 1350000

variable {ι : Type} [DecidableEq ι] {N p M k : ℕ} {U A B S : Finset ι} {v : ι → ℕ}


def pinSet (p M : ℕ) (v : ι → ℕ) (U A : Finset ι) : Prop :=
  A ⊆ U ∧ ∀ i ∈ A, ∃ f ∈ sparseLabels p M 3 v U, zeroOn (A.erase i) f ∧ f i ≠ 0

theorem select_pins [Fintype ι] (hd : k ≤ finrank ℚ (sparseLabels p M 3 v U)) :
    ∃ A, A.card=k ∧ pinSet p M v U A := by
  obtain ⟨T,htu,ht,hpin⟩ :=
    pins_exist ∅ (U:=U) (V:=sparseLabels p M 3 v U) (fun _ hf => hf.1)
  obtain ⟨A,hat,ha⟩ := exists_subset_card_eq (show k ≤ T.card by simpa using hd.trans ht)
  refine ⟨A,ha,hat.trans htu,?_⟩
  intro i hi
  obtain ⟨f,hf,_,hz,hne⟩ := hpin i (hat hi)
  have hz' : zeroOn (T.erase i) f := by
    convert hz using 2
  exact ⟨f,hf,fun j hj => hz' j (mem_erase.mpr ⟨(mem_erase.mp hj).1,hat (mem_erase.mp hj).2⟩),hne⟩

theorem lift_three {i j y : ι} (hi : i ∈ U) (hj : j ∈ U) (hy : y ∈ U)
    (hij : i ≠ j) (hyi : y ≠ i) (hyj : y ≠ j)
    {a b c : ℤ} (ha : |a| < M) (hb : |b| < M) (hc : |c| < M)
    (he : (p:ℤ) ∣ a*v i+b*v j+c*v y)
    {f : ι → ℚ} (hf : f ∈ sparseLabels p M 3 v U) :
    (a:ℚ)*f i+b*f j+c*f y=0 := by
  let r := fun x => if x=i then a else b
  have ha' : ({i,j} : Finset ι) ⊆ U := insert_subset hi (singleton_subset_iff.mpr hj)
  have hne : y ∉ ({i,j}:Finset ι) := by simp [hyi,hyj]
  have hr : ∀ x ∈ ({i,j}:Finset ι), |r x| < M := by
    intro x _
    unfold r
    split <;> assumption
  have hs : (p:ℤ) ∣ c*v y+∑ x ∈ ({i,j}:Finset ι), r x*v x := by
    simpa [hij,Ne.symm hij,r,add_comm] using he
  have h := sparse_coordinate (d:=2) ha' hy hne (by simp [hij]) hc hr hs hf
  simpa [hij,Ne.symm hij,r,add_comm] using h

def cone (p M : ℕ) (v : ι → ℕ) (y : ι) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S.erase i, free3 p M (v i) (v j) (v y)

theorem pinSet.cone_of_erase {y t : ι} (h : pinSet p M v U A) (hm : M ≤ p)
    (hu : (v y).Coprime p) (hy : y ∈ U) (hne : y ∉ A.erase t)
    (ht : (∃ f ∈ sparseLabels p M 3 v U, zeroOn (A.erase t) f ∧ f y ≠ 0) ∨
      (∀ i ∈ A, ∀ f ∈ sparseLabels p M 3 v U, zeroOn (A.erase i) f → f y = 0)) :
    cone p M v y (A.erase t) := by
  intro i hi j hj a b c ha hb hc he
  have hij := (mem_erase.mp hj).1.symm
  have hj' := (mem_erase.mp hj).2
  have hiA := (mem_erase.mp hi).2
  have hjA := (mem_erase.mp hj').2
  have hf := fun {f : ι → ℚ} (h' : f ∈ sparseLabels p M 3 v U) =>
    lift_three (h.1 hiA) (h.1 hjA) hy hij (by rintro rfl; contradiction)
      (by rintro rfl; contradiction) ha hb hc he h'
  obtain ⟨u,hu₁,hu₂,hu₃⟩ := h.2 i hiA
  obtain ⟨w,hw₁,hw₂,hw₃⟩ := h.2 j hjA
  have h₁ : (a:ℚ)*u i+c*u y=0 := by
    simpa only [hu₂ _ (mem_erase.mpr ⟨hij.symm,hjA⟩),mul_zero,add_zero] using hf hu₁
  have h₂ : (b:ℚ)*w j+c*w y=0 := by
    simpa only [hw₂ _ (mem_erase.mpr ⟨hij,hiA⟩),mul_zero,zero_add] using hf hw₁
  rcases ht with ⟨f,hf',hz,hf₀⟩ | hz
  · have hc' : c=0 := by simpa [hz _ hi,hz _ hj',hf₀] using hf hf'
    exact ⟨by simpa [hc',hu₃] using h₁,by simpa [hc',hw₃] using h₂,hc'⟩
  · have ha' : a=0 := by simpa [hz _ hiA _ hu₁ hu₂,hu₃] using h₁
    have hb' : b=0 := by simpa [hz _ hjA _ hw₁ hw₂,hw₃] using h₂
    exact ⟨ha',hb',unit_coeff hm hu hc (by simpa [ha',hb'] using he)⟩

end GB18.Forest
