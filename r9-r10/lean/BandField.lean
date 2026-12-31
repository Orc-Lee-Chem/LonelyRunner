import PinFan
import BandCount

/-! The pair rows may have much larger height than the proper triple
rows. All rank comparisons here are over the residue field. -/
namespace GB18.ForestBands
open Finset Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000

variable {I J : Type} [Fintype J] [DecidableEq J] {M p : ℕ} [Fact p.Prime]

open GB18.Mesh GB18.ForestField GB18.Forest GB18.Label
variable [DecidableEq I] {U A : Finset I} {v : I → ℕ} {r : J → ZMod p} {e : I → J}
variable {H : ℕ}

def pairSpace (H : ℕ) (r : J → ZMod p) : Submodule (ZMod p) (J → ZMod p) :=
  Submodule.span (ZMod p) {x | ∃ i j : J, ∃ a b : ℤ, |a|<H ∧ |b|<H ∧
    (a:ZMod p)*r i+b*r j=0 ∧ x=(a:ZMod p) • axis p i+(b:ZMod p) • axis p j}

def mixedSpace (H M : ℕ) (r : J → ZMod p) :=
  pairSpace H r ⊔ shortSpace M r

theorem mixed_prime (hp : p.Prime) (hu : ∀ y ∈ U, ¬p ∣ v y)
    (hr : ∀ x ∈ U, r (e x)=(v x:ZMod p))
    (hA : A ⊆ U) (hs : 3 ≤ A.card)
    (hpin : ∀ i ∈ A, axis p (e i) ∉ expand (mixedSpace H M r) e (A.erase i)) :
    H ≤ p := by
  by_contra! hm
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<A.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<(A.erase i).card by rw [card_erase_of_mem hi];omega)
  let a : ℤ := (v j%p:ℕ)
  let b : ℤ := -((v i%p:ℕ):ℤ)
  have hac : (a:ZMod p) = v j := by simp [a]
  have hbc : (b:ZMod p) = -(v i:ZMod p) := by simp [b]
  have ha : |a| < (H:ℤ) := by
    have := Nat.mod_lt (v j) hp.pos
    unfold a
    rw [abs_of_nonneg (by positivity)]
    omega
  have hb : |b| < (H:ℤ) := by
    have := Nat.mod_lt (v i) hp.pos
    unfold b
    rw [abs_neg,abs_of_nonneg (by positivity)]
    omega
  have hjA := (mem_erase.mp hj).2
  have he : (a:ZMod p) • axis p (e i)+(b:ZMod p) • axis p (e j) ∈ pairSpace H r := by
    apply Submodule.subset_span
    refine ⟨e i,e j,a,b,ha,hb,?_,rfl⟩
    rw [hac,hbc,hr i (hA hi),hr j (hA hjA)]
    ring
  let W := expand (mixedSpace H M r) e (A.erase i)
  have h₀ : (v j:ZMod p) ≠ 0 := fun h => hu j (hA hjA) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have h' : (a:ZMod p) • axis p (e i)+(b:ZMod p) • axis p (e j) ∈ W :=
    Submodule.mem_sup_left (Submodule.mem_sup_left he)
  apply hpin i hi
  apply (W.smul_mem_iff h₀).mp
  simpa [hac] using W.sub_mem h' (W.smul_mem (b:ZMod p) (axis_mem hj))

theorem mixed_eligible {y t : I} (hp : H ≤ p) (hM : M ≤ H) (hu : (v y).Coprime p)
    (hin : Set.InjOn e ↑U) (hr : ∀ x ∈ U, r (e x)=(v x:ZMod p))
    (hA : A ⊆ U) (hy : y ∈ U) (hne : y ∉ A.erase t)
    (hpin : ∀ i ∈ A, axis p (e i) ∉ expand (mixedSpace H M r) e (A.erase i))
    (ht : axis p (e y) ∉ expand (mixedSpace H M r) e (A.erase t) ∨
      ∀ i ∈ A, axis p (e y) ∈ expand (mixedSpace H M r) e (A.erase i)) :
    pairCone p H v y (A.erase t) ∧ cone p M v y (A.erase t) := by
  let P := fun l => expand (mixedSpace H M r) e (A.erase l)
  let X := fun l => axis p (e l)
  constructor
  · intro i hi a b ha hb he
    have hiA := (mem_erase.mp hi).2
    have h : (a:ZMod p) • X i+(b:ZMod p) • X y ∈ pairSpace H r := by
      apply Submodule.subset_span
      refine ⟨e i,e y,a,b,ha,hb,?_,rfl⟩
      rw [hr i (hA hiA),hr y hy]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he
    have hw (l : I) : (a:ZMod p) • X i+(b:ZMod p) • X y ∈ P l :=
      Submodule.mem_sup_left (Submodule.mem_sup_left h)
    have hb' : (b:ZMod p) • X y ∈ P i := by
      rcases ht with hn|hg
      · have hz : b=0 := coeff_zero hp hb hn
          ((P t).smul_mem (a:ZMod p) (axis_mem hi)) (by rw [add_comm];exact hw t)
        simp [hz]
      exact (P i).smul_mem _ (hg i hiA)
    have ha' : a=0 := coeff_zero hp ha (hpin i hiA) hb' (hw i)
    exact ⟨ha',unit_coeff hp hu hb (by simpa [ha'] using he)⟩
  have hp' := hM.trans hp
  intro i hi j hj a b c ha hb hc he
  have hij := (mem_erase.mp hj).1.symm
  have hj' := (mem_erase.mp hj).2
  have hiA := (mem_erase.mp hi).2
  have hjA := (mem_erase.mp hj').2
  have hw := three_row hin hr (hA hiA) (hA hjA) hy hij
    (by rintro rfl; contradiction) (by rintro rfl; contradiction) ha hb hc he
  have hw' (l : I) : (a:ZMod p) • X i+(b:ZMod p) • X j+(c:ZMod p) • X y ∈ P l :=
    Submodule.mem_sup_left (Submodule.mem_sup_right hw)
  have hy' (l : I) (hl : l ∈ A) : (c:ZMod p) • X y ∈ P l := by
    rcases ht with hn|hg
    · have hz : c=0 := coeff_zero hp' hc hn
        ((P t).add_mem ((P t).smul_mem (a:ZMod p) (axis_mem hi))
        ((P t).smul_mem (b:ZMod p) (axis_mem hj'))) (by rw [add_comm];exact hw' t)
      simp [hz]
    exact (P l).smul_mem _ (hg l hl)
  have ha' : a=0 := coeff_zero hp' ha (hpin i hiA)
    ((P i).add_mem ((P i).smul_mem (b:ZMod p) (axis_mem (mem_erase.mpr ⟨hij.symm,hjA⟩)))
      (hy' i hiA)) (by rw [← add_assoc];exact hw' i)
  have hb' : b=0 := coeff_zero hp' hb (hpin j hjA) (hy' j hjA)
    (by simpa [ha',X,P] using hw' j)
  exact ⟨ha',hb',unit_coeff hp' hu hc (by simpa [ha',hb'] using he)⟩

end
end GB18.ForestBands
