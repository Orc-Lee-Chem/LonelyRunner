import PinBasis
import ForestNeighbours

/-! Each external vertex deletes at most one pin. -/
namespace GB18.ForestField
open Finset Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000

variable {I J : Type} [Fintype J] [DecidableEq J] {M p : ℕ} [Fact p.Prime]

open GB18.Mesh GB18.Label GB18.Forest
variable [DecidableEq I] {U A : Finset I} {v : I → ℕ} {r : J → ZMod p} {e : I → J}
variable {W : Submodule (ZMod p) (J → ZMod p)}

theorem coeff_zero {X Y : J → ZMod p} {a : ℤ} (hp : M ≤ p) (ha : |a| < M)
    (hx : X ∉ W) (hy : Y ∈ W) (he : (a : ZMod p) • X + Y ∈ W) : a=0 := by
  by_contra hn
  have hz : (a:ZMod p) ≠ 0 := by
    intro h
    have hw := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h
    have hu := Int.eq_zero_of_abs_lt_dvd hw (by omega)
    contradiction
  exact hx ((W.smul_mem_iff hz).mp (by simpa only [add_sub_cancel_right] using W.sub_mem he hy))

theorem three_row {i j y : I}
    (hin : Set.InjOn e ↑U) (hr : ∀ x ∈ U, r (e x)=(v x:ZMod p))
    (hi : i ∈ U) (hj : j ∈ U) (hy : y ∈ U)
    (hij : i ≠ j) (hyi : y ≠ i) (hyj : y ≠ j)
    {a b c : ℤ} (ha : |a| < M) (hb : |b| < M) (hc : |c| < M)
    (he : (p:ℤ) ∣ a*v i+b*v j+c*v y) :
    (a:ZMod p) • axis p (e i)+(b:ZMod p) • axis p (e j)+(c:ZMod p) • axis p (e y)
      ∈ shortSpace M r := by
  let S : Finset I := {i,j,y}
  have hs : S ⊆ U := insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hy))
  let d := fun x => if x=i then a else if x=j then b else c
  have ht : S.card ≤ 3 := by simp [S,hij,hyi.symm,hyj.symm]
  have hd : ∀ x ∈ S, |d x| < M := by
    intro x _
    unfold d
    split
    · exact ha
    split <;> assumption
  have hM : 0<M := by have := abs_nonneg a;omega
  have hu : (p:ℤ) ∣ ∑ x ∈ S, d x*v x := by
    simpa [S,d,hij,hij.symm,hyi,hyi.symm,hyj,hyj.symm,add_assoc] using he
  have hw := row_mem (r:=r) (e:=e) (v:=v) hM (fun _ hx _ hz => hin (hs hx) (hs hz))
    (fun x hx => hr x (hs hx)) ht hd hu
  simpa [S,d,hij,hij.symm,hyi,hyi.symm,hyj,hyj.symm,add_assoc] using hw

theorem eligible {y t : I} (hp : M ≤ p) (hu : (v y).Coprime p)
    (hin : Set.InjOn e ↑U) (hr : ∀ x ∈ U, r (e x)=(v x:ZMod p))
    (hA : A ⊆ U) (hy : y ∈ U) (hne : y ∉ A.erase t)
    (hpin : ∀ i ∈ A, axis p (e i) ∉ expand (shortSpace M r) e (A.erase i))
    (ht : axis p (e y) ∉ expand (shortSpace M r) e (A.erase t) ∨
      ∀ i ∈ A, axis p (e y) ∈ expand (shortSpace M r) e (A.erase i)) :
    cone p M v y (A.erase t) := by
  intro i hi j hj a b c ha hb hc he
  have hij := (mem_erase.mp hj).1.symm
  have hj' := (mem_erase.mp hj).2
  have hiA := (mem_erase.mp hi).2
  have hjA := (mem_erase.mp hj').2
  let P := fun l => expand (shortSpace M r) e (A.erase l)
  let X := fun l => axis p (e l)
  have hw := three_row hin hr (hA hiA) (hA hjA) hy hij
    (by rintro rfl; contradiction) (by rintro rfl; contradiction) ha hb hc he
  have hw' (l : I) : (a:ZMod p) • X i+(b:ZMod p) • X j+(c:ZMod p) • X y ∈ P l :=
    Submodule.mem_sup_left hw
  have hy' (l : I) (hl : l ∈ A) : (c:ZMod p) • X y ∈ P l := by
    rcases ht with hn|hg
    · have hz : c=0 := coeff_zero hp hc hn
        ((P t).add_mem ((P t).smul_mem (a:ZMod p) (axis_mem hi))
        ((P t).smul_mem (b:ZMod p) (axis_mem hj'))) (by rw [add_comm];exact hw' t)
      simp [hz]
    exact (P l).smul_mem _ (hg l hl)
  have ha' : a=0 := coeff_zero hp ha (hpin i hiA)
    ((P i).add_mem ((P i).smul_mem (b:ZMod p) (axis_mem (mem_erase.mpr ⟨hij.symm,hjA⟩)))
      (hy' i hiA)) (by rw [← add_assoc];exact hw' i)
  have hb' : b=0 := coeff_zero hp hb (hpin j hjA) (hy' j hjA)
    (by simpa [ha',X,P] using hw' j)
  exact ⟨ha',hb',unit_coeff hp hu hc (by simpa [ha',hb'] using he)⟩

end
end GB18.ForestField
