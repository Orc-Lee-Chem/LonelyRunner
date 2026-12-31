import KernLocal
import EchoBase
noncomputable section
namespace GB18.Wide
open GB18.Incidence Finset GB18.Mesh GB18.Multi GB18.Harmonic
open scoped Classical
set_option maxHeartbeats 2200000
variable {I : Type} [DecidableEq I] {U : Finset I} {N p : ℕ} {v : I → ℕ}

open GB18.ForestFlat GB18.ForestField
variable {J : Type} [Fintype J] [DecidableEq J] [Fact p.Prime]
variable {W : Submodule (ZMod p) (J → ZMod p)}
variable {X Y Z : J → ZMod p} {u t w : ℕ}

omit [Fintype J] [DecidableEq J] in
theorem projected_rows (hxy : independent W X Y) (hxz : independent W X Z)
    (hr : recognizes W (20*N) u t w X Y Z) :
    localRankOne p (19*N) u t w := by
  have aux (a b c : ℤ) (h : localRow p (19*N) u t w a b c) :
      (a:ZMod p) • X + (b:ZMod p) • Y + (c:ZMod p) • Z ∈ W := by
    obtain ⟨ha,hb,hc,he⟩ := h
    exact hr a b c (by omega) (by omega) (by omega) he
  intro a b c d e f ha hd
  have h₁ := aux _ _ _ ha
  have h₂ := aux _ _ _ hd
  obtain ⟨h₃,h₄⟩ := minors hxy h₁ h₂
  rw [add_right_comm] at h₁ h₂
  exact ⟨h₃,h₄,(minors hxz h₁ h₂).1⟩

variable {v₀ : Fin (N-1) → ℕ}

theorem projected_lift (hN : 20≤N) (hp : p.Prime) (h : Function.Injective v₀)
    (hv : ∀ i, 0<v₀ i) (hm : (univ.filter (fun i => p ∣ v₀ i)).card=2*N/5)
    (hn : ¬parallel (shortSpace (20*N) (sorted hN h hm)))
    (hd : 5*shortCount N p v₀ (units p v₀) ≤ 2*((units p v₀).card:ℝ)^2) :
    ∃ t : ℝ, 0<t ∧ ∀ i, 1/(N:ℝ) ≤ min (Int.fract ((v₀ i:ℝ)*t)) (1-Int.fract ((v₀ i:ℝ)*t)) := by
  obtain ⟨e,hin,hr⟩ := numbering hN h hm
  let U := units p v₀
  let W := shortSpace (20*N) (sorted hN h hm)
  let z := fun i => axis p (e i)
  have hc : 3≤U.card := by
    change 3≤(units p v₀).card
    rw [units_card hN hm]
    omega
  have hz : ∀ i ∈ U, ∀ k ∈ U, i≠k → independent W (z i) (z k) :=
    fun i hi k hk hik => axes_independent hn (fun h => hik (hin hi hk h))
  have hw (i : Fin (N-1)) (hi : i∈U) (k : Fin (N-1)) (hk : k∈U.erase i)
      (l : Fin (N-1)) (hl : l∈(U.erase i).erase k) :
      recognizes W (20*N) (v₀ i) (v₀ k) (v₀ l) (z i) (z k) (z l) := by
    obtain ⟨hki,hk⟩ := mem_erase.mp hk
    obtain ⟨hlk,hl⟩ := mem_erase.mp hl
    obtain ⟨hli,hl⟩ := mem_erase.mp hl
    intro a b c ha hb hc he
    exact three_row hin hr hi hk hl hki.symm hli hlk ha hb hc he
  have hf (i : Fin (N-1)) (hi : i∈U) (k : Fin (N-1)) (hk : k∈U.erase i) :
      free2 p (20*N) (v₀ i) (v₀ k) := by
    obtain ⟨l,hl⟩ := card_pos.mp (show 0<((U.erase i).erase k).card by
      rw [card_erase_of_mem hk,card_erase_of_mem hi];omega)
    exact (projected_pair (by omega) hp
      (hz i hi k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm) (hw i hi k hk l hl)).1
  have hl (i : Fin (N-1)) (hi : i∈U) (k : Fin (N-1)) (hk : k∈U.erase i)
      (l : Fin (N-1)) (hl : l∈(U.erase i).erase k) :
      localRankOne p (19*N) (v₀ i) (v₀ k) (v₀ l) := by
    have hl' := (mem_erase.mp hl).2
    exact projected_rows (hz i hi k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm)
      (hz i hi l (mem_erase.mp hl').2 (mem_erase.mp hl').1.symm) (hw i hi k hk l hl)
  apply local_lift hN hp hv hm hf
  rw [count_eq hl]
  exact hd

end GB18.Wide
