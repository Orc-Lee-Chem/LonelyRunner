import EchoAggregate
import EchoBase
import EchoIntervals
noncomputable section
namespace GB18.Harmonic
open Finset Module GB18.ForestField
open scoped Classical
set_option maxHeartbeats 1800000
variable {N p M H : ℕ} [Fact p.Prime]
variable {J : Type} [Fintype J] [DecidableEq J]
variable {W : Submodule (ZMod p) (J → ZMod p)}
variable {X Y Z T : J → ZMod p}

open GB18.ForestFlat GB18.Mesh GB18.Multi
variable {I : Type} [DecidableEq I] {U : Finset I}
variable {v : I → ℕ} {r : J → ZMod p} {e : I → J}

def projectionCount (U : Finset I) (e : I → J) (W : Submodule (ZMod p) (J → ZMod p)) : ℝ :=
  triples U (fun i k l => (score W (axis p (e i)) (axis p (e k)) (axis p (e l)) : ℝ))

theorem projection_count_le (hm : 3≤U.card) (hin : Set.InjOn e ↑U) (hn : ¬parallel W) :
    projectionCount U e W ≤ (U.card:ℝ)*(U.card-1)*2 := by
  have hz : ∀ i ∈ U, ∀ k ∈ U, i≠k → independent W (axis p (e i)) (axis p (e k)) :=
    fun i hi k hk hik => axes_independent hn (fun h => hik (hin hi hk h))
  apply triples_budget U hm
  intro i hi k hk
  obtain ⟨hki,hk⟩ := mem_erase.mp hk
  exact score_sum _ ((erase_subset _ _).trans (erase_subset _ _)) hz (hz i hi k hk hki.symm)

theorem scored_escape (hN : 20≤N) (hp : p.Prime)
    (hu : ∀ i ∈ U, ¬p ∣ v i) (hm : 3≤U.card) {S : ℝ} (ht : scoreBudget N U.card S)
    (hin : Set.InjOn e ↑U) (hr : ∀ i ∈ U, r (e i)=(v i:ZMod p))
    (hn : ¬parallel (shortSpace (20*N) r))
    (hb : projectionCount U e (shortSpace (20*N) r) ≤ S) (s : ℝ) :
    ∃ j ∈ range p, ∀ i ∈ U, j ∉ arc N p s (v i) := by
  let W := shortSpace (20*N) r
  let z := fun i => axis p (e i)
  have hz : ∀ i ∈ U, ∀ k ∈ U, i≠k → independent W (z i) (z k) :=
    fun i hi k hk hik => axes_independent hn (fun h => hik (hin hi hk h))
  have hw (i k l : I) (hi : i∈U) (hk : k∈U) (hl : l∈U)
      (hik : i≠k) (hli : l≠i) (hlk : l≠k) :
      recognizes W (20*N) (v i) (v k) (v l) (z i) (z k) (z l) := by
    intro a b c ha hb hc he
    exact three_row hin hr hi hk hl hik hli hlk ha hb hc he
  have hf (i : I) (hi : i∈U) (k : I) (hk : k∈U) (hik : i≠k) :
      free2 p (20*N) (v i) (v k) ∧ (20*N)^2 ≤ p := by
    have hk' := mem_erase.mpr ⟨hik.symm,hk⟩
    obtain ⟨l,hl⟩ := card_pos.mp (show 0<((U.erase i).erase k).card by
      rw [card_erase_of_mem hk',card_erase_of_mem hi];omega)
    obtain ⟨hlk,hl⟩ := mem_erase.mp hl
    obtain ⟨hli,hl⟩ := mem_erase.mp hl
    exact projected_pair (by omega) hp (hz i hi k hk hik) (hw i k l hi hk hl hik hli hlk)
  have hp' : (20*N)^2 ≤ p := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<U.card by omega)
    obtain ⟨k,hk⟩ := card_pos.mp (show 0<(U.erase i).card by rw [card_erase_of_mem hi];omega)
    obtain ⟨hki,hk⟩ := mem_erase.mp hk
    exact (hf i hi k hk hki.symm).2
  apply weighted_escape N hN hp.pos hp' hm ht (fun i => arc N p s (v i))
    (fun i _ => grid_sub N p v s i) (fun i k l => (score W (z i) (z k) (z l):ℝ))
  · exact hb
  · intro i hi
    have h := grid_first hN hp (v:=v) s {i} (by simpa using hu i hi)
    rw [total_hits _ _ (grid_sub N p v s),sum_singleton,card_singleton,one_mul] at h
    change (N:ℝ)*((grid N p v s i).card:ℝ) ≤ 2*p+N
    exact_mod_cast h
  · intro i hi k hk
    obtain ⟨hki,hk⟩ := mem_erase.mp hk
    exact pair_floor hN hp.pos s (hf i hi k hk hki.symm).1
  · intro i hi k hk l hl
    obtain ⟨hlk,hl⟩ := mem_erase.mp hl
    obtain ⟨hli,hl⟩ := mem_erase.mp hl
    obtain ⟨hki,hk⟩ := mem_erase.mp hk
    exact score_cap hN hp.pos hp' s (hz i hi k hk hki.symm) (hz k hk l hl hlk.symm)
      (hw i k l hi hk hl hki.symm hli hlk) (hf i hi k hk hki.symm).1
      (hf k hk l hl hlk.symm).1 (hf l hl i hi hli).1

theorem projected_escape (hN : 20≤N) (hp : p.Prime)
    (hu : ∀ i ∈ U, ¬p ∣ v i) (hm : 3≤U.card) (ht : threshold N U.card)
    (hin : Set.InjOn e ↑U) (hr : ∀ i ∈ U, r (e i)=(v i:ZMod p))
    (hn : ¬parallel (shortSpace (20*N) r)) (s : ℝ) :
    ∃ j ∈ range p, ∀ i ∈ U, j ∉ arc N p s (v i) :=
  scored_escape hN hp hu hm ht hin hr hn (projection_count_le hm hin hn) s

end GB18.Harmonic
