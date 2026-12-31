import SingletonSurplus
import TwoInOneOut
import RankTwo

/-! One lightly tested pair suffices. All other triples may be resonant. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000

variable {p : ℕ} {v : Fin 19 → ℕ} {a b z : Fin 19}

theorem singleton_fifty (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hz : z ∈ units (N:=20) p v)
    (hf : ∀ i ∈ (units (N:=20) p v).erase z, free2 p 400 (v i) (v z))
    (ha : a ∈ (units (N:=20) p v).erase z) (hb : b ∈ (units (N:=20) p v).erase z)
    (hne : a ≠ b) (ht : free3 p 50 (v a) (v b) (v z)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(20:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  let A := (units (N:=20) p v).erase z
  have h : separated (N:=20) p v A {z} := by
    intro i hi k hk
    rw [mem_singleton.mp hk]
    exact hf _ hi
  have he : A ∪ {z} = units (N:=20) p v := by
    unfold A
    rw [union_comm,singleton_union,insert_erase hz]
  have hd : Disjoint A {z} := by simp [A]
  have hp' : 160000 ≤ p := square_pack hp.pos (hf _ ha)
  obtain ⟨s,hs⟩ := safe_phase_for_block 20 p (by decide) v hv hm
  change lonely 20 v
  by_contra hl
  have hu := outside_limit hp hm he hd h hs hl ha hb hne
  have h₀ := fifty_outside hp.pos s _ _ _ ht
  omega

theorem lone_column_pair (hp : p.Prime) (hp' : 400 ≤ p) (hz : loneColumn p v z)
    (ha : a ∈ (units (N:=20) p v).erase z) : free2 p 400 (v a) (v z) := by
  intro x y hx hy he
  have hu := (hp.coprime_iff_not_dvd.mpr (mem_filter.mp (mem_erase.mp ha).2).2).symm
  have hy' : y = 0 := by
    by_contra hn
    exact hz.2 {a} (singleton_subset_iff.mpr ha) (by simp) y hn hy (fun _ => x)
      (fun _ _ => hx) (by simpa [add_comm] using he)
  rw [hy',zero_mul,add_zero] at he
  exact ⟨unit_coeff hp' hu hx he,hy'⟩

theorem lone_column_triple (hz : loneColumn p v z)
    (ha : a ∈ (units (N:=20) p v).erase z) (hb : b ∈ (units (N:=20) p v).erase z)
    (hne : a ≠ b) (hf : free2 p 50 (v a) (v b)) :
    free3 p 50 (v a) (v b) (v z) := by
  intro x y w hx hy hw he
  have hw' : w = 0 := by
    by_contra hn
    have hh : ({a,b} : Finset (Fin 19)) ⊆ (units (N:=20) p v).erase z :=
      insert_subset ha (singleton_subset_iff.mpr hb)
    have hw' : |w| < (400:ℕ) := by omega
    apply hz.2 _ hh (by simp [hne]) w hn hw' (fun j => if j=a then x else y)
    · intro j _
      split <;> omega
    · simpa [hne,Ne.symm hne,add_comm,add_assoc,add_left_comm] using he
  rw [hw',zero_mul,add_zero] at he
  exact ⟨(hf _ _ hx hy he).1,(hf _ _ hx hy he).2,hw'⟩

theorem rank_two_short (hp : p.Prime) (hp' : 400 ≤ p) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hd : 2 ≤ sparseCorank (N:=20) p 400 3 v) (hl : ¬ lonely 20 v) :
    sparseCorank (N:=20) p 400 3 v = 2 ∧
      ∃ z, loneColumn p v z ∧
        ∀ a ∈ (units (N:=20) p v).erase z, ∀ b ∈ (units (N:=20) p v).erase z,
          a ≠ b → ¬ free2 p 50 (v a) (v b) := by
  obtain ⟨he,z,hz,_⟩ := rank_two_reduction hp hp' hv hm hd hl
  refine ⟨he,z,hz,?_⟩
  intro a ha b hb hne hf
  exact hl (singleton_fifty hp hv hm hz.1 (fun _ hi => lone_column_pair hp hp' hz hi)
    ha hb hne (lone_column_triple hz ha hb hne hf))

end GB18.Multi
