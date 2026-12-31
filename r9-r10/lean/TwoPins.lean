import SparseLabels

/-! If many evaluation maps vanish, keep a small independent subsystem
and let the other nonzero evaluation maps count as exceptions. -/
noncomputable section
namespace GB18.Label
open Finset GB18.Mesh Module
open scoped Classical
set_option maxHeartbeats 850000

variable {ι : Type} {U A : Finset ι} {p M d : ℕ} {v : ι → ℕ}

theorem unit_coeff {u : ℕ} {b : ℤ} (hm : M ≤ p) (hu : u.Coprime p)
    (hb : |b| < M) (hd : (p:ℤ) ∣ b*u) : b = 0 := by
  obtain ⟨l,hl⟩ := hd
  have hh := Nat.gcd_eq_gcd_ab u p
  rw [hu.gcd_eq_one,Int.natCast_one] at hh
  have he : (p:ℤ) ∣ b := by
    refine ⟨l*Nat.gcdA u p + b*Nat.gcdB u p,?_⟩
    linear_combination b*hh + Nat.gcdA u p * hl
  exact Int.eq_zero_of_abs_lt_dvd he (by omega)

theorem sparse_coordinate [DecidableEq ι] {i : ι} {b : ℤ} {c : ι → ℤ}
    (ha : A ⊆ U) (hi : i ∈ U) (hn : i ∉ A) (hs : A.card ≤ d)
    (hb : |b| < M) (hc : ∀ k ∈ A, |c k| < M)
    (he : (p:ℤ) ∣ b*v i + ∑ k ∈ A, c k*v k)
    {f : ι → ℚ} (hf : f ∈ sparseLabels p M (d+1) v U) :
    (b:ℚ)*f i + ∑ k ∈ A, (c k:ℚ)*f k = 0 := by
  have hh : clip (insert i A) f ∈ labels p M v (insert i A) :=
    hf.2 _ (insert_subset hi ha) ((card_insert_le ..).trans (by omega))
  have hg := (mem_labels.mp hh).2 A (subset_insert i A) i (mem_insert_self i A) hn b c hb hc he
  have hq : (∑ k ∈ A, (c k:ℚ)*clip (insert i A) f k) =
      ∑ k ∈ A, (c k:ℚ)*f k := by
    apply sum_congr rfl
    intro k hk
    simp [clip,hk]
  rw [hq] at hg
  simpa [clip] using hg

theorem pins_away [Fintype ι] (hm : M ≤ p)
    (hu : ∀ i ∈ U, (v i).Coprime p)
    (hd : d ≤ finrank ℚ (sparseLabels p M (d+1) v U)) :
    let Z := hull U (sparseLabels p M (d+1) v U) ∅
    ∃ A ⊆ U, A.card = d ∧ Disjoint A Z ∧ ∀ i ∈ Z, away p M M v A (v i) := by
  let V := sparseLabels p M (d+1) v U
  let Z := hull U V ∅
  obtain ⟨T,htu,ht,hpin⟩ := pins_exist ∅ (U:=U) (V:=V) (fun _ hf => hf.1)
  have he : d ≤ T.card := by simpa using hd.trans ht
  obtain ⟨A,hat,ha⟩ := exists_subset_card_eq he
  have hau := hat.trans htu
  have hz : Disjoint A Z := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨f,hf,hz,_,he⟩ := hpin i (hat hi)
    exact he ((mem_hull.mp hi').2 f hf hz)
  refine ⟨A,hau,ha,hz,?_⟩
  intro i hi b hb hbm c hc hd'
  have hiu := (mem_hull.mp hi).1
  have hin : i ∉ A := fun h => disjoint_left.mp hz h hi
  have hzero : ∀ k ∈ A, c k = 0 := by
    intro k hk
    obtain ⟨f,hf,hz',hfz,hfk⟩ := hpin k (hat hk)
    have hfi := (mem_hull.mp hi).2 f hf hz'
    have hq := sparse_coordinate hau hiu hin ha.le hbm hc hd' hf
    rw [sum_eq_single_of_mem k hk] at hq
    · simpa [hfi,hfk] using hq
    · intro l hl hlk
      rw [hfz l (mem_erase.mpr ⟨hlk,hat hl⟩),mul_zero]
  have hsum : ∑ k ∈ A, c k*(v k:ℤ) = 0 := sum_eq_zero (fun k hk => by simp [hzero k hk])
  rw [hsum,add_zero] at hd'
  exact hb (unit_coeff hm (hu i hiu) hbm hd')

end GB18.Label

