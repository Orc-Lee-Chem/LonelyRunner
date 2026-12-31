import RankTen
namespace GB18.Modular
open Finset Module GB18.Mesh GB18.Multi GB18.Assembly
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {p : ℕ} {v : I → ℕ}

theorem sorted_partition (hp : p.Prime) (h : Function.Injective v)
    (hv : ∀ i, 0 < v i) (hm : (univ.filter (fun i => p ∣ v i)).card = 8) :
    letI : Fact p.Prime := ⟨hp⟩
    let r := sorted h hm
    (∃ S : Finset J, S.Nonempty ∧ (∃ j : J, j ∉ S) ∧
      ∀ i ∈ S, ∀ j : J, j ∉ S → ∀ a b : ℤ, a.natAbs ≤ 399 → b.natAbs ≤ 399 →
      (a : ZMod p) * r i + (b : ZMod p) * r j = 0 → a = 0 ∧ b = 0) →
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(20:ℝ) ≤ min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro r
  rintro ⟨S,⟨a,ha⟩,⟨b,hb⟩,hf⟩
  obtain ⟨e,hin,hr⟩ := numbering h hm
  let U := units (N:=20) p v
  have hall : U.image e = univ := by
    have hs : U.card = 11 := units_card (N:=20) (by decide) hm
    exact eq_of_subset_of_card_le (subset_univ _) (by rw [card_image_of_injOn hin,hs];simp [J])
  obtain ⟨o,ho,heo⟩ := mem_image.mp (show a ∈ U.image e by rw [hall]; exact mem_univ _)
  obtain ⟨z,hz,hez⟩ := mem_image.mp (show b ∈ U.image e by rw [hall]; exact mem_univ _)
  let A := U.filter (fun i => e i ∈ S)
  have hao : o ∈ A := mem_filter.mpr ⟨ho,by rwa [heo]⟩
  have hbz : z ∈ U \ A :=
    mem_sdiff.mpr ⟨hz,fun hk => hb (hez ▸ (mem_filter.mp hk).2)⟩
  refine any_cut hp hv hm (A:=A) (B:=U \ A) (union_sdiff_of_subset (filter_subset _ _))
    disjoint_sdiff_self_right ⟨o,hao⟩ ⟨z,hbz⟩ ?_
  intro i hi j hj x y hx hy he
  obtain ⟨hi,hiS⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  change |x| < 400 at hx
  change |y| < 400 at hy
  have hxx := abs_lt.mp hx
  have hyy := abs_lt.mp hy
  refine hf (e i) hiS (e j) (fun hjS => hj' (mem_filter.mpr ⟨hj,hjS⟩)) x y (by omega) (by omega) ?_
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he
  push_cast at hd
  dsimp [r]
  rwa [hr i hi,hr j hj]

#check sorted_partition
#print axioms sorted_partition
end
end GB18.Modular
