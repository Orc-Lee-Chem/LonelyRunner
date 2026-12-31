import PhaseBin

open Finset PrimeBlockTools
open scoped Classical
noncomputable section
namespace GB18.Phase

def bad (a Q : ℕ) := eligibleGrid a Q (1/20) 0

theorem two_bad {a b Q : ℕ} (hQ : 0 < Q) (ha : a.Coprime Q) :
    Q ≤ 200 * ((bad a Q ∩ bad b Q).card + 1) := by
  let g := Nat.gcdA a Q
  let x (m : ℕ) := (b:ℝ) * (g:ℝ) * m / Q
  obtain ⟨B,hB,hs,hx⟩ := large_bin (range (Q / 20 + 1)) x
  rw [card_range] at hs
  obtain ⟨C,hC,ht⟩ := signed_differences B (by omega)
  let W := integerWindow (-((Q:ℝ)*(1/20))-(a:ℝ)*0) ((Q:ℝ)*(1/20)-(a:ℝ)*0)
  have hbnd (m : ℕ) (hm : m ∈ B) : 20 * (m:ℝ) ≤ (Q:ℝ) := by
    have hm' := mem_range.mp (hB hm)
    exact_mod_cast (show 20*m ≤ Q by omega)
  have hsub : C ⊆ W := by
    intro t ht'
    obtain ⟨m,hm,n,hn,rfl⟩ := ht t ht'
    apply mem_integerWindow.mpr
    push_cast
    constructor <;> linarith [hbnd m hm, hbnd n hn,Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) n]
  have hi : Set.InjOn (gridResidue a Q) (↑C) := by
    intro t ht' u hu
    exact gridResidue_inj_window a Q ha hQ (1/20) 0 (by norm_num) (hsub ht') (hsub hu)
  have hmap : C.image (gridResidue a Q) ⊆ bad a Q ∩ bad b Q := by
    intro j hj
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hj
    refine mem_inter.mpr ⟨?_, ?_⟩
    · rw [bad,eligibleGrid_eq_image a Q ha hQ]
      exact mem_image.mpr ⟨t,hsub ht',rfl⟩
    obtain ⟨m,hm,n,hn,rfl⟩ := ht t ht'
    let t := (m:ℤ) - n
    let l := g*t/(Q:ℤ)
    have hQi : (0:ℤ) < Q := by exact_mod_cast hQ
    have he : (Q:ℤ) * l + (gridResidue a Q t:ℤ) = g*t := by
      unfold gridResidue
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hQi.ne')]
      exact Int.mul_ediv_add_emod _ _
    have he' := congrArg (fun y : ℤ => (y:ℝ)) he
    dsimp [t] at he'
    push_cast at he'
    refine mem_filter.mpr ⟨mem_range.mpr (gridResidue_lt a Q hQ _),
      ⌊x m⌋ - ⌊x n⌋ - b*l, ?_⟩
    have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
    have eq : (b:ℝ) * (((gridResidue a Q t:ℝ)+0) / Q) -
        ((⌊x m⌋ - ⌊x n⌋ - b*l : ℤ) : ℝ) = Int.fract (x m) - Int.fract (x n) := by
      simp only [Int.fract, x, t, add_zero]
      push_cast
      field_simp
      linear_combination (b:ℝ)*he'
    rw [eq]
    exact hx m hm n hn
  have bound := card_le_card hmap
  rw [card_image_of_injOn hi] at bound
  omega

#check bad
#print axioms bad
#check two_bad
#print axioms two_bad
end GB18.Phase
