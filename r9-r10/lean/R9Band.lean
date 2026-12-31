import R9Sparse

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

/-- Interior of an interval, for one affine phase. Endpoints are not tested. -/
def Band (r c u X Y : ℝ) : Prop :=
  ∀ t : ℝ, X < t → t < Y → ∀ n : ℤ, r < |c*t+u-n|

theorem band_inside {r c u X Y A B : ℝ} (h : Band r c u X Y)
    (hx : X ≤ A) (hy : B ≤ Y) : Band r c u A B :=
  fun t ht ht' => h t (hx.trans_lt ht) (ht'.trans_le hy)

theorem gap_band (r c u X Y : ℝ) (n : ℤ) (hc : 0 < c)
    (hx : (n : ℝ)+r ≤ c*X+u) (hy : c*Y+u ≤ (n : ℝ)+1-r) :
    Band r c u X Y := by
  intro t ht ht' k
  rcases le_or_gt k n with h|h
  · have hk : (k : ℝ) ≤ n := by exact_mod_cast h
    exact lt_of_lt_of_le (by linarith only [hk,hx,mul_lt_mul_of_pos_left ht hc] :
        r < c*t+u-k) (le_abs_self _)
  · have hk : (n : ℝ)+1 ≤ k := by exact_mod_cast (show n+1 ≤ k by omega)
    exact lt_of_lt_of_le (by linarith only [hk,hy,mul_lt_mul_of_pos_left ht' hc] :
        r < -(c*t+u-k)) (neg_le_abs _)

def Slice (r c u X Y a : ℝ) : Prop :=
  ∃ A B : ℝ, X ≤ A ∧ B ≤ Y ∧ c*(B-A) = a ∧ Band r c u A B

/-- An obstruction to finding a gap of phase length a pins an integer strictly
between two bounds. The endpoint convention is essential. -/
theorem pinned (r c u X Y a : ℝ) (hc : 0 < c) (hwide : a ≤ c*(Y-X))
    (hshort : a + 2*r ≤ 1) (h : ¬ Slice r c u X Y a) :
    ∃ n : ℤ, c*Y+u-(a+r) < n ∧ (n : ℝ) < c*X+u+(a+r) := by
  let n : ℤ := ⌊c*X+u-r⌋ + 1
  have hn : c*X+u-r < (n : ℝ) := by
    unfold n
    push_cast
    exact Int.lt_floor_add_one _
  have hn' : (n : ℝ) ≤ c*X+u-r+1 := by
    unfold n
    push_cast
    linarith only [Int.floor_le (c*X+u-r)]
  have he : c*(a/c) = a := by field_simp
  refine ⟨n,?_,?_⟩
  · by_contra! hle
    apply h
    let A := ((n : ℝ)+r-u)/c
    have he' : c*A = (n : ℝ)+r-u := by unfold A; field_simp
    refine ⟨A,A+a/c,?_,?_,?_,gap_band _ _ _ _ _ n hc ?_ ?_⟩
    · apply (mul_le_mul_iff_right₀ hc).mp
      linarith only [he',hn]
    · apply (mul_le_mul_iff_right₀ hc).mp
      linarith only [he',he,hle]
    · linarith only [he]
    · linarith only [he']
    · linarith only [he',he,hshort]
  · by_contra! hle
    apply h
    refine ⟨X,X+a/c,le_rfl,?_,?_,gap_band _ _ _ _ _ (n-1) hc ?_ ?_⟩
    · apply (mul_le_mul_iff_right₀ hc).mp
      linarith only [he,hwide]
    · linarith only [he]
    · push_cast
      linarith only [hn']
    · push_cast
      linarith only [hle,he]

theorem half_slice (r c u X Y a : ℝ) (hc : 0 < c)
    (hwide : 2*a ≤ c*(Y-X)) (hshort : a+r ≤ 1) (hr : 0 ≤ r) (ha : 0 ≤ a) :
    Slice r c u X Y (a-r) := by
  by_contra h
  obtain ⟨n,h₀,h₁⟩ := pinned r c u X Y (a-r) hc (by linarith) (by linarith) h
  linarith

#print axioms band_inside
#print axioms gap_band
#print axioms pinned
#print axioms half_slice
end R9Corank
