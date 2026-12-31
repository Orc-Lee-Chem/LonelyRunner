import ScaledTriangle

/-! Complementary real heights d and -d lose only one mesh unit.
This improves the triangle bound also when N = 20. -/
noncomputable section
namespace GB18.GeneralArc
open Finset GB18.Mesh GB18.Triangle
open scoped Classical
set_option maxHeartbeats 1400000
variable {N p u v z : ℕ} {s d : ℝ} {a b c : ℤ}

theorem triangle_bound (hN : 20 ≤ N) (hp : 0 < p)
    (hu : free2 p (20*N) u z)
    (ha : |a|=1) (hb : |b|=1) (hc : |c|=1)
    (h : aligned p u v z s a b c d) (hl : 0 ≤ d) (hd : d ≤ 1/2) :
    198*p ≤ 400*N^2*(target N p u v z s).card := by
  let g := 1/((20*N:ℕ):ℝ)
  have hg : 0 < g := by unfold g; positivity
  have hg' : 20*g ≤ 1/2 := by
    unfold g
    have hn : (20:ℝ) ≤ N := by exact_mod_cast hN
    push_cast
    field_simp
    linarith only [hn]
  have sub (e : ℤ) : half N p u v z s e ⊆ target N p u v z s := filter_subset _ _
  suffices aux : 198*(p:ℝ) ≤ 400*(N:ℝ)^2*(target N p u v z s).card by exact_mod_cast aux
  by_cases hx : 20*g ≤ d
  · have hh := signed_half_lower hN hp hu ha hb hc h (g:=g) rfl hx hd le_rfl (k:=20)
      (by push_cast;linarith)
    have hi := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (sub a))
    push_cast at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hi (sq_nonneg (N:ℝ)),Nat.cast_nonneg (α:=ℝ) p]
  let k : ℤ := ⌊d/g⌋
  have h₁ : k*g ≤ d := (le_div_iff₀ hg).mp (Int.floor_le _)
  have h₂ : d < (k+1)*g := (div_lt_iff₀ hg).mp (Int.lt_floor_add_one _)
  have h₃ := signed_half_lower hN hp hu ha hb hc h (g:=g) rfl (t:=20*g)
    le_rfl hg' (le_of_not_ge hx) (k:=k) (by linarith only [h₁])
  have h₄ := signed_half_lower hN hp hu (by simpa only [abs_neg] using ha)
    (by simpa only [abs_neg] using hb) (by simpa only [abs_neg] using hc)
    (flip h) (g:=g) rfl (t:=20*g) le_rfl hg' (by linarith only [hl,hg]) (k:= -k-1)
    (by push_cast;linarith only [h₂])
  have hsub := card_le_card (union_subset (sub a) (sub (-a)))
  rw [card_union_of_disjoint (halves_disjoint hN p u v z a s)] at hsub
  have hi := Nat.cast_le (α:=ℝ) |>.mpr hsub
  push_cast at hi h₄
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left hi (sq_nonneg (N:ℝ))]

theorem unit_resonance (hN : 20 ≤ N) (hp : 0 < p) (hu : free2 p (20*N) u z)
    (ha : |a|=1) (hb : |b|=1) (rel : (p:ℤ) ∣ a*(u:ℤ)+b*(v:ℤ)-z) (s : ℝ) :
    198*p ≤ 400*N^2*((arc N p s u ∩ arc N p s v) \ arc N p s z).card := by
  obtain ⟨w,hw⟩ := rel
  have hreal : (a:ℝ)*u + (b:ℝ)*v - z = (p:ℝ)*w := by exact_mod_cast hw
  let l : ℤ := ⌊-(w:ℝ)*s+1/2⌋
  let D : ℝ := -(w:ℝ)*s-l
  have hlo : -(1/2) ≤ D := by unfold D; linarith only [show (l:ℝ) ≤ -(w:ℝ)*s+1/2 from Int.floor_le _]
  have hhi : D < 1/2 := by
    unfold D
    linarith only [show -(w:ℝ)*s+1/2 < (l:ℝ)+1 from Int.lt_floor_add_one _]
  have h : aligned p u v z s a b 1 D := by
    intro j
    refine ⟨l-w*j,?_⟩
    have hpr : (p:ℝ) ≠ 0 := by positivity
    unfold ph D
    push_cast
    field_simp
    linarith only [congrArg (fun x : ℝ => x*((j:ℝ)+s)) hreal]
  rcases le_total 0 D with hd|hd
  · exact triangle_bound hN hp hu ha hb (by norm_num) h hd hhi.le
  · exact triangle_bound hN hp hu (a:= -a) (b:= -b) (c:= -1) (by simpa using ha)
      (by simpa using hb) (by norm_num) (flip h) (by linarith) (by linarith)

end GB18.GeneralArc
