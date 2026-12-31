import TrianglePiece

noncomputable section
namespace GB18.Triangle
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 1400000

variable {p u v z : ℕ} {s d : ℝ} {a b c : ℤ}

theorem half_bound (hp : 0 < p) (hu : free2 p 400 u z)
    (ha : |a|=1) (hb : |b|=1) (hc : |c|=1)
    (h : aligned p u v z s a b c d) {t : ℝ}
    (ht : 1/20 ≤ t) (ht' : t ≤ 1/2) (hd : d ≤ t) :
    (288+4000*(d-t))*p ≤ 160000*((half p u v z s a).card:ℝ) := by
  let H := 400*(1/20+d-t+7/200)
  let K := 400*(1/20+d-t+1/50)
  have h₁ := box_lower hp hu ha hc s (7/200) t H (by unfold H; linarith)
  have h₂ := box_lower hp hu ha hc s (1/50) t K (by unfold K; linarith)
  have h₃ := card_le_card (union_subset
    (box_sub ha hb hc h (l:=7/200) (by norm_num) (by norm_num) ht ht' hd)
    (box_sub ha hb hc h (l:=1/50) (by norm_num) (by norm_num) ht ht' hd))
  rw [card_union_of_disjoint (boxes_disjoint p u z a c s t H K)] at h₃
  have h₄ := Nat.cast_le (α:=ℝ) |>.mpr h₃
  push_cast at h₄
  unfold H K at *
  linarith only [h₁,h₂,h₄]

theorem flip (h : aligned p u v z s a b c d) : aligned p u v z s (-a) (-b) (-c) (-d) := by
  intro j
  obtain ⟨k,hk⟩ := h j
  refine ⟨-k,?_⟩
  push_cast
  linarith

theorem triangle_bound (hp : 0 < p) (hu : free2 p 400 u z)
    (ha : |a|=1) (hb : |b|=1) (hc : |c|=1)
    (h : aligned p u v z s a b c d) (hl : 0 ≤ d) (hd : d ≤ 1/2) :
    176*p ≤ 160000*(target p u v z s).card := by
  have sub (e : ℤ) : half p u v z s e ⊆ target p u v z s := filter_subset _ _
  suffices aux : 176*(p:ℝ) ≤ 160000*((target p u v z s).card:ℝ) by exact_mod_cast aux
  by_cases hx : 1/20 ≤ d
  · have ht := half_bound hp hu ha hb hc h hx hd le_rfl
    have hi := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (sub a))
    linarith only [ht,hi,Nat.cast_nonneg (α:=ℝ) p]
  have h₁ := half_bound hp hu ha hb hc h (t:=1/20) le_rfl (by norm_num) (by linarith)
  have h₂ := half_bound hp hu (by simpa only [abs_neg] using ha)
    (by simpa only [abs_neg] using hb) (by simpa only [abs_neg] using hc)
    (flip h) (t:=1/20) le_rfl (by norm_num) (by linarith)
  have h₃ := card_le_card (union_subset (sub a) (sub (-a)))
  rw [card_union_of_disjoint (halves_disjoint p u v z a s)] at h₃
  have h₄ := Nat.cast_le (α:=ℝ) |>.mpr h₃
  push_cast at h₄
  linarith only [h₁,h₂,h₄]

theorem unit_resonance (hp : 0 < p) (hu : free2 p 400 u z)
    (ha : |a|=1) (hb : |b|=1) (rel : (p:ℤ) ∣ a*(u:ℤ)+b*(v:ℤ)-z) (s : ℝ) :
    176*p ≤ 160000*((arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s z).card := by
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
  · exact triangle_bound hp hu ha hb (by norm_num) h hd hhi.le
  · exact triangle_bound hp hu (a:= -a) (b:= -b) (c:= -1) (by simpa using ha)
      (by simpa using hb) (by norm_num) (flip h) (by linarith) (by linarith)

#check half_bound
#print axioms half_bound
#check flip
#print axioms flip
#check triangle_bound
#print axioms triangle_bound
#check unit_resonance
#print axioms unit_resonance
end GB18.Triangle
