import ScaledBox

/-! Three rectangles in each sign half of the resonant triangle.
Their left edges are measured in steps of 1/(20N). -/
noncomputable section
namespace GB18.GeneralArc
open Finset GB18.Mesh GB18.Triangle
open scoped Classical
set_option maxHeartbeats 1400000
variable {N p u v z j : ℕ} {s d t g : ℝ} {a b c : ℤ}

def target (N p u v z : ℕ) (s : ℝ) :=
  (arc N p s u ∩ arc N p s v) \ arc N p s z

def half (N p u v z : ℕ) (s : ℝ) (a : ℤ) :=
  (target N p u v z s).filter (fun j => between a (ph p u s j) 0 (1/(N:ℝ)))

theorem signed_hit {j : ℕ} (hj : j ∈ range p) (ha : |a|=1)
    (h : between a (ph p u s j) (-(1/(N:ℝ))) (1/(N:ℝ))) : j ∈ arc N p s u := by
  obtain ⟨n,hn,hn'⟩ := h
  refine mem_filter.mpr ⟨hj,?_⟩
  change ∃ k : ℤ, |ph p u s j - k| ≤ 1/(N:ℝ)
  rcases sign_cases ha with rfl|rfl
  · refine ⟨n,abs_le.mpr ?_⟩
    push_cast at *
    constructor <;> linarith
  · refine ⟨-n,abs_le.mpr ?_⟩
    push_cast at *
    constructor <;> linarith

theorem signed_miss {j : ℕ} (hc : |c|=1)
    (h : between c (ph p z s j) (1/(N:ℝ)) (1-1/(N:ℝ))) : j ∉ arc N p s z := by
  obtain ⟨k,hk,hk'⟩ := h
  intro hj
  obtain ⟨_,m,hm⟩ := mem_filter.mp hj
  change |ph p z s j - m| ≤ 1/(N:ℝ) at hm
  have hcm : |(c:ℝ)*ph p z s j - ↑(c*m)| ≤ 1/(N:ℝ) := by
    rw [Int.cast_mul, ← mul_sub, abs_mul, ← Int.cast_abs, hc, Int.cast_one, one_mul]
    exact hm
  obtain ⟨hl,hr⟩ := abs_le.mp hcm
  have hpos : (0:ℤ)< c*m-k := by
    exact_mod_cast (show (0:ℝ) < ↑(c*m)-(k:ℝ) by linarith)
  have hlt : c*m-k < (1:ℤ) := by
    exact_mod_cast (show (↑(c*m):ℝ)-(k:ℝ) < 1 by linarith)
  omega

theorem halves_disjoint {N : ℕ} (hN : 20 ≤ N) (p u v z : ℕ) (a : ℤ) (s : ℝ) :
    Disjoint (half N p u v z s a) (half N p u v z s (-a)) := by
  have hn : 1/(N:ℝ) ≤ 1/20 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have ht : (20:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  apply disjoint_left.mpr
  intro j hi hj
  obtain ⟨_,k,hk,hk'⟩ := mem_filter.mp hi
  obtain ⟨_,n,hn,hn'⟩ := mem_filter.mp hj
  push_cast at hn hn'
  have hu : (k:ℝ)+n<0 := by linarith
  have hv : (-1:ℝ)<k+n := by linarith
  have hu' : k+n<0 := by exact_mod_cast hu
  have hv' : -1<k+n := by exact_mod_cast hv
  omega


theorem sub_half (ha : |a|=1) (hb : |b|=1) (hc : |c|=1)
    (h : aligned p u v z s a b c d)
    (hg : 0 < g) (hg' : 20*g ≤ 1/20) (hgn : 1/(N:ℝ) = 20*g)
    (ht : 20*g ≤ t) (ht' : t ≤ 1/2) (hd : d ≤ t)
    {L k : ℤ} (hL : 5 ≤ L) (hL' : L ≤ 15) (hk : k*g ≤ 20*g+d-t) :
    strip p u z s a c g L t k ⊆ half N p u v z s a := by
  intro j hj
  obtain ⟨hj',⟨m,hu,hu'⟩,⟨r,hz,hz'⟩⟩ := mem_filter.mp hj
  obtain ⟨n,hn⟩ := h j
  have hl := mul_le_mul_of_nonneg_right (show (5:ℝ) ≤ L by exact_mod_cast hL) hg.le
  have hl' := mul_le_mul_of_nonneg_right (show (L:ℝ) ≤ 15 by exact_mod_cast hL') hg.le
  have h₁ : 0 < (a:ℝ)*ph p u s j - m := by linarith only [hu,hl,hg]
  have h₂ : (a:ℝ)*ph p u s j - m < 1/(N:ℝ) := by linarith only [hu',hl',hgn]
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨signed_hit hj' ha ⟨m,by linarith,h₂⟩,
    signed_hit hj' hb ?_⟩,signed_miss hc ⟨r,by linarith,by linarith⟩⟩,⟨m,h₁,h₂⟩⟩
  refine ⟨r-m-n,?_⟩
  push_cast
  constructor <;> linarith

theorem signed_half_lower (hN : 20 ≤ N) (hp : 0<p)
    (hu : free2 p (20*N) u z) (ha : |a|=1) (hb : |b|=1) (hc : |c|=1)
    (h : aligned p u v z s a b c d)
    (hg : g = 1/((20*N:ℕ):ℝ)) (ht : 20*g ≤ t) (ht' : t ≤ 1/2) (hd : d ≤ t)
    {k : ℤ} (hk : k*g ≤ 20*g+d-t) :
    (105+12*(k:ℝ))*p ≤ 400*(N:ℝ)^2*(half N p u v z s a).card := by
  have hg₀ : 0 < g := by rw [hg]; positivity
  have hgn : 1/(N:ℝ) = 20*g := by rw [hg];push_cast;field_simp
  have hg' : 20*g ≤ 1/20 := by
    rw [← hgn,div_le_div_iff₀ (by positivity) (by norm_num)]
    have hn : (20:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hk' : k ≤ 20 := by
    have hh : (k:ℝ) ≤ 20 := le_of_mul_le_mul_right (by linarith only [hk,hd]) hg₀
    exact_mod_cast hh
  have low := strip_lower hp (by omega : 400≤20*N) hg hu ha hc s t
  have h₁ := low 5 k (by omega)
  have h₂ := low 10 k (by omega)
  have h₃ := low 15 k (by omega)
  have sub (L : ℤ) (hl : 5≤L) (hr : L≤15) :=
    sub_half ha hb hc h hg₀ hg' hgn ht ht' hd hl hr hk
  have hsub := card_le_card (union_subset
    (union_subset (sub 5 (by decide) (by decide)) (sub 10 (by decide) (by decide)))
    (sub 15 (by decide) (by decide)))
  have dis (L L' : ℝ) (hl : 0≤L) (hr : L'+5≤20) (hu : L+5≤L') :
      Disjoint (strip p u z s a c g L t k) (strip p u z s a c g L' t k) :=
    strip_disjoint hg₀ hg' hl hr hu
  push_cast at h₁ h₂ h₃ hsub
  rw [card_union_of_disjoint (disjoint_union_left.mpr
      ⟨dis 5 15 (by norm_num) (by norm_num) (by norm_num),
        dis 10 15 (by norm_num) (by norm_num) (by norm_num)⟩),
    card_union_of_disjoint (dis 5 10 (by norm_num) (by norm_num) (by norm_num))] at hsub
  have h₄ := Nat.cast_le (α:=ℝ) |>.mpr hsub
  push_cast at h₄
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₄ (sq_nonneg (N:ℝ))]

end GB18.GeneralArc
