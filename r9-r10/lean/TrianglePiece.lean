import UnitBox
noncomputable section
namespace GB18.Triangle
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 1200000

variable {p u v z : ℕ} {s d : ℝ} {a b c : ℤ}

def aligned (p u v z : ℕ) (s : ℝ) (a b c : ℤ) (d : ℝ) : Prop :=
  ∀ j : ℕ, ∃ n : ℤ, (c:ℝ)*ph p z s j - a*ph p u s j - b*ph p v s j = d+n

def target (p u v z : ℕ) (s : ℝ) :=
  (arc 20 p s u ∩ arc 20 p s v) \ arc 20 p s z

def half (p u v z : ℕ) (s : ℝ) (a : ℤ) :=
  (target p u v z s).filter (fun j => between a (ph p u s j) 0 (1/20))

theorem signed_hit {j : ℕ} (hj : j ∈ range p) (ha : |a|=1)
    (h : between a (ph p u s j) (-(1/20)) (1/20)) : j ∈ arc 20 p s u := by
  obtain ⟨n,hn,hn'⟩ := h
  refine mem_filter.mpr ⟨hj,?_⟩
  change ∃ k : ℤ, |ph p u s j - k| ≤ 1/(20:ℝ)
  rcases sign_cases ha with rfl|rfl
  · refine ⟨n,abs_le.mpr ?_⟩
    push_cast at *
    constructor <;> linarith
  · refine ⟨-n,abs_le.mpr ?_⟩
    push_cast at *
    constructor <;> linarith

theorem signed_miss {j : ℕ} (hc : |c|=1)
    (h : between c (ph p z s j) (1/20) (19/20)) : j ∉ arc 20 p s z := by
  obtain ⟨k,hk,hk'⟩ := h
  intro hj
  obtain ⟨_,m,hm⟩ := mem_filter.mp hj
  change |ph p z s j - m| ≤ 1/(20:ℝ) at hm
  have hcm : |(c:ℝ)*ph p z s j - ↑(c*m)| ≤ 1/(20:ℝ) := by
    rw [Int.cast_mul, ← mul_sub, abs_mul, ← Int.cast_abs, hc, Int.cast_one, one_mul]
    exact hm
  obtain ⟨hl,hr⟩ := abs_le.mp hcm
  have hpos : (0:ℤ)< c*m-k := by
    exact_mod_cast (show (0:ℝ) < ↑(c*m)-(k:ℝ) by linarith)
  have hlt : c*m-k < (1:ℤ) := by
    exact_mod_cast (show (↑(c*m):ℝ)-(k:ℝ) < 1 by linarith)
  omega

theorem box_sub (ha : |a|=1) (hb : |b|=1) (hc : |c|=1)
    (h : aligned p u v z s a b c d) {l t : ℝ}
    (hl : 0 ≤ l) (hl' : l ≤ 7/200) (ht : 1/20 ≤ t) (ht' : t ≤ 1/2)
    (hd : d ≤ t) :
    box p u z s a c l t (400*(1/20+d-t+l)) ⊆ half p u v z s a := by
  intro j hj
  obtain ⟨hj',⟨m,hu,hu'⟩,⟨k,hz,hz'⟩⟩ := mem_filter.mp hj
  obtain ⟨n,hn⟩ := h j
  have hu0 : 0 < (a:ℝ)*ph p u s j - m := by linarith
  have hu1 : (a:ℝ)*ph p u s j - m < 1/20 := by linarith
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨signed_hit hj' ha ⟨m,by linarith,hu1⟩,
    signed_hit hj' hb ?_⟩,signed_miss hc ⟨k,by linarith,by linarith⟩⟩,⟨m,hu0,hu1⟩⟩
  refine ⟨k-m-n,?_⟩
  push_cast
  constructor <;> linarith

theorem boxes_disjoint (p u z : ℕ) (a c : ℤ) (s t H K : ℝ) :
    Disjoint (box p u z s a c (7/200) t H) (box p u z s a c (1/50) t K) := by
  apply disjoint_left.mpr
  intro j hi hj
  obtain ⟨_,⟨k,hk,hk'⟩,_⟩ := mem_filter.mp hi
  obtain ⟨_,⟨n,hn,hn'⟩,_⟩ := mem_filter.mp hj
  have hu : (k:ℝ)<n := by linarith
  have hv : (n:ℝ)<k+1 := by linarith
  have hu' : k<n := by exact_mod_cast hu
  have hv' : n<k+1 := by exact_mod_cast hv
  omega

theorem halves_disjoint (p u v z : ℕ) (a : ℤ) (s : ℝ) :
    Disjoint (half p u v z s a) (half p u v z s (-a)) := by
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

#check signed_hit
#print axioms signed_hit
#check signed_miss
#print axioms signed_miss
#check box_sub
#print axioms box_sub
#check boxes_disjoint
#print axioms boxes_disjoint
#check halves_disjoint
#print axioms halves_disjoint
end GB18.Triangle
