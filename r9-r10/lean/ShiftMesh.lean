import EndpointFloor

/-! Rectangles of independently shifted open or closed arcs.
This adapts EndpointFloor and EndpointMean from the ninth round. -/
noncomputable section
namespace GB18.Mesh
open Finset Complex
open scoped Classical
set_option maxHeartbeats 1100000
variable {p M K L u v : ℕ}

def centerOpen (p M K u : ℕ) (x : ℝ) :=
  (range p).filter (fun j : ℕ => ∃ m : ℤ, |(u:ℝ)*j/p - m - x| < (K:ℝ)/(2*M))

def centered (p M K u : ℕ) (x : ℝ) :=
  (range p).filter (fun j : ℕ => ∃ m : ℤ, |(u:ℝ)*j/p - m - x| ≤ (K:ℝ)/(2*M))

def jamb (M K : ℕ) (x : ℝ) := mass M x 0 + mass M x K
def side (M K : ℕ) (x : ℝ) := major M K x - jamb M K x
def defect (M K : ℕ) (x : ℝ) := jamb M K x - chord M K x * (1/K)

theorem defect_bounds (hK : 2 ≤ K) (M : ℕ) (x : ℝ) :
    0 ≤ defect M K x ∧ -(defect M K x) ≤ 2 * side M K x := by
  have hk : (0:ℝ) < K := by positivity
  unfold defect side jamb
  constructor
  · field_simp
    linarith only [chord_cap hK M x]
  · field_simp
    linarith only [chord_lower M K x]

theorem side_complement (hm : 2 ≤ M) (hK : K < M) (x : ℝ) :
    side M K x = (M:ℝ)^2 - major M (M-K) (x-K/M) := by
  have hpos : (0:ℝ)<M := by positivity
  have ht := major_add M K (M-K) x
  rw [Nat.add_sub_of_le hK.le,major_cycle hm x] at ht
  have he : mass M x M = mass M x 0 := by
    unfold mass C node
    rw [div_self hpos.ne',sub_eq_add_neg,show (-1:ℝ) = ((-1:ℤ):ℝ) by simp,D_period]
    simp
  rw [he] at ht
  unfold side jamb
  linarith only [ht]

theorem side_open (hK : 2 ≤ K) (hK' : K < M) {j : ℕ} (hj : j ∈ range p)
    (u : ℕ) (x : ℝ) :
    side M K (loc p u ((K:ℝ)/(2*M)-x) j) ≤
      if j ∈ centerOpen p M K u x then (M:ℝ)^2 else 0 := by
  let y := loc p u ((K:ℝ)/(2*M)-x) j
  have hm : 2 ≤ M := by omega
  rw [side_complement hm hK']
  split
  · exact sub_le_self _ (major_nonneg ..)
  · rename_i hout
    have hc : (K:ℝ)/M ≤ Int.fract y ∨ Int.fract y = 0 := by
      by_contra! hn
      have h0 := lt_of_le_of_ne (Int.fract_nonneg y) (Ne.symm hn.2)
      apply hout
      refine mem_filter.mpr ⟨hj,⌊y⌋,abs_lt.mpr ?_⟩
      have hy : y = (u:ℝ)*j/p + ((K:ℝ)/(2*M)-x) := by simp [y,loc]
      have hw := hn.1
      rw [Int.fract] at h0 hw
      have hhalf : (K:ℝ)/M = 2*((K:ℝ)/(2*M)) := by ring
      constructor <;> linarith only [hw,h0,hy,hhalf]
    obtain ⟨n,hn,hn'⟩ : ∃ n : ℤ, (K:ℝ)/M ≤ y+n ∧ y+n ≤ 1 := by
      rcases hc with hc|hc
      · refine ⟨-⌊y⌋,?_⟩
        rw [Int.cast_neg,← sub_eq_add_neg]
        exact ⟨hc,(Int.fract_lt_one y).le⟩
      · refine ⟨1-⌊y⌋,?_⟩
        rw [Int.cast_sub,Int.cast_one]
        rw [Int.fract] at hc
        have hh : (K:ℝ)/M < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hK')
        constructor <;> linarith
    apply sub_nonpos.mpr
    rw [← major_period M (M-K) _ n]
    apply major_inside hm (by omega) (by omega)
    · change 0 ≤ y-K/M+n
      linarith only [hn]
    · change y-K/M+n ≤ _
      rw [Nat.cast_sub hK'.le,sub_div,div_self (show (M:ℝ) ≠ 0 by positivity)]
      linarith only [hn']

theorem side_mean (hm : 2 ≤ M) (K p u : ℕ) (x : ℝ) :
    exactMean p M u (fun j => side M K (loc p u x j)) (((K:ℝ)+1)*M-2*M) :=
  (major_mean hm u p K x).sub (endpoint_mean M u p K x)

theorem jamb_cross_mean (hK : 2 ≤ K) (hK' : K < M) (p u : ℕ) (x : ℝ) :
    exactMean p M u
      (fun j => C M (node M (loc p u x j) 0) (node M (loc p u x j) K)) 0 := by
  intro W t ht
  have hx : node M x 0-node M x K = K/M := by unfold node; push_cast; ring
  have hn : node M x K-node M x 0 = -(K:ℝ)/M := by unfold node; push_cast; ring
  have hd : ¬(M:ℤ) ∣ K := by
    intro he
    have := Int.le_of_dvd (show (0:ℤ)<K by omega) he
    omega
  have hd' : ¬(M:ℤ) ∣ -(K:ℤ) := by simpa using hd
  have hd₁ := D_grid (M:=M) (by omega) K
  have hd₂ := D_grid (M:=M) (by omega) (-(K:ℤ))
  simp only [Int.cast_natCast,hd,hd',↓reduceIte,Nat.cast_zero] at hd₁ hd₂
  rw [Int.cast_neg,Int.cast_natCast] at hd₂
  have hg := mode_C ht (node M x 0) (node M x K)
  rw [hx,hn,hd₁,hd₂,zero_add,mul_zero,zero_div] at hg
  rw [ofReal_zero,mul_zero,mode]
  conv_lhs =>
    arg 2
    ext j
    dsimp only
    rw [mul_right_comm,loc_node,loc_node]
  exact hg

theorem defect_mean (hK : 2 ≤ K) (hK' : K < M) (p u : ℕ) (x : ℝ) :
    exactMean p M u (fun j => defect M K (loc p u x j)) (2*M-2*M*(1/(K:ℝ))) := by
  have hh := (endpoint_mean M u p K x).sub
    (((endpoint_mean M u p K x).sub ((jamb_cross_mean hK hK' p u x).scale 2)).scale (1/(K:ℝ)))
  unfold defect jamb chord
  simp only [gap_expand]
  simpa only [zero_mul,sub_zero,mass,mul_comm (C M _ _) 2] using hh

theorem open_pair (hp : 0<p) (hK : 2 ≤ K) (hK' : K<M) (hL : 2 ≤ L) (hL' : L<M)
    (he : free2 p M u v) (x y : ℝ) :
    (((K:ℝ)-1)*((L:ℝ)-1)-(1-1/(K:ℝ))*(1-1/(L:ℝ)))*p ≤
      (M:ℝ)^2*(centerOpen p M K u x ∩ centerOpen p M L v y).card := by
  let S := centerOpen p M K u x ∩ centerOpen p M L v y
  let a := (K:ℝ)/(2*M)-x
  let b := (L:ℝ)/(2*M)-y
  have hm : 2 ≤ M := by omega
  have hs : S ⊆ range p := fun _ hj => (mem_filter.mp (mem_inter.mp hj).1).1
  have ht : ∀ j ∈ range p,
      4*(side M K (loc p u a j)*side M L (loc p v b j)) -
        defect M K (loc p u a j)*defect M L (loc p v b j) ≤
        if j ∈ S then 4*(M:ℝ)^4 else 0 := by
    intro j hj
    let I := if j ∈ centerOpen p M K u x then (M:ℝ)^2 else 0
    let J := if j ∈ centerOpen p M L v y then (M:ℝ)^2 else 0
    have hi : 0 ≤ I := by unfold I; split <;> positivity
    have hj' : 0 ≤ J := by unfold J; split <;> positivity
    have h := signed_product (defect_bounds hK M (loc p u a j)).1
      (defect_bounds hL M (loc p v b j)).1 hi hj'
      (defect_bounds hK M (loc p u a j)).2 (defect_bounds hL M (loc p v b j)).2
      (side_open hK hK' hj u x) (side_open hL hL' hj v y)
    have hx : (if j ∈ S then 4*(M:ℝ)^4 else 0) = 4*I*J := by
      by_cases h₁ : j ∈ centerOpen p M K u x <;> by_cases h₂ : j ∈ centerOpen p M L v y <;>
        simp [S,I,J,h₁,h₂]
      ring
    rw [hx,← mul_assoc]
    exact h
  have h := sum_le_sum ht
  rw [sum_inter _ hs,sum_sub_distrib,← mul_sum,
    product_two hp (by omega) he (side_mean hm K p u a) (side_mean hm L p v b),
    product_two hp (by omega) he (defect_mean hK hK' p u a) (defect_mean hL hL' p v b)] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<M^2 by positivity)
  unfold S at h
  linarith only [h]

theorem centerOpen_subset (p M K u : ℕ) (x : ℝ) :
    centerOpen p M K u x ⊆ centered p M K u x := by
  intro j hj
  obtain ⟨h,m,hm⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨h,m,hm.le⟩

theorem centered_pair (hp : 0<p) (hK : 2 ≤ K) (hK' : K<M) (hL : 2 ≤ L) (hL' : L<M)
    (he : free2 p M u v) (x y : ℝ) :
    (((K:ℝ)-1)*((L:ℝ)-1)-(1-1/(K:ℝ))*(1-1/(L:ℝ)))*p ≤
      (M:ℝ)^2*(centered p M K u x ∩ centered p M L v y).card := by
  refine (open_pair hp hK hK' hL hL' he x y).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
    (inter_subset_inter (centerOpen_subset ..) (centerOpen_subset ..)))) (sq_nonneg _)
end GB18.Mesh
