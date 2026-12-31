import SlopeModerate

/-! Integer coordinates on a pair of closed bad arcs. -/
namespace GB18.Multi.Scaled
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {N p : ℕ}


variable {u v a b j k : ℕ} {x x' y y' V r : ℤ} {s : ℝ}

def badPoint (N p : ℕ) (s : ℝ) (V : ℤ) (j : ℕ) (x : ℤ) :=
  j<p ∧ (p:ℤ) ∣ V*j-x ∧ |(x:ℝ)+V*s| ≤ (p:ℝ)/(N:ℝ)

theorem bad_point_iff (hp : 0<p) :
    j ∈ arc N p s u ↔ ∃ x, badPoint N p s u j x := by
  constructor
  · intro hj
    obtain ⟨hj,k,hk⟩ := mem_filter.mp hj
    have h := (grid_witness_iff u p j hp (1/(N:ℝ)) s k).mp (by simpa [mul_div_assoc] using hk)
    rw [← mul_div_assoc,mul_one] at h
    refine ⟨(u:ℤ)*j-p*k,mem_range.mp hj,⟨k,by ring⟩,?_⟩
    rw [abs_le,Int.cast_natCast]
    constructor <;> linarith only [h.1,h.2]
  · rintro ⟨x,hj,⟨k,hk⟩,hx⟩
    refine mem_filter.mpr ⟨mem_range.mpr hj,k,?_⟩
    have h := (grid_witness_iff u p j hp (1/(N:ℝ)) s k).mpr (by
      rw [← mul_div_assoc,mul_one]
      rw [show (u:ℤ)*j-p*k=x by omega]
      rw [abs_le,Int.cast_natCast] at hx
      constructor <;> linarith only [hx.1,hx.2])
    simpa [mul_div_assoc] using h

theorem negate_bad (hx : badPoint N p s V j x) : badPoint N p s (-V) j (-x) := by
  refine ⟨hx.1,?_,?_⟩
  · convert dvd_neg.mpr hx.2.1 using 1
    ring
  · rw [Int.cast_neg,Int.cast_neg,neg_mul,← neg_add,abs_neg]
    exact hx.2.2

theorem signed_bad_iff (hp : 0<p) {σ : ℤ} (hσ : |σ|=1) :
    j ∈ arc N p s v ↔ ∃ y, badPoint N p s (σ*v) j y := by
  rw [bad_point_iff hp]
  have hh : σ=1 ∨ σ= -1 := by
    rcases le_total 0 σ with h|h
    · exact Or.inl (by rwa [abs_of_nonneg h] at hσ)
    · rw [abs_of_nonpos h] at hσ
      omega
  rcases hh with h|h
  · rw [h,one_mul]
  · rw [h,neg_one_mul]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨-y,negate_bad hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨-y,by simpa using negate_bad hy⟩

theorem bad_diameter (hN : 20 ≤ N) (hx : badPoint N p s V j x) (hx' : badPoint N p s V k x') :
    (N:ℤ)*|x-x'| ≤ 2*p := by
  have h₁ := abs_le.mp hx.2.2
  have h₂ := abs_le.mp hx'.2.2
  have hh : |(x:ℝ)-x'| ≤ 2*(p:ℝ)/N := by
    rw [abs_le, mul_div_assoc]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  have he : (N:ℝ)*|(x:ℝ)-x'| ≤ 2*(p:ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < N)).mp hh
  exact_mod_cast he

theorem bad_unique (hN : 20 ≤ N) (hx : badPoint N p s V j x) (hx' : badPoint N p s V j x') :
    x=x' := by
  have hd : (p:ℤ) ∣ x-x' := by
    convert dvd_sub hx'.2.1 hx.2.1 using 1
    ring
  have := bad_diameter hN hx hx'
  have := mul_le_mul_of_nonneg_right (show (20:ℤ) ≤ N by omega) (abs_nonneg (x-x'))
  have := hx.1
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd (by omega))

theorem bad_solution (hu : u.Coprime p) (hx : badPoint N p s u j x) :
    gridResidue u p x=j := by
  obtain ⟨hj,⟨k,hk⟩,_⟩ := hx
  exact solution_gridResidue u p hu hj x k (by omega)

theorem pair_label (he : (p:ℤ) ∣ (b:ℤ)*V-a*u)
    (hx : badPoint N p s u j x) (hy : badPoint N p s V j y) :
    ∃ r : ℤ, (a:ℤ)*x-b*y=p*r := by
  obtain ⟨l,hl⟩ := hx.2.1
  obtain ⟨m,hm⟩ := hy.2.1
  obtain ⟨n,hn⟩ := he
  refine ⟨(b:ℤ)*m-a*l-n*j,?_⟩
  linear_combination (b:ℤ)*hm-(a:ℤ)*hl-(j:ℤ)*hn

theorem label_span (hN : 20 ≤ N) (hp : 0<p) (hx : badPoint N p s u j x) (hy : badPoint N p s V j y)
    (hx' : badPoint N p s u k x') (hy' : badPoint N p s V k y')
    {r' : ℤ} (hr : (a:ℤ)*x-b*y=p*r) (hr' : (a:ℤ)*x'-b*y'=p*r') :
    (N:ℤ)*|r-r'| ≤ 2*((a:ℤ)+b) := by
  have h := abs_sub ((a:ℤ)*(x-x')) ((b:ℤ)*(y-y'))
  rw [show (a:ℤ)*(x-x')-b*(y-y')=p*(r-r') by linear_combination hr-hr',
    abs_mul,abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg p),
    abs_of_nonneg (Int.natCast_nonneg a),abs_of_nonneg (Int.natCast_nonneg b)] at h
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<p by omega)
  linarith only [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg N),mul_le_mul_of_nonneg_left (bad_diameter hN hx hx') (Int.natCast_nonneg a),
    mul_le_mul_of_nonneg_left (bad_diameter hN hy hy') (Int.natCast_nonneg b)]

end GB18.Multi.Scaled
