import ScaledCoords

/-! Every nonempty determinant fibre consists of a full finite progression. -/
namespace GB18.Multi.Scaled
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {N p : ℕ}


variable {u a b j k q : ℕ} {x x' y y' V r : ℤ} {s : ℝ}

theorem branch_steps (hc : a.Coprime b) (hb : 0<b)
    (hr : (a:ℤ)*x-b*y=p*r) (hr' : (a:ℤ)*x'-b*y'=p*r) (hle : x ≤ x') :
    ∃ n : ℕ, x'=x+(b:ℤ)*n ∧ y'=y+(a:ℤ)*n := by
  have hd : (b:ℤ) ∣ x'-x := by
    apply cancel_integer hc
    exact ⟨y'-y,by linear_combination hr'-hr⟩
  obtain ⟨n,hn⟩ := hd
  have hb' : (0:ℤ)<b := by omega
  have hn' : 0 ≤ n := nonneg_of_mul_nonneg_right (hn ▸ (sub_nonneg.mpr hle)) hb'
  refine ⟨n.toNat,by rw [Int.toNat_of_nonneg hn']; omega,?_⟩
  rw [Int.toNat_of_nonneg hn']
  apply mul_left_cancel₀ hb'.ne'
  linear_combination hr-hr'+(a:ℤ)*hn

theorem step_sandwich (hle : k ≤ q)
    (h : |(x:ℝ)+V*s| ≤ (p:ℝ)/(N:ℝ))
    (h' : |((x+(b:ℤ)*q:ℤ):ℝ)+V*s| ≤ (p:ℝ)/(N:ℝ)) :
    |((x+(b:ℤ)*k:ℤ):ℝ)+V*s| ≤ (p:ℝ)/(N:ℝ) := by
  rw [abs_le] at *
  push_cast at h' ⊢
  constructor
  · linarith only [h.1,mul_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b) (Nat.cast_nonneg k)]
  · linarith only [h'.2,mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ q by exact_mod_cast hle)
      (Nat.cast_nonneg b)]

theorem step_points (hp : 0<p) (hu : u.Coprime p) (he : (p:ℤ) ∣ (b:ℤ)*V-a*u)
    (hx : badPoint N p s u j x) (hy : badPoint N p s V j y)
    (hx' : badPoint N p s u k (x+(b:ℤ)*q)) (hy' : badPoint N p s V k (y+(a:ℤ)*q))
    (t : ℕ) (ht : t≤q) :
    badPoint N p s u (gridResidue u p (x+(b:ℤ)*t)) (x+(b:ℤ)*t) ∧
    badPoint N p s V (gridResidue u p (x+(b:ℤ)*t)) (y+(a:ℤ)*t) := by
  obtain ⟨l,hl⟩ := gridResidue_solution u p hu hp (x+(b:ℤ)*t)
  refine ⟨⟨gridResidue_lt _ _ hp _,⟨l,by omega⟩,step_sandwich ht hx.2.2 hx'.2.2⟩,
    gridResidue_lt _ _ hp _,?_,step_sandwich ht hy.2.2 hy'.2.2⟩
  obtain ⟨l₁,h₁⟩ := hx.2.1
  obtain ⟨l₂,h₂⟩ := hy.2.1
  obtain ⟨l₃,h₃⟩ := he
  apply cancel_integer hu
  refine ⟨V*l-V*l₁+u*l₂+t*l₃,?_⟩
  linear_combination V*hl-V*h₁+(u:ℤ)*h₂+(t:ℤ)*h₃

def inBranch (N p u a b : ℕ) (s : ℝ) (V r : ℤ) (j : ℕ) :=
  ∃ x y, badPoint N p s u j x ∧ badPoint N p s V j y ∧ (a:ℤ)*x-b*y=p*r

theorem branch_interval (hN : 20 ≤ N) (hp : 0<p) (hu : u.Coprime p) (hc : a.Coprime b) (hb : 0<b)
    (he : (p:ℤ) ∣ (b:ℤ)*V-a*u) {S : Finset ℕ} (hs : S.Nonempty)
    (hmem : ∀ j, j ∈ S ↔ inBranch N p u a b s V r j) :
    ∃ (m : ℤ) (q : ℕ), 10*q ≤ p ∧ S.card=q+1 ∧
      S=(range (q+1)).image (fun t : ℕ => gridResidue u p (m+(b:ℤ)*t)) := by
  let X := fun j => if h : j ∈ S then ((hmem j).mp h).choose else 0
  have hX (j) (hj : j ∈ S) : ∃ y, badPoint N p s u j (X j) ∧ badPoint N p s V j y ∧
      (a:ℤ)*X j-b*y=p*r := by
    simpa only [X,dite_eq_left hj] using ((hmem j).mp hj).choose_spec
  obtain ⟨j,hj,hmin⟩ := exists_min_image S X hs
  obtain ⟨k,hk,hmax⟩ := exists_max_image S X hs
  obtain ⟨y,hx,hy,hr⟩ := hX _ hj
  obtain ⟨y',hx',hy',hr'⟩ := hX _ hk
  obtain ⟨q,hq,hyq⟩ := branch_steps hc hb hr hr' (hmin k hk)
  rw [hq] at hx'
  rw [hyq] at hy'
  have hb' : (0:ℤ)<b := by omega
  have hbound : 10*q≤p := by
    have hd := bad_diameter hN hx' hx
    rw [add_sub_cancel_left,abs_of_nonneg (by positivity)] at hd
    have := mul_le_mul_of_nonneg_right (show (20:ℤ) ≤ N by omega) (show (0:ℤ) ≤ b*(q:ℤ) by positivity)
    have hle : (q:ℤ) ≤ b*(q:ℤ) := by
      simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ b by omega) (Int.natCast_nonneg q)
    omega
  let f := fun t : ℕ => gridResidue u p (X j+(b:ℤ)*t)
  have hstep (i : ℕ) (hi : i ∈ range (q+1)) :=
    step_points hp hu he hx hy hx' hy' i (Nat.le_of_lt_succ (mem_range.mp hi))
  have heq : S=(range (q+1)).image f := by
    ext i
    constructor
    · intro hi
      obtain ⟨z,hz,_,hri⟩ := hX _ hi
      obtain ⟨n,hn,_⟩ := branch_steps hc hb hr hri (hmin i hi)
      have hle : (n:ℤ) ≤ q := by
        apply le_of_mul_le_mul_left _ hb'
        have := hmax i hi
        omega
      exact mem_image.mpr ⟨n,mem_range.mpr (by omega),by unfold f; rw [← hn,bad_solution hu hz]⟩
    · intro hi
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      obtain ⟨htx,hty⟩ := hstep t ht
      exact (hmem _).mpr ⟨_,_,htx,hty,by linear_combination hr⟩
  have hinj : Set.InjOn f (range (q+1)) := by
    intro i hi l hl hil
    have h₁ : badPoint N p s u (f i) (X j+(b:ℤ)*i) := (hstep i hi).1
    rw [hil] at h₁
    have h₂ := bad_unique hN h₁ (hstep l hl).1
    have h₃ := mul_left_cancel₀ hb'.ne' (add_left_cancel h₂)
    omega
  exact ⟨X j,q,hbound,by rw [heq,card_image_of_injOn hinj,card_range],heq⟩

theorem labels_card {K : ℕ} {R : Finset ℤ} (hK : 2*(a+b) < K*N)
    (h : ∀ r ∈ R, ∀ r' ∈ R, (N:ℤ)*|r-r'| ≤ 2*((a:ℤ)+b)) :
    R.card ≤ K := by
  by_cases hr : R.Nonempty
  · let l := R.min' hr
    let t := R.max' hr
    have hs : R ⊆ Icc l t := fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
    have hl : l ∈ R := min'_mem _ hr
    have ht : t ∈ R := max'_mem _ hr
    have hc := card_le_card hs
    have he := Int.card_Icc_of_le l t (show l ≤ t+1 by have := (mem_Icc.mp (hs hl)).2; omega)
    have hd := h t ht l hl
    rw [abs_of_nonneg (sub_nonneg.mpr (mem_Icc.mp (hs ht)).1)] at hd
    have ht' : (t-l:ℤ) < K := by
      by_contra! hn
      have hu := mul_le_mul_of_nonneg_left hn (Int.natCast_nonneg N)
      have hv : 2*((a:ℤ)+b)<(K:ℤ)*N := by exact_mod_cast hK
      linarith
    omega
  · simp [not_nonempty_iff_eq_empty.mp hr]

end GB18.Multi.Scaled
