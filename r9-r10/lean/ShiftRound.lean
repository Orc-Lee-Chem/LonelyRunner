import ShiftOrbit

/-! A quantitative local lifting lemma on a two-dimensional box.
Subtract nearby integer combinations of two given grid vectors.
No primitivity, lattice basis, or invertibility is assumed. -/
noncomputable section
namespace GB18.Mesh
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

def gridApprox (U V ε : ℝ) : Prop :=
  ∀ x y : ℝ, ∃ h m n : ℤ, |h*U-m-x| ≤ ε ∧ |h*V-n-y| ≤ ε

theorem gridApprox_of_pair {p M u v : ℕ} (hp : 0<p) (hm : 2<M) (he : free2 p M u v) :
    gridApprox ((u:ℝ)/p) ((v:ℝ)/p) (1/(M:ℝ)) := by
  intro x y
  have h := centered_pair hp (by decide : 2 ≤ 2) hm (by decide : 2 ≤ 2) hm he x y
  have hn : 0 < (centered p M 2 u x ∩ centered p M 2 v y).card := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh] at h
    push_cast at h
    linarith only [h,show (0:ℝ)<p by positivity]
  obtain ⟨j,hj⟩ := card_pos.mp hn
  obtain ⟨_,m,hx⟩ := mem_filter.mp (mem_inter.mp hj).1
  obtain ⟨_,n,hy⟩ := mem_filter.mp (mem_inter.mp hj).2
  refine ⟨j,m,n,?_⟩
  push_cast at hx hy ⊢
  rw [show (j:ℝ)*(u/(p:ℝ))=u*j/(p:ℝ) by ring,
    show (j:ℝ)*(v/(p:ℝ))=v*j/(p:ℝ) by ring,
    show 1/(M:ℝ)=2/(2*M) by ring]
  exact ⟨hx,hy⟩

def liftedGrid (U V Z x y z : ℝ) : Prop :=
  ∃ h m n l : ℤ, x = h*U-m ∧ y = h*V-n ∧ z = h*Z-l

variable {U V Z R x y z : ℝ}

theorem liftedGrid.sub_three {X Y W x' y' z' : ℝ}
    (hc : liftedGrid U V Z x y z) (ha : liftedGrid U V Z X Y W)
    (hb : liftedGrid U V Z x' y' z') (k : ℕ) (q r : ℤ) :
    liftedGrid U V Z (k*x-q*X-r*x') (k*y-q*Y-r*y') (k*z-q*W-r*z') := by
  obtain ⟨t,m,n,l,rfl,rfl,rfl⟩ := hc
  obtain ⟨u,a,b,c,rfl,rfl,rfl⟩ := ha
  obtain ⟨v,i,j,d,rfl,rfl,rfl⟩ := hb
  exact ⟨k*t-q*u-r*v,k*m-q*a-r*i,k*n-q*b-r*j,k*l-q*c-r*d,
    by push_cast;ring,by push_cast;ring,by push_cast;ring⟩

theorem liftedGrid.tighten (hc : liftedGrid U V Z x y z) (hs : smallLift U V Z R)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : |z| ≤ 4/5) : |z| ≤ 1/10 := by
  obtain ⟨h,m,n,l,rfl,rfl,rfl⟩ := hc
  obtain ⟨k,hk⟩ := hs h m n hx hy
  have hd : |((k-l:ℤ):ℝ)| < 1 := by
    rw [Int.cast_sub,abs_lt]
    constructor <;> linarith only [(abs_le.mp hz).1,(abs_le.mp hz).2,
      (abs_le.mp hk).1,(abs_le.mp hk).2]
  have hh : |k-l| < 1 := by exact_mod_cast hd
  rw [abs_lt] at hh
  obtain rfl : k=l := by omega
  exact hk

def liftRound (α : ℝ) (k : ℕ) : ℤ := ⌊(k:ℝ)*α+1/2⌋

theorem liftRound_error (α : ℝ) (k : ℕ) : |(k:ℝ)*α-liftRound α k| ≤ 1/2 := by
  unfold liftRound
  rw [abs_le]
  constructor <;> linarith only [Int.floor_le ((k:ℝ)*α+1/2),Int.lt_floor_add_one ((k:ℝ)*α+1/2)]

theorem liftRound_diff {α : ℝ} (h : |α| ≤ 3) (k : ℕ) :
    |(liftRound α (k+1):ℝ) - liftRound α k| ≤ 3 := by
  have hd : |((liftRound α (k+1)-liftRound α k:ℤ):ℝ)| < 4 := by
    rw [Int.cast_sub,abs_lt]
    unfold liftRound
    have hx := Int.floor_le (((k+1:ℕ):ℝ)*α+1/2)
    have hx' := Int.lt_floor_add_one (((k+1:ℕ):ℝ)*α+1/2)
    push_cast at hx hx' ⊢
    constructor <;> linarith only [hx,hx',Int.floor_le ((k:ℝ)*α+1/2),
      Int.lt_floor_add_one ((k:ℝ)*α+1/2),(abs_le.mp h).1,(abs_le.mp h).2]
  have hh : |liftRound α (k+1)-liftRound α k| < 4 := by exact_mod_cast hd
  have he : |liftRound α (k+1)-liftRound α k| ≤ 3 := by omega
  exact_mod_cast he

theorem liftRound_box {α β a b c : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R)
    (hc : c = α*a+β*b) (k : ℕ) :
    |(k:ℝ)*c-liftRound α k*a-liftRound β k*b| ≤ R := by
  rw [hc,show (k:ℝ)*(α*a+β*b)-liftRound α k*a-liftRound β k*b =
    ((k:ℝ)*α-liftRound α k)*a+((k:ℝ)*β-liftRound β k)*b by ring]
  apply le_trans (abs_add_le ..)
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul (liftRound_error α k) ha (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (liftRound_error β k) hb (abs_nonneg _) (by norm_num)
  linarith only [h₁,h₂]

theorem liftRound_step {α β a b c : ℝ} (ha : |a| ≤ 1/10) (hb : |b| ≤ 1/10)
    (hc : |c| ≤ 1/10) (hα : |α| ≤ 3) (hβ : |β| ≤ 3) (k : ℕ)
    (ih : |(k:ℝ)*c-liftRound α k*a-liftRound β k*b| ≤ 1/10) :
    |((k+1:ℕ):ℝ)*c-liftRound α (k+1)*a-liftRound β (k+1)*b| ≤ 4/5 := by
  have h₁ := mul_le_mul (liftRound_diff hα k) ha (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (liftRound_diff hβ k) hb (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₁ h₂
  rw [abs_le] at h₁ h₂ hc ih ⊢
  rw [Nat.cast_add,Nat.cast_one]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hc.1,hc.2,ih.1,ih.2]

theorem liftRound_limit {α β a b c : ℝ} (ha : |a| ≤ 1/10) (hb : |b| ≤ 1/10)
    (h : ∀ k : ℕ, |(k:ℝ)*c-liftRound α k*a-liftRound β k*b| ≤ 1/10) :
    c = α*a+β*b := by
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨k,hk⟩ := exists_nat_gt ((1/5)/|c-(α*a+β*b)|)
  have ht := (div_lt_iff₀ hp).mp hk
  rw [← abs_of_nonneg (Nat.cast_nonneg k (α:=ℝ)),← abs_mul] at ht
  have hh := liftRound_box (α:=α) (β:=β) ha hb rfl k
  have hd := h k
  rw [abs_le] at hh hd
  rcases lt_abs.mp ht with he|he <;> linarith only [he,hh.1,hh.2,hd.1,hd.2]

theorem liftRound_linear {α β A B C D P Q : ℝ} (hs : smallLift U V Z R)
    (ha : liftedGrid U V Z A B P) (hb : liftedGrid U V Z C D Q)
    (hc : liftedGrid U V Z x y z)
    (hA : |A| ≤ R) (hB : |B| ≤ R) (hC : |C| ≤ R) (hD : |D| ≤ R)
    (hP : |P| ≤ 1/10) (hQ : |Q| ≤ 1/10) (hz : |z| ≤ 1/10)
    (hα : |α| ≤ 3) (hβ : |β| ≤ 3)
    (hx : x = α*A+β*C) (hy : y = α*B+β*D) : z = α*P + β*Q := by
  apply liftRound_limit hP hQ
  intro k
  induction k with
  | zero =>
    have h₀ (t : ℝ) : liftRound t 0 = 0 := by
      apply Int.floor_eq_iff.mpr
      norm_num
    simp [h₀]
  | succ k ih =>
    exact (hc.sub_three ha hb (k+1) (liftRound α (k+1)) (liftRound β (k+1))).tighten hs
      (liftRound_box hA hC hx _) (liftRound_box hB hD hy _)
      (liftRound_step hP hQ hz hα hβ k ih)

end GB18.Mesh
