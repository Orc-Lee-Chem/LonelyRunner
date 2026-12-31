import ShiftMesh

/-! Two vertical open rectangles inside a triangular piece.
Coordinates are real phases in turns.  Widths of the mesh are in units of 1/400. -/
noncomputable section
namespace GB18.Triangle
open Finset GB18.Mesh
open scoped Classical
set_option maxHeartbeats 1000000

def ph (p u : ℕ) (s : ℝ) (j : ℕ) : ℝ := u*((j+s)/p)

def between (e : ℤ) (x l h : ℝ) : Prop :=
  ∃ k : ℤ, l < (e:ℝ)*x-k ∧ (e:ℝ)*x-k < h

def box (p u z : ℕ) (s : ℝ) (a c : ℤ) (l t H : ℝ) : Finset ℕ :=
  (range p).filter (fun j =>
    between a (ph p u s j) l (l+3/200) ∧ between c (ph p z s j) t (t+H/400))

theorem sign_cases {e : ℤ} (h : |e|=1) : e=1 ∨ e= -1 := by
  rcases le_total 0 e with he|he
  · exact Or.inl ((abs_of_nonneg he).symm.trans h)
  · rw [abs_of_nonpos he] at h
    omega

theorem from_center {p u k j : ℕ} {e : ℤ} {s l : ℝ} (he : |e|=1)
    (h : j ∈ centerOpen p 400 k u
      ((e:ℝ)*(l+(k:ℝ)/800)-(u:ℝ)*s/p)) :
    between e (ph p u s j) l (l+(k:ℝ)/400) := by
  obtain ⟨_,n,hn⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hn
  have hx : ph p u s j = (u:ℝ)*j/p+u*s/p := by unfold ph; ring
  rcases sign_cases he with rfl|rfl
  · refine ⟨n,?_⟩
    norm_num at h₁ h₂ ⊢
    constructor <;> linarith
  · refine ⟨-n,?_⟩
    norm_num at h₁ h₂ ⊢
    constructor <;> linarith

theorem box_lower {p u z : ℕ} {a c : ℤ} (hp : 0 < p)
    (hu : free2 p 400 u z) (ha : |a|=1) (hc : |c|=1)
    (s l t H : ℝ) (hH : H ≤ 40) :
    (5*(H-2)-1)*p ≤ 160000*((box p u z s a c l t H).card:ℝ) := by
  by_cases h : H < 2
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by positivity)
  let L := ⌊H⌋₊
  have h1 : (L:ℝ) ≤ H := Nat.floor_le (by linarith)
  have h2 : H < (L:ℝ)+1 := Nat.lt_floor_add_one H
  have h3 : 2 ≤ L := by exact_mod_cast (show (2:ℝ) ≤ L by
    by_contra! hh
    have hh' : L < 2 := by exact_mod_cast hh
    have ht : (L:ℝ) ≤ 1 := by exact_mod_cast (show L ≤ 1 by omega)
    linarith)
  have h4 : L < 400 := by exact_mod_cast (show (L:ℝ)<400 by linarith)
  let x := (a:ℝ)*(l+(6:ℕ)/800)-(u:ℝ)*s/p
  let y := (c:ℝ)*(t+(L:ℝ)/800)-(z:ℝ)*s/p
  have hr := open_pair (K:=6) hp (by decide) (by decide) h3 h4 hu x y
  have hsub : centerOpen p 400 6 u x ∩ centerOpen p 400 L z y ⊆ box p u z s a c l t H := by
    intro j hj
    obtain ⟨hju,hjz⟩ := mem_inter.mp hj
    obtain ⟨n,hn,hn'⟩ := from_center (s:=s) (l:=l) ha hju
    obtain ⟨k,hk,hk'⟩ := from_center (s:=s) (l:=t) hc hjz
    exact mem_filter.mpr ⟨(mem_filter.mp hju).1,⟨n,hn,by push_cast at hn'; linarith⟩,
      ⟨k,hk,by linarith⟩⟩
  have hcard := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub)
  push_cast at hr
  have hv : 0 ≤ 1/(L:ℝ) := by positivity
  have he : 5*(H-2)-1 ≤ (6-1)*((L:ℝ)-1)-(1-1/(6:ℝ))*(1-1/(L:ℝ)) := by
    linarith only [h2,hv]
  linarith only [hr, hcard,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg p : (0:ℝ) ≤ p)]

#check sign_cases
#print axioms sign_cases
#check from_center
#print axioms from_center
#check box_lower
#print axioms box_lower
end GB18.Triangle
