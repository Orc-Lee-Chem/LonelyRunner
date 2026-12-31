import TenPulse

/-! Integer sums over translated orbits, with exact rotation and
cancellation identities. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {n L a b c g : ℕ} {ε : ℝ} {f g₀ : ℝ → ℤ}

def Periodic (f : ℝ → ℤ) : Prop := ∀ x : ℝ, ∀ k : ℤ, f (x+k) = f x

def orbitSum (L : ℕ) (f : ℝ → ℤ) (x : ℝ) : ℤ :=
  ∑ j∈range L, f (x+j/(L:ℝ))

def tone (a : ℕ) (ε x : ℝ) : ℤ := sign (a*x+ε)

theorem tone_period (a : ℕ) (ε : ℝ) : Periodic (tone a ε) := by
  intro x k
  unfold tone
  rw [show (a:ℝ)*(x+k)+ε=a*x+ε+(((a:ℤ)*k:ℤ):ℝ) by push_cast; ring,sign_int]

theorem rotate (hL : 0<L) (hn : 0<n) (hd : n ∣ L) (h : Periodic f) (x : ℝ) (k : ℕ) :
    orbitSum L f (x+k/(n:ℝ)) = orbitSum L f x := by
  let q := k*(L/n)
  let p (j : ℕ) := (j+q)%L
  have hi : Set.InjOn p (range L) := by
    intro i hi j hj he
    have hh : Nat.ModEq L (i+q) (j+q) := he
    exact (Nat.ModEq.add_right_cancel' q hh).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have hp : (range L).image p=range L := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.mod_lt _ hL)
    · rw [card_image_iff.mpr hi]
  have hL' : (0:ℝ)<L := by exact_mod_cast hL
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hq : (q:ℝ)*n=(k:ℝ)*L := by
    exact_mod_cast (show q*n=k*L by unfold q; rw [mul_assoc,Nat.div_mul_cancel hd])
  have hq' : (k:ℝ)/n=(q:ℝ)/L := (div_eq_div_iff hn'.ne' hL'.ne').mpr hq.symm
  unfold orbitSum
  conv_rhs => rw [← hp,sum_image hi]
  apply sum_congr rfl
  intro j _
  let m := (j+q)/L
  have he : (p j:ℝ)+L*m=(j:ℝ)+q := by exact_mod_cast Nat.mod_add_div (j+q) L
  have hh : x+k/(n:ℝ)+j/(L:ℝ) = x+p j/(L:ℝ)+((m:ℤ):ℝ) := by
    rw [hq',Int.cast_natCast]
    field_simp
    linarith only [he]
  rw [hh,h]

theorem cancel_shift (hL : 0<L) (hn : 0<n) (hd : n ∣ L) (h : Periodic f)
    (ha : ∀ y : ℝ, f (y+1/(n:ℝ))= -f y) (x : ℝ) : orbitSum L f x=0 := by
  have hh := rotate hL hn hd h x 1
  rw [Nat.cast_one] at hh
  have he : orbitSum L f (x+1/(n:ℝ)) = -orbitSum L f x := by
    unfold orbitSum
    rw [← sum_neg_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    rw [add_right_comm,ha]
  omega

theorem tone_shift (hg : 0<g) (m : ℕ) (ε x : ℝ) :
    tone (g*m) ε (x+1/((2*g:ℕ):ℝ)) =
      if m%2=0 then tone (g*m) ε x else -tone (g*m) ε x := by
  have hg' : (0:ℝ)<g := by exact_mod_cast hg
  have he : ((g*m:ℕ):ℝ)*(x+1/((2*g:ℕ):ℝ))+ε =
      ((g*m:ℕ):ℝ)*x+ε+(m:ℝ)/2 := by
    push_cast
    field_simp
    ring
  unfold tone
  rw [he,sign_odd_shift]

theorem tone_cancel (hL : 0<L) (ha : 0<a) (hd : 2*a ∣ L) (ε x : ℝ) :
    orbitSum L (tone a ε) x=0 := by
  apply cancel_shift hL (by omega : 0<2*a) hd (tone_period a ε) _ x
  intro y
  simpa using tone_shift ha 1 ε y

theorem triple_cancel (hL : 0<L) (hg : 0<g) (hd : 2*g ∣ L)
    (hpar : (a+b+c)%2=1) (ε x : ℝ) :
    orbitSum L (fun y => tone (g*a) ε y*tone (g*b) ε y*tone (g*c) ε y) x=0 := by
  apply cancel_shift hL (by omega : 0<2*g) hd _ _ x
  · intro y k
    simp only [tone_period _ _ y k]
  · intro y
    rw [tone_shift hg,tone_shift hg,tone_shift hg]
    split_ifs <;> first | ring1 | omega

#check Periodic
#print axioms Periodic
#check orbitSum
#print axioms orbitSum
#check tone
#print axioms tone
#check tone_period
#print axioms tone_period
#check rotate
#print axioms rotate
#check cancel_shift
#print axioms cancel_shift
#check tone_shift
#print axioms tone_shift
#check tone_cancel
#print axioms tone_cancel
#check triple_cancel
#print axioms triple_cancel

end GB18.Ten
