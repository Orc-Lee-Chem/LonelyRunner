import PairRows

namespace GB18.Modular
open Finset Module GB18.Mesh GB18.Multi GB18.Label GB18.Blend
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000

variable {p : ℕ} [Fact p.Prime] {r : V p} {j k : J} {u v : ℕ}
  {P : Submodule (ZMod p) (V p)}

theorem outside_zero (hs : pairSpace r ≤ P) (hj : axis p j ∈ P) (hk : axis p k ∉ P)
    {a b : ℤ} (ha : |a| < 400) (hb : |b| < 400)
    (he : (a:ZMod p) * r j + (b:ZMod p) * r k = 0) : (b:ZMod p) = 0 := by
  have hne : j ≠ k := by rintro rfl; contradiction
  have hr := hs (pair_mem hne ha hb he)
  have hm := P.sub_mem hr (P.smul_mem (a:ZMod p) hj)
  rw [add_sub_cancel_left] at hm
  by_contra h
  exact hk ((P.smul_mem_iff h).mp hm)

theorem outside_large (hp : p.Prime)
    (hs : pairSpace r ≤ P) (hj : axis p j ∈ P) (hk : axis p k ∉ P)
    (hu : ¬p ∣ u) (hr : r j = (u : ZMod p)) (ht : r k = (v : ZMod p)) :
    400 ≤ p := by
  by_contra! h
  let a : ℤ := ↑(v % p)
  let b : ℤ := -(↑(u % p):ℤ)
  have hac : (a:ZMod p) = v := by simp [a]
  have hbc : (b:ZMod p) = -(u:ZMod p) := by simp [b]
  have ha : |a| < 400 := by
    unfold a
    rw [abs_of_nonneg (Int.natCast_nonneg (v%p))]
    exact_mod_cast (Nat.mod_lt v hp.pos).trans h
  have hb : |b| < 400 := by
    unfold b
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (Nat.mod_lt u hp.pos).trans h
  have hz := outside_zero hs hj hk ha hb (by rw [hac,hbc,hr,ht]; ring)
  rw [hbc,neg_eq_zero] at hz
  exact hu ((ZMod.natCast_eq_zero_iff u p).mp hz)

theorem outside_free (hp : p.Prime)
    (hs : pairSpace r ≤ P) (hj : axis p j ∈ P) (hk : axis p k ∉ P)
    (hu : ¬p ∣ u) (hr : r j = (u : ZMod p)) (ht : r k = (v : ZMod p)) :
    free2 p 400 u v := by
  have hp' := outside_large hp hs hj hk hu hr ht
  intro a b ha hb he
  have hz : ((a*(u:ℤ)+b*(v:ℤ) : ℤ):ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he
  push_cast at hz
  rw [← hr, ← ht] at hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (outside_zero hs hj hk ha hb hz)
  have hzero : b = 0 := Int.eq_zero_of_abs_lt_dvd hd (hb.trans_le (by exact_mod_cast hp'))
  rw [hzero,zero_mul,add_zero] at he
  exact ⟨unit_coeff hp' (hp.coprime_iff_not_dvd.mpr hu).symm ha he,hzero⟩

#check outside_zero
#print axioms outside_zero
#check outside_large
#print axioms outside_large
#check outside_free
#print axioms outside_free
end
end GB18.Modular
