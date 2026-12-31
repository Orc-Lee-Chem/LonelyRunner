import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GB18.ChenR10
set_option maxHeartbeats 1200000

def near (a z : ℤ) : Prop := ∃ k : ℤ, -a < 19 * (z - k * a) ∧ 19 * (z - k * a) < a

theorem prime_nineteen : Prime (19 : ℤ) := by
  apply Int.prime_iff_natAbs_prime.mpr
  change Nat.Prime 19
  decide

theorem near_zero {a z : ℤ} (ha : 0 < a) (hz : a ∣ z) : near a z := by
  obtain ⟨k,rfl⟩ := hz
  refine ⟨k, ?_, ?_⟩ <;> nlinarith

theorem near_scale {g a z : ℤ} (hg : 0 < g) : near (g*a) (g*z) ↔ near a z := by
  constructor
  · rintro ⟨k,l,u⟩
    refine ⟨k, ?_, ?_⟩
    · apply lt_of_mul_lt_mul_left _ hg.le
      convert l using 1 <;> ring
    · apply lt_of_mul_lt_mul_left _ hg.le
      convert u using 1; ring
  · rintro ⟨k,l,u⟩
    refine ⟨k, ?_, ?_⟩
    · convert mul_lt_mul_of_pos_left l hg using 1 <;> ring
    · convert mul_lt_mul_of_pos_left u hg using 1; ring

theorem stretch {a z k : ℤ} (ha : 0 < a)
    (hl : -a < 19 * (z-k*a)) (hu : 19 * (z-k*a) < a) (s : ℕ)
    (hp : ∀ j : ℕ, j ≤ s → near a (z*j)) :
    -a < 19 * (z-k*a) * s ∧ 19 * (z-k*a) * s < a := by
  induction s with
  | zero => simp [ha]
  | succ s ih =>
    obtain ⟨l,u⟩ := ih (fun j hj => hp j (by omega))
    obtain ⟨w,wl,wu⟩ := hp (s+1) le_rfl
    push_cast at wl wu ⊢
    have lo : -2*a < 19 * (z-k*a) * (s+1:ℤ) := by nlinarith
    have up : 19 * (z-k*a) * (s+1:ℤ) < 2*a := by nlinarith
    have he : w = k * (s+1:ℤ) := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h|h
      · have ht := mul_le_mul_of_nonneg_right (show w+1 ≤ k*(s+1:ℤ) by omega) ha.le
        nlinarith
      · have ht := mul_le_mul_of_nonneg_right (show k*(s+1:ℤ)+1 ≤ w by omega) ha.le
        nlinarith
    rw [he] at wl wu
    constructor <;> nlinarith

theorem all_near {a z : ℤ} (ha : 0 < a) (h : ∀ j : ℕ, near a (z*j)) : a ∣ z := by
  obtain ⟨k,l,u⟩ := (show near a z by simpa using h 1)
  obtain ⟨lo,hi⟩ := stretch ha l u a.toNat (fun j _ => h j)
  rw [Int.toNat_of_nonneg ha.le] at lo hi
  refine ⟨k,?_⟩
  by_contra hn
  rcases lt_or_gt_of_ne hn with ht|ht
  · have hm := mul_le_mul_of_nonneg_right (show z+1 ≤ a*k by omega) ha.le
    nlinarith
  · have hm := mul_le_mul_of_nonneg_right (show a*k+1 ≤ z by omega) ha.le
    nlinarith

theorem unit_transfer {a b v x y : ℤ} (hv : 0<v) (hvb : v<b) (hba : b<a)
    (ha : 19<a) (bez : a*x+b*y=1) (h : ∀ t : ℤ, near a (b*t) → near a (v*t)) :
    v+b=a := by
  have hfirst : near a (v*y) := by
    apply h
    refine ⟨-x, ?_, ?_⟩ <;> nlinarith
  obtain ⟨k,l,u⟩ := hfirst
  let s : ℕ := (a.toNat-1)/19
  have hs : 19*(s:ℤ)<a ∧ a≤38*(s:ℤ) := by unfold s; omega
  have hp : ∀ j : ℕ, j≤s → near a (v*y*j) := by
    intro j hj
    rw [mul_assoc]
    apply h
    have be := congrArg (fun t : ℤ => t*(j:ℤ)) bez
    have jt : 19*(j:ℤ)<a := by omega
    refine ⟨-x*j, ?_, ?_⟩ <;> nlinarith
  obtain ⟨lo,hi⟩ := stretch (by omega) l u s hp
  let r := v*y-k*a
  have hrl : -1≤r := by
    by_contra! hr
    have ht := mul_le_mul_of_nonneg_right (show r≤ -2 by omega) (Int.natCast_nonneg s)
    dsimp [r] at ht
    nlinarith
  have hru : r≤1 := by
    by_contra! hr
    have ht := mul_le_mul_of_nonneg_right (show 2≤r by omega) (Int.natCast_nonneg s)
    dsimp [r] at ht
    nlinarith
  let q := v*x+b*k
  have he : v=b*r+a*q := by
    unfold r q
    nlinarith [congrArg (fun t : ℤ => v*t) bez]
  have hrb : -b≤b*r ∧ b*r≤b := by
    constructor <;> nlinarith
  have hq : 0≤q ∧ q≤1 := by
    constructor
    · by_contra! hn
      have ht := mul_le_mul_of_nonneg_left (show q≤ -1 by omega) (show 0≤a by omega)
      nlinarith
    · by_contra! hn
      have ht := mul_le_mul_of_nonneg_left (show 2≤q by omega) (show 0≤a by omega)
      nlinarith
  rcases (show q=0 ∨ q=1 by omega) with h|h <;>
    rcases (show r= -1 ∨ r=0 ∨ r=1 by omega) with h'|h'|h' <;> rw [h,h'] at he <;> nlinarith

theorem transfer {a b v : ℤ} (hv : 0<v) (hvb : v<b) (hba : b<a)
    (hv' : 19 ∣ v) (ha' : ¬19 ∣ a)
    (h : ∀ t : ℤ, near a (b*t) → near a (v*t)) : v+b=a := by
  let g : ℤ := Int.gcd a b
  have hg : 0<g := by
    unfold g
    exact_mod_cast Int.gcd_pos_of_ne_zero_left b (show a ≠ 0 by omega)
  have bez : g=a*Int.gcdA a b+b*Int.gcdB a b := Int.gcd_eq_gcd_ab a b
  obtain ⟨A,hA⟩ := (show g ∣ a from Int.gcd_dvd_left a b)
  obtain ⟨B,hB⟩ := (show g ∣ b from Int.gcd_dvd_right a b)
  have hp : 0<A := by by_contra! hn; nlinarith
  have hgv : g ∣ v := by
    apply all_near hg
    intro j
    have hh := h (A*j) (near_zero (by omega) ⟨B*j,by rw [hA,hB]; ring⟩)
    rw [hA, mul_comm g A, show v * (A * (j:ℤ)) = A * (v*j) by ring] at hh
    exact (near_scale hp).mp hh
  obtain ⟨V,hV⟩ := hgv
  have hvp : 0<V := by by_contra! hn; nlinarith
  have hVB : V<B := by by_contra! hn; nlinarith
  have hBA : B<A := by by_contra! hn; nlinarith
  have hV' : 19 ∣ V := by
    rw [hV] at hv'
    exact (prime_nineteen.dvd_or_dvd hv').resolve_left (fun hd => ha' (dvd_trans hd ⟨A,hA⟩))
  have hAp : 19<A := by obtain ⟨j,hj⟩ := hV'; omega
  have hbz : A*Int.gcdA a b+B*Int.gcdB a b=1 := by
    apply mul_left_cancel₀ hg.ne'
    calc
      _ = g * A * Int.gcdA a b + g * B * Int.gcdB a b := by ring
      _ = g*1 := by rw [← hA,← hB,mul_one]; exact bez.symm
  have htrans : ∀ t : ℤ, near A (B*t) → near A (V*t) := by
    intro t ht
    simp only [hA,hB,hV,mul_assoc] at h
    exact (near_scale hg).mp (h t ((near_scale hg).mpr ht))
  have hf := unit_transfer hvp hVB hBA hAp hbz htrans
  rw [hA,hB,hV,← mul_add,hf]

end GB18.ChenR10
