import AxisOrder

/-! Each non-free pair occupying the lifted axis defines a primitive
slope in (0,1], after fixing the larger member as anchor. -/
namespace GB18.Multi
open Finset GB18.Mesh GB18.Blend GB18.Label PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000
variable {p : ℕ}


variable {u v A B M : ℕ} {x y g α β σ : ℤ}

theorem axis_signed (he : (p:ℤ) ∣ α*u+β*v) :
    ∃ σ : ℤ, |σ|=1 ∧ (p:ℤ) ∣ (β.natAbs:ℤ)*σ*v-α.natAbs*u := by
  simp only [Int.natCast_natAbs]
  rcases le_total 0 α with ha|ha <;> rcases le_total 0 β with hb|hb
  · refine ⟨-1,by norm_num,?_⟩
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    convert dvd_neg.mpr he using 1
    ring
  · refine ⟨1,by norm_num,?_⟩
    rw [abs_of_nonneg ha,abs_of_nonpos hb]
    convert dvd_neg.mpr he using 1
    ring
  · refine ⟨1,by norm_num,?_⟩
    rw [abs_of_nonpos ha,abs_of_nonneg hb]
    convert he using 1
    ring
  · refine ⟨-1,by norm_num,?_⟩
    rw [abs_of_nonpos ha,abs_of_nonpos hb]
    convert he using 1
    ring

theorem primitive_relation (hp : p.Prime) (hA : 0<A) (hle : A ≤ B) (hB : B<p)
    (hs : (p:ℤ) ∣ (B:ℤ)*σ*v-A*u) :
    ∃ a b : ℕ, 0<a ∧ a ≤ b ∧ b ≤ B ∧ a.Coprime b ∧ (p:ℤ) ∣ (b:ℤ)*σ*v-a*u := by
  let d := A.gcd B
  have hd : 0<d := Nat.gcd_pos_of_pos_left B hA
  have hdp : d.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun hh => by
    have := Nat.le_of_dvd hd hh
    have : d ≤ A := Nat.le_of_dvd hA (Nat.gcd_dvd_left A B)
    omega)).symm
  refine ⟨A/d,B/d,Nat.div_gcd_pos_of_pos_left B hA,Nat.div_le_div_right hle,
    Nat.div_le_self _ _,Nat.coprime_div_gcd_div_gcd hd,?_⟩
  apply cancel_integer hdp
  have ha : (d:ℤ)*(A/d:ℕ)=(A:ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
  have hb : (d:ℤ)*(B/d:ℕ)=(B:ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
  convert hs using 1
  linear_combination (σ*v)*hb - (u:ℤ)*ha

theorem primitive_slope (hp : p.Prime) (hp' : 160000 ≤ p)
    (hu : u.Coprime p) (hv : v.Coprime p) (hx : shortLift g p u x)
    (hy : shortLift g p v y) (hle : |y| ≤ |x|) (hM : M≤50)
    (hf : ¬ free2 p M u v) :
    ∃ (a b : ℕ) (σ : ℤ), 0<a ∧ a ≤ b ∧ b<M ∧ a.Coprime b ∧ |σ|=1 ∧
        (p:ℤ) ∣ (b:ℤ)*σ*v-a*u := by
  unfold free2 at hf
  push Not at hf
  obtain ⟨α,β,ha,hb,he,hn⟩ := hf
  have ha' : α ≠ 0 := by
    intro e
    rw [e,zero_mul,zero_add] at he
    have := unit_coeff (M:=M) (by omega) hv hb he
    tauto
  have ho := axis_pair_order hp hp' hu hx hy hle (α:=α) (β:=β) (by omega) (by omega) he
  obtain ⟨σ,hσ,hs⟩ := axis_signed he
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at ho
  rw [← Int.natCast_natAbs] at hb
  obtain ⟨a,b,ha₀,hab,hb₀,hc,hd⟩ :=
    primitive_relation hp (A:=α.natAbs) (B:=β.natAbs) (by omega) (by omega) (by omega) hs
  exact ⟨a,b,σ,ha₀,hab,by omega,hc,hσ,hd⟩

end GB18.Multi
