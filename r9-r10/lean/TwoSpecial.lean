import ProbeCombo
import AxisWindow

/-! At most two exceptional third indices for each fixed pair. -/
noncomputable section
namespace GB18.Band
open Finset GB18.Mesh GB18.Axis
open scoped Classical
set_option maxHeartbeats 850000

variable {p u v w : ℕ}

theorem small_coeff {a b : ℤ} (h : free2 p 400 u v)
    (ha : |a| < 20) (hb : |b| < 20) (hu : (p:ℤ) ∣ a*u+b*v+w)
    (hc : smallCombo p v w u) : a = 1 ∨ a = -1 := by
  obtain ⟨c,d,hc,hd,he⟩ := hc
  have he' : (p:ℤ) ∣ (1-d*a)*u+(c-d*b)*v := by
    convert dvd_sub he (dvd_mul_of_dvd_right hu d) using 1
    ring
  have hda : |d*a| ≤ 19*19 := by
    rw [abs_mul]
    exact mul_le_mul (by omega) (by omega) (abs_nonneg _) (by norm_num)
  have hdb : |d*b| ≤ 19*19 := by
    rw [abs_mul]
    exact mul_le_mul (by omega) (by omega) (abs_nonneg _) (by norm_num)
  rw [abs_le] at hda hdb
  rw [abs_lt] at hc
  have h' := (h _ _ (by rw [abs_lt]; omega) (by rw [abs_lt]; omega) he').1
  exact Int.eq_one_or_neg_one_of_mul_eq_one (v:=d) (by linarith)

def special (p u v w : ℕ) :=
  ∃ a b : ℤ, (a=1 ∨ a= -1) ∧ (b=1 ∨ b= -1) ∧ (p:ℤ) ∣ a*u+b*v+w

theorem triple_special (hp : 0 < p) (h : free2 p 400 u v) (hu : free2 p 400 u w)
    (hv : free2 p 400 v w) (s : ℝ)
    (ht : 84*p < 10000*(arc 20 p s u ∩ arc 20 p s v ∩ arc 20 p s w).card) :
    special p u v w := by
  obtain ⟨a,b,ha,hb,he⟩ := triple_combo hp h s ht
  have h₁ := triple_combo hp hv s (w:=u)
    (by simpa only [inter_assoc,inter_comm,inter_left_comm] using ht)
  have h₂ := triple_combo hp hu s (w:=v)
    (by simpa only [inter_assoc,inter_comm,inter_left_comm] using ht)
  have hvu : free2 p 400 v u := by
    intro x y hx hy hd
    exact (h y x hy hx (by rwa [add_comm])).symm
  exact ⟨a,b,small_coeff h ha hb he h₁,small_coeff hvu hb ha
    (by rwa [add_comm (b*(v:ℤ)) (a*u)]) h₂,he⟩

def sameSign (p u v w : ℕ) :=
  ∃ a : ℤ, (a=1 ∨ a= -1) ∧ (p:ℤ) ∣ a*(u+v:ℤ)+w

def oppositeSign (p u v w : ℕ) :=
  ∃ a : ℤ, (a=1 ∨ a= -1) ∧ (p:ℤ) ∣ a*(u-v:ℤ)+w

theorem split_special (h : special p u v w) :
    sameSign p u v w ∨ oppositeSign p u v w := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact Or.inl ⟨1,by omega,by simpa [mul_add] using he⟩
  · exact Or.inr ⟨1,by omega,by simpa [mul_sub,sub_eq_add_neg,add_comm,add_assoc,add_left_comm] using he⟩
  · exact Or.inr ⟨-1,by omega,by simpa [mul_sub,sub_eq_add_neg,add_comm,add_assoc,add_left_comm] using he⟩
  · exact Or.inl ⟨-1,by omega,by simpa [mul_add] using he⟩

variable {ι : Type} {S : Finset ι} {z : ι → ℕ}

def far (p : ℕ) (z : ι → ℕ) (S : Finset ι) :=
  ∀ i ∈ S, ∀ k ∈ S, i ≠ k → free2 p 400 (z i) (z k)

theorem at_most_one (h : far p z S) (t : ℤ) :
    (S.filter (fun i => ∃ a : ℤ, (a=1 ∨ a= -1) ∧ (p:ℤ) ∣ a*t+z i)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi k hk
  obtain ⟨hi,a,ha,he⟩ := mem_filter.mp hi
  obtain ⟨hk,b,hb,hf⟩ := mem_filter.mp hk
  by_contra hn
  have hh : (p:ℤ) ∣ b*z i+(-a)*z k := by
    convert dvd_sub (dvd_mul_of_dvd_right he b) (dvd_mul_of_dvd_right hf a) using 1
    ring
  have := (h i hi k hk hn b (-a) (by rw [abs_lt]; omega) (by rw [abs_lt]; omega) hh).1
  omega

theorem special_card (h : far p z S) (u v : ℕ) :
    (S.filter (fun i => special p u v (z i))).card ≤ 2 := by
  let X := S.filter fun i => sameSign p u v (z i)
  let Y := S.filter fun i => oppositeSign p u v (z i)
  have hx : X.card ≤ 1 := at_most_one h (u+v)
  have hy : Y.card ≤ 1 := at_most_one h (u-v)
  have he : S.filter (fun i => special p u v (z i)) ⊆ X ∪ Y := by
    intro i hi
    obtain ⟨hi,hh⟩ := mem_filter.mp hi
    rcases split_special hh with h'|h'
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h'⟩)
  exact (card_le_card he).trans ((card_union_le X Y).trans (by omega))

theorem pair_cap (hp : 0 < p) (h : free2 p 400 u v) (s : ℝ) :
    160000*(arc 20 p s u ∩ arc 20 p s v).card ≤ 1681*p := by
  have hh := window_upper (N:=20) (K:=40) (by decide) hp (by decide) (by decide) u v s s h
  unfold arc at *
  norm_num at hh ⊢
  exact_mod_cast hh

end GB18.Band

