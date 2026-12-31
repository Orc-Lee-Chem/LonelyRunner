import TenCover

/-! Compress a passage along a short arc into one labelled step.  Its
height can cross an integer level only at a fixed contact, b=19. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {A : Finset ℤ} {b : ℕ} {s : ℝ} {D a c n : ℤ}

def offset (b : ℕ) (z : ℤ) (i : ℕ) : ℤ := 10*b*z+b*i

def score (b : ℕ) (D : ℤ) (s : ℝ) (a z : ℤ) (i : ℕ) : ℝ :=
  balance b D s a-offset b z i

def Next (b : ℕ) (D : ℤ) (s : ℝ) (a c n : ℤ) : Prop :=
  0 < c*s-a*s-n ∧
    (score b D s c n 1 < balance b D s a ∨
      ∃ k : ℤ, balance b D s a < 10*(k:ℝ) ∧
        (10*(k:ℝ) < balance b D s a + 1 ∨
          (10*(k:ℝ) = balance b D s a + 1 ∧ b=19 ∧ (b:ℤ)*a=D)) ∧
        (score b D s c n 1 < 10*(k:ℝ) ∨
          (score b D s c n 1 = 10*(k:ℝ) ∧ b=19)))

theorem next_exists (hb : 2 ≤ b) (hb' : b ≤ 38) (hc : Covered A b D s)
    (hl : Clear A b D s) (ha : a∈A) :
    ∃ u : ℤ × ℤ, u.1∈A ∧ Next b D s a u.1 u.2 := by
  have hbp : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  rcases hc (a*s+1/20) with ⟨c,hc',n,h₁,h₂⟩|⟨m,h₁,h₂⟩
  · have h₃ := hl.direct a ha c hc' n (by linarith only [h₂])
    refine ⟨(c,n),hc',by linarith only [h₁],Or.inl ?_⟩
    have h₄ := mul_lt_mul_of_pos_left h₃ hbp
    unfold score offset balance
    push_cast
    linarith only [h₄]
  obtain ⟨c,hc',n,h₃,h₄⟩ := after_short hb hb' hc m
  have h₅ := hl.enter a ha m (by unfold balance; linarith only [h₂])
  have h₆ := hl.leave c hc' ((b:ℤ)*n-m) (by push_cast; exact h₄)
  push_cast at h₆
  have hn : 0 < c*s-a*s-n := by
    apply (mul_lt_mul_iff_right₀ hbp).mp
    unfold balance at h₃
    linarith only [h₁,h₃]
  refine ⟨(c,n),hc',hn,Or.inr ⟨-m,?_,?_,?_⟩⟩
  · push_cast
    unfold balance
    linarith only [h₁]
  · push_cast
    rcases h₅ with h|⟨h,hb₀,he⟩
    · exact Or.inl (by linarith only [h])
    · exact Or.inr ⟨by linarith only [h],hb₀,he⟩
  · unfold score offset
    push_cast
    rcases h₆ with h|⟨h,hb₀,_⟩
    · exact Or.inl (by linarith only [h])
    · exact Or.inr ⟨by linarith only [h],hb₀⟩

def cost (b : ℕ) (D a : ℤ) : ℤ :=
  if b=19 ∧ (b:ℤ)*a=D then 1 else 0

theorem next_bound (h : Next b D s a c n) (z : ℤ) (i : ℕ) :
    let U := score b D s a z i
    let V := score b D s c (z+n) (i+1)
    ⌈V⌉ ≤ ⌈U⌉ + cost b D a ∧ (b≠19 → V < ⌈U⌉ ∧
      (U ≤ V → (10:ℤ) ∣ ⌈U⌉+(b:ℤ)*i)) := by
  intro U V
  have hcost : 0≤cost b D a := by unfold cost; split <;> omega
  have hU : U ≤ (⌈U⌉:ℝ) := Int.le_ceil _
  have hV : V=score b D s c n 1 - (offset b z i:ℝ) := by
    unfold V score offset
    push_cast
    ring
  rcases h.2 with h|⟨k,h₁,h₂,h₃⟩
  · have hvu : V < U := by unfold U score; rw [hV]; exact sub_lt_sub_right h _
    have hv := hvu.trans_le hU
    exact ⟨(Int.ceil_le.mpr hv.le).trans (by omega),fun _ => ⟨hv,fun he => (hvu.not_ge he).elim⟩⟩
  let K : ℤ := 10*k-offset b z i
  have hK : (K:ℝ)=10*(k:ℝ)-offset b z i := by unfold K; push_cast <;> ring
  have hbase : U < K := by
    rw [hK]
    exact sub_lt_sub_right h₁ _
  have hto : V ≤ K := by
    rw [hV,hK]
    exact sub_le_sub_right (h₃.elim (fun hh => hh.le) (fun hh => hh.1.le)) _
  have hlt : (K:ℝ) < (⌈U⌉:ℝ)+1+cost b D a := by
    rw [hK]
    change balance b D s a-(offset b z i:ℝ) ≤ (⌈U⌉:ℝ) at hU
    rcases h₂ with h|⟨h,hb',ha⟩
    · have hh : (0:ℝ) ≤ cost b D a := by exact_mod_cast hcost
      linarith only [h,hU,hh]
    · rw [show cost b D a=1 from ite_eq_left ⟨hb',ha⟩]
      push_cast
      linarith only [h,hU]
  have hlt' : K < ⌈U⌉ + 1 + cost b D a := by exact_mod_cast hlt
  refine ⟨(Int.ceil_le.mpr hto).trans (by omega),?_⟩
  intro hb₁
  have he : cost b D a=0 := ite_eq_right (fun h => hb₁ h.1)
  have hk : K=⌈U⌉ := by have := Int.ceil_le.mpr hbase.le; omega
  have hstrict : V < K := by
    rw [hV,hK]
    exact sub_lt_sub_right (h₃.resolve_right (fun hh => hb₁ hh.2)) _
  refine ⟨by rw [← hk]; exact hstrict,?_⟩
  intro _
  rw [← hk]
  refine ⟨k-(b:ℤ)*z,?_⟩
  unfold K offset
  ring

#check offset
#print axioms offset
#check score
#print axioms score
#check Next
#print axioms Next
#check next_exists
#print axioms next_exists
#check cost
#print axioms cost
#check next_bound
#print axioms next_bound

end GB18.Ten
