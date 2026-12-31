import PhaseReturn

noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Drift
set_option maxHeartbeats 2000000

/-- A vacant arc of length 41/400 in an eleven-term progression.
Coincident orbit points do not count as positive returns. -/
theorem eleven_gap {x : ℝ} (hx : Good x) :
    ∃ m : ℕ, m ≤ 10 ∧ ∀ i : ℕ, i ≤ 10 → ∀ n : ℤ,
      41/800 ≤ |((i:ℝ)-m)*x-n-41/800| := by
  let bad (j i : ℕ) := ∃ n : ℤ, 0 < ((i:ℝ)-j)*x-n ∧ ((i:ℝ)-j)*x-n < 41/400
  let T := (range 11).filter fun j => ∀ i : ℕ, i ≤ 10 → j < i → ¬bad j i
  have h10 : 10 ∈ T := mem_filter.mpr ⟨mem_range.mpr (by decide),fun i hi h => by omega⟩
  obtain ⟨m,hm,hmin⟩ := exists_min_image T id ⟨10,h10⟩
  obtain ⟨hm,ht⟩ := mem_filter.mp hm
  have hm' := mem_range.mp hm
  refine ⟨m,by omega,?_⟩
  intro i hi b
  by_contra! h
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  have hbad : bad m i := ⟨b,by linarith only [hl],by linarith only [hu]⟩
  have hle : i ≤ m := le_of_not_gt (fun h => ht i hi h hbad)
  have hlt : i < m := by
    apply lt_of_le_of_ne hle
    rintro rfl
    rw [sub_self,zero_mul] at hl hu
    have hb : (-1 : ℝ) < b := by linarith only [hu]
    have hb' : (b:ℝ) < 0 := by linarith only [hl]
    have : (-1:ℤ) < b := by exact_mod_cast hb
    have : b < 0 := by exact_mod_cast hb'
    omega
  have hpre : m-1 ∉ T := fun h => (show m-1 < m by omega).not_ge (hmin _ h)
  have hb : ¬ ∀ j : ℕ, j ≤ 10 → m-1 < j → ¬bad (m-1) j :=
    fun h => hpre (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
  push Not at hb
  obtain ⟨j,hj,hj',a,ha,ha'⟩ := hb
  refine rival_returns (h:=(j:ℤ)-(↑(m-1):ℤ)) (k:=(m:ℤ)-i) (a:=a) (b:=-b)
    hx (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
  · push_cast; exact ha
  · push_cast; exact ha'
  · push_cast; linarith only [hl]
  · push_cast; linarith only [hu]

#check eleven_gap
#print axioms eleven_gap

end GB18.Drift
