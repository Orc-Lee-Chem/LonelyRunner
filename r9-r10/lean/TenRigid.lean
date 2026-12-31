import TenDummy
import TenAverage

/-! For b=3,7 the relative tenfold positions force the unscaled
relative positions. -/
noncomputable section
open scoped Classical BigOperators
open PrimeBlockTools R9Corank Finset
namespace GB18.Ten
set_option maxHeartbeats 2000000


variable {A : Finset ℤ} {b : ℕ} {D a : ℤ} {s t : ℝ}

theorem relative_rigid (T : Tour A b D s) (U : Tour A b D t)
    (hc : A.card≤10) (hb : b=3 ∨ b=7) (ha : a∈A)
    (hh : ∀ d∈A, ∃ n : ℤ, 10*((d:ℝ)-a)*(s-t)=n) :
    ∀ d∈A, ∃ n : ℤ, ((d:ℝ)-a)*(s-t)=n := by
  obtain ⟨hN,_,hw⟩ := one_turn T hc (by omega)
  rw [hN] at hw
  obtain ⟨c,_,h₁⟩ := split_step T hc hb
  obtain ⟨d,_,h₂⟩ := split_step U hc hb
  obtain ⟨r,r',hr,hu,hr',hu',n,hn⟩ := match_extras (((c:ℝ)-a)*s) (((d:ℝ)-a)*t)
  have hf := pack_added (a:=a) hw h₁ hr hu
  have hg := pack_added (a:=a) hw h₂ hr' hu'
  have hten (i : ℕ) (hi : i∈range 11) : ∃ z : ℤ,
      10*(added T.w a c s r i - added T.w a d t r' i)=z := by
    by_cases hi' : i=10
    · simp only [added,ite_eq_left hi']
      exact ⟨n,hn⟩
    have hm : T.w i∈A := T.mem i
    obtain ⟨z,hz⟩ := hh _ hm
    simp only [added,ite_eq_right hi']
    exact ⟨z,by linarith only [hz]⟩
  obtain ⟨i,hi,hi'⟩ := mem_image.mp (hw.symm ▸ ha : a∈(range 10).image T.w)
  have hmi := mem_range.mp hi
  have hrig := Orbit.packed_rigid (mem_range.mpr (show i<11 by omega))
    (by rw [card_range]) hf hg hten
  intro e he
  obtain ⟨j,hj,hj'⟩ := mem_image.mp (hw.symm ▸ he : e∈(range 10).image T.w)
  have hmj := mem_range.mp hj
  obtain ⟨z,hz⟩ := hrig j (mem_range.mpr (by omega))
  simp only [added,ite_eq_right hmi.ne,ite_eq_right hmj.ne,hi',hj'] at hz
  exact ⟨z,by linarith only [hz]⟩

theorem label_unique {j k g : ℕ} (hg : 0<g)
    (he : A.gcd (fun d => (d-a).natAbs)=g) (hj : j<5) (hk : k≤j)
    (T : Tour A b D (s+j/(5*(g:ℝ)))) (U : Tour A b D (s+k/(5*(g:ℝ))))
    (hc : A.card≤10) (hb : b=3 ∨ b=7) (ha : a∈A) :
    k=j := by
  have hg' : (0:ℝ)<g := by exact_mod_cast hg
  have hrel (d : ℤ) (hd : d∈A) : ∃ n : ℤ,
      10*((d:ℝ)-a)*(s+j/(5*(g:ℝ))-(s+k/(5*(g:ℝ))))=n := by
    have h₁ : g ∣ (d-a).natAbs := he ▸ Finset.gcd_dvd (f:=fun e => (e-a).natAbs) hd
    have h₂ := Int.natCast_dvd_natCast.mpr h₁
    rw [Int.natCast_natAbs,dvd_abs] at h₂
    obtain ⟨m,hm⟩ := h₂
    have h₃ : (d:ℝ)-a=(g:ℝ)*m := by exact_mod_cast hm
    refine ⟨2*m*((j:ℤ)-k),?_⟩
    rw [h₃]
    push_cast
    field_simp
    ring
  have hforce := relative_rigid T U hc hb ha hrel
  have hdvd (d : ℤ) (hd : d∈A) : 5*g ∣ (d-a).natAbs*(j-k) := by
    obtain ⟨n,hn⟩ := hforce _ hd
    have h₁ : ((d:ℝ)-a)*((j-k:ℕ):ℝ)=(5*(g:ℝ))*n := by
      rw [Nat.cast_sub hk]
      field_simp at hn
      linarith only [hn]
    have h₂ : (d-a)*((j-k:ℕ):ℤ)=((5*g:ℕ):ℤ)*n := by exact_mod_cast h₁
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul (d-a).natAbs (j-k),Int.natCast_natAbs]
    have h₃ : ((5*g:ℕ):ℤ) ∣ (d-a)*((j-k:ℕ):ℤ) := ⟨n,h₂⟩
    rcases le_total 0 (d-a) with h|h
    · rwa [abs_of_nonneg h]
    rw [abs_of_nonpos h,neg_mul]
    exact dvd_neg.mpr h₃
  have hdiv := Finset.dvd_gcd hdvd
  rw [Finset.gcd_mul_right,he,mul_comm 5 g] at hdiv
  have hh := Nat.dvd_of_mul_dvd_mul_left hg hdiv
  have hh' : 5 ∣ j-k := by simpa using hh
  have := Nat.eq_zero_of_dvd_of_lt hh' (by omega)
  omega

theorem exclude_odd (h : Dense A b D) (hc : A.card≤10) (hb : b=3 ∨ b=7) : False := by
  have he := dense_card h hc (by omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
  obtain ⟨c,hm,hne⟩ := exists_mem_ne (show 1<A.card by omega) a
  let g := A.gcd (fun d => (d-a).natAbs)
  have hg : 0<g := by
    by_contra! h
    have h₀ := Finset.gcd_eq_zero_iff.mp
      (show A.gcd (fun d => (d-a).natAbs)=0 from Nat.eq_zero_of_le_zero h) c hm
    have h₁ : (c-a).natAbs=0 := h₀
    omega
  apply reject_shifts h (show 0<5 by decide) (fun j => j/(5*(g:ℝ))) (fun j => by positivity)
  intro x
  let S := (range 5).filter (fun j : ℕ => Nonempty (Tour A b D (x+j/(5*(g:ℝ)))))
  have hh : S.card≤1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,⟨T⟩⟩ := mem_filter.mp hi
    obtain ⟨hj,⟨U⟩⟩ := mem_filter.mp hj
    rcases le_total i j with h|h
    · exact label_unique hg rfl (mem_range.mp hj) h U T hc hb ha
    · exact (label_unique hg rfl (mem_range.mp hi) h T U hc hb ha).symm
  exact (Nat.mul_le_mul_left 9 hh).trans (by decide)

#check relative_rigid
#print axioms relative_rigid
#check label_unique
#print axioms label_unique
#check exclude_odd
#print axioms exclude_odd

end GB18.Ten
