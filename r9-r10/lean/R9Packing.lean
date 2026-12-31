import R9Weighted

/- The R9 auxiliary-grid argument.  The integer drift q is retained throughout. -/
noncomputable section
open scoped BigOperators Classical
open PrimeBlockTools
namespace R9Corank

/-- Weighted obstruction to bad shifts for a whole height interval,
all p ≥ P and every integer drift. -/
theorem weighted_unit {ι : Type} [Fintype ι] (N P H m d D K : ℕ) (L : Samples)
    (p w : ℕ) (v : ι → ℕ) (c : ℕ → ℕ) (q : ℕ → ℤ)
    (hP : 0 < P) (hd : 0 < d) (hD : 0 < D) (hN : d < N)
    (hcheck : checked N P d D H K L = true) (hcost : m*K < mass L)
    (hp : P ≤ p) (hw : w.Coprime p)
    (hu : ∀ u ∈ divided p v, ¬ d ∣ u)
    (hm : (remaining p v).card ≤ m)
    (hf : ∀ b ∈ remaining p v, Fold p w b (c b) (q b))
    (hc : ∀ b ∈ remaining p v, 0 < c b ∧ c b ≤ H) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N : ℝ) < rho ((v i : ℝ)*t) := by
  let e (b : ℕ) := (q b % (d : ℤ)).toNat
  let f (b : ℕ) := hit N P d D (c b) (e b)
  have he (b : ℕ) : e b < d := by
    have hh := Int.emod_lt_of_pos (q b) (show (0 : ℤ) < d by omega)
    unfold e
    omega
  have hb : ∀ b ∈ remaining p v, charge (f b) L ≤ K := by
    intro b hb'
    exact certified N P d D H K L hcheck _ _ (hc _ hb').1 (hc _ hb').2 (he b)
  obtain ⟨a,_,ha⟩ := weighted_escape (remaining p v) f L K hb
    ((Nat.mul_le_mul_right K hm).trans_lt hcost)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hN' : (d : ℝ) < N := by exact_mod_cast hN
  have hs : safePhase N p v (1 / (d : ℝ)) := by
    refine ⟨div_pos one_pos hd',?_⟩
    intro u hu' n
    have h := rational_gap u d 1 hd (by simpa using hu u hu') n
    rw [Nat.cast_one] at h
    exact (one_div_lt_one_div_of_lt hd' hN').trans_le h
  apply target_transfer N p w v c q _ ((a.1 : ℝ) / ((d*D : ℕ) : ℝ))
    (hP.trans_le hp) hw hs hf
  intro b hb'
  exact clear_sample N P d D p (c b) a.1 (q b) (hd.trans hN) hP hd hD hp (ha b hb')

theorem remaining_bound (N p : ℕ) (v : Fin (N-1) → ℕ)
    (hm : (Finset.univ.filter (fun i => p ∣ v i)).card = 2*N/5) :
    (remaining p v).card ≤ N - 1 - 2*N/5 := by
  apply Finset.card_image_le.trans
  have hh := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (N-1)))) (p := fun i => p ∣ v i)
  rw [Finset.card_univ,Fintype.card_fin,hm] at hh
  omega

/-- A common unit is only needed modulo p. This interface avoids any
assumption that a particular integer lift has small drift. -/
def HeightAt {ι : Type} [Fintype ι] (p w H : ℕ) (v : ι → ℕ) : Prop :=
  ∀ b ∈ remaining p v, ∃ c : ℕ, 0 < c ∧ c ≤ H ∧
    ((p : ℤ) ∣ (b : ℤ) - w*c ∨ (p : ℤ) ∣ -(b : ℤ) - w*c)

theorem height_lift {ι : Type} [Fintype ι] (p w H : ℕ) (v : ι → ℕ)
    (hh : HeightAt p w H v) :
    ∃ (c : ℕ → ℕ) (q : ℕ → ℤ),
      (∀ b ∈ remaining p v, Fold p w b (c b) (q b)) ∧
      (∀ b ∈ remaining p v, 0 < c b ∧ c b ≤ H) := by
  have h : ∀ b : ℕ, ∃ (k : ℕ) (r : ℤ), b ∈ remaining p v →
      Fold p w b k r ∧ 0 < k ∧ k ≤ H := by
    intro b
    by_cases hb : b ∈ remaining p v
    · obtain ⟨k,hk,hH,hk'⟩ := hh _ hb
      rcases hk' with ⟨r,hr⟩ | ⟨r,hr⟩
      · exact ⟨k,r,fun _ => ⟨Or.inl (by linarith),hk,hH⟩⟩
      · exact ⟨k,r,fun _ => ⟨Or.inr (by linarith),hk,hH⟩⟩
    · exact ⟨0,0,fun h => (hb h).elim⟩
  choose c q h using h
  exact ⟨c,q,fun b hb => (h b hb).1,fun b hb => (h b hb).2⟩

theorem packed_twenty (d D H K : ℕ) (L : Samples)
    (p w : ℕ) (v : Fin 19 → ℕ)
    (hd : 0 < d) (hD : 0 < D) (hN : d < 20)
    (hcheck : checked 20 401 d D H K L = true) (hcost : 11*K < mass L)
    (hp : 400 < p) (hw : w.Coprime p)
    (hu : ∀ u ∈ divided p v, ¬ d ∣ u)
    (hm : (Finset.univ.filter (fun i => p ∣ v i)).card = 8)
    (hh : HeightAt p w H v) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / 20 < rho ((v i : ℝ)*t) := by
  obtain ⟨c,q,hf,hc⟩ := height_lift p w H v hh
  have hb : (remaining p v).card ≤ 11 := remaining_bound 20 p v hm
  have h := weighted_unit 20 401 H 11 d D K L p w v c q (by decide)
    hd hD hN hcheck hcost hp hw hu hb hf hc
  norm_num at h
  exact h

#print axioms weighted_unit
#print axioms remaining_bound
#print axioms height_lift
#print axioms packed_twenty
end R9Corank
