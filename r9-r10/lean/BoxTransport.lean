import BoxWindow

/-! Transport from a box in auxiliary directions to the physical speeds.
Only the ℓ¹ norm of each row controls the loss. -/
noncomputable section
namespace GB18.Mesh
open Finset PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 850000

variable {ι κ : Type} {u : ι → ℕ} {S : Finset ι}
    {v : κ → ℕ} {A : Finset κ} {N p H K : ℕ}

def generated (p H : ℕ) (u : ι → ℕ) (S : Finset ι) (w : ℕ) : Prop :=
  ∃ (c : ι → ℤ) (n : ℤ), (∑ i ∈ S, |c i|) ≤ (H:ℤ) ∧
    (w:ℤ) = (∑ i ∈ S, c i*(u i:ℤ)) + n*p

theorem generate_error {w : ℕ} {r : ℝ} {j j₀ : ℕ}
    (hp : 0 < p) (hr : 0 ≤ r) (hw : generated p H u S w)
    (hj : ∀ i ∈ S, j ∈ eligibleGrid (u i) p r (-(j₀:ℝ))) :
    ∃ k : ℤ, |(w:ℝ)*((j-(j₀:ℝ))/p)-k| ≤ H*r := by
  obtain ⟨c,n,hc,he⟩ := hw
  let δ := (j-(j₀:ℝ))/p
  have hh : ∀ i ∈ S, ∃ l : ℤ, |(u i:ℝ)*δ-l| ≤ r :=
    fun i hi => (mem_filter.mp (hj i hi)).2
  choose! k hk using hh
  have hu : ∑ i ∈ S, |(c i:ℝ)| ≤ H := by
    exact_mod_cast hc
  have hv : (w:ℝ) = (∑ i ∈ S, (c i:ℝ)*(u i:ℝ))+n*p := by exact_mod_cast he
  have hp' : (0:ℝ)<p := by positivity
  have hδ : (p:ℝ)*δ=(j:ℝ)-j₀ := by unfold δ; field_simp
  refine ⟨(∑ i ∈ S, c i*k i)+n*((j:ℤ)-j₀),?_⟩
  push_cast
  change |(w:ℝ)*δ-((∑ i ∈ S, (c i:ℝ)*k i)+n*((j:ℝ)-j₀))| ≤ _
  rw [hv,add_mul,mul_assoc (n:ℝ) (p:ℝ),hδ,add_sub_add_right_eq_sub,
    sum_mul,← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, |(c i:ℝ)*u i*δ-(c i:ℝ)*k i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ S, |(c i:ℝ)| * r := by
      apply sum_le_sum
      intro i hi
      rw [mul_assoc, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hk i hi) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hu hr

theorem box_transport {w j j₀ : ℕ} {s z r : ℝ}
    (hp : 0 < p) (hr : 0 ≤ r) (hw : generated p H u S w)
    (hj : ∀ i ∈ S, j ∈ eligibleGrid (u i) p r (-(j₀:ℝ)))
    (hb : j ∈ eligibleGrid w p z s) (hj₀ : j₀ < p) :
    j₀ ∈ eligibleGrid w p (z+H*r) s := by
  obtain ⟨l,hl⟩ := generate_error hp hr hw hj
  obtain ⟨_,k,hk⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨mem_range.mpr hj₀,k-l,?_⟩
  rw [Int.cast_sub,show (w:ℝ)*((j₀+s)/p)-(k-(l:ℝ)) =
      (w:ℝ)*((j+s)/p)-k-((w:ℝ)*((j-(j₀:ℝ))/p)-l) by ring]
  exact le_trans (abs_sub _ _) (add_le_add hk hl)

theorem clear_box (hN : 20 ≤ N) (hp : p.Prime) (hp' : 400*N^2 < p)
    (s : ℝ) (hk : H*K ≤ 78) (ha : (40+H*K)*A.card < 20*N)
    (hu : ∀ i ∈ A, ¬p ∣ v i) :
    ∃ j₀ < p, ∀ i ∈ A, j₀ ∉ eligibleGrid (v i) p (1/N+H*(K/(40*N:ℝ))) s := by
  let r := 1/N+H*(K/(40*N:ℝ))
  have hr : 0 ≤ r := by unfold r; positivity
  have hn : (0:ℝ)<N := by positivity
  have hhalf : r < 1 / 2 := by
    have hh : (20:ℝ)≤N := by exact_mod_cast hN
    have hj : (H:ℝ)*K≤78 := by exact_mod_cast hk
    unfold r
    field_simp
    linarith
  have hc : ∀ a ∈ A.image v, a.Coprime p := by
    intro a ha'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha'
    exact (hp.coprime_iff_not_dvd.mpr (hu i hi)).symm
  have he : (40+H*K)*(A.image v).card < 20*N :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ card_image_le) ha
  have hb : ((A.image v).card:ℝ)*(2*p*r+1)<p := by
    have ha' : (A.image v).card < N := by
      linarith only [he,Nat.zero_le (H*K*(A.image v).card),Nat.zero_le N]
    have hu' : (40+(H:ℝ)*K)*(A.image v).card+1 ≤ 20*N := by exact_mod_cast he
    have hv : 20*(N:ℝ)*(A.image v).card < p := by
      exact_mod_cast (show 20*N*(A.image v).card<p by nlinarith)
    have hh := mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg p : (0:ℝ)≤p)
    unfold r
    field_simp
    linarith only [hh,hv]
  have hcost := cost_of_overlap (A.image v) (fun _ => ∅) p s r hp.pos hr hhalf hc (by simpa using hb)
  obtain ⟨j,hj,hout⟩ := exists_outside_discounted_union (A.image v)
    (fun a => eligibleGrid a p r s) (fun _ => ∅) p (by simp) hcost
  exact ⟨j,hj,fun i hi => hout _ (mem_image_of_mem v hi)⟩

end GB18.Mesh
