import ShellBudget
import PhaseSafe

/-! Choose the rational grid after every drift is fixed. One common
estimate on the nine slopes suffices. -/
namespace GB18.Anchor
open Finset GB18.Mesh GB18.Multi GB18.DoubleStar PrimeBlockTools
open scoped Classical
set_option maxHeartbeats 900000
variable {p : ℕ} {v : Fin 19 → ℕ} {A : Finset (Fin 19)} {o z : Fin 19}

/-- Eventual averaged fee for one ordered pair, valid for any sufficiently
large prime and any subset of density at least 234/1000. -/
def UniformFee (p u v w c : ℕ) : Prop :=
  ∃ M : ℕ, ∀ Q : ℕ, ∀ S : Finset ℕ, Q.Prime → 1000000 ≤ Q → M < Q →
    S ⊆ range Q → 234*Q ≤ 1000*S.card → SlopeFee p Q u v w c S

theorem singleton_of_uniform_fee (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hU : A ∪ {z} = units (N:=20) p v) (hd : Disjoint A {z})
    (h : separated (N:=20) p v A {z}) (ho : o ∈ A)
    {c : ℕ} (hc : c ≤ 1372)
    (ht : ∀ i ∈ A.erase o, UniformFee p (v o) (v i) (v z) c) : lonely 20 v := by
  unfold UniformFee at ht
  choose! M hM using ht
  let L := ∑ i ∈ A.erase o, M i
  obtain ⟨Q,S,hQ,hQ',hL,hS,hS',hs⟩ := GB18.Phase.many_safe hv hm L
  have hn := card_pos.mp (show 0 < S.card by omega)
  apply singleton_at_phases hp hv hm hU hd h ho hn hs hc
  intro i hi
  have hi' : M i ≤ L := single_le_sum (f:=M) (fun _ _ => Nat.zero_le _) hi
  exact hM i hi Q S hQ hQ' (lt_of_le_of_lt hi' hL) hS hS'

#check singleton_of_uniform_fee
#print axioms singleton_of_uniform_fee

end GB18.Anchor
