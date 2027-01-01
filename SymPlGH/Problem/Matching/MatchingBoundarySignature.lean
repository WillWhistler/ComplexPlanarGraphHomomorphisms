module

public import SymPlGH.Problem.PfaffianBoundaryIdentity
public import SymPlGH.Algorithm.Pfaffian.MatchingSelectionProperties

/-!
# Matching signatures on an ordered boundary

Selected labelled edges cover exactly the retained vertices. The
resulting weighted matching sum has the same boundary-set convention as
`pfaffianBoundarySignature`: a one bit retains the corresponding port.
The active-vertex count gives the parity support condition.
-/

@[expose] public section

namespace SymPlGH.GHStatement
open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical
noncomputable section

/-- A matching of precisely the active vertices of a labelled graph. -/
def IsPerfectSelectionOn {K : Type} {N e : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (selected : Finset (Fin e)) : Prop :=
  (∀ row ∈ selected,
    (edges row).source ∈ active ∧ (edges row).target ∈ active) ∧
  (∀ vertex ∈ active,
    ∃! row : {row : Fin e // row ∈ selected},
      (edges row.val).Incident vertex)

/-- A perfect selection covers an even number of active vertices. -/
theorem IsPerfectSelectionOn.card_eq_two_mul
    {K : Type} {N e : ℕ}
    (edges : Fin e → Edge K N)
    (active : Finset (Fin N)) (selected : Finset (Fin e))
    (hperfect : IsPerfectSelectionOn edges active selected) :
    active.card = 2 * selected.card := by
  have hsingle (vertex : Fin N) (hvertex : vertex ∈ active) :
      ∑ row ∈ selected,
        (if (edges row).Incident vertex then 1 else 0 : ℕ) = 1 := by
    obtain ⟨⟨row, hrow⟩, hinc, huniq⟩ := hperfect.2 vertex hvertex
    have hzero (other : Fin e) (hother : other ∈ selected)
        (hne : other ≠ row) : ¬ (edges other).Incident vertex := by
      intro hinc'
      have heq := huniq ⟨other, hother⟩ hinc'
      exact hne (congrArg Subtype.val heq)
    rw [Finset.sum_eq_single row]
    · simp [hinc]
    · intro other hother hne
      simp [hzero other hother hne]
    · intro hnot
      exact False.elim (hnot hrow)
  have hindicator (row : Fin e) (vertex : Fin N) :
      (if (edges row).Incident vertex then 1 else 0 : ℕ) =
      (if vertex = (edges row).source then 1 else 0) +
        (if vertex = (edges row).target then 1 else 0) := by
    by_cases hs : vertex = (edges row).source <;>
      by_cases ht : vertex = (edges row).target
    · exact False.elim ((edges row).distinct (hs.symm.trans ht))
    · simp [Edge.Incident, hs, (edges row).distinct]
    · simp [Edge.Incident, ht, (edges row).distinct.symm]
    · simp [Edge.Incident, hs, ht]
  have hrow (row : Fin e) (hselected : row ∈ selected) :
      (∑ vertex ∈ active,
        (if (edges row).Incident vertex then 1 else 0 : ℕ)) = 2 := by
    simp_rw [hindicator row]
    rw [Finset.sum_add_distrib]
    have hends := hperfect.1 row hselected
    simp [hends.1, hends.2]
  calc
    active.card = ∑ vertex ∈ active, (1 : ℕ) := by simp
    _ = ∑ vertex ∈ active,
        ∑ row ∈ selected,
          (if (edges row).Incident vertex then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro vertex hvertex
      exact (hsingle vertex hvertex).symm
    _ = ∑ row ∈ selected,
        ∑ vertex ∈ active,
          (if (edges row).Incident vertex then 1 else 0 : ℕ) := by
      rw [Finset.sum_comm]
    _ = ∑ row ∈ selected, (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro row hselected
      exact hrow row hselected
    _ = 2 * selected.card := by simp [Nat.mul_comm]

/-- The weighted sum over all perfect matchings of the active graph. -/
def matchingBoundaryValue {K : Type} [CommSemiring K] {N e : ℕ}
    (edges : Fin e → Edge K N) (active : Finset (Fin N)) : K :=
  ∑ selected : Finset (Fin e),
    if IsPerfectSelectionOn edges active selected then
      ∏ row ∈ selected, (edges row).weight
    else 0

/-- An odd active graph has no perfect matching. -/
theorem matchingBoundaryValue_eq_zero_of_odd
    {K : Type} [CommSemiring K] {N e : ℕ}
    (edges : Fin e → Edge K N) (active : Finset (Fin N))
    (hodd : Odd active.card) :
    matchingBoundaryValue edges active = 0 := by
  unfold matchingBoundaryValue
  apply Finset.sum_eq_zero
  intro selected _
  by_cases hperfect : IsPerfectSelectionOn edges active selected
  · have hcard := IsPerfectSelectionOn.card_eq_two_mul
      edges active selected hperfect
    obtain ⟨k, hk⟩ := hodd
    omega
  · simp [hperfect]

/-- The actual perfect-matching table of a graph with fixed internal
vertices and ordered optional external vertices. Bit one retains a port. -/
def matchingBoundarySignature
    {K : Type} [CommSemiring K] {N e n : ℕ}
    (edges : Fin e → Edge K N)
    (U : Finset (Fin N)) (external : Fin n ↪o Fin N) :
    Statement.Signature K 2 where
  arity := n
  table word := matchingBoundaryValue edges
    (pfaffianBoundarySet U external word)

/-- The retained vertex count is the internal count plus the Hamming
weight of the boundary word. -/
theorem pfaffianBoundarySet_card_eq_internal_add_weight
    {N n : ℕ} (U : Finset (Fin N))
    (external : Fin n ↪o Fin N)
    (hU : ∀ port, external port ∉ U)
    (word : Fin n → Fin 2) :
    (pfaffianBoundarySet U external word).card =
      U.card + binaryOneCount word := by
  have hdisjoint : Disjoint U
      (Finset.image external (binaryOneSupport word)) := by
    apply Finset.disjoint_left.mpr
    intro vertex hvertex himage
    obtain ⟨port, _, rfl⟩ := Finset.mem_image.mp himage
    exact hU port hvertex
  unfold pfaffianBoundarySet
  rw [Finset.card_union_of_disjoint hdisjoint,
    Finset.card_image_of_injective _ external.injective,
    binaryOneSupport_card]

/-- The matching table vanishes when the retained vertex set has odd size. -/
theorem matchingBoundarySignature_eq_zero_of_odd
    {K : Type} [CommSemiring K] {N e n : ℕ}
    (edges : Fin e → Edge K N)
    (U : Finset (Fin N)) (external : Fin n ↪o Fin N)
    (word : Fin n → Fin 2)
    (hodd : Odd (pfaffianBoundarySet U external word).card) :
    (matchingBoundarySignature edges U external).table word = 0 :=
  matchingBoundaryValue_eq_zero_of_odd edges
    (pfaffianBoundarySet U external word) hodd

/-- Every nonzero boundary matching value has the fixed parity
specified by the number of internal vertices. -/
theorem matchingBoundarySignature_eq_zero_of_odd_weight
    {K : Type} [CommSemiring K] {N e n : ℕ}
    (edges : Fin e → Edge K N)
    (U : Finset (Fin N)) (external : Fin n ↪o Fin N)
    (hU : ∀ port, external port ∉ U)
    (word : Fin n → Fin 2)
    (hodd : Odd (U.card + binaryOneCount word)) :
    (matchingBoundarySignature edges U external).table word = 0 := by
  apply matchingBoundarySignature_eq_zero_of_odd
  rwa [pfaffianBoundarySet_card_eq_internal_add_weight U external hU word]

/-- The physical matching table satisfies the standard matchgate parity
condition, independently of any Pfaffian orientation. -/
theorem matchingBoundarySignature_hasBinaryMatchgateParity
    {K : Type} [CommSemiring K] {N e n : ℕ}
    (edges : Fin e → Edge K N)
    (U : Finset (Fin N)) (external : Fin n ↪o Fin N)
    (hU : ∀ port, external port ∉ U) :
    HasBinaryMatchgateParity
      (matchingBoundarySignature edges U external) := by
  let parity : Fin 2 := ⟨U.card % 2, Nat.mod_lt _ (by omega)⟩
  refine ⟨parity, ?_⟩
  intro word hwrong
  change Fin n → Fin 2 at word
  apply matchingBoundarySignature_eq_zero_of_odd_weight
    edges U external hU word
  change binaryOneCount word % 2 ≠ U.card % 2 at hwrong
  apply Nat.odd_iff.mpr
  have hsum : U.card % 2 + binaryOneCount word % 2 = 1 := by
    have hUmod := Nat.mod_lt U.card (by omega : 0 < 2)
    have hWmod := Nat.mod_lt (binaryOneCount word) (by omega : 0 < 2)
    omega
  rw [Nat.add_mod, hsum]

end
end SymPlGH.GHStatement
