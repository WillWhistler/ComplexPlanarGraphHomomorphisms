module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComponentFactorExtraction

/-!
# A parity component frame for every consistent local relation list

This is the structural existence half of Cai–Fu's product-type
primitive decomposition. Starting with one satisfying assignment, we
group ports by whether their flip relative to that assignment agrees
in every solution. The quotient has one free Boolean choice per
component. This construction is intentionally semantic and
noncomputable; no polynomial-time component algorithm is claimed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open scoped Classical

/-- Whether a Boolean colour differs from a fixed reference colour. -/
def caiFuRelativeBit (reference value : Fin 2) : Fin 2 :=
  if value = reference then 0 else 1

/-- Relative differences agree whenever two pairs of colours have
the same equality status. -/
theorem caiFuRelativeBit_eq_of_sameEqualityStatus
    (x y a b : Fin 2)
    (hstatus : (x = y) ↔ (a = b)) :
    caiFuRelativeBit a x = caiFuRelativeBit b y := by
  fin_cases x <;> fin_cases y <;>
    fin_cases a <;> fin_cases b <;>
    simp_all [caiFuRelativeBit]

/-- A satisfying assignment and the reference assignment have equal
relative flips at both endpoints of every parity relation. -/
theorem caiFuRelativeBit_eq_of_parityRelation
    {n : ℕ} (relation : BooleanPortParity n)
    (reference bits : Fin n → Fin 2)
    (href : relation.Holds reference)
    (hbits : relation.Holds bits) :
    caiFuRelativeBit (reference relation.left)
        (bits relation.left) =
      caiFuRelativeBit (reference relation.right)
        (bits relation.right) := by
  apply caiFuRelativeBit_eq_of_sameEqualityStatus
  by_cases hunequal : relation.unequal
  · have href' : reference relation.left ≠
        reference relation.right := by
      simpa [BooleanPortParity.Holds, hunequal] using href
    have hbits' : bits relation.left ≠ bits relation.right := by
      simpa [BooleanPortParity.Holds, hunequal] using hbits
    simp [href', hbits']
  · have href' : reference relation.left =
        reference relation.right := by
      simpa [BooleanPortParity.Holds, hunequal] using href
    have hbits' : bits relation.left = bits relation.right := by
      simpa [BooleanPortParity.Holds, hunequal] using hbits
    simp [href', hbits']

/-- The reference colour, encoded as a parity potential, is
recovered after applying its relative flip. -/
theorem caiFuParityFlip_relativeBit
    (reference value : Fin 2) :
    parityFlipColour (decide (reference = 1))
        (caiFuRelativeBit reference value) = value := by
  fin_cases reference <;> fin_cases value <;>
    decide

/-- Applying the same component choice to two parity potentials
preserves their equality or inequality. -/
theorem caiFuParityFlip_sameChoice_eq_iff
    (left right choice : Fin 2) :
    (parityFlipColour (decide (left = 1)) choice =
      parityFlipColour (decide (right = 1)) choice) ↔
      left = right := by
  fin_cases left <;> fin_cases right <;>
    fin_cases choice <;> decide

/-- Ports are equivalent when every parity solution flips them in
the same way relative to the reference solution. -/
def caiFuParityDifferenceSetoid
    {n : ℕ} (relations : List (BooleanPortParity n))
    (reference : Fin n → Fin 2) : Setoid (Fin n) where
  r := fun left right =>
    ∀ bits : Fin n → Fin 2,
      (∀ relation ∈ relations, relation.Holds bits) →
        caiFuRelativeBit (reference left) (bits left) =
          caiFuRelativeBit (reference right) (bits right)
  iseqv := ⟨
    by intro port bits hbits; rfl,
    by intro left right hrel bits hbits;
       exact (hrel bits hbits).symm,
    by intro left middle right hfirst hsecond bits hbits;
       exact (hfirst bits hbits).trans (hsecond bits hbits)⟩

/-- Every satisfiable finite parity relation list has a complete
local component frame. The quotient is defined semantically from all
solutions, without a costed graph component construction. -/
noncomputable def caiFuParityFrameOfWitness
    {n : ℕ} (relations : List (BooleanPortParity n))
    (reference : Fin n → Fin 2)
    (href : ∀ relation ∈ relations,
      relation.Holds reference) :
    CaiFuLocalParityFrame n relations := by
  classical
  let equivalence :=
    caiFuParityDifferenceSetoid relations reference
  letI : Fintype (Quotient equivalence) :=
    Quotient.fintype equivalence
  letI : DecidableEq (Quotient equivalence) :=
    Classical.decEq _
  refine {
    Component := Quotient equivalence
    componentOf := fun port => Quotient.mk equivalence port
    potential := fun port => decide (reference port = 1)
    relation_iff := ?_ }
  intro bits
  constructor
  · intro hbits
    let choice : Quotient equivalence → Fin 2 :=
      Quotient.lift
        (fun port => caiFuRelativeBit
          (reference port) (bits port))
        (by
          intro left right hrel
          exact hrel bits hbits)
    refine ⟨choice, ?_⟩
    intro port
    exact (caiFuParityFlip_relativeBit
      (reference port) (bits port)).symm
  · rintro ⟨choice, hbits⟩ relation hmem
    have hequivalent : equivalence.r
        relation.left relation.right := by
      intro candidate hcand
      exact caiFuRelativeBit_eq_of_parityRelation
        relation reference candidate
        (href relation hmem) (hcand relation hmem)
    have hcomponent :
        Quotient.mk equivalence relation.left =
          Quotient.mk equivalence relation.right :=
      Quotient.sound hequivalent
    have hstatus :
        (bits relation.left = bits relation.right) ↔
          (reference relation.left = reference relation.right) := by
      rw [hbits relation.left, hbits relation.right,
        hcomponent]
      exact caiFuParityFlip_sameChoice_eq_iff
        (reference relation.left)
        (reference relation.right)
        (choice (Quotient.mk equivalence relation.right))
    by_cases hunequal : relation.unequal
    · have href' : reference relation.left ≠
          reference relation.right := by
        simpa [BooleanPortParity.Holds, hunequal] using
          href relation hmem
      have hbits' : bits relation.left ≠ bits relation.right :=
        fun heq => href' (hstatus.mp heq)
      simpa [BooleanPortParity.Holds, hunequal] using hbits'
    · have href' : reference relation.left =
          reference relation.right := by
        simpa [BooleanPortParity.Holds, hunequal] using
          href relation hmem
      simpa [BooleanPortParity.Holds, hunequal] using
        hstatus.mpr href'

/-- Every component of the semantic quotient contains at least one
physical port, so its fibers form a partition with no empty blocks. -/
theorem caiFuParityFrameOfWitness_component_surjective
    {n : ℕ} (relations : List (BooleanPortParity n))
    (reference : Fin n → Fin 2)
    (href : ∀ relation ∈ relations,
      relation.Holds reference) :
    Function.Surjective
      (caiFuParityFrameOfWitness relations reference href).componentOf := by
  intro component
  change ∃ port : Fin n,
    Quotient.mk (caiFuParityDifferenceSetoid relations reference)
      port = component
  induction component using Quotient.inductionOn with
  | _ port => exact ⟨port, rfl⟩

end SymPlGH.Bridge
