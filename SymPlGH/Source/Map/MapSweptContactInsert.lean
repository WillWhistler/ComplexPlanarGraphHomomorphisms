module

public import SymPlGH.Source.Map.MapNumberedPermutations
public import SymPlGH.Source.Permutation.PermutationSelectedSubdivisionEuler

/-!
# Retain the original dart names through one contact subdivision

The selected two-edge path adds two consecutive numbers.
The old source and target retain their numeric addresses,
including when their vertex is the same.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Permutation

variable (code : MapCode) (well : code.WellFormed) (d : Fin code.dartCount)

def contactEnds (a : Fin code.dartCount) : Bool :=
  decide (a = d ∨ a = code.pairing d)

theorem contactEnds_stable (a : Fin code.dartCount) :
    code.contactEnds d (code.pairingPermutation well a) = code.contactEnds d a := by
  apply Bool.eq_iff_iff.mpr
  simp only [contactEnds,decide_eq_true_eq]
  change (code.pairing a = d ∨ code.pairing a = code.pairing d) ↔ _
  have toward : code.pairing a = d ↔ a = code.pairing d := by
    constructor
    · intro eq
      rw [← eq,well.2.1 a]
    · intro eq
      rw [eq,well.2.1 d]
  rw [toward,well.2.1.injective.eq_iff,or_comm]

def sourcePort : SelectedDart (code.contactEnds d) :=
  ⟨d,by simp [contactEnds]⟩

def targetPort : SelectedDart (code.contactEnds d) :=
  ⟨code.pairing d,by simp [contactEnds]⟩

def portNumber : SelectedDart (code.contactEnds d) ≃ Fin 2 where
  toFun a := if a.val = d then 0 else 1
  invFun i := if i = 0 then code.sourcePort d else code.targetPort d
  left_inv := by
    intro a
    obtain ⟨p,marked⟩ := a
    have choice : p = d ∨ p = code.pairing d := of_decide_eq_true marked
    rcases choice with rfl | rfl
    · simp [sourcePort]
    · simp [targetPort,well.2.2 d]
  right_inv := by
    intro i
    fin_cases i
    · simp [sourcePort]
    · simp [targetPort,well.2.2 d]

/-- The old prefix and the two new flags use one exact enumeration. -/
def contactNumbers : SubdividedDart (code.contactEnds d) ≃ Fin (code.dartCount+2) :=
  (Equiv.sumCongr (Equiv.refl _) (code.portNumber well d)).trans finSumFinEquiv

@[simp] theorem contactNumbers_old (a : Fin code.dartCount) :
    code.contactNumbers well d (.inl a) = Fin.castAdd 2 a := rfl

@[simp] theorem contactNumbers_source :
    code.contactNumbers well d (.inr (code.sourcePort d)) = Fin.natAdd code.dartCount (0 : Fin 2) := by
  change finSumFinEquiv (.inr (if d = d then 0 else 1)) = _
  rw [ite_eq_left rfl]
  rfl

@[simp] theorem contactNumbers_target :
    code.contactNumbers well d (.inr (code.targetPort d)) = Fin.natAdd code.dartCount (1 : Fin 2) := by
  change finSumFinEquiv (.inr (if code.pairing d = d then 0 else 1)) = _
  rw [ite_eq_right (well.2.2 d)]
  rfl

abbrev cutRotation :=
  selectedSubdivisionRotation (code.contactEnds d) (code.pairingPermutation well)
    (code.contactEnds_stable well d) (code.rotationPermutation well)

theorem contactMate_involutive : Function.Involutive (code.pairingPermutation well) :=
  well.2.1

abbrev cutMate :=
  selectedSubdivisionMate (code.contactEnds d) (code.pairingPermutation well)
    (code.contactEnds_stable well d) (code.contactMate_involutive well)

/-- The actual degree-two subdivision in the original prefix numbering. -/
def sweptContactMap : MapCode :=
  ofNumberedPermutations (code.contactNumbers well d) (code.cutRotation well d) (code.cutMate well d)

/-- Inserting a swept contact adds two darts. -/
@[simp] theorem sweptContactMap_dartCount :
    (code.sweptContactMap well d).dartCount = code.dartCount+2 := rfl

end SymPlGH.Source.MapCode
