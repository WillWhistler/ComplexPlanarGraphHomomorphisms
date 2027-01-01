module

public import SymPlGH.Problem.Initial.InitialLeftSignedArmRoster
public import SymPlGH.Problem.Initial.InitialRightPrintedSignedArm

/-!
# Read both shores in the common original signed slot alphabet

Every old signed wire keeps its original directed occurrence.
The original reversed site row supplies the arm number before
that unique arm's fixed left or right source slot is selected.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle RightCarryLabel
open SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
open scoped Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R) (x : FieldedNonzeroConnectedInput D.residuePalette)

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "well" => x.val.property.1.1
local notation "Wire" => PublicNegativeEdge graph (run).success × Bool
local notation "Label" => RightCarryLabel period phasePeriod

abbrev InitialMixedSignedLabels.count (v : PublicExteriorSite graph) := (checkerboardArmWord (checkerboardPrintedSiteRow graph v)).length
open InitialMixedSignedLabels

theorem count_shift (v : PublicExteriorSite graph) : count D x v = count D x v - 1 + 1 := by
  have p := checkerboardNativeSiteArmCount_pos graph (run).success well v (x.val.property.2 v)
  change 0 < count D x v at p
  omega

def originalArmOrder (v : PublicExteriorSite graph) : Fin (count D x v) ≃ CheckerboardPrintedArms graph v :=
  (finCongr (count_shift D x v)).trans
    (checkerboardReversedSiteArmOrder graph well (run).success v (count D x v - 1) (count_shift D x v))

/-- Read the unchanged owner's original arm ordinal for every
signed old wire, including parallel occurrences. -/
def initialMixedOriginalArmIndex : Wire ≃ (v : PublicExteriorSite graph) × Fin (count D x v) :=
  (checkerboardSignedArmWires graph (run).success).trans (Equiv.sigmaCongrRight fun v => (originalArmOrder D x v).symm)

/-- A left signed rail is read as the left site and arm. -/
theorem initialMixedOriginalArmIndex_left (v : Fin (graph).val.leftVertices) (j : Fin (count D x (.inl v))) :
    initialMixedOriginalArmIndex D x (initialLeftSiteSignedRail D x v j) = ⟨.inl v,j⟩ := by
  exact (initialMixedOriginalArmIndex D x).apply_symm_apply ⟨.inl v,j⟩

/-- A right signed rail is read as the right site and arm. -/
theorem initialMixedOriginalArmIndex_right (v : Fin (graph).val.rightVertices) (j : Fin (count D x (.inr v))) :
    initialMixedOriginalArmIndex D x (initialRightSiteSignedRail D x v j) = ⟨.inr v,j⟩ := by
  exact (initialMixedOriginalArmIndex D x).apply_symm_apply ⟨.inr v,j⟩

variable (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (leftBase rightBase : NativeSourceUnit period phasePeriod)

/-- The fixed global signed alphabet distinguishes a restored
original left packet from an original right packet. -/
def initialMixedSignedKind (e : Wire) : Label ⊕ Label :=
  match initialMixedOriginalArmIndex D x e with
  | ⟨.inl v,j⟩ => .inl (rightTailArmLabel divides twoPower leftBase (count D x (.inl v)) j)
  | ⟨.inr v,j⟩ => .inr (rightTailArmLabel divides twoPower rightBase (count D x (.inr v)) j)

/-- The signed kind of the `j`-th signed rail at a left site is the left right-tail arm label of
    `j`. -/
theorem initialMixedSignedKind_left (v : Fin (graph).val.leftVertices) (j : Fin (count D x (.inl v))) :
    initialMixedSignedKind D x divides twoPower leftBase rightBase (initialLeftSiteSignedRail D x v j) =
      .inl (rightTailArmLabel divides twoPower leftBase (count D x (.inl v)) j) := by
  unfold initialMixedSignedKind
  rw [initialMixedOriginalArmIndex_left]

/-- The signed kind of the `j`-th signed rail at a right site is the right right-tail arm label of
    `j`. -/
theorem initialMixedSignedKind_right (v : Fin (graph).val.rightVertices) (j : Fin (count D x (.inr v))) :
    initialMixedSignedKind D x divides twoPower leftBase rightBase (initialRightSiteSignedRail D x v j) =
      .inr (rightTailArmLabel divides twoPower rightBase (count D x (.inr v)) j) := by
  unfold initialMixedSignedKind
  rw [initialMixedOriginalArmIndex_right]

/-- Enumerate both kinds in one literal finite entrance alphabet. -/
def initialMixedSignedKindNumber (period phasePeriod : ℕ) :
    (RightCarryLabel period phasePeriod ⊕ RightCarryLabel period phasePeriod) ≃
      Fin (Fintype.card (RightCarryLabel period phasePeriod) + Fintype.card (RightCarryLabel period phasePeriod)) :=
  (Equiv.sumCongr rightCarryNumber rightCarryNumber).trans finSumFinEquiv

end SymPlGH.Record
