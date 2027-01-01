module

public import SymPlGH.Problem.Initial.InitialRightSignedArmRoster

/-!
# The original right source roster reads the actual signed ribbon

The exact original reversed-arm chart fixes each flag's dart. Its
printed carry numeral selects the original fixed source-one entry.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted NativeSourceOneRoster
open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
open scoped Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  (x : FieldedNonzeroConnectedInput D.residuePalette) (v : Fin x.val.val.val.val.graph.val.rightVertices)

local notation "input" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "well" => x.val.property.1.1
local notation "here" => (Sum.inr v)
local notation "m" => initialRightSiteArmCount D x v
local notation "k" => m-1
local notation "row" => checkerboardPrintedSiteRow input here
local notation "flags" => (checkerboardArmWord row).reverse
local notation "signed[" j "]" => initialRightSiteSignedRail D x v j
local notation "flag[" j "]" => checkerboardArmAt input (publicBlockEdgeDart input (signed[j]).1.val (signed[j]).2)

def printedIndex (j : Fin m) : Fin (flags).length :=
  ⟨j.val,by rw [List.length_reverse]; exact j.isLt⟩

/-- The literal numeric flag at the near end of the original signed
ribbon agrees with the selected original directed arm occurrence. -/
theorem initialRightSiteSignedRail_printedFlag (j : Fin m) : (flags).get (printedIndex D x v j) = flag[j] := by
  have count : m = k+1 := by have positive := initialRightSiteArmCount_pos D x v; omega
  let a := checkerboardReversedSiteArmOrder input well (run).success here k count (finCongr count j)
  let wires := checkerboardSignedArmWires input (run).success
  have selection : signed[j] = wires.symm ⟨here,a⟩ := rfl
  have address := checkerboardSignedArmWires_at input (run).success (signed[j]).1 (signed[j]).2
  change (wires signed[j]).2.val = _ at address
  rw [selection,wires.apply_symm_apply] at address
  have present := checkerboardReversedSiteArmOrder_get input well (run).success here k count (finCongr count j)
  change checkerboardArmAt input a.val = (flags).get (printedIndex D x v j) at present
  exact present.symm.trans (congrArg (checkerboardArmAt input) address)

variable (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (last : NativeSourceUnit period phasePeriod)

/-- The actual fielded input selects each literal signed ribbon and
its carry numeral, including the original final arm. -/
theorem fieldedInitialRightSignedArmRosterProgram_at (j : Fin m) :
    (((fieldedInitialRightSignedArmRosterProgram divides twoPower last D).run x)[v.val]?).bind (·[j.val]?) =
      some (flag[j],(rightCarryNumber (rightTailArmLabel divides twoPower last m j)).val) := by
  rw [fieldedInitialRightSignedArmRosterProgram_exact,List.getElem?_ofFn,dite_eq_left v.isLt,Option.bind_some]
  have read := rightSignedArmRosterProgram_at divides twoPower last (row) (printedIndex D x v j)
  change ((rightSignedArmRosterProgram divides twoPower last).run (row))[j.val]? = _ at read
  rw [read,initialRightSiteSignedRail_printedFlag]
  have equal : rightTailArmLabel divides twoPower last (flags).length (printedIndex D x v j) =
      rightTailArmLabel divides twoPower last m j := by
    let choose (n : ℕ) := if j.val+1 < n then
      (RightCarryLabel.tailSplitNode divides twoPower last n j.val).val.1 else RightCarryLabel.endsAt divides twoPower
          last 1
    change choose (flags).length = choose m
    exact congrArg choose List.length_reverse
  rw [equal]

namespace OriginalRightSiteDecoder

variable [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

end OriginalRightSiteDecoder
end SymPlGH.Record
