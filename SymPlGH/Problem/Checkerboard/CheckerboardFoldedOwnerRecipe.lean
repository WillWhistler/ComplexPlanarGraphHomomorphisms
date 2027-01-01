module

public import SymPlGH.Problem.Folded.FoldedOwnerRecipeStep

/-!
# Extend the original replay with its folded coefficient recipe

The successful physical successor determines the receipt. The
coefficient archive is installed alongside that same state.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open CategoryTheory MonoidalCategory SymPlGH.PhysicalPassage

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {Right Left : Type*} {nr nl : ℕ}
  (bank : CurrentBanks host Right Left) (right : Right ≃ Fin nr) (left : Left ≃ Fin nl)

abbrev State_checkerboardFoldedOwnerRecipe := checkerboardReplayStateBits G k
abbrev CheckerboardFoldedOwnerRecipe.Store := foldedOwnerRecipeStoreBits
open CheckerboardFoldedOwnerRecipe
abbrev Input_checkerboardFoldedOwnerRecipe := foldedOwnerRecipeInputBits
abbrev CheckerboardFoldedOwnerRecipe.Receipt := checkerboardReplayOpenFoldReceiptBits
abbrev CheckerboardFoldedOwnerRecipe.Saved := prodBitEncoding Store Input_checkerboardFoldedOwnerRecipe
abbrev Prices := listBitEncoding (checkerboardReplayPaymentBits G k)
abbrev CheckerboardFoldedOwnerRecipe.Result := prodBitEncoding (State_checkerboardFoldedOwnerRecipe (G := G) (k := k)) Store

/-- The polynomial-time program sending `state` to `state.payments`. -/
def replayPaymentListProgram :
    Program (CheckerboardReplayState G k) (List (CheckerboardReplayPayment G k)) State_checkerboardFoldedOwnerRecipe Prices := by
  let prices := listBitEncoding (checkerboardReplayPaymentBits G k)
  let tail := prodBitEncoding checkerboardReplayWordsBits prices
  let state := projectSecond (prodBitEncoding natBitEncoding natBitEncoding)
    (prodBitEncoding checkerboardReplayHostsBits tail)
  exact (projectSecond checkerboardReplayWordsBits prices).comp
    ((projectSecond checkerboardReplayHostsBits tail).comp state)

attribute [local irreducible] foldedOwnerRecipeStepProgram lastFoldedRecipeReceiptProgram

set_option maxRecDepth 2600 in
/-- Select the latest fold and append its recipe to the separate
addressed archive using the same emitted physical state. -/
def checkerboardFoldedOwnerRecipeProgram :
    Program (CheckerboardReplayState G k × (FoldedOwnerRecipeStore × FoldedOwnerRecipeInput))
      (Option (CheckerboardReplayState G k × FoldedOwnerRecipeStore))
      (prodBitEncoding State_checkerboardFoldedOwnerRecipe Saved) (optionBitEncoding Result) := by
  let bits := checkerboardReplayStateBits G k
  let state := projectFirst bits Saved
  let data := projectSecond bits Saved
  let receipt := (lastFoldedRecipeReceiptProgram (G := G) (k := k)).comp
    ((replayPaymentListProgram (G := G) (k := k)).comp state)
  let absentReceipt : CheckerboardReplayOpenFoldReceipt := ((0,0),false,none)
  let optional := (mapOptionWithRetained (foldedOwnerRecipeStepProgram bank right left) absentReceipt).comp
    (receipt.fanout data)
  let archive := (optionGetD (optionBitEncoding Store) none).comp
    ((mapOptionProgram (projectSecond Receipt (optionBitEncoding Store)) (absentReceipt,none)).comp optional)
  let result := (mapOptionWithRetained (swapProduct Store bits) ([],[])).comp (archive.fanout state)
  exact (mapOptionProgram (projectSecond Store Result)
      (([], []), ((default : CheckerboardReplayState G k), ([], [])))).comp result

end SymPlGH.Record
