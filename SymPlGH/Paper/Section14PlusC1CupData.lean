module

public import SymPlGH.Paper.Section14PlusC1CupLook
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyData
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyFold

/-!
# The data of the nodes read by the rows of the cups (Lemma 14.36)

The rows of a node (`Record.cupRows`) read, beside the rows of its children: the leaves of the children (as the keys
of the wraps), the number of items of the construction (C1) of the first node of a juxtaposition, the traces of the
insertions of the cups of the blocks at a placed cup in the disc with seams (`Record.placeData'`), the choice of the
disc of the first map of a composite (`Record.mcompData'`), the first items of a rotation (`Record.rotData`), the path
to the disc of the map of the form in the disc with seams of a map of a rotated form (`Record.rotPathData'`), the number
of leaves of the written-out local tensor in its port of an earlier node (`Record.portLeaves`), the cup placed in an
identity (`Record.placePortData'`) and the number of letters of the string of a cup. `CupData` says that programs of
these data are right at a node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **The traces of the insertions of the cups of the blocks at a placed cup**, in the disc with seams. -/
def Record.placeData' (i p a n : ℕ) : Option (List (List Step × ℕ)) :=
  match (r.exprLegs K a).bind fun la => splitItems r.program n la.2, (Record.envParts' Cat leg cands K r i a).disc with
  | some c, some da => some (cupTraces (plusKinds Cat r.program) da (discLetters Cat r.program c.1).length
      (cupBlocks Cat r.program p (Record.gapPlan Cat K r)))
  | _, _ => none

open Classical in
/-- **The choice of the disc of the first map of a composite**, in the family with seams. -/
def Record.mcompData' (i a b : ℕ) : Bool :=
  match (Record.envParts' Cat leg cands K r i a).disc, (Record.envParts' Cat leg cands K r i b).port,
      (r.exprLegs K b).map Prod.snd with
  | some Δ, some t, some T => decide (t.atoms = 0 ∧ GapsOK Cat r.program Δ T)
  | _, _, _ => false

/-- **The path to the disc of the map of the form** in the disc with seams of a map of a rotated form. -/
def Record.rotPathData' (i tR tL j k : ℕ) : Option (List Step) :=
  match r.exprLegs K tR, r.exprLegs K tL, r.exprLegs K j with
  | some lR, some lL, some lJ =>
      match splitItems r.program k lJ.2, splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1,
          splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1, splitItems r.program k lL.2,
          splitItems r.program k lR.2 with
      | some cJ, some cR, some cL, some cLt, some cRt =>
          match rotSidePieces Cat r.program leg K i 0 3
              (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
              (itemsWord r.program cR.1) (itemsWord r.program cRt.2),
            rotSidePieces Cat r.program leg K i 1 2
              (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
              (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with
          | some oR, some oL =>
              (seamsOf Cat r.program leg cands i oR oL (rotPorts Cat r.program cJ.1) 1
                ((rotPorts Cat r.program cJ.1).length - 1)).map fun ss =>
                  rotInnerPath oR oL ss (rotPorts Cat r.program cJ.1).length
          | _, _ => none
      | _, _, _, _, _ => none
  | _, _, _ => none

/-- **The cup placed in an identity**: the number of leaves of the written-out identity before the cup. -/
def Record.placePortData' (i a n : ℕ) : Option ℕ :=
  match (r.exprLegs K a).bind fun la => splitItems r.program n la.2, (Record.envParts' Cat leg cands K r i a).port with
  | some c, some (.ident w) => some (leafCount (flatten Cat r.program (.ident (w.take (discLetters Cat r.program c.1).length))))
  | _, _ => none

variable {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
  (bodyP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB)
  (tracesP : Program (I × ℕ) (Option (List (List Step × ℕ))) (prodBitEncoding eI NB)
    (optionBitEncoding (listBitEncoding traceBits)))
  (mcompP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (rotItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (rotPathP : Program (I × ℕ) (Option (List Step)) (prodBitEncoding eI NB) (optionBitEncoding stepsBits))
  (portLeafP : Program (I × (ℕ × ℕ)) ℕ (prodBitEncoding eI (prodBitEncoding NB NB)) NB)
  (placePortP : Program (I × ℕ) (Option ℕ) (prodBitEncoding eI NB) (optionBitEncoding NB))
  (cupLenP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB)
  (closeP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)

/-- **The data programs are right at the node `i`** of the kind `E`, for the rows. -/
def CupData (i : ℕ) (x : I) : ENode → Prop
  | .cup p => cupLenP.run (x, p) = (Cat.flatW ((recP.run x).program.word p)).length
  | .juxt a _ => (bodyP.run (x, (i, a))).length =
        ((Record.envParts' Cat leg cands K (recP.run x) i a).body.map fun bd => bd.items.length).getD 0 ∧
      KOffOK Cat K offP (recP.run x) x i [Step.tens_l] ∧ KOffOK Cat K offP (recP.run x) x i [Step.tens_r]
  | .mtensor a _ => (bodyP.run (x, (i, a))).length =
        ((Record.envParts' Cat leg cands K (recP.run x) i a).body.map fun bd => bd.items.length).getD 0 ∧
      portLeafP.run (x, (i, a)) = Record.portLeaves Cat K (recP.run x) leg cands i a ∧
      KOffOK Cat K offP (recP.run x) x i [Step.tens_l] ∧ KOffOK Cat K offP (recP.run x) x i [Step.tens_r]
  | .placeCup p a n => tracesP.run (x, i) = Record.placeData' Cat K (recP.run x) leg cands i p a n ∧
      placePortP.run (x, i) = Record.placePortData' Cat K (recP.run x) leg cands i a n ∧
      cupLenP.run (x, p) = (Cat.flatW ((recP.run x).program.word p)).length ∧
      KOffOK Cat K offP (recP.run x) x i [Step.compL] ∧
      KOffOK Cat K offP (recP.run x) x i [Step.compR, Step.tens_r, Step.tens_l]
  | .rotate a k => rotItemsP.run (x, i) = Record.rotData K (recP.run x) a k ∧
      KOffOK Cat K offP (recP.run x) x i [Step.compR, Step.compL, Step.tens_r, Step.tens_l]
  | .close a n p => closeP.run (x, i) = ((recP.run x).exprLegs K a |>.bind fun la =>
        (splitItems (recP.run x).program n la.2).bind fun c =>
          (splitItems (recP.run x).program (2 * ((recP.run x).program.word p).length) c.2).map fun d => (c, d)).isSome ∧
      KOffOK Cat K offP (recP.run x) x i [Step.compL]
  | .apply _ _ => KOffOK Cat K offP (recP.run x) x i [Step.compL] ∧ KOffOK Cat K offP (recP.run x) x i [Step.compR]
  | .scalar _ _ => KOffOK Cat K offP (recP.run x) x i []
  | .mcomp a b => mcompP.run (x, i) = Record.mcompData' Cat K (recP.run x) leg cands i a b ∧
      KOffOK Cat K offP (recP.run x) x i [Step.compL] ∧ KOffOK Cat K offP (recP.run x) x i [Step.compR]
  | .rotMap tR tL j k => rotPathP.run (x, i) = Record.rotPathData' Cat K (recP.run x) leg cands i tR tL j k ∧
      KOffOK Cat K offP (recP.run x) x i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l]
  | _ => True

end SymPlGH.Paper.Section14Composite
