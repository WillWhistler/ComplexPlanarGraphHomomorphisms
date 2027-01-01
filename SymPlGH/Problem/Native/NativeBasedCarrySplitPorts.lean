module

public import SymPlGH.Problem.Native.NativeCarryBasedGeneratorMenu
public import SymPlGH.Problem.NativeRight.NativeRightTailSplitRectangle

/-!
# The original arm and suffix of the numbered based split

The fired product cut is exactly the two original cuts in their
physical order. Retyping the product to the two ordered intervals
preserves the graph and the written local vertex on every fine lane.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeMarkedSourcePacket SymPlGH.TwoSorted.NativeRailPiece
open scoped Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (base : NativeSourceUnit period phasePeriod) (s : RightCarryLabel.Adjacent period phasePeriod)

local notation "R₀" => C.carryRosterAt DL DR base
local notation "enc[" label "]" => (R₀).encoding label
local notation "firstCut" => enc[s.val.1]
local notation "secondCut" => enc[s.val.2]
local notation "old" => enc[RightCarryLabel.joined s]
local notation "pair" => C.pairEncodingAt DL DR base s
local notation "rest" => (C.packetAt DL.control s.val.2).val.retypeStartEncoding s.property.symm (secondCut)
local notation "same" => retypeStartEncoding_arity s.property.symm (secondCut)

/-- The arities of the two cuts add to the arity of the pair encoding. -/
theorem pairEncodingAt_arity : (firstCut).arity + (secondCut).arity = (pair).arity :=
  congrArg ((firstCut).arity+·) (same).symm

private theorem cast_append {X : Type} {m b c : ℕ}
    (first : Fin m → X) (second : Fin b → X) (size : c = b) :
    Fin.append first second ∘ Fin.cast (congrArg (m+·) size) = Fin.append first (second ∘ Fin.cast size) := by
  cases size
  rfl

/-- The pair encoding word is the concatenation of the two cut words. -/
theorem pairEncodingAt_word :
    (pair).word ∘ Fin.cast (C.pairEncodingAt_arity DL DR base s) = Fin.append (firstCut).word (secondCut).word := by
  change Fin.append (firstCut).word (rest).word ∘ Fin.cast _ = _
  exact (cast_append _ _ _).trans
    (congrArg (Fin.append (firstCut).word) (retypeStartEncoding_word s.property.symm (secondCut)))

/-- The pair encoding currents are the concatenation of the two cut currents. -/
theorem pairEncodingAt_currents :
    (pair).currents ∘ Fin.cast (C.pairEncodingAt_arity DL DR base s) =
        Fin.append (firstCut).currents (secondCut).currents := by
  change Fin.append (firstCut).currents (rest).currents ∘ Fin.cast _ = _
  exact (cast_append _ _ _).trans
    (congrArg (Fin.append (firstCut).currents) (retypeStartEncoding_currents s.property.symm (secondCut)))

/-- The based paid graph at the literal three original cuts, with
the written local order of each fine arm and suffix lane. -/
def basedCarrySplitRectangle :
    MarkedRectangularOperator D.residuePalette (old).word (Fin.append (firstCut).word (secondCut).word)
      (old).currents (Fin.append (firstCut).currents (secondCut).currents) :=
  ((C.basedGeneratorSplit DL DR base s).retypeOutputCut (C.pairEncodingAt_arity DL DR base s)).castWordsAndCurrents
    rfl (C.pairEncodingAt_word DL DR base s) rfl (C.pairEncodingAt_currents DL DR base s)

/-- The table of the based carry split rectangle at a concatenated output word equals the table of
    the based generator split at the recast word. -/
theorem basedCarrySplitRectangle_table
    (x : Fin (old).arity → Fin q ⊕ Fin q) (u : Fin (firstCut).arity → Fin q ⊕ Fin q)
    (v : Fin (secondCut).arity → Fin q ⊕ Fin q) :
    (C.basedCarrySplitRectangle DL DR base s).table (Fin.append u v) x =
      (C.basedGeneratorSplit DL DR base s).table (Fin.append u (v ∘ Fin.cast (same))) x := by
  rw [basedCarrySplitRectangle,table_castWordsAndCurrents,retypeOutputCut_table]
  exact congrArg (fun pins => (C.basedGeneratorSplit DL DR base s).table pins x) (cast_append u v (same))

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
