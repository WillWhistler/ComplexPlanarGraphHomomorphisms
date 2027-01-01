module

public import SymPlGH.Problem.Entrance.EntranceFiredRectangle
public import SymPlGH.Problem.NativeSource.NativeSourceOneSocketRead

/-!
# The individual cuts of the paid right splitter

The fixed coupon's paired output carries the old first arm and the
old suffix in order. The pair's internal source equality does not
change either physical cut or its occupied coordinate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeMarkedSourcePacket

open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X U : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed}
  {one a a' b : U} {word : Fin n → Bool} {currents : Fin n → R.PortCurrent}
  {A : NativeMarkedSourcePacket source a b word currents X} (same : a = a')
  (E : NativeSourceOneEncoding one A)

/-- Retyping the start encoding keeps its arity. -/
theorem retypeStartEncoding_arity : (A.retypeStartEncoding same E).arity = E.arity := by
  cases same
  rfl

/-- Retyping the start of an encoding keeps its shore word up to recasting. -/
theorem retypeStartEncoding_word :
    (A.retypeStartEncoding same E).word ∘ Fin.cast (retypeStartEncoding_arity same E).symm = E.word := by
  cases same
  rfl

/-- Retyping the start of an encoding keeps its currents up to recasting. -/
theorem retypeStartEncoding_currents :
    (A.retypeStartEncoding same E).currents ∘ Fin.cast (retypeStartEncoding_arity same E).symm = E.currents := by
  cases same
  rfl

/-- Retyping the start of an encoding keeps its ambient inclusion up to recasting. -/
theorem retypeStartEncoding_ambientInclusion (x : Fin E.arity → Fin l ⊕ Fin r) (j : X) :
    (A.retypeStartEncoding same E).ambientInclusion (x ∘ Fin.cast (retypeStartEncoding_arity same E)) j =
      E.ambientInclusion x j := by
  cases same
  rfl

/-- Retyping the start of an encoding keeps its cut gauge. -/
theorem retypeStartEncoding_gauge : (A.retypeStartEncoding same E).encoded.cut.gauge = E.encoded.cut.gauge := by
  cases same
  rfl

end SymPlGH.TwoSorted.NativeMarkedSourcePacket

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.TwoSorted.NativeRailPiece

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  (G : MarkedRectangularOperator R u v p q) (size : c = b)

/-- Use equal arities and signed words to identify exactly the
physical ports of the output, leaving all marked vertices fixed. -/
def retypeOutputCut : MarkedRectangularOperator R u (v ∘ Fin.cast size) p (q ∘ Fin.cast size) := by
  cases size
  exact G

/-- Retyping the output cut of a marked operator along an equality of sizes leaves its table
    unchanged up to recasting the output word. -/
theorem retypeOutputCut_table (x : Fin a → Fin l ⊕ Fin r) (y : Fin c → Fin l ⊕ Fin r) :
    (G.retypeOutputCut size).table y x = G.table (y ∘ Fin.cast size.symm) x := by
  cases size
  rfl

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle
open SymPlGH.TwoSorted.NativeMarkedSourcePacket SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeRailPiece
open scoped Matrix Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {N : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

local notation "Label" => RightCarryLabel period phasePeriod
local notation "Gen" => Generator period phasePeriod
local notation "enc[" a "]" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) a
local notation "genRoster" => C.generatorRoster DL DR
local notation "coupons" => C.numberedGeneratorCoupons DL DR
local notation "index[" a "]" => generatorNumber (Sum.inl (a,false) : Gen)
local notation "Colour" => Fin q ⊕ Fin q

variable (s : RightCarryLabel.Adjacent period phasePeriod)

/-- The rebased suffix of a packet. -/
abbrev suffixRebased :=
  (C.packetAt DL.control s.val.2).val.retypeStartEncoding s.property.symm (enc[s.val.2])

/-- The pair encoding arity is the sum of the two arities. -/
theorem pairEncoding_arity :
    (enc[s.val.1]).arity + (enc[s.val.2]).arity = (C.pairEncoding DL DR s).arity :=
  congrArg ((enc[s.val.1]).arity+·) (retypeStartEncoding_arity s.property.symm (enc[s.val.2])).symm

private theorem cast_append_output {X : Type} {a b c : ℕ} (x : Fin a → X) (y : Fin b → X) (h : c = b) :
    Fin.append x y ∘ Fin.cast (congrArg (a+·) h) = Fin.append x (y ∘ Fin.cast h) := by
  cases h
  rfl

/-- The pair encoding word is the concatenation of the two words. -/
theorem pairEncoding_word :
    (C.pairEncoding DL DR s).word ∘ Fin.cast (C.pairEncoding_arity DL DR s) =
      Fin.append (enc[s.val.1]).word (enc[s.val.2]).word := by
  change Fin.append (enc[s.val.1]).word (C.suffixRebased DL DR s).word ∘ Fin.cast _ = _
  exact (cast_append_output _ _ _).trans
    (congrArg (Fin.append (enc[s.val.1]).word) (retypeStartEncoding_word s.property.symm (enc[s.val.2])))

/-- The pair encoding currents are the concatenation of the two currents. -/
theorem pairEncoding_currents :
    (C.pairEncoding DL DR s).currents ∘ Fin.cast (C.pairEncoding_arity DL DR s) =
      Fin.append (enc[s.val.1]).currents (enc[s.val.2]).currents := by
  change Fin.append (enc[s.val.1]).currents (C.suffixRebased DL DR s).currents ∘ Fin.cast _ = _
  exact (cast_append_output _ _ _).trans
    (congrArg (Fin.append (enc[s.val.1]).currents) (retypeStartEncoding_currents s.property.symm (enc[s.val.2])))

/-- The split rectangle of the original packet. -/
def originalSplitRectangle : MarkedRectangularOperator D.residuePalette
    (enc[RightCarryLabel.joined s]).word (C.pairEncoding DL DR s).word
    (enc[RightCarryLabel.joined s]).currents (C.pairEncoding DL DR s).currents :=
  (genRoster).completedFixedCouponRectangleAt coupons index[s] (C.generatorCoupon DL DR (.inl (s,false)))
    (C.numberedGeneratorCoupons_read DL DR _)

/-- The old splitter stands at its original parent, first arm,
and suffix cuts, with the physical pre-fired coupon unchanged. -/
def paidSplitRectangle : MarkedRectangularOperator D.residuePalette
    (enc[RightCarryLabel.joined s]).word (Fin.append (enc[s.val.1]).word (enc[s.val.2]).word)
    (enc[RightCarryLabel.joined s]).currents (Fin.append (enc[s.val.1]).currents (enc[s.val.2]).currents) :=
  ((C.originalSplitRectangle DL DR s).retypeOutputCut (C.pairEncoding_arity DL DR s)).castWordsAndCurrents
    rfl (C.pairEncoding_word DL DR s) rfl (C.pairEncoding_currents DL DR s)

/-- The table of the paid split rectangle at a concatenated output word equals the table of the
    original split rectangle at the recast word. -/
theorem paidSplitRectangle_table (x : Fin (enc[RightCarryLabel.joined s]).arity → Colour)
    (a : Fin (enc[s.val.1]).arity → Colour) (b : Fin (enc[s.val.2]).arity → Colour) :
    (C.paidSplitRectangle DL DR s).table (Fin.append a b) x =
      (C.originalSplitRectangle DL DR s).table
        (Fin.append a (b ∘ Fin.cast (retypeStartEncoding_arity s.property.symm (enc[s.val.2])))) x := by
  rw [paidSplitRectangle,table_castWordsAndCurrents,retypeOutputCut_table]
  exact congrArg (fun out => (C.originalSplitRectangle DL DR s).table out x)
    (cast_append_output a b (retypeStartEncoding_arity s.property.symm (enc[s.val.2])))

open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

local notation "receipt" => NativeSourceOneRoster.completedFixedCouponReceipt
  (C.generatorRoster DL DR) (C.numberedGeneratorCoupons DL DR) index[s]

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
