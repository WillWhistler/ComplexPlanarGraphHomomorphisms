module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCup
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCupTransport
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCapTransport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized cup and cap of the wire of the cell as opened cups of the record (Lemma 15.16)

Lemma 15.16 (the cups and caps of the wire), Section 15 (the genuine dual and its
cup), Lemma 15.17 (the realization at the record).

At the datum with the wire, the record cup of a letter of the cell is `δ` in the coordinates of its charged letter
(`cellWire_cup_emb_true`, `cellWire_cup_emb_false`: the genuine cups of the charged datum). So, in these coordinates
(`cellCupCoord`, `cellCupDualCoord`), the realization of the cup `𝟙 → Wᵛ W` of the wire of the cell is the opened cup of the
letter `Wᵛ` (`realNatAt_cellCupW`) and the realization of the adjoint of the cap `W Wᵛ → 𝟙` is the opened cup of the
letter `W` (`realNatAt_cellCapW_adj`), from their transports `1 ⊗ δ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Symmetric (sepMorW)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.Rb_3
  Notation.lawsb_3 Notation.Z1 Notation.cw

/-- **The record cup of the letter `Wᵛ` of the cell is `δ`** in the coordinates of the charged letters. -/
theorem cellWire_cup_emb_true (y₁ : Fin ((Rn).letterDim (cw true)))
    (y₂ : Fin ((Rn).letterDim (cw false))) :
    X.L.complexEmbedding ((Rn).cup (cw true) (y₁, (y₂, ())) ()) =
      if X.cellWireCoord R' E true y₁ = X.cellWireCoord R' E false y₂ then 1 else 0 := by
  have h := X.hf _ (ComplexRecordData.cup_mem _
    (Charged.ddual period (Charged.dletter period false (ExpansionTable.pairDegV period false))) (y₁, (y₂, ())) ())
  refine h.trans ((chargedResolvedInputs_cups (slots := fun s => Fintype.card (Cd.X s)) (k := k') period
    (recordPresentation D X.ι) (recordPalette D period X.ι) X.fields X.block
    X.invRoot X.seed N.letterSort (pointReaders R'.toSlotFrame pts rdr) _ y₁ y₂).trans ?_)
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.ext (congrArg Fin.val h1).symm) h2
  · exact absurd (Fin.ext (congrArg Fin.val h2).symm) h1
  · rfl

/-- **The record cup of the letter `W` of the cell is `δ`** in the coordinates of the charged letters. -/
theorem cellWire_cup_emb_false (y₁ : Fin ((Rn).letterDim (cw false)))
    (y₂ : Fin ((Rn).letterDim (cw true))) :
    X.L.complexEmbedding ((Rn).cup (cw false) (y₁, (y₂, ())) ()) =
      if X.cellWireCoord R' E false y₁ = X.cellWireCoord R' E true y₂ then 1 else 0 := by
  have h := X.hf _ (ComplexRecordData.cup_mem _
    (Charged.dletter period false (ExpansionTable.pairDegV period false)) (y₁, (y₂, ())) ())
  refine h.trans ((chargedResolvedInputs_cups (slots := fun s => Fintype.card (Cd.X s)) (k := k') period
    (recordPresentation D X.ι) (recordPalette D period X.ι) X.fields X.block
    X.invRoot X.seed N.letterSort (pointReaders R'.toSlotFrame pts rdr) _ y₁ y₂).trans ?_)
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.ext (congrArg Fin.val h1).symm) h2
  · exact absurd (Fin.ext (congrArg Fin.val h2).symm) h1
  · rfl

/-- Coordinates of the record word of `Wᵛ W`. -/
abbrev cellCupCoord : WordIdx (Rn).letterDim [cw true, (Rn).dual (cw true)] ≃ (Fin q × (Fin q × Unit)) :=
  (X.cellWireCoord R' E true).prodCongr ((X.cellWireCoord R' E false).prodCongr (Equiv.refl Unit))

/-- The record cup of `Wᵛ` in the coordinates of the charged letters is the coordinate copairing. -/
theorem cup_cellCoord : ∀ (v : WordIdx (Rn).letterDim [cw true, (Rn).dual (cw true)])
    (w : WordIdx (Rn).letterDim []),
    X.L.complexEmbedding ((Rn).cup (cw true) v w) = cellCupMat (q := q) (cellCupCoord N R' X E v) w := by
  intro v w
  exact (cellWire_cup_emb_true N R' X E v.1 v.2.1).trans (cellCupMat_apply _ _).symm

/-- **The cup of the wire of the cell is realized as the opened cup of the letter `Wᵛ`**, in the coordinates of the
charged letters. -/
theorem realNatAt_cellCupW :
    realNatAt Y N R' X E hK hO (cellCupW Y) (ExtCY).cup_actual (Z1) (cellCupCoord N R' X E) =
      RecordDatum.ocup (RLaws) (cw true) :=
  realNatAt_eq_ocup Y N R' X E hK hO (g := cellCupW Y) (ExtCY).cup_actual (cw true) (cellCupCoord N R' X E)
    (cellTransport_cellCupW Y) (cup_cellCoord N R' X E)

/-- Coordinates of the record word of `W Wᵛ`. -/
abbrev cellCupDualCoord : WordIdx (Rn).letterDim [cw false, (Rn).dual (cw false)] ≃ (Fin q × (Fin q × Unit)) :=
  (X.cellWireCoord R' E false).prodCongr ((X.cellWireCoord R' E true).prodCongr (Equiv.refl Unit))

/-- The record cup of `W` in the coordinates of the charged letters is the adjoint pairing. -/
theorem cupDual_cellCoord : ∀ (v : WordIdx (Rn).letterDim [cw false, (Rn).dual (cw false)])
    (w : WordIdx (Rn).letterDim []),
    X.L.complexEmbedding ((Rn).cup (cw false) v w) = (cellCapMat (q := q))ᴴ (cellCupDualCoord N R' X E v) w := by
  intro v w
  refine (cellWire_cup_emb_false N R' X E v.1 v.2.1).trans ?_
  rw [Matrix.conjTranspose_apply, cellCapMat_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1 h2
  · exact absurd h2 h1
  · simp

/-- **The adjoint of the cap of the wire of the cell is realized as the opened cup of the letter `W`**, in the
coordinates of the charged letters. -/
theorem realNatAt_cellCapW_adj :
    realNatAt Y N R' X E hK hO ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellCapW Y))
      ((EActY).adjoint_mem (ExtCY).cap_actual) (Z1) (cellCupDualCoord N R' X E) =
      RecordDatum.ocup (RLaws) (cw false) := by
  have hCT : (CTY) ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellCapW Y)) =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (cellCapMat (q := q))ᴴ := by
    rw [cellTransport_adjoint, cellTransport_cellCapW]
    exact (Matrix.conjTranspose_kronecker _ _).trans (by rw [Matrix.conjTranspose_one])
  exact realNatAt_eq_ocup Y N R' X E hK hO
    (g := (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellCapW Y))
    ((EActY).adjoint_mem (ExtCY).cap_actual) (cw false) (cellCupDualCoord N R' X E) hCT (cupDual_cellCoord N R' X E)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
