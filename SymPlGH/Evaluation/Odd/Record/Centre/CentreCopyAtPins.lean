module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinned
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinFactorOrth
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The value of a copy of the centre indexed by the pins (Lemma 15.17)

Lemma 15.17.

The value at the unit of a copy of the centre as a sum over the pins and the centre points
(`unitValC_centreCopy_at_pins`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

open scoped Notation.LObjY Notation.AlphY Notation.YB

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc


variable {zs : N.τ} {hZ : N.G.code zs = K.codeR}

set_option maxHeartbeats 1600000 in
/-- The value at the unit of a copy of the centre indexed by the pins. -/
theorem unitValC_centreCopy_at_pins (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    (Rn).unitValC (RLaws) (centreCopy E hK hO hF root i) =
      ∑ p : K.codeR.H × K.codeR.H,
        (∑ s : oneSlotPt S, frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)) ⊗ₖ
          Matrix.of fun z _ => K.rangeIso (cellPairEquiv Y s, wireEquiv Y N R' X E ((AlphY).rword U) z) p.2 :
          Matrix ((Rn).Reg × WordIdx (Rn).letterDim (((AlphY).rword U).map (X.cellWireLetter R' E)))
            ((Rn).Reg × WordIdx (Rn).letterDim []) ℂ) *
        ((X.L.complexEmbedding (root * (hF.vec p.1 p.2).choose) •
            ((Rn).rightMul (fun t => (hF.image i p.1 t).choose)).map X.L.complexEmbedding) ⊗ₖ
          (1 : Matrix (WordIdx (Rn).letterDim []) (WordIdx (Rn).letterDim []) ℂ)) := by
  refine (unitValC_centreCopy_pinned Y N R' K X E hK hO hF root i).trans ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  exact congrArg (fun m => m *
      ((X.L.complexEmbedding (root * (hF.vec p.1 p.2).choose) •
          ((Rn).rightMul (fun t => (hF.image i p.1 t).choose)).map X.L.complexEmbedding) ⊗ₖ
          (1 : Matrix (WordIdx (Rn).letterDim []) (WordIdx (Rn).letterDim []) ℂ)))
    (Equiv.sum_comp (cellPairEquiv Y) (fun t =>
      frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res t) ⊗ₖ
        (Matrix.of fun (z : WordIdx (Rn).letterDim (((AlphY).rword U).map (X.cellWireLetter R' E)))
          (_ : WordIdx (Rn).letterDim []) => K.rangeIso (t, wireEquiv Y N R' X E ((AlphY).rword U) z) p.2))).symm

end SymPlGH.Evaluation.Odd.Record.RNatCell
