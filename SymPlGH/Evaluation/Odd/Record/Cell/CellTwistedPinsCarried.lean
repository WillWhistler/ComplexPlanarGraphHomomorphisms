module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwistedPins
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPinsCarried
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The twisted pins of the cell cross the images of a new code carried by its line (Lemmas 13.19 and 15.17)

Lemmas 13.19, 15.16 and 15.17 (an old passage can move points).

The twisted pins `F_s` of the cell (as in `RNatCell.cellTwistedPins_placeFactors`, on the fused datum with the bent
wire adjoined) cross the factors `R(c y_z)` of the images of a new code `t` at a place of its sort carried by the
conjugate entries of the passage of the last two slots through `t`:
`F_s R(c y_z) = Σ_(x, s') conj P_t((z, e s), (e s', x)) R(c y_x) F_(s')`, for every central `c`
(`RNatCell.cellTwistedPins_cross`).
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

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped Notation.Rj

/-- **The twisted pins of the cell cross the factors of a new code carried by its line** (Lemmas 13.19 and 15.17):
`F_s R(c y_z) = Σ_(x, s') conj P_t((z, e s), (e s', x)) R(c y_x) F_(s')` for a central `c`, with `y` the lifts of the
images of the points of `t` at a place of its sort and `P_t` the passage of the last two slots through `t`. -/
theorem cellTwistedPins_cross (hP : ∀ s, (N.family.code s).P = 1) (t : N.τ) (x₀ : Cd.X (Sum.inr t))
    {c : (Rj).Reg → X.L.K} (hc : (Rj).IsCentral c)
    (y : (N.family.code (Sum.inr t)).H → (Rj).Reg → X.L.K)
    (hy : ∀ h r, X.L.complexEmbedding (y h r) = R'.image ⟨Sum.inr t, h⟩ ⟨Sum.inr t, x₀⟩ r ())
    (g : (Rj).Perms) (s : oneSlotPt S) (z : (N.G.code t).H) :
    rightMulM (show Matrix (Rj).Reg ((Rj).Reg × (Rj).Reg) ℂ from Cd.compMul R'.ι)
        (((Rj).slotAction g).map X.L.complexEmbedding *ᵥ
        fun r => ((FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K *
          pairPinCol Y.O.res (cellPairEquiv Y s)) r ()) *
        ((Rj).rightMul ((Rj).prod c (y z))).map X.L.complexEmbedding =
      ∑ x, ∑ s', star (S.outer.framePassage (N.newCodeCarrier t) (Fine.lastTwo Y.O.sort)
          (z, cellPairEquiv Y s) (cellPairEquiv Y s', x)) •
        (((Rj).rightMul ((Rj).prod c (y x))).map X.L.complexEmbedding *
          rightMulM (show Matrix (Rj).Reg ((Rj).Reg × (Rj).Reg) ℂ from Cd.compMul R'.ι)
            (((Rj).slotAction g).map X.L.complexEmbedding *ᵥ
            fun r => ((FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K *
              pairPinCol Y.O.res (cellPairEquiv Y s')) r ())) := by
  kernel_exact cellJ_pinsCross N R' Y.O X E hP t x₀ hc y hy (cellPairEquiv Y) g s z

end RNatCell

end SymPlGH.Evaluation.Odd.Record
