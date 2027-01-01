module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellColumnPinned
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyRmul
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The copy of the centre at a slot in pinned copy form (Lemma 15.17)

Lemma 15.17 (the copy `√d_B Σ_{h,h'} (m^* η)(h, h') F(col h') ∘ r(γ_i(e_h))`), Lemma 15.17.

`RNatCell.unitValC_centreCopy_pinned`: **the value at the unit of the copy of the centre at the slot `i` is
`Σ_(h, h') (Σ_t R(K p_t) ⊗ ζ_(t, h')) (κ_(h, h') R(γ_i(e_h)) ⊗ 1)`**, `κ = √d_B (m^* η)(h, h')`: the copy form of the
copy, with pinned columns (`unitValC_realMat_centreCol`).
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

set_option maxHeartbeats 3200000 in
/-- **The copy of the centre at a slot in pinned copy form** (Lemma 15.17). -/
theorem unitValC_centreCopy_pinned (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    (Rn).unitValC (RLaws) (centreCopy E hK hO hF root i) =
      ∑ p : K.codeR.H × K.codeR.H,
        (∑ t, frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res t) ⊗ₖ
          Matrix.of fun z _ => K.rangeIso (t, wireEquiv Y N R' X E ((AlphY).rword U) z) p.2 :
          Matrix ((Rn).Reg × WordIdx (Rn).letterDim (((AlphY).rword U).map (X.cellWireLetter R' E)))
            ((Rn).Reg × WordIdx (Rn).letterDim []) ℂ) *
        ((X.L.complexEmbedding (root * (hF.vec p.1 p.2).choose) •
            ((Rn).rightMul (fun t => (hF.image i p.1 t).choose)).map X.L.complexEmbedding) ⊗ₖ
          (1 : Matrix (WordIdx (Rn).letterDim []) (WordIdx (Rn).letterDim []) ℂ)) := by
  rw [unitValC_centreCopy_rmul E hK hO hF root i]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [unitValC_realMat_centreCol Y N R' K X E hK hO p.2 (hF.col p.2), Matrix.smul_kronecker, Matrix.mul_smul]
  rfl

end SymPlGH.Evaluation.Odd.Record.RNatCell
