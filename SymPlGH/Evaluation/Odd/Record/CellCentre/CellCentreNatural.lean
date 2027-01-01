module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreBimod
public import SymPlGH.Evaluation.Odd.Codes.FrameChainNewImage
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The copy of the centre is a bimodule map when its word vector is central (Lemma 15.17)

Lemma 15.17 (the lifted block unit `p̂_i` as an opened bimodule map), Lemma 13.19 and Section 15.

The image `γ_i(e_h)` of each coordinate of the centre at the slot `i` is the element of the new places at the column
`n_h` of its slot embedding into the new word (`centreImageCol_eq_newElt`), so the matrix of the copy `c_i` between
the openings of the empty word and of the host word is a copy form indexed by pairs. The opening of the empty word
has one coordinate and the passage of the regular frame through it is the literal exchange (`wirePassOf_nil`). So the
copy is an opened bimodule map as soon as its word vector `Σ_{h,h'} c (m^* η)(h,h') (n_h ⊗ ι) col_{h'}(u ⊗ 1)` on
the frame word is central for the cable of the carrier of the host word (`CentreCentral`,
`obimod_centreCopy_of_centreCentral`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix MulOpposite
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open SymPlGH.Evaluation.Odd.Codes.CopyFrame (oldWord)
open SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily (mat)

namespace RNatCell

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.AlphY Notation.cw Notation.NW

/-- The opening of the empty word of the cell has one coordinate. -/
instance wireNilUnique : Unique (Fine.wordTy (YB) (wireBase Y [])) := inferInstanceAs (Unique Unit)

/-- **The passage of the regular frame through the carrier of the empty word is the literal exchange.** -/
theorem wirePassOf_nil :
    wirePassOf Y N R' X E [] = Matrix.of fun (p : Fine.wordTy (YB) (wireBase Y []) × Fin k')
      (q : Fin k' × Fine.wordTy (YB) (wireBase Y [])) => if p.2 = q.1 then (1 : ℂ) else 0 := by
  unfold wirePassOf
  rw [FrobCodeFamily.Coords.FrameResolution.carrierPass_ofEquiv]
  erw [FrobCodeFamily.Coords.FrameResolution.carrierPass_unitC]
  ext ⟨y, a⟩ ⟨c, y'⟩
  simp [reindexCarrierPassage]

/-- **The carrier of the host word**, read on the coordinates of its base word. -/
abbrev hostCarrier : N.family.Carrier (Fine.wordTy (YB) (wireBase Y ((AlphY).rword U))) :=
  (X.adjoinWireWordCarrier R' E false (((AlphY).rword U).map (cw))).ofEquiv
    (wireEquiv Y N R' X E ((AlphY).rword U)).symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
