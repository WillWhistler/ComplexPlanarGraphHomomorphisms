module

public import SymPlGH.Paper.Section15BundlesHostStrings
public import SymPlGH.Paper.Section15BundlesHostNaturalPair
public import SymPlGH.Evaluation.Odd.Codes.PassReindex
public import SymPlGH.Evaluation.Odd.Codes.FrameOldPass

/-!
# The reading at the pair of the cell commutes with the passage of a new code through the pair and the legs
(Lemmas 15.16, 15.17 and 15.57)

For a new code passing the old letters as a carrier `P_t` of the coarse codes and the letters of a list of the cell
by a passage `R_T` through the string `T` of its legs (in the coordinates of the base word), the passage of the code
through the last two old letters and then the carrier of the extra word is, in the coordinates of the place `𝒪` and
the legs, the successive passage `(1 ⊗ R_T)(τ^* ⊗ 1)` with `τ` the passage of the coarse codes through `P_t`
(`pairExtraPass_eq`). So the premise of `cellNatural_of_mixCarriers` at the code follows from the naturality of this
successive passage for the map of strings of the host map (`pairNatural_of_successive`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Chains SymPlGH.Even.Record
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **The passage of the coarse codes through a carrier at sorts equal to `false, true`** is the one at `bundleSort`,
on the tuples carried along the equality. -/
theorem framePassage_pairSort {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
    {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    {S : ChargedSupportInputs D period pair} {Z : Type} [Fintype Z] [DecidableEq Z] (Pc : S.outer.Carrier Z)
    {t : Fin 2 → Bool} (ht : t = ![false, true]) :
    S.outer.framePassage Pc t = (S.outer.framePassage Pc bundleSort).submatrix
      ((Equiv.refl Z).prodCongr ((pairTupEquiv S).trans (pairTupEquivAt ht)).symm)
      (((pairTupEquiv S).trans (pairTupEquivAt ht)).symm.prodCongr (Equiv.refl Z)) := by
  subst ht
  ext ⟨z, a⟩ ⟨a', z'⟩
  simp [pairTupEquivAt]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped RNatCell.Notation.YB RNatCell.Notation.LObjY RNatCell.Notation.AlphY RNatCell.Notation.EActY
  RNatCell.Notation.CTY RNatCell.Notation.CBaseY RNatCell.Notation.CRY

/-- **A base passes the old word of the last two slots of the cell** by the inverse of the passage of the coarse codes
at the place, in the coordinates of the place. -/
theorem oldPairPass_cell {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
    (Mx : FrobMixedCrossing S.outer.toFrob G) {Ω : Type} [Fintype Ω] [DecidableEq Ω] (Pc : S.outer.Carrier Ω) :
    FrobCodeFamily.wordPassOf (FrameChain.oldPassOf S.outer G Mx Pc) (CopyFrame.oldWord τ (Fine.lastTwo Y.O.sort)) =
      reindexCarrierPassage (cellPairWordEquiv Y G Mx) (S.outer.framePassage Pc bundleSort)ᴴ := by
  rw [FrameChain.wordPassOf_oldWord,
    framePassage_pairSort Pc (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec)]
  ext ⟨p, a⟩ ⟨a', p'⟩
  simp [reindexCarrierPassage, cellPairWordEquiv, cellTupEquiv, Matrix.conjTranspose_apply]

/-- **The premise of `cellNatural_of_mixCarriers` from the naturality of the successive passage** (Lemmas 15.16,
15.17 and 15.57): if every new code passes the letters of the lists of the cell by passages `R_T` through the strings of
their legs, and the successive passage `(1 ⊗ R_T)(τ^* ⊗ 1)` through the place and the legs is natural for the map of
strings of a host map, the reading of the map at the pair commutes with the passage of the code through the last two
old letters and then the carrier of the extra word. -/
theorem pairNatural_of_successive (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame pts rdr))
    (E : X.ExtendedReaders) (Pc : ∀ t, S.outer.Carrier (N.G.code t).H)
    (Rb : ∀ (t : N.τ) (T : List Bool), Matrix (strType q T × (N.G.code t).H) ((N.G.code t).H × strType q T) ℂ)
    (hext : ∀ t (U : Detectors.Alpha.AWords (LObjY)),
      (RNatCell.cellExtraCarrier Y N R' X E ((AlphY).rword U)).pass (Sum.inr t) =
        reindexCarrierPassage (cellBaseStrEquiv Y U).symm (Rb t (cellLegs ((AlphY).rword U))))
    {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W)
    (hnat : ∀ t, successiveCarrierPassage (S.outer.framePassage (Pc t) bundleSort)ᴴ (Rb t (cellLegs ((AlphY).rword W))) *
        ((1 : Matrix (N.G.code t).H (N.G.code t).H ℂ) ⊗ₖ cellHost_stringMap Y g) =
      (cellHost_stringMap Y g ⊗ₖ (1 : Matrix (N.G.code t).H (N.G.code t).H ℂ)) *
        successiveCarrierPassage (S.outer.framePassage (Pc t) bundleSort)ᴴ (Rb t (cellLegs ((AlphY).rword U)))) :
    ∀ t a c, passageBlock (successiveCarrierPassage
        (FrobCodeFamily.wordPassOf (FrameChain.oldPassOf S.outer N.G N.mixed (Pc t))
          (CopyFrame.oldWord N.τ (Fine.lastTwo Y.O.sort)))
        ((RNatCell.cellExtraCarrier Y N R' X E ((AlphY).rword W)).pass (Sum.inr t))) a c *
          oldWordMat S.outer N.G N.mixed (Fine.lastTwo Y.O.sort) ((CRY) g) =
        oldWordMat S.outer N.G N.mixed (Fine.lastTwo Y.O.sort) ((CRY) g) *
          passageBlock (successiveCarrierPassage
            (FrobCodeFamily.wordPassOf (FrameChain.oldPassOf S.outer N.G N.mixed (Pc t))
              (CopyFrame.oldWord N.τ (Fine.lastTwo Y.O.sort)))
            ((RNatCell.cellExtraCarrier Y N R' X E ((AlphY).rword U)).pass (Sum.inr t))) a c := by
  intro t a c
  rw [oldPairPass_cell, hext, hext, successiveCarrierPassage_reindexCarriers, successiveCarrierPassage_reindexCarriers,
    FrameChain.passageBlock_reindexCarrierPassage, FrameChain.passageBlock_reindexCarrierPassage, oldWordMat_cellRead,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  exact (matrixCarrierNaturality_iff_block _ _ _).1 (hnat t) a c

end SymPlGH.Paper.Section15Steps
