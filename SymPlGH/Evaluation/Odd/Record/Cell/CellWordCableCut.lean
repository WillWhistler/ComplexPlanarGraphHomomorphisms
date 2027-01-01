module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWordCable
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The cable of the passages of a word through the realization word of another (Lemma 15.17)

Lemma 15.17 (the passage of a word through a word is the cable of the passages through its
letters), Lemma 15.17 (the crossing `r_(J,C)` of a pair through the third letter).

`realNatAt_of_wordCable`: a map `V ⊗ U ⟶ U ⊗ V` that the realization of `U` into the word of its realization list
carries to the cable of the passages of `V` through the letters is realized at the record as the letter cable of the
realized passages of `V` through the record word of `U`, between the realized identities of `U` and `V`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section PairCable

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]

/-- **A map carried by an inclusion to a cable carries the pair crossing to the cable of the pair**: if
`(A ◁ ι) H = S (ι ▷ A)`, then `((A ⊗ A) ◁ ι)` carries the crossing `α (A ◁ S) α⁻¹ (S ▷ A) α` of the pair to the
cables `α (A ◁ H) α⁻¹ (H ▷ A) α` of its two letters. -/
theorem pairCable_restrict {A W : 𝒞} (ι : A ⟶ W) (H : A ⊗ W ⟶ W ⊗ A) (S : A ⊗ A ⟶ A ⊗ A)
    (h : (A ◁ ι) ≫ H = S ≫ (ι ▷ A)) :
    ((A ⊗ A) ◁ ι) ≫ (α_ A A W).hom ≫ (A ◁ H) ≫ (α_ A W A).inv ≫ (H ▷ A) ≫ (α_ W A A).hom =
      ((α_ A A A).hom ≫ (A ◁ S) ≫ (α_ A A A).inv ≫ (S ▷ A) ≫ (α_ A A A).hom) ≫ (ι ▷ (A ⊗ A)) := by
  rw [MonoidalCategory.associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h,
    MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.associator_inv_naturality_middle_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, h, MonoidalCategory.comp_whiskerRight_assoc,
    MonoidalCategory.associator_naturality_left]
  simp only [Category.assoc]

end PairCable

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end RecordDatum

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
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.crWord


/-! ### The cable of a pair through a list -/

section Pair

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

end Pair

variable {U V : Detectors.Alpha.AWords (LObjY)} {eV : V ⟶ V}
  {P : ∀ b : Bool, V ⊗ wireLetterWord Y b ⟶ wireLetterWord Y b ⊗ V}
  (heV : eV.hom ∈ (EActY).actual) (hP : ∀ b, (P b).hom ∈ (EActY).actual)

/-! ### The crossing of a pair through a word carried to the cable of the pair -/

section PairCross

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

end PairCross

end RNatCell

end SymPlGH.Evaluation.Odd.Record
