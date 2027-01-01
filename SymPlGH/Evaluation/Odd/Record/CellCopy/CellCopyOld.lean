module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairWords
public import SymPlGH.Evaluation.Odd.Record.FamVacProjRule
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOldCable
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacFamily
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The old cable of the vacuum lift of a cell through a word with its factors at their own position pairs
(Section 15)

See Section 15.

At the cell of a support pair (`RNatCell`), on the chain datum of the cell `c₀ = (lastSlotL, lastSlotR)` with the
letters of all the shores (`famExt`) and the realized alphabet of the probes and the vacuum lifts of all the shores
(`famVacAlphabet`):

* `cellPair₀`: the position pair of the cell;
* `copyBase`, `copyTransport`, `copyAppendEquiv`: the base word of a word over the alphabet of all the shores, the
  transport of a map of such words to the openings of the base words, and the coordinates of the base word of a
  tensor product;
* `copyStrand x`: the strand of the vacuum lift of the cell of side `x` (the lift at the shore `cellLiftSide c₀ x`),
  with its passages through every word over the alphabet of all the shores;
* `copyLiftLetter x`: the letter of that lift, the letter `cellLiftLetter x` of the cell carried to `c₀`;
* `copyLetterPass`, `copyFramePass`, `copyFramePassW`, `copyOld x U`: **the old cable of the vacuum lift of the cell
  through a word `U` of all the shores**, `Ĉ * Π_X` as `cellOld`; at `U = cellCopyWord …` (each factor at its own
  position pair) it is the copy of Lemma 15.17 for the tuple of the pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The adjoint of the passage of a detector through an object.** -/
def detectorPassAdj (X : Pair.DetectorPassage d) (T : C) : T ⊗ X.obj ⟶ X.obj ⊗ T := d.adjoint (X.pass T)

/-- The adjoint of the passage of a detector, then the passage, is the identity. -/
theorem detectorPassAdj_pass (X : Pair.DetectorPassage d) (T : C) :
    detectorPassAdj X T ≫ X.pass T = 𝟙 (T ⊗ X.obj) :=
  X.unitary T

/-- The passage of a detector, then its adjoint, is the identity. -/
theorem pass_detectorPassAdj (X : Pair.DetectorPassage d) (T : C) :
    X.pass T ≫ detectorPassAdj X T = 𝟙 (X.obj ⊗ T) :=
  X.unitary' T

end Generic

section GenericPass

variable {Ca : Type*} [Category Ca] [MonoidalCategory Ca] [Preadditive Ca] [Linear ℂ Ca] [MonoidalPreadditive Ca]
  [MonoidalLinear ℂ Ca] {La : Type} {fa : La → Ca} {k : ℕ} {Wd : Type}
  (Yt : Wd → Type) (bw : Detectors.Alpha.AWords fa → Wd)

/-- **A transported passage read on the pairs of coordinates of the factors**, in the coordinates
`(T × Yw) × Xc ← T × (Xc × Yw)`: the transport `T(p U)` of a passage `p U : Z ⊗ U ⟶ U ⊗ Z`, the coordinates of the
base word of a tensor product being the pairs of coordinates of the factors (`ae`). -/
def pairsLetterPass
    (T : ∀ {U W : Detectors.Alpha.AWords fa}, (U ⟶ W) → Matrix (Fin k × Yt (bw W)) (Fin k × Yt (bw U)) ℂ)
    (ae : ∀ A B : Detectors.Alpha.AWords fa, Yt (bw (A ⊗ B)) ≃ Yt (bw A) × Yt (bw B))
    (Z : Detectors.Alpha.AWords fa) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z) (U : Detectors.Alpha.AWords fa) :
    Matrix ((Fin k × Yt (bw U)) × Yt (bw Z)) (Fin k × (Yt (bw Z) × Yt (bw U))) ℂ :=
  (T (p U)).submatrix ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (ae U Z).symm))
    ((Equiv.refl _).prodCongr (ae Z U).symm)

end GenericPass


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The position pair of the cell**: the slot of sort `false` and the slot of sort `true` of the last pair. -/
def cellPair₀ : Fin (Y.M.outerFamily.slotCount Y.O.sort false) × Fin (Y.M.outerFamily.slotCount Y.O.sort true) :=
  (Y.lastSlotL, Y.lastSlotR)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY

/-- **The base word of a word over the alphabet of all the shores**: the base word of its realization in the words
in `W` and `Wᵛ`. -/
abbrev copyBase (U : Detectors.Alpha.AWords (FObjY)) : Word (ShoreCharged ⊕ Bool) :=
  ReadWords.baseWord (Sum.elim (fun a => ((FRngY) a).base) ReadWords.ProjLetter.base)
    ((FExtY).wordObj ((FAlphY).rword U))

open scoped Notation.FBaseY

/-- **The transport of a map of words over the alphabet of all the shores to the openings of the base words**
(Lemma 15.17 of the base change), as `cellTransport`. -/
def copyTransport {U W : Detectors.Alpha.AWords (FObjY)} (g : U ⟶ W) :
    Matrix (Fin Y.O.k × Fine.wordTy (YB) ((FBaseY) W)) (Fin Y.O.k × Fine.wordTy (YB) ((FBaseY) U)) ℂ :=
  BimCat.mat (Fine.wordTransport Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _ _
    (ReadWords.extHom (fun a => ((FRngY) a).j) ((FAlphY).realize g.hom)).hom)

open scoped Notation.FCTY

/-- **The coordinates of the base word of a tensor product of words over the alphabet of all the shores**: the pairs
of coordinates of the base words of the factors. -/
def copyAppendEquiv (U U' : Detectors.Alpha.AWords (FObjY)) :
    Fine.wordTy (YB) ((FBaseY) (U ⊗ U')) ≃ Fine.wordTy (YB) ((FBaseY) U) × Fine.wordTy (YB) ((FBaseY) U') :=
  wireAppendEquiv (FExtY) (YB) (Sum.elim (fun a => ((FRngY) a).base) ReadWords.ProjLetter.base)
    ((FAlphY).rword U) ((FAlphY).rword U')

/-- **The strand of the vacuum lift of the cell of side `x`** (the lift at the shore `cellLiftSide c₀ x`), with its
passages through the words over the alphabet of all the shores (Section 15). -/
abbrev copyStrand (x : Bool) :=
  Detectors.Alpha.liftStrand (D := FExtY) (S := FSidesY) (side := id) (fun k => ((FUnitY) k).toReal)
    (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract) (FFixY) (FHutY) (FLawY)
    (cellLiftSide Y.M Y.O (cellPair₀ Y) x)

/-- **The letter of the vacuum lift of the cell of side `x`** among the letters of all the shores. -/
abbrev copyLiftLetter (x : Bool) : Detectors.Alpha.AWords (FObjY) :=
  FreeMonoidalCategory.of (Sum.inr (Sum.inr (cellLiftSide Y.M Y.O (cellPair₀ Y) x)))

/-- The letter of the lift of the cell is the letter of the lift of the cell carried to the pair of the cell. -/
theorem copyLiftLetter_eq (x : Bool) :
    copyLiftLetter Y x = cellWordAtPair Y.M Y.O (cellPair₀ Y) (FreeMonoidalCategory.of (Sum.inr (Sum.inr x))) :=
  rfl

/-- **The passage of the strand of the vacuum lift `x` of the cell through a word of all the shores**, as a map of
words over the alphabet of all the shores (Lemma 15.16). -/
def copyStrandPassF (x : Bool) (U : Detectors.Alpha.AWords (FObjY)) :
    copyLiftLetter Y x ⊗ U ⟶ U ⊗ copyLiftLetter Y x :=
  (copyStrand Y x).pass U

/-- **The adjoint of the passage of the strand of the vacuum lift `x` of the cell through a word of all the
shores**. -/
def copyStrandPassFAdj (x : Bool) (U : Detectors.Alpha.AWords (FObjY)) :
    U ⊗ copyLiftLetter Y x ⟶ copyLiftLetter Y x ⊗ U :=
  detectorPassAdj (copyStrand Y x) U

/-- The passage of the strand of the vacuum lift through a word is unitary: its adjoint, then the passage, is the
identity. -/
theorem copyStrandPassF_unitary (x : Bool) (U : Detectors.Alpha.AWords (FObjY)) :
    copyStrandPassFAdj Y x U ≫ copyStrandPassF Y x U = 𝟙 (U ⊗ copyLiftLetter Y x) :=
  detectorPassAdj_pass (copyStrand Y x) U

/-- The passage of the strand of the vacuum lift through a word is unitary: the passage, then its adjoint, is the
identity. -/
theorem copyStrandPassF_unitary' (x : Bool) (U : Detectors.Alpha.AWords (FObjY)) :
    copyStrandPassF Y x U ≫ copyStrandPassFAdj Y x U = 𝟙 (copyLiftLetter Y x ⊗ U) :=
  pass_detectorPassAdj (copyStrand Y x) U

/-- The passage of the strand of the vacuum lift through a tensor product of words is the cable of its passages
through the factors. -/
theorem copyStrandPassF_tensor (x : Bool) (U U' : Detectors.Alpha.AWords (FObjY)) :
    copyStrandPassF Y x (U ⊗ U') = (α_ (copyLiftLetter Y x) U U').inv ≫ (copyStrandPassF Y x U ▷ U') ≫
      (α_ U (copyLiftLetter Y x) U').hom ≫ (U ◁ copyStrandPassF Y x U') ≫ (α_ U U' (copyLiftLetter Y x)).inv :=
  (copyStrand Y x).tensor U U'

/-- **The transported passage of a strand `Z` through a word of all the shores** (`Ĉ`), the passages `p`, in the
coordinates `(T × Yw) × Xc ← T × (Xc × Yw)`. -/
def strandCopyLetterPass (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (U : Detectors.Alpha.AWords (FObjY)) :
    Matrix ((Fin Y.O.k × Fine.wordTy (YB) ((FBaseY) U)) × Fine.wordTy (YB) ((FBaseY) Z))
      (Fin Y.O.k × (Fine.wordTy (YB) ((FBaseY) Z) × Fine.wordTy (YB) ((FBaseY) U))) ℂ :=
  pairsLetterPass (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y) Z p U

/-- **A strand `Z` passing the old regular frame** (`Π_X`): the adjoint of the passage of the old regular frame
through the carrier of the base word of `Z`. -/
def strandCopyFramePass (Z : Detectors.Alpha.AWords (FObjY)) :
    Matrix (Fin Y.O.k × Fine.wordTy (YB) ((FBaseY) Z)) (Fine.wordTy (YB) ((FBaseY) Z) × Fin Y.O.k) ℂ :=
  (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) Z)) Y.O.sort Y.O.res.ι)ᴴ

/-- **A strand passing the old regular frame beside a word**: `Π_X ⊗ 1`, reassociated. -/
def strandCopyFramePassW (Z U : Detectors.Alpha.AWords (FObjY)) :
    Matrix (Fin Y.O.k × (Fine.wordTy (YB) ((FBaseY) Z) × Fine.wordTy (YB) ((FBaseY) U)))
      (Fine.wordTy (YB) ((FBaseY) Z) × (Fin Y.O.k × Fine.wordTy (YB) ((FBaseY) U))) ℂ :=
  (strandCopyFramePass Y Z ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((FBaseY) U)) (Fine.wordTy (YB) ((FBaseY) U)) ℂ)).submatrix
    (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm

/-- **The old cable of a strand `Z` through a word of all the shores** (Section 15): the strand passing the old
regular frame, then the word, `Ĉ * Π_X`. -/
def strandCopyOld (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z) (U : Detectors.Alpha.AWords (FObjY)) :
    Matrix ((Fin Y.O.k × Fine.wordTy (YB) ((FBaseY) U)) × Fine.wordTy (YB) ((FBaseY) Z))
      (Fine.wordTy (YB) ((FBaseY) Z) × (Fin Y.O.k × Fine.wordTy (YB) ((FBaseY) U))) ℂ :=
  strandCopyLetterPass Y Z p U * strandCopyFramePassW Y Z U

/-- **The transported passage of the strand of the vacuum lift `x` of the cell through a word of all the shores**
(`Ĉ`), in the coordinates `(T × Yw) × Xc ← T × (Xc × Yw)`. -/
abbrev copyLetterPass (x : Bool) (U : Detectors.Alpha.AWords (FObjY)) :
    Matrix ((Fin Y.O.k × Fine.wordTy (YB) ((FBaseY) U)) × Fine.wordTy (YB) ((FBaseY) (copyLiftLetter Y x)))
      (Fin Y.O.k × (Fine.wordTy (YB) ((FBaseY) (copyLiftLetter Y x)) × Fine.wordTy (YB) ((FBaseY) U))) ℂ :=
  strandCopyLetterPass Y (copyLiftLetter Y x) (copyStrandPassF Y x) U

/-- **The lift passing the old regular frame** (`Π_X`): the adjoint of the passage of the old regular frame through
the carrier of the base word of the lift. -/
abbrev copyFramePass (x : Bool) :
    Matrix (Fin Y.O.k × Fine.wordTy (YB) ((FBaseY) (copyLiftLetter Y x)))
      (Fine.wordTy (YB) ((FBaseY) (copyLiftLetter Y x)) × Fin Y.O.k) ℂ :=
  strandCopyFramePass Y (copyLiftLetter Y x)

/-- **The lift passing the old regular frame beside a word**: `Π_X ⊗ 1`, reassociated. -/
abbrev copyFramePassW (x : Bool) (U : Detectors.Alpha.AWords (FObjY)) :
    Matrix (Fin Y.O.k × (Fine.wordTy (YB) ((FBaseY) (copyLiftLetter Y x)) × Fine.wordTy (YB) ((FBaseY) U)))
      (Fine.wordTy (YB) ((FBaseY) (copyLiftLetter Y x)) × (Fin Y.O.k × Fine.wordTy (YB) ((FBaseY) U))) ℂ :=
  strandCopyFramePassW Y (copyLiftLetter Y x) U

/-- **The old cable of the vacuum lift `x` of the cell through a word of all the shores** (Section 15):
the lift passing the old regular frame, then the word, `Ĉ * Π_X`. At `U = cellCopyWord …` it is the copy at the
tuple of position pairs of the factors. -/
abbrev copyOld (x : Bool) (U : Detectors.Alpha.AWords (FObjY)) :
    Matrix ((Fin Y.O.k × Fine.wordTy (YB) ((FBaseY) U)) × Fine.wordTy (YB) ((FBaseY) (copyLiftLetter Y x)))
      (Fine.wordTy (YB) ((FBaseY) (copyLiftLetter Y x)) × (Fin Y.O.k × Fine.wordTy (YB) ((FBaseY) U))) ℂ :=
  strandCopyOld Y (copyLiftLetter Y x) (copyStrandPassF Y x) U

end RNatCell

end SymPlGH.Evaluation.Odd.Record
