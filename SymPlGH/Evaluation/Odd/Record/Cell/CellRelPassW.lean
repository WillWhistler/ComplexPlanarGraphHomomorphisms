module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetters
public import SymPlGH.Evaluation.Odd.Record.RelPassLetters
public import SymPlGH.Evaluation.Odd.Record.Cell.CellKeptCarrier
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Codes.IndependentTwoSlot
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The relative unit of a code of the cell passes the letters `W`, `Wᵛ` as the pair of points (Lemma 15.17)

Lemma 15.17 (the bundle over the one-slot algebra `A` and its relative unit, with the passage equation
on the common slot; the half-passages of the bundles through `V` and `Vᵛ`; the
physical legs are words on `W_1` and `W_{N−1}`).

For a code of the cell given on a word `U` with passages through the letters (`LetterPasses`), the half-passage through
the letter `W` or `Wᵛ` carries the unit read at each pair of points of the last two slots as the pair of points passes
the carrier of the letter (`letterTq_relPair`, on the pairs of outer points). In the orthonormal coordinates of the
range of the code (`CellWordCode.rangeIso`) the relative unit `relR` is natural for the compressed half-passage and the
passage of the pair of points (`CellWordCode.passW_relR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Detectors.Alpha
open scoped Kronecker

/-- A passage reindexed along the identities is itself. -/
theorem reindexBoth_refl {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    (c : Matrix (Y × U) (U × Y) ℂ) : reindexBoth (Equiv.refl Y) (Equiv.refl U) c = c := by
  ext ⟨y, a⟩ ⟨a', y'⟩
  rfl

/-- **Naturality read on new coordinates of the passing code of the source.** -/
theorem passNatural_reindex_source {Y U U' V : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]
    [Fintype U'] [DecidableEq U'] [Fintype V] [DecidableEq V] {src : Matrix (Y × U) (U × Y) ℂ}
    {tgt : Matrix (Y × V) (V × Y) ℂ} {M : Matrix V U ℂ} (h : MatrixPassNatural src tgt M) (eU : U' ≃ U) :
    MatrixPassNatural (src.submatrix ((Equiv.refl Y).prodCongr eU) (eU.prodCongr (Equiv.refl Y))) tgt
      (M.submatrix id eU) := by
  have h' := Codes.matrixPassNatural_reindex (Equiv.refl Y) eU (Equiv.refl V) h
  rw [reindexBoth_refl] at h'
  exact h'

/-- Naturality for a source given by an equal matrix. -/
theorem passNatural_of_eq_source {Y U V : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [Fintype V]
    {src src' : Matrix (Y × U) (U × Y) ℂ} {tgt : Matrix (Y × V) (V × Y) ℂ} {M : Matrix V U ℂ}
    (h : MatrixPassNatural src tgt M) (e : src = src') : MatrixPassNatural src' tgt M :=
  e ▸ h

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY Notation.TUPY Notation.PTE

section Passes

variable {U : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))} {e Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U}
  {mu : aread (AlphY).obj U ⊗ aread (AlphY).obj U ⟶ aread (AlphY).obj U} {u : 𝟙_ _ ⟶ aread (AlphY).obj U}

/-- **The half-passage through a letter carries the unit read at each pair of points as the pair passes the letter**
(Lemma 15.17), on the pairs of outer points and the carrier `W_1` of `W` or `W_{N−1}` of `Wᵛ`. -/
theorem letterTq_relPair (P : LetterPasses (AlphY) U e Pi mu u) (hu : u ∈ (EActY).actual) (b : Bool) :
    MatrixPassNatural (pairPassage (chargedDCarrier period S.V S.W (shoreDLetter period (wireLetter b))))
      (letterTq Y P b) ((cellUnitRead Y u * (CodeFamily.Carrier.rightUnitorMat TUPY)ᴴ).submatrix id (PTE)) := by
  cases b
  · exact passNatural_of_eq_source (passNatural_reindex_source (letterT_rel Y P false hu) (PTE))
      ((framePassage_pairTupEquivAt (cell_last_two Y) _).trans (congrArg pairPassage (wireLetter_car Y false)))
  · exact passNatural_of_eq_source (passNatural_reindex_source (letterT_rel Y P true hu) (PTE))
      ((framePassage_pairTupEquivAt (cell_last_two Y) _).trans (congrArg pairPassage (wireLetter_car Y true)))

end Passes

namespace CellWordCode

variable {Y} {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-- **The relative unit of a code of the cell on its range** (Lemma 15.17): the
unit read at each pair of outer points, in the orthonormal coordinates of the range. -/
def relR : Matrix (Fin K.code.P.rank) (S.outer.X false × S.outer.X true) ℂ :=
  K.rangeIsoᴴ * (show Matrix K.code.H (S.outer.X false × S.outer.X true) ℂ from
    (cellUnitRead Y u.hom * (CodeFamily.Carrier.rightUnitorMat TUPY)ᴴ).submatrix id (PTE))

/-- **The relative unit of a code on its range is natural for the compressed half-passage through a letter and the
passage of the pair of points** (Lemma 15.17). -/
theorem passW_relR {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U}
    (P : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (b : Bool) :
    MatrixPassNatural (pairPassage (chargedDCarrier period S.V S.W (shoreDLetter period (wireLetter b))))
      (K.code.compressPass K.rangeIso (letterTq Y P b)) K.relR :=
  compress_rel K.rangeIso_iso K.rangeIso_range (letterTq_support Y P K.he b) (letterTq_relPair Y P K.hu b)

end CellWordCode

end RNatCell

end SymPlGH.Evaluation.Odd.Record
