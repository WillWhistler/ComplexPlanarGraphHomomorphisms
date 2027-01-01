module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairReadAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetters
public import SymPlGH.Evaluation.Odd.Detectors.IsometryCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cable of a word of the cell through a tree of the letters `W`, `Wᵛ` (Lemma 15.17)

Lemma 15.17 (the passage of a word through a word is the cable of the passages through its
letters).

For a word `U` over the alphabet of the cell with a projection `e` and passages `π b` through the letters `W`, `Wᵛ`
(`LetterPasses`), the host cable through a tree of letters (`RNatCell.treeHostCab`) passes the letters one after the
other by the passages cut by the projection at the input, `(e ▷ W) ≫ π b`, with `ρ ≫ e ≫ λ⁻¹` through the unit; for
an idempotent projection it is fixed by the projection at its output (`RNatCell.treeHostCab_cut`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace WireTree

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {Pw : ObjectProperty 𝒞} [Pw.IsMonoidal]

/-- **The cable of passages of an object through the letters of a full monoidal subcategory**, through a tree of
letters: the given passage through the unit and through each letter, cabled through a tensor product. -/
def fullCable (ℓ : Bool → Pw.FullSubcategory) (U : 𝒞) (cu : U ⊗ 𝟙_ 𝒞 ⟶ 𝟙_ 𝒞 ⊗ U)
    (cl : ∀ b, U ⊗ (ℓ b).obj ⟶ (ℓ b).obj ⊗ U) : ∀ x : WireTree, U ⊗ (eval ℓ x).obj ⟶ (eval ℓ x).obj ⊗ U
  | .unit => cu
  | .letter b => cl b
  | .tensor x y => (α_ _ _ _).inv ≫ (fullCable ℓ U cu cl x ▷ (eval ℓ y).obj) ≫ (α_ _ _ _).hom ≫
      ((eval ℓ x).obj ◁ fullCable ℓ U cu cl y) ≫ (α_ _ _ _).inv

end WireTree

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.RY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

/-- **The passage of a word of the cell through a letter cut by its projection at the input**: `(e ▷ W) ≫ π b`. -/
def letterHostPass (b : Bool) :
    U ⊗ (FreeMonoidalCategory.of (Sum.inl b) : Detectors.Alpha.AWords (LObjY)) ⟶
      (FreeMonoidalCategory.of (Sum.inl b) : Detectors.Alpha.AWords (LObjY)) ⊗ U :=
  InducedCategory.homMk ((e.hom ▷ (ExtCY).letter b) ≫ (Pp.pass b).map)

/-- **The host cable of a word of the cell through a tree of letters**: through each letter the passage of the word
cut by its projection at the input, `(e ▷ W) ≫ π b`, cabled through the tree, with `ρ ≫ e ≫ λ⁻¹` through the
unit. -/
def treeHostCab : ∀ x : WireTree, U ⊗ ((RY).evalTree x).obj ⟶ ((RY).evalTree x).obj ⊗ U :=
  WireTree.fullCable (Pw := cellWireWords Y) (cellWireLetter Y) U ((ρ_ U).hom ≫ e ≫ (λ_ U).inv)
    (letterHostPass Y Pp)

/-- The host cable through the unit tree is the right unitor, `e` and the inverse left unitor. -/
theorem treeHostCab_unit : treeHostCab Y Pp .unit = (ρ_ U).hom ≫ e ≫ (λ_ U).inv := rfl

/-- The host cable through a letter is the letter passage. -/
theorem treeHostCab_letter (b : Bool) : treeHostCab Y Pp (.letter b) = letterHostPass Y Pp b := rfl

/-- The host cable through a tensor tree is the cable through the left tree followed by the cable
    through the right tree, with associators. -/
theorem treeHostCab_tensor (x y : WireTree) :
    treeHostCab Y Pp (.tensor x y) = (α_ _ _ _).inv ≫ (treeHostCab Y Pp x ▷ ((RY).evalTree y).obj) ≫
      (α_ _ _ _).hom ≫ (((RY).evalTree x).obj ◁ treeHostCab Y Pp y) ≫ (α_ _ _ _).inv := rfl

/-- **The host cable of a word with an idempotent projection is fixed by the projection at its output.** -/
theorem treeHostCab_cut (he : e ≫ e = e) : ∀ x : WireTree,
    treeHostCab Y Pp x ≫ (((RY).evalTree x).obj ◁ e) = treeHostCab Y Pp x
  | .unit => isoCable_cut_unit he
  | .letter b => InducedCategory.hom_ext (isoCable_cut_letter (congrArg InducedCategory.Hom.hom he) _ (Pp.natE b))
  | .tensor _ y => isoCable_cut_tensor _ (treeHostCab_cut he y)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
