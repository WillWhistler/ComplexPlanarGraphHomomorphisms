module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTreeHostCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCupCore
public import SymPlGH.Evaluation.Odd.Structure.CableBraid
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The host cable of a word of the cell passes the cup of the wire (Lemma 15.17)

Lemma 15.17, Section 15 (the passages of a host through the cups of the letters).

In a monoidal category, passages `p`, `q` of `H` through `A`, `B` natural for a projection `e` of `H`, the passage
through `A` the mate of the passage through `B` across a cup `𝟙 → A B`: the cable of the passages cut by `e` at the
input, with `ρ ≫ e ≫ λ⁻¹` through the unit, passes the cup, the projection left behind (`cab_cut_cup_of_mate`). At a
word of the cell with an idempotent projection and passages through the letters `Wᵛ`, `W` (`LetterPasses`), the host
cable through the tree of the list `[Wᵛ, W]` passes the cup of the wire (`RNatCell.treeHostCab_cup`).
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

section Mate

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {H A B : 𝒞} {e : H ⟶ H} {p : H ⊗ A ⟶ A ⊗ H}
  {q : H ⊗ B ⟶ B ⊗ H} {η : 𝟙_ 𝒞 ⟶ A ⊗ B}

/-- **The cut cable passes the cup of a mate** (Lemma 15.17): if the passage `p` through `A` is the mate of the
passage `q` through `B` across the cup `η`, both are natural for the idempotent `e`, the cable of the passages cut by
`e` at the input, with `ρ ≫ e ≫ λ⁻¹` through the unit, carries `η` (with the unit `B ⊗ 𝟙`) to itself beside `e`. -/
theorem cab_cut_cup_of_mate (he : e ≫ e = e) (hp : e ▷ A ≫ p = p ≫ A ◁ e) (hq : e ▷ B ≫ q = q ≫ B ◁ e)
    (hmate : (ρ_ H).inv ≫ H ◁ η ≫ (α_ H A B).inv ≫ p ▷ B ≫ (α_ A H B).hom ≫ A ◁ q ≫ (α_ A B H).inv =
      (λ_ H).inv ≫ η ▷ H) :
    H ◁ (η ≫ A ◁ (ρ_ B).inv) ≫ cab (e ▷ A ≫ p) (cab (e ▷ B ≫ q) ((ρ_ H).hom ≫ e ≫ (λ_ H).inv)) =
      (ρ_ H).hom ≫ (λ_ H).inv ≫ ((η ≫ A ◁ (ρ_ B).inv) ⊗ₘ e) := by
  rw [hp, cab_unit_right, hq]
  calc H ◁ (η ≫ A ◁ (ρ_ B).inv) ≫ cab (p ≫ A ◁ e) (H ◁ (ρ_ B).hom ≫ (q ≫ B ◁ e) ≫ B ◁ e ≫ (ρ_ B).inv ▷ H)
      = (ρ_ H).hom ≫ (ρ_ H).inv ≫ H ◁ η ≫ (α_ H A B).inv ≫ p ▷ B ≫ (α_ A H B).hom ≫
          A ◁ (e ▷ B ≫ q ≫ B ◁ e ≫ B ◁ e) ≫ (α_ A B H).inv ≫ (A ◁ (ρ_ B).inv) ▷ H := by
        unfold cab
        monoidal
    _ = (ρ_ H).hom ≫ (ρ_ H).inv ≫ H ◁ η ≫ (α_ H A B).inv ≫ p ▷ B ≫ (α_ A H B).hom ≫
          A ◁ (q ≫ B ◁ (e ≫ e ≫ e)) ≫ (α_ A B H).inv ≫ (A ◁ (ρ_ B).inv) ▷ H := by
        rw [reassoc_of% hq]
        simp only [MonoidalCategory.whiskerLeft_comp]
    _ = (ρ_ H).hom ≫ ((ρ_ H).inv ≫ H ◁ η ≫ (α_ H A B).inv ≫ p ▷ B ≫ (α_ A H B).hom ≫ A ◁ q ≫
          (α_ A B H).inv) ≫ (A ⊗ B) ◁ e ≫ (A ◁ (ρ_ B).inv) ▷ H := by
        rw [he, he]
        monoidal
    _ = (ρ_ H).hom ≫ (λ_ H).inv ≫ ((η ≫ A ◁ (ρ_ B).inv) ⊗ₘ e) := by
        rw [hmate, MonoidalCategory.tensorHom_def]
        monoidal

end Mate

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

/-- The letter `Wᵛ` (`true`) or `W` (`false`) of the wire, as a word of the cell. -/
abbrev wireLetterObj (b : Bool) : Detectors.Alpha.AWords (LObjY) := FreeMonoidalCategory.of (Sum.inl b)

/-- The passage of a word of the cell through a letter of the wire, as a map of words. -/
abbrev letterPassW (b : Bool) : U ⊗ wireLetterObj Y b ⟶ wireLetterObj Y b ⊗ U :=
  InducedCategory.homMk (Pp.pass b).map

/-- The host cable through the tree of a two-letter list is the cable of the two cut passages. -/
theorem treeHostCab_pair (b b' : Bool) :
    treeHostCab Y Pp (WireTree.ofList [b, b']) =
      cab (letterHostPass Y Pp b) (cab (letterHostPass Y Pp b') ((ρ_ U).hom ≫ e ≫ (λ_ U).inv)) := rfl

set_option maxHeartbeats 3300000 in
/-- **The host cable of a word of the cell through `[Wᵛ, W]` passes the cup of the wire** (Lemma 15.17): the passage
through `Wᵛ` is the mate of the passage through `W` across the cup (`LetterPasses.mate`), both natural for the
idempotent projection of the word. -/
theorem treeHostCab_cup (he : e ≫ e = e) :
    U ◁ (cellCupW Y ≫ wireLetterObj Y true ◁ (ρ_ (wireLetterObj Y false)).inv) ≫
      treeHostCab Y Pp (WireTree.ofList [true, false]) =
    (ρ_ U).hom ≫ (λ_ U).inv ≫ ((cellCupW Y ≫ wireLetterObj Y true ◁ (ρ_ (wireLetterObj Y false)).inv) ⊗ₘ e) := by
  have hl : ∀ b, letterHostPass Y Pp b = e ▷ _ ≫ letterPassW Y Pp b := fun _ => rfl
  have hn : ∀ b, e ▷ _ ≫ letterPassW Y Pp b = letterPassW Y Pp b ≫ _ ◁ e := fun b =>
    InducedCategory.hom_ext (Pp.natE b)
  have hm : (ρ_ U).inv ≫ U ◁ cellCupW Y ≫ (α_ _ _ _).inv ≫ letterPassW Y Pp true ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ letterPassW Y Pp false ≫ (α_ _ _ _).inv = (λ_ U).inv ≫ cellCupW Y ▷ U :=
    InducedCategory.hom_ext Pp.mate
  rw [treeHostCab_pair, hl, hl]
  exact cab_cut_cup_of_mate he (hn true) (hn false) hm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
