module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCellLetterCodes
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellTwoSlotK
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairReadAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossActual
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# A code of the cell realized on the word of its realization list (Section 15)

Lemma 15.17 (a code of the cell, read at the pair of slots of the cell, on the word of the letters `W`, `Wᵛ`
realizing its word), Section 15 (`Q` is realised inside an independent word on `W` and `Wᵛ` by an actual isometric
inclusion).

For a code of the cell on a word `U` (`CellSortCode`), with the realization list `l` of `U`, in the reading of the
words of the letters `W`, `Wᵛ` at the pair of slots of the cell (`onePairRead`):

* `sortIota`: the realization of `U` in the word of `l`, an actual isometry;
* `sortProj`, `sortPass`, `sortMul`: the projection, the passages through the letters and the scaled product of the
  code carried to the word of `l` along the realization;
* `CellSortCode.SelfPassMul`: the passage of the code through its own word fixes its product on the range;
* `sortCoords_heq`: the coordinates of the tree of `l` are the coordinates of the opened word of `U`.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

/-- Pairs of heterogeneously equal components are heterogeneously equal. -/
theorem prod_mk_heq {α α' β β' : Type} {a : α} {a' : α'} {b : β} {b' : β'} (ha : HEq a a') (hb : HEq b b') :
    HEq (a, b) (a', b') := by
  cases ha
  cases hb
  rfl

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.AWY Notation.RY Notation.CRY_2
  Notation.CRLY Notation.RngY Notation.BWY Notation.YB Notation.EWY Notation.WTY Notation.ExtCY_2

/-! ### The coordinates of the tree of a list -/

/-- **The coordinates of the tree of a list in the reading at the pair are the coordinates of the opened word of the
list**: along the coordinates of the base word of the list, letter by letter. -/
theorem sortCoords_heq :
    ∀ (l : List Bool) (x : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l)),
    HEq (((RY).treeEquiv (WireTree.ofList l)).symm ((ofListEquiv (q := q) period l).symm x)) (wireCoordEquiv Y l x)
  | [], x => by
    rw [wireCoordEquiv, Equiv.trans_apply, Equiv.cast_apply]
    exact (cast_heq _ _).symm
  | b :: l, (x₀, x) => by
    have ih := sortCoords_heq l x
    rw [wireCoordEquiv, Equiv.trans_apply, Equiv.cast_apply] at ih ⊢
    refine HEq.trans ?_ (cast_heq _ _).symm
    cases b
    · exact prod_mk_heq HEq.rfl (ih.trans (cast_heq _ _))
    · exact prod_mk_heq HEq.rfl (ih.trans (cast_heq _ _))

/-! ### A code of the cell carried to the word of its realization list -/

variable (c : CellSortCode Y)

/-- The realization list of the word of a code of the cell. -/
abbrev sortList : List Bool := (AlphY).rword c.U

/-- The word of the realization list in the reading at the pair is the word of the list over the alphabet. -/
theorem sortWire_obj : ((RY).wire (Y.sortList c)).obj = wire (LObjY) (Y.sortList c) :=
  wire_obj (LObjY) (cellWireWords Y) (fun _ => rfl) _

/-- The reading of the word of the realization list is the realization word. -/
theorem sortWire_aread :
    (ExtCY).wordObj (Y.sortList c) = Detectors.Alpha.aread (LObjY) ((RY).wire (Y.sortList c)).obj := by
  rw [sortWire_obj]
  exact (aread_wire _ _).symm

/-- **The realization of the word of a code in the word of its realization list** (Section 15): the realization
isometry of the word followed by the coherence of the realization word with the word of the list. -/
def sortIota : c.U ⟶ ((RY).wire (Y.sortList c)).obj :=
  InducedCategory.homMk ((AlphY).rincl c.U ≫ eqToHom (Y.sortWire_aread c))

/-- **The projection of the code on the word of its realization list**: `ιᴴ e ι`. -/
def sortProj : (RY).wire (Y.sortList c) ⟶ (RY).wire (Y.sortList c) :=
  ObjectProperty.homMk ((AWY).adjoint (Y.sortIota c) ≫ c.e ≫ Y.sortIota c)

/-- **The passage of the code through a letter on the word of its realization list**:
`(ιᴴ ▷ W_b) ≫ π b ≫ (W_b ◁ ι)`. -/
def sortPass (b : Bool) : (RY).wire (Y.sortList c) ⊗ (RY).letter b ⟶ (RY).letter b ⊗ (RY).wire (Y.sortList c) :=
  ObjectProperty.homMk
    (MonoidalCategoryStruct.whiskerRight (C := Detectors.Alpha.AWords (LObjY)) ((AWY).adjoint (Y.sortIota c))
        (FreeMonoidalCategory.of (Sum.inl b)) ≫ wordPass Y c.Pw b ≫
      MonoidalCategoryStruct.whiskerLeft (C := Detectors.Alpha.AWords (LObjY)) (FreeMonoidalCategory.of (Sum.inl b))
        (Y.sortIota c))

/-- **The scaled product of the code on the word of its realization list**: `a (ιᴴ ⊗ ιᴴ) μ ι`. -/
def sortMul : (RY).wire (Y.sortList c) ⊗ (RY).wire (Y.sortList c) ⟶ (RY).wire (Y.sortList c) :=
  ObjectProperty.homMk (c.K.a • (((AWY).adjoint (Y.sortIota c) ⊗ₘ (AWY).adjoint (Y.sortIota c)) ≫ c.mu ≫
    Y.sortIota c))

/-- **The passage of a code of the cell through its own word fixes its product on the range** (for
Lemma 15.17): the projection on both factors, the passage of the first factor through the word of
the second, cabled from the
passages through its letters, and the scaled product, on the word of the realization list. -/
def CellSortCode.SelfPassMul : Prop :=
  ((Y.sortProj c ⊗ₘ Y.sortProj c) ≫ (RY).cab (Y.sortPass c) (WireTree.ofList (Y.sortList c)) ≫ Y.sortMul c) =
    (Y.sortProj c ⊗ₘ Y.sortProj c) ≫ Y.sortMul c

/-! ### The reading of a map carried along the realization -/

/-- The adjoint of a coherence of equal objects is the inverse coherence. -/
theorem adjoint_eqToHom {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
    [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] (dg : MonoidalDagger 𝒞) {A B : 𝒞} (h : A = B) :
    dg.adjoint (eqToHom h) = eqToHom h.symm := by
  subst h
  exact dg.adjoint_id _

/-- **The reading of a map conjugated by two coherences of equal words is the reading of the map**, reindexed along
the identification of the coordinates. -/
theorem cellRead_eqToHom_conj {A B B' A₁ A₂ : EWY} (h : A = B) (H : B = B') (X₁ : A ⟶ A₁) (X₂ : A₁ ⟶ A₂)
    (X₃ : A₂ ⟶ A) :
    (CRY) (eqToHom H.symm ≫ (eqToHom h.symm ≫ X₁ ≫ X₂ ≫ X₃ ≫ eqToHom h) ≫ eqToHom H) =
      ((CRY) (X₁ ≫ X₂ ≫ X₃)).submatrix (Prod.map id (cast (congrArg (fun Z : EWY => WTY Z) (h.trans H)).symm))
        (Prod.map id (cast (congrArg (fun Z : EWY => WTY Z) (h.trans H)).symm)) := by
  subst h
  subst H
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The reading at the cell of a map of words over the alphabet of the cell is the reading of its realization. -/
theorem cellLastRead_eq {V W : Detectors.Alpha.AWords (LObjY)} (g : V ⟶ W) :
    (CRLY) g = (CRY) ((AlphY).realize g.hom) :=
  rfl

/-- The realization of a word equal to the word of a list is a coherence isomorphism. -/
theorem rincl_of_eq_wire (Z : Detectors.Alpha.AWords (LObjY)) (l : List Bool) (hZ : Z = wire (LObjY) l) :
    (AlphY).rincl Z = eqToHom (by subst hZ; exact Record.aread_wire_rword _ _ _ _ _ l) := by
  subst hZ
  exact rincl_wire Y l

/-- The reading of the word of the realization list is the word of its own realization list. -/
theorem sortWire_rword : Detectors.Alpha.aread (LObjY) ((RY).wire (Y.sortList c)).obj =
    (ExtCY).wordObj ((AlphY).rword ((RY).wire (Y.sortList c)).obj) := by
  rw [sortWire_obj]
  exact Record.aread_wire_rword _ _ _ _ _ (Y.sortList c)

/-- The realization of the word of the realization list is a coherence isomorphism. -/
theorem rincl_sortWire : (AlphY).rincl ((RY).wire (Y.sortList c)).obj = eqToHom (Y.sortWire_rword c) :=
  rincl_of_eq_wire Y _ _ (Y.sortWire_obj c)

set_option maxHeartbeats 1200000 in
/-- The adjoint of the realization of the word of the realization list is the inverse coherence. -/
theorem adjoint_rincl_sortWire :
    (EDagY).adjoint ((AlphY).rincl ((RY).wire (Y.sortList c)).obj) = eqToHom (Y.sortWire_rword c).symm := by
  rw [rincl_sortWire]
  exact adjoint_eqToHom _ _

/-- The realization word of the code and the realization word of the word of its realization list. -/
theorem sortWord_eq :
    (ExtCY).wordObj (Y.sortList c) = (ExtCY).wordObj ((AlphY).rword ((RY).wire (Y.sortList c)).obj) :=
  (Y.sortWire_aread c).trans (Y.sortWire_rword c)

set_option maxHeartbeats 3700000 in
/-- **The realization of a map of the word of a code carried to the word of its realization list** is the
realization of the map, conjugated by the coherences of the realization words. -/
theorem realize_sortConj (g : c.U ⟶ c.U) :
    (AlphY).realize (((AWY).adjoint (Y.sortIota c) ≫ g ≫ Y.sortIota c).hom) =
      eqToHom (Y.sortWire_rword c).symm ≫ (eqToHom (Y.sortWire_aread c).symm ≫ (EDagY).adjoint ((AlphY).rincl c.U) ≫
        g.hom ≫ (AlphY).rincl c.U ≫ eqToHom (Y.sortWire_aread c)) ≫ eqToHom (Y.sortWire_rword c) := by
  unfold Realized.realize
  rw [Y.adjoint_rincl_sortWire c, rincl_sortWire]
  conv_lhs => simp only [InducedCategory.comp_hom, AWords.dagger_adjoint_hom, sortIota, InducedCategory.homMk_hom,
    Detectors.LiftDagger.adjoint_comp', adjoint_eqToHom, Category.assoc]
  rfl

set_option maxHeartbeats 3100000 in
/-- **The reading of a map of the word of a code carried to the word of its realization list** is the reading of
the map, reindexed along the identification of the coordinates of the realization words. -/
theorem cellLastRead_sortConj (g : c.U ⟶ c.U) :
    (CRLY) ((AWY).adjoint (Y.sortIota c) ≫ g ≫ Y.sortIota c) =
      ((CRLY) g).submatrix (Prod.map id (cast (congrArg (fun Z : EWY => WTY Z) (Y.sortWord_eq c)).symm))
        (Prod.map id (cast (congrArg (fun Z : EWY => WTY Z) (Y.sortWord_eq c)).symm)) := by
  rw [cellLastRead_eq, cellLastRead_eq, realize_sortConj, cellRead_eqToHom_conj]
  rfl

/-! ### The range and the projection of the code read at the pair -/

/-- The coordinates of the word of the realization list in the coordinates of the opened word of the code. -/
abbrev sortCoords : (RY).idx ((RY).wire (Y.sortList c)) ≃
    WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y c.U) :=
  wireWordCoords (RY) (Y.sortList c) (rfl : keptWord Y c.U = wireKept period (Y.sortList c))

/-- **The coordinates of the word of the realization list, carried to the realization word of the code, are the
coordinates of the opened word of the code.** -/
theorem sortCoords_cast (x : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y c.U)) :
    cast (congrArg (fun Z : EWY => WTY Z) (Y.sortWord_eq c)).symm ((Y.sortCoords c).symm x) =
      cellKeptEquiv Y c.U x :=
  eq_of_heq ((cast_heq _ _).trans (sortCoords_heq Y (Y.sortList c) x))

/-- **The range of the code read at the pair** (Lemma 15.17): the projection of the code on the word of
its realization list reads, in the coordinates of the opened word, as the range of the code. -/
theorem sort_range_read : c.K.embR * c.K.embRᴴ =
    ((RY).read (Y.sortProj c)).submatrix (Prod.map id (Y.sortCoords c).symm)
      (Prod.map id (Y.sortCoords c).symm) := by
  rw [c.K.embR_range]
  ext ⟨p, x⟩ ⟨p', x'⟩
  have h := congrFun (congrFun (Y.cellLastRead_sortConj c c.e) (cellPairEquiv Y p, (Y.sortCoords c).symm x))
    (cellPairEquiv Y p', (Y.sortCoords c).symm x')
  simp only [Matrix.submatrix_apply, Prod.map_apply, id_eq, sortCoords_cast] at h
  exact h.symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
