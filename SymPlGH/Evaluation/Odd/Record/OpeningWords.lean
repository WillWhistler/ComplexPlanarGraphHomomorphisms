module

public import SymPlGH.Evaluation.Odd.Record.OpeningCorner
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTensorUnit
public import SymPlGH.Evaluation.Odd.Chains.BimHostIso
public import SymPlGH.Evaluation.Odd.Chains.BimPositions

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opened words of the chains inside the opened words of the record (Lemma 15.16)

Lemmas 15.16 and 15.17 (the tensorator is unitary on the balanced range).

Let `π` pull bimodules over `K'` back to the record reference, with central support `p`
(`PullSupport`, an idempotent). A family of letters with wires (`OpeningWireFamily`) gives, for each
index, an object over `K'`, a record letter, and an isometric bimodule map from the pulled object
into the opened letter whose range is the left action of `p`, on which `p` acts equally on both
sides. Then for every word of indices (`OpeningWireFamily.chainWord`, the tensor product of the
objects, the unit for the empty word) there is a map into the opened record word
(`OpeningWireFamily.wireWord`): the unit comparison followed by the opened empty word, and for a
longer word the inverse tensorator of the pullback, the tensor of the wires and the tensorator
`openedTensorIso` of the record. It is an isometry (`wireWord_isometry`) with range the left action
of `p` on the opened word (`wireWord_range`): the opened words of the chains are the `p`-summands of
the opened words of the record.

The wire of `OpeningCorner` is such a wire (`openingWire_range`, `openingWire_rightP`).

Every map `f` between chain words is then read on the record words by `realize f := wire ∘ π^*f ∘
wire^*` (`OpeningWireFamily.realize`). Reading is multiplicative (`realize_comp`), preserves adjoints
(`realize_adj`), is injective (`realize_injective`), and sends the identity to the left action of `p`
(`realize_id`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'}

/-- The central support as an endomorphism of the unit of the record reference. -/
abbrev supportUnit (P : PullSupport (R.refFrobenius laws) Fo π) : 𝟙_ (BimCat (R.refFrobenius laws)) ⟶ 𝟙_ _ :=
  centralUnit P.p P.central

variable (π) in
/-- **Letters with wires** (Lemma 15.16): objects over `K'`, record letters, and isometric bimodule
maps from the pulled objects into the opened letters with range the left action of the central
support, on which the support acts equally on both sides. -/
structure OpeningWireFamily (P : PullSupport (R.refFrobenius laws) Fo π) where
  ι : Type
  obj : ι → BimCat Fo
  letter : ι → Fin R.letters
  wire : ∀ i, BimCat.pullObj π (obj i) ⟶ R.openedObj laws [letter i]
  isometry : ∀ i, wire i ≫ BimCat.adj (wire i) = 𝟙 _
  range : ∀ i, BimCat.adj (wire i) ≫ wire i = unitLeft (supportUnit laws P) (R.openedObj laws [letter i])
  right_p : ∀ i, (R.openedObj laws [letter i]).bim.right (op P.p) = (R.openedObj laws [letter i]).bim.left P.p

namespace OpeningWireFamily

variable {laws} {P : PullSupport (R.refFrobenius laws) Fo π} (Wf : OpeningWireFamily laws π P)
  (hπ : Function.Surjective π)

/-- The tensor product of the objects of a word of indices. -/
def chainWord : List Wf.ι → BimCat Fo
  | [] => unitObj Fo
  | i :: l => BimCat.tensorObj (Wf.obj i) (chainWord l)

/-- The record word of a word of indices. -/
abbrev letterWord (l : List Wf.ι) : List (Fin R.letters) := l.map Wf.letter

include hπ in
/-- **The wire of a word.** -/
def wireWord : ∀ l : List Wf.ι, BimCat.pullObj π (Wf.chainWord l) ⟶ R.openedObj laws (Wf.letterWord l)
  | [] => pullUnit ≫ (R.openedUnitIso laws).hom
  | i :: l => (pullTensor hπ (Wf.obj i) (Wf.chainWord l)).inv ≫ (Wf.wire i ⊗ₘ wireWord l) ≫
      (R.openedTensorIso laws [Wf.letter i] (Wf.letterWord l)).hom

/-- The adjoint of the inverse of the pullback tensorator is its forward map. -/
theorem adj_pullTensor_inv (M N : BimCat Fo) :
    BimCat.adj (pullTensor (F := R.refFrobenius laws) hπ M N).inv = (pullTensor hπ M N).hom := by
  rw [← pullTensor_unitary, adj_adj_host]

/-- The adjoint of the forward opened tensor isomorphism is its inverse. -/
theorem adj_openedTensorIso_hom (u u' : List (Fin R.letters)) :
    BimCat.adj (R.openedTensorIso laws u u').hom = (R.openedTensorIso laws u u').inv := rfl

/-- The adjoint of the forward opened unit isomorphism is its inverse. -/
theorem adj_openedUnitIso_hom : BimCat.adj (R.openedUnitIso laws).hom = (R.openedUnitIso laws).inv := rfl

/-- **The wire of a word is an isometry.** -/
theorem wireWord_isometry :
    ∀ l, Wf.wireWord hπ l ≫ BimCat.adj (Wf.wireWord hπ l) = 𝟙 _
  | [] => by
    change (pullUnit ≫ (R.openedUnitIso laws).hom) ≫ BimCat.adj (pullUnit ≫ (R.openedUnitIso laws).hom) = 𝟙 _
    rw [adj_comp_bim', adj_openedUnitIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
      pullUnit_isometry hπ P]
  | i :: l => by
    change ((pullTensor hπ (Wf.obj i) (Wf.chainWord l)).inv ≫ (Wf.wire i ⊗ₘ Wf.wireWord hπ l) ≫
        (R.openedTensorIso laws [Wf.letter i] (Wf.letterWord l)).hom) ≫
      BimCat.adj ((pullTensor hπ (Wf.obj i) (Wf.chainWord l)).inv ≫ (Wf.wire i ⊗ₘ Wf.wireWord hπ l) ≫
        (R.openedTensorIso laws [Wf.letter i] (Wf.letterWord l)).hom) = 𝟙 _
    rw [adj_comp_bim', adj_comp_bim', adj_openedTensorIso_hom, adj_tensorHom_bim,
      adj_pullTensor_inv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc,
      Wf.isometry i, wireWord_isometry l, id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]

/-- The support unit commutes with the opened object of every letter of the word. -/
theorem unit_commutes (i : Wf.ι) :
    UnitCommutes (supportUnit laws P) (R.openedObj laws [Wf.letter i]) := by
  change unitLeft (supportUnit laws P) _ = unitRight (supportUnit laws P) _
  apply mat_injective
  rw [mat_unitLeft, mat_unitRight, Wf.right_p i]

/-- For an idempotent support projection, the support unit is idempotent. -/
theorem supportUnit_idem (hpp : P.p * P.p = P.p) :
    supportUnit laws P ≫ supportUnit laws P = supportUnit laws P := by
  apply mat_injective
  rw [mat_comp, mat_centralUnit, ← map_mul, hpp]

/-- **The range of the wire of a word is the left action of the support.** -/
theorem wireWord_range (hpp : P.p * P.p = P.p) :
    ∀ l, BimCat.adj (Wf.wireWord hπ l) ≫ Wf.wireWord hπ l =
      unitLeft (supportUnit laws P) (R.openedObj laws (Wf.letterWord l))
  | [] => by
    change BimCat.adj (pullUnit ≫ (R.openedUnitIso laws).hom) ≫ (pullUnit ≫ (R.openedUnitIso laws).hom) = _
    rw [adj_comp_bim', adj_openedUnitIso_hom, Category.assoc, ← Category.assoc (BimCat.adj pullUnit)]
    have h : BimCat.adj (pullUnit (F := R.refFrobenius laws) (F' := Fo) (π := π)) ≫ pullUnit =
        unitLeft (supportUnit laws P) (unitObj (R.refFrobenius laws)) := by
      apply mat_injective
      rw [mat_pullUnit_range P, mat_unitLeft]
    rw [h, unitLeft_natural, Iso.inv_hom_id_assoc]
    rfl
  | i :: l => by
    change BimCat.adj ((pullTensor hπ (Wf.obj i) (Wf.chainWord l)).inv ≫ (Wf.wire i ⊗ₘ Wf.wireWord hπ l) ≫
        (R.openedTensorIso laws [Wf.letter i] (Wf.letterWord l)).hom) ≫
      ((pullTensor hπ (Wf.obj i) (Wf.chainWord l)).inv ≫ (Wf.wire i ⊗ₘ Wf.wireWord hπ l) ≫
        (R.openedTensorIso laws [Wf.letter i] (Wf.letterWord l)).hom) = _
    rw [adj_comp_bim', adj_comp_bim', adj_openedTensorIso_hom, adj_tensorHom_bim,
      adj_pullTensor_inv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% (tensorHom_comp_tensorHom (BimCat.adj (Wf.wire i)) (BimCat.adj (Wf.wireWord hπ l)) (Wf.wire i)
      (Wf.wireWord hπ l)), Wf.range i, wireWord_range hpp l, MonoidalCategory.tensorHom_def, whiskerLeft_unitLeft,
      ← unitLeft_eq_unitRight (Wf.unit_commutes i), ← comp_whiskerRight,
      unitLeft_idem' (supportUnit_idem hpp), unitLeft_whiskerRight, unitLeft_natural, Iso.inv_hom_id_assoc]
    rfl

include hπ in
/-- **A map of chain words read on the record words**: `wire ∘ π^* f ∘ wire^*`. -/
def realize {l l' : List Wf.ι} (f : Wf.chainWord l ⟶ Wf.chainWord l') :
    R.openedObj laws (Wf.letterWord l) ⟶ R.openedObj laws (Wf.letterWord l') :=
  BimCat.adj (Wf.wireWord hπ l) ≫ pullHom f ≫ Wf.wireWord hπ l'

/-- **Reading is multiplicative.** -/
theorem realize_comp {l l' l'' : List Wf.ι}
    (f : Wf.chainWord l ⟶ Wf.chainWord l') (g : Wf.chainWord l' ⟶ Wf.chainWord l'') :
    Wf.realize hπ (f ≫ g) = Wf.realize hπ f ≫ Wf.realize hπ g := by
  simp only [realize, pullHom_comp, Category.assoc]
  rw [reassoc_of% (Wf.wireWord_isometry hπ l')]

/-- **Reading preserves adjoints.** -/
theorem realize_adj {l l' : List Wf.ι} (f : Wf.chainWord l ⟶ Wf.chainWord l') :
    Wf.realize hπ (BimCat.adj f) = BimCat.adj (Wf.realize hπ f) := by
  simp only [realize, adj_comp_bim', adj_adj_host, pullHom_adj, Category.assoc]

/-- **The identity is read as the left action of the support.** -/
theorem realize_id (hpp : P.p * P.p = P.p) (l : List Wf.ι) :
    Wf.realize hπ (𝟙 (Wf.chainWord l)) = unitLeft (supportUnit laws P) (R.openedObj laws (Wf.letterWord l)) := by
  rw [realize, pullHom_id, Category.id_comp, Wf.wireWord_range hπ hpp]

/-- **Reading recovers the map**: compressing the reading by the wires gives the pulled map back. -/
theorem wire_realize_adj {l l' : List Wf.ι}
    (f : Wf.chainWord l ⟶ Wf.chainWord l') :
    Wf.wireWord hπ l ≫ Wf.realize hπ f ≫ BimCat.adj (Wf.wireWord hπ l') = pullHom f := by
  simp only [realize, Category.assoc]
  rw [Wf.wireWord_isometry hπ l', Category.comp_id, reassoc_of% (Wf.wireWord_isometry hπ l)]

/-- **Reading is injective.** -/
theorem realize_injective {l l' : List Wf.ι}
    {f g : Wf.chainWord l ⟶ Wf.chainWord l'} (h : Wf.realize hπ f = Wf.realize hπ g) : f = g := by
  apply pullHom_injective (F := R.refFrobenius laws) (π := π)
  rw [← Wf.wire_realize_adj hπ f, ← Wf.wire_realize_adj hπ g, h]

end OpeningWireFamily

section Corner

variable {m : Matrix R.Reg (R.Reg × R.Reg) ℂ} {η : Matrix R.Reg Unit ℂ}
  (lawsC : SpecialDaggerFrobeniusMatrix m η 1)
  (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m i (a, b))
  {r : ℕ} {V : Matrix R.Reg (Fin r) ℂ} {hV : CornerData (regularAlg m lawsC) V}
  {hp : V * Vᴴ ∈ regularAlg m lawsC} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}

variable {D : OpenedCarrierData lawsC std hV hp} {w : Fin R.letters} {e : Fin (R.letterDim w) ≃ D.Y}
  (hpass : ∀ y' v u y, L.complexEmbedding (R.passage w (y', v) (u, y)) = D.c (e y', v) (u, e y))
  (hη : ∀ i, η i () = R.unitVecC i)

/-- **The range of the opened wire is the left action of the support.** -/
theorem openingWire_range :
    BimCat.adj (openingWire laws lawsC hm D w e hpass hη) ≫ openingWire laws lawsC hm D w e hpass hη =
      unitLeft (supportUnit laws (openingSupport laws lawsC hm hV hp)) (R.openedObj laws [w]) := by
  apply mat_injective
  rw [mat_unitLeft]
  exact mat_openingWire_range laws hm hpass hη

include hpass hη in
/-- **The support acts equally on both sides of the opened letter**: it passes the carrier. -/
theorem openingWire_rightP :
    (R.openedObj laws [w]).bim.right (op (openingSupport laws lawsC hm hV hp).p) =
      (R.openedObj laws [w]).bim.left (openingSupport laws lawsC hm hV hp).p := by
  change R.openedRight laws [w] (V * Vᴴ) =
    (V * Vᴴ) ⊗ₖ (1 : Matrix (WordIdx R.letterDim [w]) (WordIdx R.letterDim [w]) ℂ)
  rw [openedRight_eq_submatrix laws hm hpass hη,
    show Fine.openedRight m η D.c (V * Vᴴ) = (V * Vᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ) from D.pass,
    kron_one_word_eq (D := D) (e := e)]
  rfl

end Corner

variable {m : Matrix R.Reg (R.Reg × R.Reg) ℂ} {η : Matrix R.Reg Unit ℂ}
  {r : ℕ} {V : Matrix R.Reg (Fin r) ℂ} in
/-- **The opened carriers at a component as letters with wires**: for a family of opened carriers
whose passages are record passages, the wires `V ⊗ 1` of `OpeningCorner`. -/
def openingWireFamily (lawsC : SpecialDaggerFrobeniusMatrix m η 1)
    (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m i (a, b))
    {hV : CornerData (regularAlg m lawsC) V} {hp : V * Vᴴ ∈ regularAlg m lawsC}
    {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace} {ι : Type}
    (D : ι → OpenedCarrierData lawsC std hV hp) (w : ι → Fin R.letters)
    (e : ∀ i, Fin (R.letterDim (w i)) ≃ (D i).Y)
    (hpass : ∀ i y' v u y, L.complexEmbedding (R.passage (w i) (y', v) (u, y)) = (D i).c (e i y', v) (u, e i y))
    (hη : ∀ i, η i () = R.unitVecC i) :
    OpeningWireFamily laws (openingStarHom laws lawsC hm hV) (openingSupport laws lawsC hm hV hp) where
  ι := ι
  obj i := (D i).letter
  letter := w
  wire i := openingWire laws lawsC hm (D i) (w i) (e i) (hpass i) hη
  isometry i := openingWire_isometry laws hm (hpass i) hη
  range i := openingWire_range laws lawsC hm (hpass i) hη
  right_p i := openingWire_rightP laws lawsC hm (hpass i) hη

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
