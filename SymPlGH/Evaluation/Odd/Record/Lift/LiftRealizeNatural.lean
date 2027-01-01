module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftRealize
public import SymPlGH.Evaluation.Odd.Detectors.DensityCarriers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The naturality of the lifts realised from the chains at the corner: the readings of the cables

Lemma 15.17 (the crossings are natural for the structural arrows of Lemma 15.16 on a common slot, for their flattened
algebra products, units and adjoints), Lemma 15.16.

Passages read through isometric inclusions (`Structure.Passage.readAlong`): the reading is natural for every map of
the passing objects natural for the passages (`readAlong_objNatural`); the readings of the passage of a tensor
product, of a cabled passage and of a transparent state (`readAlong_tensorLeft`, `readAlong_cable`,
`readAlong_transparent`).

Readings of maps of chain words, transported to equal record words (`OpeningWireFamily.creal`), compose, carry tensor
products to the balanced products of the readings (`ptmap_creal`), read the identity as the left action of the
support, do not see transports of the chain words (`creal_congr`), and absorb the cuts by the support in balanced
products (`ptmap_creal_unitLeft`, `ptmap_unitLeft_creal`). Maps of tensor products of chain words are read on the chain
words of the concatenations (`ctw`, `ctw3`), coherently with the identifications of the chain words of concatenations
(`chainWordAppend_assoc_hom`, `chainWordAppend_assoc_inv`, `chainWordAppend_nil_right`).

The cables of the realised passages and projections are readings of chain maps: past a letter for words of one and two
pieces (`hatPassWord_one`, `hatPassWord_two`), the projections along words of one and two pieces (`hatProjWord_one`,
`hatProjWord_two`), and the symmetry by cabling and the passage past the pair of a piece, both the reading of the chain
symmetry `chainSigma` (`hatSymm_ctw`, `hatPassLetter_ctw`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure.Passage

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

end SymPlGH.Evaluation.Odd.Structure.Passage

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P) (hπ : Function.Surjective π) (hpp : P.p * P.p = P.p)

/-- **The reading of a map of chain words on equal record words.** -/
def creal {l l' : List Wf.ι} {u v : List (Fin R.letters)} (hu : Wf.letterWord l = u) (hv : Wf.letterWord l' = v)
    (f : Wf.chainWord l ⟶ Wf.chainWord l') : R.openedObj laws u ⟶ R.openedObj laws v :=
  ocastHom laws hu hv (Wf.realize hπ f)

/-- **A map of tensor products of chain words read on the chain words of the concatenations.** -/
def ctw {l₁ l₂ l₁' l₂' : List Wf.ι}
    (F : Wf.chainWord l₁ ⊗ Wf.chainWord l₂ ⟶ Wf.chainWord l₁' ⊗ Wf.chainWord l₂') :
    Wf.chainWord (l₁ ++ l₂) ⟶ Wf.chainWord (l₁' ++ l₂') :=
  (Wf.chainWordAppend l₁ l₂).hom ≫ F ≫ (Wf.chainWordAppend l₁' l₂').inv

/-- The reading of a composite of maps of chain words is the composite of the readings. -/
theorem creal_comp {l l' l'' : List Wf.ι} {u v w : List (Fin R.letters)} (hu : Wf.letterWord l = u)
    (hv : Wf.letterWord l' = v) (hw : Wf.letterWord l'' = w) (f : Wf.chainWord l ⟶ Wf.chainWord l')
    (g : Wf.chainWord l' ⟶ Wf.chainWord l'') :
    Wf.creal hπ hu hv f ≫ Wf.creal hπ hv hw g = Wf.creal hπ hu hw (f ≫ g) := by
  unfold creal
  rw [ocastHom_comp, ← Wf.realize_comp]

/-- The reading of the adjoint is the adjoint of the reading. -/
theorem adj_creal {l l' : List Wf.ι} {u v : List (Fin R.letters)} (hu : Wf.letterWord l = u)
    (hv : Wf.letterWord l' = v) (f : Wf.chainWord l ⟶ Wf.chainWord l') :
    BimCat.adj (Wf.creal hπ hu hv f) = Wf.creal hπ hv hu (BimCat.adj f) := by
  unfold creal
  rw [adj_ocastHom, Wf.realize_adj]

include hpp in
/-- The reading of the identity of a chain word is the left action of the support unit. -/
theorem creal_id {l : List Wf.ι} {u : List (Fin R.letters)} (hu : Wf.letterWord l = u) :
    Wf.creal hπ hu hu (𝟙 (Wf.chainWord l)) = unitLeft (supportUnit laws P) (R.openedObj laws u) := by
  unfold creal
  rw [Wf.realize_id hπ hpp, ocastHom_unitLeft]

/-- The tensor product of two readings is the reading of the tensor product on the chain words of the concatenations.
-/
theorem ptmap_creal {l₁ l₁' l₂ l₂' : List Wf.ι} {u₁ v₁ u₂ v₂ : List (Fin R.letters)}
    (h₁ : Wf.letterWord l₁ = u₁) (k₁ : Wf.letterWord l₁' = v₁) (h₂ : Wf.letterWord l₂ = u₂)
    (k₂ : Wf.letterWord l₂' = v₂) (f : Wf.chainWord l₁ ⟶ Wf.chainWord l₁') (g : Wf.chainWord l₂ ⟶ Wf.chainWord l₂') :
    ptmap laws (Wf.creal hπ h₁ k₁ f) (Wf.creal hπ h₂ k₂ g) =
      Wf.creal hπ (by rw [Wf.letterWord_append, h₁, h₂]) (by rw [Wf.letterWord_append, k₁, k₂]) (Wf.ctw (f ⊗ₘ g)) :=
  Wf.ptmap_ocastHom_realize hπ h₁ k₁ h₂ k₂ f g

include hpp in
/-- A reading is fixed by the right action of the support on its target. -/
theorem creal_unitRight {l l' : List Wf.ι} {u v : List (Fin R.letters)} (hu : Wf.letterWord l = u)
    (hv : Wf.letterWord l' = v) (f : Wf.chainWord l ⟶ Wf.chainWord l') :
    Wf.creal hπ hu hv f ≫ unitRight (supportUnit laws P) (R.openedObj laws v) = Wf.creal hπ hu hv f := by
  unfold creal ocastHom
  simp only [Category.assoc]
  rw [← unitRight_natural, ← Category.assoc (Wf.realize hπ _), Wf.realize_unitRight hπ hpp]

include hpp in
/-- A reading is fixed by the left action of the support on its target. -/
theorem creal_unitLeft {l l' : List Wf.ι} {u v : List (Fin R.letters)} (hu : Wf.letterWord l = u)
    (hv : Wf.letterWord l' = v) (f : Wf.chainWord l ⟶ Wf.chainWord l') :
    Wf.creal hπ hu hv f ≫ unitLeft (supportUnit laws P) (R.openedObj laws v) = Wf.creal hπ hu hv f := by
  unfold creal ocastHom
  simp only [Category.assoc]
  rw [← unitLeft_natural, ← Category.assoc (Wf.realize hπ _), Wf.realize_unitLeft hπ hpp]

include hpp in
/-- The left action of the support on the source of a reading is the identity. -/
theorem unitLeft_creal {l l' : List Wf.ι} {u v : List (Fin R.letters)} (hu : Wf.letterWord l = u)
    (hv : Wf.letterWord l' = v) (f : Wf.chainWord l ⟶ Wf.chainWord l') :
    unitLeft (supportUnit laws P) (R.openedObj laws u) ≫ Wf.creal hπ hu hv f = Wf.creal hπ hu hv f := by
  rw [← Wf.creal_id hπ hpp hu, Wf.creal_comp, Category.id_comp]

include hpp in
/-- **The support cut on the right factor of a balanced product with a reading** may be dropped. -/
theorem ptmap_creal_unitLeft {l l' : List Wf.ι} {u v u' v' : List (Fin R.letters)} (hu : Wf.letterWord l = u)
    (hv : Wf.letterWord l' = v) (f : Wf.chainWord l ⟶ Wf.chainWord l')
    (g : R.openedObj laws u' ⟶ R.openedObj laws v') :
    ptmap laws (Wf.creal hπ hu hv f) (unitLeft (supportUnit laws P) (R.openedObj laws u') ≫ g) =
      ptmap laws (Wf.creal hπ hu hv f) g := by
  unfold ptmap
  have e : Wf.creal hπ hu hv f ⊗ₘ (unitLeft (supportUnit laws P) (R.openedObj laws u') ≫ g) =
      (Wf.creal hπ hu hv f ⊗ₘ unitLeft (supportUnit laws P) (R.openedObj laws u')) ≫ (𝟙 _ ⊗ₘ g) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  rw [e, tensorHom_unitLeft_right _ (Wf.creal_unitRight hπ hpp hu hv f), MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id]

/-! ### Maps of right-nested triple tensor products of chain words -/

/-- The chain word of a concatenation of three words as the right-nested tensor product. -/
def chainWordAppend3 (l₁ l₂ l₃ : List Wf.ι) :
    Wf.chainWord (l₁ ++ (l₂ ++ l₃)) ≅ Wf.chainWord l₁ ⊗ (Wf.chainWord l₂ ⊗ Wf.chainWord l₃) :=
  Wf.chainWordAppend l₁ (l₂ ++ l₃) ≪≫ whiskerLeftIso (Wf.chainWord l₁) (Wf.chainWordAppend l₂ l₃)

/-- **The associativity of the identifications**, towards the right-nested triple product. -/
@[reassoc]
theorem chainWordAppend_assoc_hom (l₁ l₂ l₃ : List Wf.ι) :
    (Wf.chainWordAppend (l₁ ++ l₂) l₃).hom ≫ ((Wf.chainWordAppend l₁ l₂).hom ▷ Wf.chainWord l₃) =
      eqToHom (congrArg Wf.chainWord (List.append_assoc l₁ l₂ l₃)) ≫ (Wf.chainWordAppend3 l₁ l₂ l₃).hom ≫
        (α_ (Wf.chainWord l₁) (Wf.chainWord l₂) (Wf.chainWord l₃)).inv := by
  rw [← cancel_mono (α_ (Wf.chainWord l₁) (Wf.chainWord l₂) (Wf.chainWord l₃)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Wf.chainWordAppend_assoc l₁ l₂ l₃]
  simp [chainWordAppend3]

/-- **The associativity of the identifications**, from the right-nested triple product. -/
@[reassoc]
theorem chainWordAppend_assoc_inv (l₁ l₂ l₃ : List Wf.ι) :
    ((Wf.chainWordAppend l₁ l₂).inv ▷ Wf.chainWord l₃) ≫ (Wf.chainWordAppend (l₁ ++ l₂) l₃).inv =
      (α_ (Wf.chainWord l₁) (Wf.chainWord l₂) (Wf.chainWord l₃)).hom ≫ (Wf.chainWordAppend3 l₁ l₂ l₃).inv ≫
        eqToHom (congrArg Wf.chainWord (List.append_assoc l₁ l₂ l₃).symm) := by
  rw [← cancel_epi ((Wf.chainWordAppend (l₁ ++ l₂) l₃).hom ≫ ((Wf.chainWordAppend l₁ l₂).hom ▷ Wf.chainWord l₃))]
  conv_rhs => rw [Wf.chainWordAppend_assoc_hom l₁ l₂ l₃]
  simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, eqToHom_trans,
    eqToHom_refl]

section Hat

variable {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι) (hic : ∀ c, Wf.letter (ic c) = c)
  (Xc : Fin p → BimCat Fo) (ιc : ∀ a, Xc a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (hιc : ∀ a, ιc a ≫ BimCat.adj (ιc a) = 𝟙 (Xc a))
  (pc : ∀ (a : Fin p) (c : Fin R.letters), Structure.Passage bimMonoidalDagger (Xc a) (Wf.chainWord [ic c]))

include hic in
/-- The letter word of the chain of `base a` and its dual is the doubled word of `a`. -/
theorem letterWord_jflat_one (a : Fin p) :
    Wf.letterWord [ic (base a), ic (R.dual (base a))] = R.jflat base [a] := by
  simp [OpeningWireFamily.letterWord, hic, jflat]

include hic in
/-- The letter word of the chains of two pieces is the doubled word of the two pieces. -/
theorem letterWord_jflat_two (a a' : Fin p) :
    Wf.letterWord ([ic (base a), ic (R.dual (base a))] ++ [ic (base a'), ic (R.dual (base a'))]) =
      R.jflat base [a, a'] := by
  simp [OpeningWireFamily.letterWord, hic, jflat]

/-- The associativity of the identifications, from the right-nested triple product, transported back. -/
@[reassoc]
theorem chainWordAppend_assoc_inv' (l₁ l₂ l₃ : List Wf.ι) :
    (α_ (Wf.chainWord l₁) (Wf.chainWord l₂) (Wf.chainWord l₃)).hom ≫
        (Wf.chainWord l₁ ◁ (Wf.chainWordAppend l₂ l₃).inv) ≫ (Wf.chainWordAppend l₁ (l₂ ++ l₃)).inv =
      ((Wf.chainWordAppend l₁ l₂).inv ▷ Wf.chainWord l₃) ≫ (Wf.chainWordAppend (l₁ ++ l₂) l₃).inv ≫
        eqToHom (congrArg Wf.chainWord (List.append_assoc l₁ l₂ l₃)) := by
  rw [Wf.chainWordAppend_assoc_inv_assoc]
  simp [chainWordAppend3]

end Hat

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
