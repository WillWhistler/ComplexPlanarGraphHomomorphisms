module

public import SymPlGH.Paper.Section15BundlesHostStrings
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreLiftRead
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedCoherence

/-!
# Section 15.11: the readings at the cell of the associators and the unitors of words (Lemma 15.68)

The comparisons of the words in `W` and `Wᵛ` are coherent: the composite of append comparisons and the associator
`(T T') T'' ≅ (T ⊗ T') ⊗ T'' ≅ T ⊗ (T' ⊗ T'') ≅ T (T' T'')` is the identity of the word `T T' T''`
(`appendIso_assoc_eq`), and so is `T [] ≅ T ⊗ 𝟙 ≅ T` (`appendIso_nil_eq`). Hence the realization of an associator or a
unitor of words over a realized alphabet is the realization of the identity, followed by the identification of the
realization words along `List.append_assoc`, `List.nil_append` or `List.append_nil` (`realize_associator_hom_eq`, …).

At the cell (`RNatCell`):

* `cellHost_stringMap_assoc`, `cellHost_stringMap_assoc_inv`, `cellHost_stringMap_leftUnitor`,
  `cellHost_stringMap_leftUnitor_inv`, `cellHost_stringMap_rightUnitor`, `cellHost_stringMap_rightUnitor_inv`:
  **the map of strings of an associator or a unitor is the map of strings of the identity of its source**, its target
  legs read through the cast `legsCast` of the legs;
* `cellHost_stringMap_id_mul_self`, `cellHost_stringMap_id_conjTranspose`, `cellHost_stringMap_id_anchored`:
  **the map of strings of the identity of a word is a projection** (rule (L4)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Chains
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Coherence of the comparisons of the words in `W` and `Wᵛ` -/

section Coherence

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- **The append comparisons are associative**: `(T T') T'' ≅ (T ⊗ T') ⊗ T'' ≅ T ⊗ (T' ⊗ T'')` is the comparison
`T (T' T'') ≅ T ⊗ (T' ⊗ T'')` after the identification of the words along `List.append_assoc`. -/
theorem appendIso_assoc_hom : ∀ T T' T'' : List Bool,
    (D.appendIso (T ++ T') T'').hom ≫ ((D.appendIso T T').hom ▷ D.wordObj T'') ≫
        (α_ (D.wordObj T) (D.wordObj T') (D.wordObj T'')).hom =
      eqToHom (congrArg D.wordObj (List.append_assoc T T' T'')) ≫ (D.appendIso T (T' ++ T'')).hom ≫
        (D.wordObj T ◁ (D.appendIso T' T'').hom)
  | [], T', T'' => by
    change (D.appendIso T' T'').hom ≫ ((λ_ (D.wordObj T')).inv ▷ D.wordObj T'') ≫ (α_ _ _ _).hom =
      𝟙 _ ≫ (λ_ _).inv ≫ (𝟙_ C ◁ (D.appendIso T' T'').hom)
    rw [leftUnitor_inv_whiskerRight, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp,
      leftUnitor_inv_naturality]
  | b :: T, T', T'' => by
    have ih := appendIso_assoc_hom T T' T''
    rw [show eqToHom (congrArg D.wordObj (List.append_assoc (b :: T) T' T'')) =
      D.letter b ◁ eqToHom (congrArg D.wordObj (List.append_assoc T T' T'')) by rw [whiskerLeft_eqToHom]]
    change ((D.letter b ◁ (D.appendIso (T ++ T') T'').hom) ≫ (α_ _ _ _).inv) ≫
        (((D.letter b ◁ (D.appendIso T T').hom) ≫ (α_ _ _ _).inv) ▷ D.wordObj T'') ≫ (α_ _ _ _).hom =
      (D.letter b ◁ eqToHom (congrArg D.wordObj (List.append_assoc T T' T''))) ≫
        ((D.letter b ◁ (D.appendIso T (T' ++ T'')).hom) ≫ (α_ _ _ _).inv) ≫
          ((D.letter b ⊗ D.wordObj T) ◁ (D.appendIso T' T'').hom)
    have e : (D.letter b ◁ eqToHom (congrArg D.wordObj (List.append_assoc T T' T''))) ≫
        ((D.letter b ◁ (D.appendIso T (T' ++ T'')).hom) ≫ (α_ _ _ _).inv) ≫
          ((D.letter b ⊗ D.wordObj T) ◁ (D.appendIso T' T'').hom) =
        (D.letter b ◁ ((D.appendIso (T ++ T') T'').hom ≫ ((D.appendIso T T').hom ▷ D.wordObj T'') ≫
          (α_ (D.wordObj T) (D.wordObj T') (D.wordObj T'')).hom)) ≫ (α_ _ _ _).inv := by
      rw [ih]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_right]
    rw [e]
    monoidal

/-- **The comparison with the empty word on the right is the right unitor**, after the identification of the words
along `List.append_nil`. -/
theorem appendIso_nil_hom : ∀ T : List Bool,
    (D.appendIso T []).hom ≫ (ρ_ (D.wordObj T)).hom = eqToHom (congrArg D.wordObj (List.append_nil T))
  | [] => by
    change (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 _
    rw [unitors_inv_equal, Iso.inv_hom_id]
  | b :: T => by
    have ih := appendIso_nil_hom T
    rw [show eqToHom (congrArg D.wordObj (List.append_nil (b :: T))) =
      D.letter b ◁ eqToHom (congrArg D.wordObj (List.append_nil T)) by rw [whiskerLeft_eqToHom]]
    change ((D.letter b ◁ (D.appendIso T []).hom) ≫ (α_ _ _ _).inv) ≫ (ρ_ (D.letter b ⊗ D.wordObj T)).hom =
      D.letter b ◁ eqToHom (congrArg D.wordObj (List.append_nil T))
    rw [← ih, MonoidalCategory.whiskerLeft_comp, whiskerLeft_rightUnitor, Category.assoc]
    rfl

/-- The inverse right unitor followed by the inverse comparison with the empty word is the identification of the words
along `List.append_nil`. -/
theorem rightUnitor_inv_appendIso_inv (T : List Bool) :
    (ρ_ (D.wordObj T)).inv ≫ (D.appendIso T []).inv = eqToHom (congrArg D.wordObj (List.append_nil T).symm) := by
  have h := appendIso_nil_hom D T
  rw [← cancel_epi (eqToHom (congrArg D.wordObj (List.append_nil T))), eqToHom_trans, eqToHom_refl, ← h,
    Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

end Coherence

/-! ### The realization of the associators and the unitors of words -/

section Realize

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}
  {L : Type} (A : Detectors.Alpha.Realized D L)

open Detectors.Alpha

/-- **The realization of an associator of words is the realization of the identity** of its source, followed by the
identification of the realization words along `List.append_assoc`. -/
theorem realize_associator_hom_eq (U V W : FreeMonoidalCategory L) :
    A.realize (U := (U.tensor V).tensor W) (V := U.tensor (V.tensor W))
        (α_ (aread A.obj U) (aread A.obj V) (aread A.obj W)).hom =
      A.realize (U := (U.tensor V).tensor W) (V := (U.tensor V).tensor W) (𝟙 _) ≫
        eqToHom (congrArg D.wordObj (List.append_assoc (A.rword U) (A.rword V) (A.rword W))) := by
  have hK : eqToHom (congrArg D.wordObj (List.append_assoc (A.rword U) (A.rword V) (A.rword W))) =
      (D.appendIso (A.rword U ++ A.rword V) (A.rword W)).hom ≫
        ((D.appendIso (A.rword U) (A.rword V)).hom ▷ D.wordObj (A.rword W)) ≫ (α_ _ _ _).hom ≫
          (D.wordObj (A.rword U) ◁ (D.appendIso (A.rword V) (A.rword W)).inv) ≫
            (D.appendIso (A.rword U) (A.rword V ++ A.rword W)).inv := by
    rw [reassoc_of% (appendIso_assoc_hom D (A.rword U) (A.rword V) (A.rword W)), ← whiskerLeft_comp_assoc,
      Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  rw [Realized.realize_id, hK]
  change d.adjoint (A.rincl ((U.tensor V).tensor W)) ≫ (α_ (aread A.obj U) (aread A.obj V) (aread A.obj W)).hom ≫
      ((A.rincl U ⊗ₘ ((A.rincl V ⊗ₘ A.rincl W) ≫ (D.appendIso (A.rword V) (A.rword W)).inv)) ≫
        (D.appendIso (A.rword U) (A.rword V ++ A.rword W)).inv) =
    (d.adjoint (A.rincl ((U.tensor V).tensor W)) ≫
      ((((A.rincl U ⊗ₘ A.rincl V) ≫ (D.appendIso (A.rword U) (A.rword V)).inv) ⊗ₘ
      A.rincl W) ≫ (D.appendIso (A.rword U ++ A.rword V) (A.rword W)).inv)) ≫ _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  congr 1
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.comp_id, associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- **The realization of an inverse right unitor of words is the realization of the identity**, followed by the
identification of the realization words along `List.append_nil`. -/
theorem realize_rightUnitor_inv_eq (U : FreeMonoidalCategory L) :
    A.realize (U := U) (V := U.tensor FreeMonoidalCategory.unit) (ρ_ (aread A.obj U)).inv =
      A.realize (U := U) (V := U) (𝟙 _) ≫ eqToHom (congrArg D.wordObj (List.append_nil (A.rword U)).symm) := by
  rw [Realized.realize_rightUnitor_inv, Realized.realize_id, rightUnitor_inv_appendIso_inv]

/-- **The realization of an inverse left unitor of words is the realization of the identity**, read on the realization
word `[] ++ T = T`. -/
theorem realize_leftUnitor_inv_eq (U : FreeMonoidalCategory L) :
    A.realize (U := U) (V := FreeMonoidalCategory.unit.tensor U) (λ_ (aread A.obj U)).inv =
      A.realize (U := U) (V := U) (𝟙 _) ≫ eqToHom (congrArg D.wordObj (List.nil_append (A.rword U)).symm) := by
  rw [Realized.realize_leftUnitor_inv, Realized.realize_id]
  exact (Category.comp_id _).symm

/-- **The inverse of a map realized as the identity followed by an identification of the realization words** is
realized as the identity followed by the inverse identification. -/
theorem realize_inv_eq {X X' : FreeMonoidalCategory L} {g : aread A.obj X ⟶ aread A.obj X'}
    {g' : aread A.obj X' ⟶ aread A.obj X} (hgg : g' ≫ g = 𝟙 _) {e : D.wordObj (A.rword X) = D.wordObj (A.rword X')}
    (hg : A.realize g = A.realize (𝟙 _) ≫ eqToHom e) :
    A.realize g' = A.realize (𝟙 _) ≫ eqToHom e.symm := by
  have h : A.realize (g' ≫ g) = A.realize (𝟙 _) := by rw [hgg]
  rw [Realized.realize_comp, hg, ← Category.assoc, ← Realized.realize_comp, Category.comp_id] at h
  rw [← h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end Realize

/-! ### The readings at the cell of the associators and the unitors -/

section Cell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped RNatCell.Notation.YB RNatCell.Notation.LObjY RNatCell.Notation.AlphY RNatCell.Notation.EActY
  RNatCell.Notation.CBaseY RNatCell.Notation.CRY RNatCell.Notation.ExtCY_2 RNatCell.Notation.CRc
  RNatCell.Notation.AWY

/-- **The cast of the legs along an equality of lists of letters of the cell.** -/
def legsCast {l l' : List Bool} (h : l = l') : strType q (cellLegs l') ≃ strType q (cellLegs l) :=
  Equiv.cast (congrArg (fun l => strType q (cellLegs l)) h.symm)

/-- The coordinates of the reading at the cell on a list of letters of the cell: the place `𝒪` and the string of legs
(`cellStringEquiv U` at the realization word of `U`). -/
def cellLegsEquiv (l : List Bool) :
    (shoreFamily Y.M).Tup bundleSort × strType q (cellLegs l) ≃
      S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) (RNatCell.wireBase Y l) :=
  (cellTupEquiv Y).prodCongr ((keptStrEquiv period l).trans (RNatCell.wireCoordEquiv Y l))

/-- The reading at the cell of a map followed by an identification of words along an equality of lists, on the strings
of legs, is the reading of the map with its target legs cast. -/
theorem cellRead_comp_eqToHom {m l l' : List Bool} (h : l = l')
    (ψ : ChainData.wordObj (ExtCY) m ⟶ ChainData.wordObj (ExtCY) l)
    {β : Type} (c : β → S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) (RNatCell.wireBase Y m)) :
    ((CRc) (ψ ≫ eqToHom (congrArg (ChainData.wordObj (ExtCY)) h))).submatrix (cellLegsEquiv Y l') c =
      ((CRc) ψ).submatrix (cellLegsEquiv Y l ∘ Prod.map id (legsCast h)) c := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  rfl

/-- **A map of words realized as the identity followed by an identification of the realization words has the map of
strings of the identity**, its target legs read through the cast of the legs. -/
theorem cellHost_stringMap_of_realize {X X' : Detectors.Alpha.AWords (LObjY)} (φ : X ⟶ X')
    (h : (AlphY).rword X = (AlphY).rword X')
    (hφ : (AlphY).realize φ.hom =
      (AlphY).realize (U := X) (V := X) (𝟙 _) ≫ eqToHom (congrArg (ChainData.wordObj (ExtCY)) h)) :
    cellHost_stringMap Y φ = (cellHost_stringMap Y (𝟙 X)).submatrix (Prod.map id (legsCast h)) id := by
  unfold cellHost_stringMap
  rw [Matrix.submatrix_submatrix]
  change ((CRc) ((AlphY).realize φ.hom)).submatrix (cellLegsEquiv Y ((AlphY).rword X'))
      (cellLegsEquiv Y ((AlphY).rword X)) =
    ((CRc) ((AlphY).realize (U := X) (V := X) (𝟙 _))).submatrix
      (cellLegsEquiv Y ((AlphY).rword X) ∘ Prod.map id (legsCast h))
      (cellLegsEquiv Y ((AlphY).rword X) ∘ id)
  rw [hφ]
  exact cellRead_comp_eqToHom Y h _ _

/-- **The map of strings of an associator** (Lemma 15.68) is the map of strings of the identity of its source, its
target legs `T (T' T'')` read as `(T T') T''`. -/
theorem cellHost_stringMap_assoc (U U' U'' : Detectors.Alpha.AWords (LObjY)) :
    cellHost_stringMap Y (α_ U U' U'').hom =
      (cellHost_stringMap Y (𝟙 ((U ⊗ U') ⊗ U''))).submatrix
        (Prod.map id (legsCast (List.append_assoc ((AlphY).rword U) ((AlphY).rword U') ((AlphY).rword U'')))) id :=
  cellHost_stringMap_of_realize Y _ _ (realize_associator_hom_eq (AlphY) U U' U'')

/-- **The map of strings of an inverse associator** is the map of strings of the identity of its source, its target
legs `(T T') T''` read as `T (T' T'')`. -/
theorem cellHost_stringMap_assoc_inv (U U' U'' : Detectors.Alpha.AWords (LObjY)) :
    cellHost_stringMap Y (α_ U U' U'').inv =
      (cellHost_stringMap Y (𝟙 (U ⊗ (U' ⊗ U'')))).submatrix
        (Prod.map id (legsCast (List.append_assoc ((AlphY).rword U) ((AlphY).rword U') ((AlphY).rword U'')).symm))
        id :=
  cellHost_stringMap_of_realize Y _ _
    (realize_inv_eq (AlphY) (Iso.inv_hom_id (α_ (Detectors.Alpha.aread (LObjY) U) (Detectors.Alpha.aread (LObjY) U')
      (Detectors.Alpha.aread (LObjY) U''))) (realize_associator_hom_eq (AlphY) U U' U''))

/-- **The map of strings of an inverse left unitor** is the map of strings of the identity, on the legs
`[] ++ T = T`. -/
theorem cellHost_stringMap_leftUnitor_inv (U : Detectors.Alpha.AWords (LObjY)) :
    cellHost_stringMap Y (λ_ U).inv =
      (cellHost_stringMap Y (𝟙 U)).submatrix (Prod.map id (legsCast (List.nil_append ((AlphY).rword U)).symm)) id :=
  cellHost_stringMap_of_realize Y _ _ (realize_leftUnitor_inv_eq (AlphY) U)

/-- **The map of strings of a left unitor** is the map of strings of the identity of its source, on the legs
`[] ++ T = T`. -/
theorem cellHost_stringMap_leftUnitor (U : Detectors.Alpha.AWords (LObjY)) :
    cellHost_stringMap Y (λ_ U).hom =
      (cellHost_stringMap Y (𝟙 (𝟙_ _ ⊗ U))).submatrix (Prod.map id (legsCast (List.nil_append ((AlphY).rword U)))) id :=
  cellHost_stringMap_of_realize Y _ _
    (realize_inv_eq (AlphY) (Iso.hom_inv_id (λ_ (Detectors.Alpha.aread (LObjY) U)))
      (realize_leftUnitor_inv_eq (AlphY) U))

/-- **The map of strings of an inverse right unitor** is the map of strings of the identity, its target legs `T []`
read as `T`. -/
theorem cellHost_stringMap_rightUnitor_inv (U : Detectors.Alpha.AWords (LObjY)) :
    cellHost_stringMap Y (ρ_ U).inv =
      (cellHost_stringMap Y (𝟙 U)).submatrix (Prod.map id (legsCast (List.append_nil ((AlphY).rword U)).symm)) id :=
  cellHost_stringMap_of_realize Y _ _ (realize_rightUnitor_inv_eq (AlphY) U)

/-- **The map of strings of a right unitor** is the map of strings of the identity of its source, its target legs `T`
read as `T []`. -/
theorem cellHost_stringMap_rightUnitor (U : Detectors.Alpha.AWords (LObjY)) :
    cellHost_stringMap Y (ρ_ U).hom =
      (cellHost_stringMap Y (𝟙 (U ⊗ 𝟙_ _))).submatrix (Prod.map id (legsCast (List.append_nil ((AlphY).rword U))))
        id :=
  cellHost_stringMap_of_realize Y _ _
    (realize_inv_eq (AlphY) (Iso.hom_inv_id (ρ_ (Detectors.Alpha.aread (LObjY) U)))
      (realize_rightUnitor_inv_eq (AlphY) U))

/-! ### The map of strings of the identity of a word is a projection -/

/-- **The map of strings of the identity of a word is idempotent.** -/
theorem cellHost_stringMap_id_mul_self (U : Detectors.Alpha.AWords (LObjY)) :
    cellHost_stringMap Y (𝟙 U) * cellHost_stringMap Y (𝟙 U) = cellHost_stringMap Y (𝟙 U) := by
  have h := cellHost_stringMap_comp Y (g := 𝟙 U) (h := 𝟙 U) ((EActY).id_mem _) ((EActY).id_mem _)
  rw [Category.comp_id] at h
  exact h.symm

/-- **The map of strings of the identity of a word is self-adjoint.** -/
theorem cellHost_stringMap_id_conjTranspose (U : Detectors.Alpha.AWords (LObjY)) :
    (cellHost_stringMap Y (𝟙 U))ᴴ = cellHost_stringMap Y (𝟙 U) := by
  unfold cellHost_stringMap
  rw [Matrix.conjTranspose_submatrix, ← RNatCell.cellLastRead_adjointY Y (f := 𝟙 U) ((EActY).id_mem _)]
  congr 2
  exact ComplexDagger.adjoint_id _ U

/-- **The map of strings of the identity of a word is a projection** (rule (L4)): a realisable idempotent commuting
with the two actions of the list `𝒪`. -/
theorem cellHost_stringMap_id_anchored (U : Detectors.Alpha.AWords (LObjY)) :
    AnchoredStringMap Y.M (cellLegs ((AlphY).rword U)) (cellLegs ((AlphY).rword U)) (cellHost_stringMap Y (𝟙 U))
      none :=
  AnchoredStringMap.idem _ (cellHost_stringMap_realisable Y ((EActY).id_mem _)) (cellHost_stringMap_id_mul_self Y U)
    (cellHost_stringMap_acts Y ((EActY).id_mem _))

end Cell

end SymPlGH.Paper.Section15Steps
