module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyTransport
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCoherence
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The transports of the associators and unitors of the words of all the shores (Lemmas 15.17 and 13.19)

Lemma 13.19 (for a word take successive passages; successive tensorators agree by
associativity), Lemma 15.17 (the base change: the transport of the maps of words to the
openings of the base words).

On the words over the alphabet of all the shores at the cell (`CellCopyTransport`):

* `copyTransportE_assocWordIso`, `copyTransportE_unitWordIso`: the comparisons of the realization words of
  `U (V W)` with `(U V) W` and of `U` with `U 𝟙` in the wire transport to the matrices of the bijections of the
  coordinates of the base words (with `copyTransportE_whiskerRight`, `copyTransportE_rightUnitor_inv`);
* `copyAssocCoords`, `copyUnitCoords`: these bijections on the base words of words over the alphabet, the pairs of
  coordinates of the factors reassociated, and the coordinates paired with the point of the empty word
  (`copyAssocCoords_eq_append`, `copyUnitCoords_eq_append`);
* `copyTransport_associator_inv_comp`, `_hom_comp`, `copyTransport_comp_associator_inv`, `_hom`, and the same for
  the left and right unitors: **the transport of a map before or after an associator or a unitor is the transport
  of the map read through these bijections**, the columns for a structural map before it, the rows for one after it.
  The left unitor changes no coordinates: the base word of `𝟙 ⊗ U` is that of `U`.

The structural maps are moved at the level of the realizations (`realize_comp_assocInv_eq`,
`realize_eq_assocWordIso_comp`, `realize_eq_comp_assocHom` and their unitor forms, over any realized alphabet).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker


section Generic

/-- A product with a matrix equal to the identity. -/
theorem mul_eq_of_eq_one {m n : Type} [Fintype m] [DecidableEq m] {M : Matrix m m ℂ} (R : Matrix m n ℂ)
    (h : M = 1) : M * R = R := by
  rw [h, Matrix.one_mul]

/-- A product with the matrix of a bijection beside the identity on the right is the matrix with its columns read
through the bijection. -/
theorem eq_submatrix_of_eq_mul {K X X' m : Type} [Fintype K] [DecidableEq K] [Fintype X'] [DecidableEq X']
    {T : Matrix m (K × X) ℂ} {M : Matrix m (K × X') ℂ} {N : Matrix (K × X') (K × X) ℂ} (e : X ≃ X')
    (h₁ : T = M * N) (h₂ : N = (1 : Matrix K K ℂ) ⊗ₖ ofEquiv e) :
    T = M.submatrix id ((Equiv.refl K).prodCongr e) := by
  rw [h₁, h₂, ← ofEquiv_refl, ofEquiv_prod, mul_ofEquiv]

/-- A product with the matrix of a bijection beside the identity on the left is the matrix with its rows read
through the inverse bijection. -/
theorem eq_submatrix_rows_of_eq_mul {K X X' n : Type} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X']
    {T : Matrix (K × X') n ℂ} {M : Matrix (K × X) n ℂ} {N : Matrix (K × X') (K × X) ℂ} (e : X ≃ X')
    (h₁ : T = N * M) (h₂ : N = (1 : Matrix K K ℂ) ⊗ₖ ofEquiv e) :
    T = M.submatrix ((Equiv.refl K).prodCongr e).symm id := by
  rw [h₁, h₂, ← ofEquiv_refl, ofEquiv_prod, ofEquiv_mul]

/-- A matrix with its columns read through a bijection is recovered through the inverse bijection. -/
theorem eq_submatrix_symm_of_eq {m n n' : Type} {X : Matrix m n ℂ} {T : Matrix m n' ℂ} (e : n' ≃ n)
    (h : T = X.submatrix id e) : X = T.submatrix id e.symm := by
  rw [h, Matrix.submatrix_submatrix]
  ext i j
  simp

/-- A matrix with its rows read through a bijection is recovered through the inverse bijection. -/
theorem eq_submatrix_rows_symm_of_eq {m m' n : Type} {X : Matrix m n ℂ} {T : Matrix m' n ℂ} (e : m' ≃ m)
    (h : T = X.submatrix e id) : X = T.submatrix e.symm id := by
  rw [h, Matrix.submatrix_submatrix]
  ext i j
  simp

end Generic

section RealizeStructural

variable {Cc : Type*} [Category Cc] [MonoidalCategory Cc] [Preadditive Cc] [Linear ℂ Cc] [MonoidalPreadditive Cc]
  [MonoidalLinear ℂ Cc] {d : MonoidalDagger Cc} {act : ActualClass d} {D : ChainData d act} {L : Type}
  (A : Detectors.Alpha.Realized D L)

omit [Preadditive Cc] [Linear ℂ Cc] [MonoidalPreadditive Cc] [MonoidalLinear ℂ Cc] in
/-- The inverse associator before three inclusions is the inclusion of the reassociated words through two
comparisons. -/
theorem associator_inv_incl {a b c a' b' c' bc ab z : Cc} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c')
    (i : bc ≅ b' ⊗ c') (j : ab ≅ a' ⊗ b') (k : ab ⊗ c' ⟶ z) :
    (α_ a b c).inv ≫ (((f ⊗ₘ g) ≫ j.inv) ⊗ₘ h) ≫ k =
      (f ⊗ₘ ((g ⊗ₘ h) ≫ i.inv)) ≫ (a' ◁ i.hom) ≫ (α_ _ _ _).inv ≫ (j.inv ▷ c') ≫ k := by
  simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc,
    Iso.inv_hom_id, associator_inv_naturality_assoc]

omit [Preadditive Cc] [Linear ℂ Cc] [MonoidalPreadditive Cc] [MonoidalLinear ℂ Cc] in
/-- The inverse left unitor before the inclusion beside the unit and the left unitor is the inclusion. -/
theorem leftUnitor_inv_incl {a b : Cc} (r : a ⟶ b) : (λ_ a).inv ≫ (𝟙 (𝟙_ Cc) ⊗ₘ r) ≫ (λ_ b).hom = r := by
  rw [id_tensorHom, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The realization of a map followed by the inverse associator** is the realization of the map followed by the
comparison of the realization words. -/
theorem realize_comp_assocInv_eq {U V W X : FreeMonoidalCategory L}
    (f : Detectors.Alpha.aread A.obj X ⟶ Detectors.Alpha.aread A.obj (U.tensor (V.tensor W))) :
    A.realize (V := (U.tensor V).tensor W)
        (f ≫ (α_ (Detectors.Alpha.aread A.obj U) (Detectors.Alpha.aread A.obj V)
          (Detectors.Alpha.aread A.obj W)).inv) =
      A.realize (V := U.tensor (V.tensor W)) f ≫
        Detectors.Alpha.Realized.assocWordIso (D := D) (A.rword U) (A.rword V) (A.rword W) := by
  have key := associator_inv_incl (A.rincl U) (A.rincl V) (A.rincl W) (D.appendIso (A.rword V) (A.rword W))
    (D.appendIso (A.rword U) (A.rword V)) (D.appendIso (A.rword U ++ A.rword V) (A.rword W)).inv
  show d.adjoint (A.rincl X) ≫ (f ≫ _) ≫ (((A.rincl U ⊗ₘ A.rincl V) ≫ (D.appendIso _ _).inv) ⊗ₘ A.rincl W) ≫
      (D.appendIso _ _).inv =
    (d.adjoint (A.rincl X) ≫ f ≫ ((A.rincl U ⊗ₘ ((A.rincl V ⊗ₘ A.rincl W) ≫ (D.appendIso _ _).inv)) ≫
      (D.appendIso _ _).inv)) ≫ (D.appendIso _ _).hom ≫ _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun t => d.adjoint (A.rincl X) ≫ f ≫ t) key

/-- **The realization of a map is the comparison of the realization words followed by the realization of the map
after the associator.** -/
theorem realize_eq_assocWordIso_comp {U V W Z : FreeMonoidalCategory L}
    (h : Detectors.Alpha.aread A.obj (U.tensor (V.tensor W)) ⟶ Detectors.Alpha.aread A.obj Z) :
    A.realize (U := U.tensor (V.tensor W)) h =
      Detectors.Alpha.Realized.assocWordIso (D := D) (A.rword U) (A.rword V) (A.rword W) ≫
        A.realize (U := (U.tensor V).tensor W)
          ((α_ (Detectors.Alpha.aread A.obj U) (Detectors.Alpha.aread A.obj V)
            (Detectors.Alpha.aread A.obj W)).hom ≫ h) := by
  have e := Detectors.Alpha.Realized.realize_associator_inv_comp A (U := U) (V := V) (W := W) (Z := Z)
    ((α_ (Detectors.Alpha.aread A.obj U) (Detectors.Alpha.aread A.obj V) (Detectors.Alpha.aread A.obj W)).hom ≫ h)
  exact (congrArg (A.realize (U := U.tensor (V.tensor W)) (V := Z))
    (Iso.inv_hom_id_assoc (α_ (Detectors.Alpha.aread A.obj U) (Detectors.Alpha.aread A.obj V)
      (Detectors.Alpha.aread A.obj W)) h).symm).trans e

/-- **The realization of a map is the realization of the map followed by the associator, then the comparison of
the realization words.** -/
theorem realize_eq_comp_assocHom {U V W X : FreeMonoidalCategory L}
    (f : Detectors.Alpha.aread A.obj X ⟶ Detectors.Alpha.aread A.obj ((U.tensor V).tensor W)) :
    A.realize (V := (U.tensor V).tensor W) f =
      A.realize (V := U.tensor (V.tensor W))
          (f ≫ (α_ (Detectors.Alpha.aread A.obj U) (Detectors.Alpha.aread A.obj V)
            (Detectors.Alpha.aread A.obj W)).hom) ≫
        Detectors.Alpha.Realized.assocWordIso (D := D) (A.rword U) (A.rword V) (A.rword W) := by
  have e := realize_comp_assocInv_eq A (U := U) (V := V) (W := W) (X := X)
    (f ≫ (α_ (Detectors.Alpha.aread A.obj U) (Detectors.Alpha.aread A.obj V) (Detectors.Alpha.aread A.obj W)).hom)
  exact (congrArg (A.realize (U := X) (V := (U.tensor V).tensor W))
    (((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id f))).symm :
      f = (f ≫ (α_ (Detectors.Alpha.aread A.obj U) (Detectors.Alpha.aread A.obj V)
        (Detectors.Alpha.aread A.obj W)).hom) ≫ (α_ (Detectors.Alpha.aread A.obj U)
          (Detectors.Alpha.aread A.obj V) (Detectors.Alpha.aread A.obj W)).inv)).trans e

/-- **The realization of a map followed by the inverse left unitor** is the realization of the map. -/
theorem realize_comp_leftUnitorInv_eq {U X : FreeMonoidalCategory L}
    (f : Detectors.Alpha.aread A.obj X ⟶ Detectors.Alpha.aread A.obj U) :
    A.realize (V := FreeMonoidalCategory.unit.tensor U) (f ≫ (λ_ (Detectors.Alpha.aread A.obj U)).inv) =
      A.realize (V := U) f := by
  show d.adjoint (A.rincl X) ≫ (f ≫ _) ≫ ((𝟙 (𝟙_ Cc) ⊗ₘ A.rincl U) ≫ (λ_ (D.wordObj (A.rword U))).hom) =
    d.adjoint (A.rincl X) ≫ f ≫ A.rincl U
  simp only [Category.assoc]
  exact congrArg (fun t => d.adjoint (A.rincl X) ≫ f ≫ t) (leftUnitor_inv_incl (A.rincl U))

/-- **The realization of a map is the comparison of the realization words of `U` and `U 𝟙` followed by the
realization of the map after the right unitor.** -/
theorem realize_eq_unitWordIso_comp {U Z : FreeMonoidalCategory L}
    (h : Detectors.Alpha.aread A.obj U ⟶ Detectors.Alpha.aread A.obj Z) :
    A.realize (U := U) h = Detectors.Alpha.Realized.unitWordIso (D := D) (A.rword U) ≫
      A.realize (U := U.tensor FreeMonoidalCategory.unit) ((ρ_ (Detectors.Alpha.aread A.obj U)).hom ≫ h) := by
  have e := Detectors.Alpha.Realized.realize_rightUnitor_inv_comp A (U := U) (Z := Z)
    ((ρ_ (Detectors.Alpha.aread A.obj U)).hom ≫ h)
  exact (congrArg (A.realize (U := U) (V := Z))
    (Iso.inv_hom_id_assoc (ρ_ (Detectors.Alpha.aread A.obj U)) h).symm).trans e

end RealizeStructural

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl



/-! ### The structural maps of the words in the wire -/

/-- The right whiskering by a word with a unitary isometry transports to the right tensor rule. -/
theorem copyTransportE_whiskerRight {X u v : FEWY} (hX : (FJCY) X) (φ : u ⟶ v) :
    copyTransportE Y (φ ▷ X) = Fine.rtensor ((FBWY) X) (copyTransportE Y φ) :=
  (congrArg (copyTransportE Y) (MonoidalCategory.tensorHom_id φ X).symm).trans
    ((copyTransportE_tensorHom Y φ (𝟙 X)).trans (mul_eq_of_eq_one _
      ((congrArg (Fine.ltensor Y.O.res (PcY) ((FBWY) v)) (copyTransportE_id_of_coiso Y hX)).trans
        (ltensor_one_cell Y _))))

/-- The transport of a map of words is read from its transport to the base words. -/
theorem copyTransportE_eq_of_extHom {u v : FEWY} {φ : u ⟶ v}
    {f : @Quiver.Hom (ReadWords.Words _) _ ((FBWY) u) ((FBWY) v)}
    (h : ReadWords.extHom (fun a => ((FRngY) a).j) φ = f) :
    copyTransportE Y φ = OpenedCarrierData.wmat (Fine.wordTransport Y.O.res (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res) _ _ f.hom) := by
  subst h
  rfl

/-- **The inverse right unitor of a word with a unitary isometry transports to the adjoint of the unit map.** -/
theorem copyTransportE_rightUnitor_inv {u : FEWY} (hu : (FJCY) u) :
    copyTransportE Y (ρ_ u).inv = ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
      CodeFamily.Carrier.rightUnitorMat (Fine.wordTy (YB) ((FBWY) u)))ᴴ := by
  have e1 := extHom_id_of_coiso (fun a => ((FRngY) a).j) (u := u ⊗ 𝟙_ (FEWY)) (hu.tensor _ (extCoiso_empty _))
  have e := extHom_rightUnitor_inv_comp (fun a => ((FRngY) a).j) (𝟙 (u ⊗ 𝟙_ (FEWY)))
  have e' := (congrArg (ReadWords.extHom (fun a => ((FRngY) a).j)) (Category.comp_id (ρ_ u).inv).symm).trans
    (e.trans ((congrArg (_ ≫ ·) e1).trans (Category.comp_id _)))
  exact (copyTransportE_eq_of_extHom Y e').trans
    (Fine.mat_wordTransport_rightUnitor_inv Y.O.res (PcY) _ ((FBWY) u))

/-- **The coordinates of the comparison of `a (b c)` with `(a b) c`** in the words of the wire: the comparisons of
the juxtaposed coordinates and the reassociation of the pairs. -/
def copyAssocEquiv (a b c : List Bool) :
    Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj (a ++ (b ++ c)))) ≃
      Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj (a ++ b ++ c))) :=
  ((FWAY) a (b ++ c)).trans (((Equiv.refl _).prodCongr ((FWAY) b c)).trans ((Equiv.prodAssoc _ _ _).symm.trans
    ((((FWAY) a b).symm.prodCongr (Equiv.refl _)).trans ((FWAY) (a ++ b) c).symm)))

/-- **The comparison of the realization words of `U (V W)` and `(U V) W`** in the words of the wire of all the
shores transports to the matrix of the bijection of the coordinates of the base words. -/
theorem copyTransportE_assocWordIso (a b c : List Bool) :
    copyTransportE Y (Detectors.Alpha.Realized.assocWordIso (D := FExtY) a b c) =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (copyAssocEquiv Y a b c) := by
  have h2 : copyTransportE Y ((FExtY).wordObj a ◁ ((FExtY).appendIso b c).hom) =
      ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBWY) ((FExtY).wordObj a))) Y.O.sort Y.O.res.ι)
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv ((FWAY) b c)) :=
    (copyTransportE_whiskerLeft Y (copy_wordObj_coiso Y a) _).trans ((congrArg (Fine.ltensor Y.O.res (PcY) _)
      (copyTransportE_appendIso_hom Y b c)).trans (ltensor_eq_ltensorMat Y _ _))
  have h4 : copyTransportE Y (((FExtY).appendIso a b).inv ▷ (FExtY).wordObj c) =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (((FWAY) a b).symm.prodCongr (Equiv.refl _)) :=
    (copyTransportE_whiskerRight Y (copy_wordObj_coiso Y c) _).trans ((congrArg (Fine.rtensor _)
      (copyTransportE_appendIso_inv Y a b)).trans (rtensor_one_kronecker_ofEquiv Y _ _))
  have c1 := copyTransportE_comp Y ((FExtY).appendIso a (b ++ c)).hom
    (((FExtY).wordObj a ◁ ((FExtY).appendIso b c).hom) ≫ (α_ _ _ _).inv ≫
      (((FExtY).appendIso a b).inv ▷ (FExtY).wordObj c) ≫ ((FExtY).appendIso (a ++ b) c).inv)
  have c2 := copyTransportE_comp Y ((FExtY).wordObj a ◁ ((FExtY).appendIso b c).hom)
    ((α_ _ _ _).inv ≫ (((FExtY).appendIso a b).inv ▷ (FExtY).wordObj c) ≫ ((FExtY).appendIso (a ++ b) c).inv)
  have c3 := copyTransportE_comp Y (α_ ((FExtY).wordObj a) ((FExtY).wordObj b) ((FExtY).wordObj c)).inv
    ((((FExtY).appendIso a b).inv ▷ (FExtY).wordObj c) ≫ ((FExtY).appendIso (a ++ b) c).inv)
  have c4 := copyTransportE_comp Y (((FExtY).appendIso a b).inv ▷ (FExtY).wordObj c)
    ((FExtY).appendIso (a ++ b) c).inv
  exact c1.trans ((congrArg (· * _) (c2.trans (congrArg (· * _) (c3.trans (congrArg (· * _) c4))))).trans
    (one_kronecker_assoc_chain _
      (Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) ((FBWY) ((FExtY).wordObj a)))).1
      _ _ _ _ (copyTransportE_appendIso_hom Y a (b ++ c)) h2
      (copyTransportE_associator_inv Y (copy_wordObj_coiso Y a) (copy_wordObj_coiso Y b) (copy_wordObj_coiso Y c))
      h4 (copyTransportE_appendIso_inv Y (a ++ b) c)))

/-- **The coordinates of the comparison of `a` with `a 𝟙`** in the words of the wire. -/
def copyUnitEquiv (a : List Bool) :
    Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj a)) ≃ Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj (a ++ []))) :=
  (Equiv.prodPUnit _).symm.trans ((FWAY) a []).symm

/-- **The comparison of the realization words of `U` and `U 𝟙`** in the words of the wire of all the shores
transports to the matrix of the bijection of the coordinates of the base words. -/
theorem copyTransportE_unitWordIso (a : List Bool) :
    copyTransportE Y (Detectors.Alpha.Realized.unitWordIso (D := FExtY) a) =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (copyUnitEquiv Y a) :=
  (copyTransportE_comp Y (ρ_ ((FExtY).wordObj a)).inv ((FExtY).appendIso a []).inv).trans
    (one_kronecker_unit_chain _ (copyTransportE_rightUnitor_inv Y (copy_wordObj_coiso Y a))
      (copyTransportE_appendIso_inv Y a []))

/-! ### The associators and unitors of the words over the alphabet of all the shores -/

/-- **The coordinates of the comparison of `A ⊗ (B ⊗ C)` with `(A ⊗ B) ⊗ C`**: the pairs of coordinates of the
factors, reassociated (`copyAssocCoords_eq_append`). -/
def copyAssocCoords (A B Cw : Detectors.Alpha.AWords (FObjY)) :
    Fine.wordTy (YB) (copyBase Y (A ⊗ (B ⊗ Cw))) ≃ Fine.wordTy (YB) (copyBase Y ((A ⊗ B) ⊗ Cw)) :=
  copyAssocEquiv Y ((FAlphY).rword A) ((FAlphY).rword B) ((FAlphY).rword Cw)

/-- **The coordinates of the comparison of `A ⊗ (B ⊗ C)` with `(A ⊗ B) ⊗ C` are the pairs of coordinates of the
factors, reassociated.** -/
theorem copyAssocCoords_eq_append (A B Cw : Detectors.Alpha.AWords (FObjY)) :
    copyAssocCoords Y A B Cw =
      (copyAppendEquiv Y A (B ⊗ Cw)).trans (((Equiv.refl _).prodCongr (copyAppendEquiv Y B Cw)).trans
        ((Equiv.prodAssoc _ _ _).symm.trans (((copyAppendEquiv Y A B).symm.prodCongr (Equiv.refl _)).trans
          (copyAppendEquiv Y (A ⊗ B) Cw).symm))) :=
  rfl

/-- **The coordinates of the comparison of `U` with `U ⊗ 𝟙`**: the coordinates paired with the point of the base
word of the empty word (`copyUnitCoords_eq_append`). -/
def copyUnitCoords (U : Detectors.Alpha.AWords (FObjY)) :
    Fine.wordTy (YB) (copyBase Y U) ≃ Fine.wordTy (YB) (copyBase Y (U ⊗ 𝟙_ (Detectors.Alpha.AWords (FObjY)))) :=
  copyUnitEquiv Y ((FAlphY).rword U)

/-- **The transport of a map after the associator** is the transport of the map with its columns read through the
inverse reassociation of the coordinates Lemma 13.19. -/
theorem copyTransport_associator_hom_comp (A B Cw Z : Detectors.Alpha.AWords (FObjY)) (h : A ⊗ (B ⊗ Cw) ⟶ Z) :
    copyTransport Y (U := (A ⊗ B) ⊗ Cw) (W := Z) ((α_ A B Cw).hom ≫ h) =
      (copyTransport Y (U := A ⊗ (B ⊗ Cw)) (W := Z) h).submatrix id
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAssocCoords Y A B Cw)).symm := by
  have r := realize_eq_assocWordIso_comp (FAlphY) (U := A) (V := B) (W := Cw) (Z := Z) h.hom
  have c := (congrArg (copyTransportE Y) r).trans (copyTransportE_comp Y _ _)
  have m := copyTransportE_assocWordIso Y ((FAlphY).rword A) ((FAlphY).rword B) ((FAlphY).rword Cw)
  exact eq_submatrix_symm_of_eq _ (eq_submatrix_of_eq_mul _ c m)

/-- **The transport of a map followed by the associator** is the transport of the map with its rows read through
the reassociation of the coordinates Lemma 13.19. -/
theorem copyTransport_comp_associator_hom (A B Cw X : Detectors.Alpha.AWords (FObjY)) (f : X ⟶ (A ⊗ B) ⊗ Cw) :
    copyTransport Y (U := X) (W := A ⊗ (B ⊗ Cw)) (f ≫ (α_ A B Cw).hom) =
      (copyTransport Y (U := X) (W := (A ⊗ B) ⊗ Cw) f).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAssocCoords Y A B Cw)) id := by
  have r := realize_eq_comp_assocHom (FAlphY) (U := A) (V := B) (W := Cw) (X := X) f.hom
  have c := (congrArg (copyTransportE Y) r).trans (copyTransportE_comp Y _ _)
  have m := copyTransportE_assocWordIso Y ((FAlphY).rword A) ((FAlphY).rword B) ((FAlphY).rword Cw)
  exact eq_submatrix_rows_symm_of_eq _ (eq_submatrix_rows_of_eq_mul _ c m)

/-- **The transport of a map after the inverse left unitor** is the transport of the map: the base word of `𝟙 ⊗ U`
is that of `U`. -/
theorem copyTransport_leftUnitor_inv_comp (U Z : Detectors.Alpha.AWords (FObjY))
    (g : 𝟙_ (Detectors.Alpha.AWords (FObjY)) ⊗ U ⟶ Z) :
    copyTransport Y (U := U) (W := Z) ((λ_ U).inv ≫ g) =
      copyTransport Y (U := 𝟙_ (Detectors.Alpha.AWords (FObjY)) ⊗ U) (W := Z) g :=
  congrArg (copyTransportE Y) (realize_leftUnitor_inv_comp (FAlphY) (U := U) (W := Z) g.hom)

/-- **The transport of a map followed by the inverse left unitor** is the transport of the map. -/
theorem copyTransport_comp_leftUnitor_inv (U X : Detectors.Alpha.AWords (FObjY)) (f : X ⟶ U) :
    copyTransport Y (U := X) (W := 𝟙_ (Detectors.Alpha.AWords (FObjY)) ⊗ U) (f ≫ (λ_ U).inv) =
      copyTransport Y (U := X) (W := U) f :=
  congrArg (copyTransportE Y) (realize_comp_leftUnitorInv_eq (FAlphY) (U := U) (X := X) f.hom)

/-- **The transport of a map after the right unitor** is the transport of the map with its columns read through
the inverse comparison of the coordinates. -/
theorem copyTransport_rightUnitor_hom_comp (U Z : Detectors.Alpha.AWords (FObjY)) (h : U ⟶ Z) :
    copyTransport Y (U := U ⊗ 𝟙_ (Detectors.Alpha.AWords (FObjY))) (W := Z) ((ρ_ U).hom ≫ h) =
      (copyTransport Y (U := U) (W := Z) h).submatrix id
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyUnitCoords Y U)).symm := by
  have r := realize_eq_unitWordIso_comp (FAlphY) (U := U) (Z := Z) h.hom
  have c := (congrArg (copyTransportE Y) r).trans (copyTransportE_comp Y _ _)
  exact eq_submatrix_symm_of_eq _ (eq_submatrix_of_eq_mul _ c (copyTransportE_unitWordIso Y ((FAlphY).rword U)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
