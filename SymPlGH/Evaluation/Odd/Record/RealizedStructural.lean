module

public import SymPlGH.Evaluation.Odd.Fine.WordTransportTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastRead
public import SymPlGH.Evaluation.Odd.Record.RecordChainCable
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetters

/-!
# The realization of the structural maps of words in juxtaposed coordinates

Lemma 15.17 (a code is realized in the opened word of the letters of its realization, the
associator and the unitors by the identifications of the juxtaposed words), Lemma 13.19.

The coordinates of a word juxtaposed in two ways are related by the reassociation of the pairs
(`appendEquiv_append_assoc`), and those of a word juxtaposed with the empty word are its coordinates
(`appendEquiv_append_nil`). The realization over the field of the record along an identification of equal words is the
realization in the transported coordinates (`RecordDatum.ocast_recordWordRealizeAtL`), and a realized matrix followed by
the identity beside the matrix of a bijection is the realization in the coordinates moved by the bijection
(`RecordDatum.recordWordRealizeAtL_mul_ofEquiv`).

For an alphabet realized in words, the realization of a map after the inverse associator, or after the inverse right
unitor, is the realization of the map after the comparison of the realization words through the append isomorphisms
(`Realized.realize_associator_inv_comp`, `Realized.realize_rightUnitor_inv_comp`), and at the whole reference the
inverse right unitor transports to the adjoint of the unit map (`Fine.mat_wordTransport_rightUnitor_inv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The coordinates of juxtaposed words -/

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.OrderedCoordinateMatrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- A cast between products with equal second factors acts on the second component. -/
theorem cast_prod_mk_snd {A B B' : Type} (h : B = B') (h' : (A × B) = (A × B')) (a : A) (b : B) :
    cast h' (a, b) = (a, cast h b) := by
  subst h
  rfl

section AppendCoords

variable {n : ℕ} (dim : Fin n → ℕ)

/-- **The coordinates of a word juxtaposed in two ways**: splitting `(x y) w` after the reassociation of the words is
splitting `x (y w)` twice and joining the first two parts. -/
theorem appendEquiv_append_assoc : ∀ (x y w : List (Fin n)) (z : WordIdx dim (x ++ (y ++ w))),
    appendEquiv dim (x ++ y) w (cast (congrArg (WordIdx dim) (List.append_assoc x y w).symm) z) =
      ((appendEquiv dim x y).symm ((appendEquiv dim x (y ++ w) z).1,
          (appendEquiv dim y w (appendEquiv dim x (y ++ w) z).2).1),
        (appendEquiv dim y w (appendEquiv dim x (y ++ w) z).2).2)
  | [], _, _, _ => rfl
  | a :: x, y, w, (i, z) => by
    have hc : cast (congrArg (WordIdx dim) (List.append_assoc (a :: x) y w).symm)
        ((i, z) : WordIdx dim (a :: x ++ (y ++ w))) =
        ((i, cast (congrArg (WordIdx dim) (List.append_assoc x y w).symm) z) : WordIdx dim (a :: (x ++ y) ++ w)) :=
      cast_prod_mk_snd _ _ i z
    rw [hc]
    show ((i, (appendEquiv dim (x ++ y) w (cast (congrArg (WordIdx dim) (List.append_assoc x y w).symm) z)).1),
      (appendEquiv dim (x ++ y) w (cast (congrArg (WordIdx dim) (List.append_assoc x y w).symm) z)).2) = _
    rw [appendEquiv_append_assoc x y w z]
    rfl

/-- **The coordinates of a word juxtaposed with the empty word** are the coordinates of the word. -/
theorem appendEquiv_append_nil : ∀ (x : List (Fin n)) (z : WordIdx dim x),
    (appendEquiv dim x [] (cast (congrArg (WordIdx dim) (List.append_nil x).symm) z)).1 = z
  | [], _ => rfl
  | a :: x, (i, z) => by
    have hc : cast (congrArg (WordIdx dim) (List.append_nil (a :: x)).symm) ((i, z) : WordIdx dim (a :: x)) =
        ((i, cast (congrArg (WordIdx dim) (List.append_nil x).symm) z) : WordIdx dim (a :: (x ++ []))) :=
      cast_prod_mk_snd _ _ i z
    rw [hc]
    show (i, (appendEquiv dim x [] (cast (congrArg (WordIdx dim) (List.append_nil x).symm) z)).1) = (i, z)
    rw [appendEquiv_append_nil x z]

end AppendCoords

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {m' : Matrix (Fin Rr.rdim) (Fin Rr.rdim × Fin Rr.rdim) ℂ}
  {η' : Matrix (Fin Rr.rdim) Unit ℂ} (C : RefChain R m' η')
  {Y Z Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype Y'] [DecidableEq Y']
  (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = m' i (a, b)) (hK : MatOverL L C.K)
  (hu : MatOverL L R.unitCol)

/-- **The realization along an identification of equal words** is the realization in the coordinates transported
along it. -/
theorem ocast_recordWordRealizeAtL {u v u' v' : List (Fin Rr.letters)} (hu₁ : u = u') (hv₁ : v = v')
    (eu : WordIdx Rr.letterDim u ≃ Y) (ev : WordIdx Rr.letterDim v ≃ Z) {f : Matrix (Fin k × Z) (Fin k × Y) ℂ}
    (hf : MatOverL L f) :
    ocast Rr hu₁ hv₁ (recordWordRealizeAtL laws C hm eu ev hK hu hf) =
      recordWordRealizeAtL laws C hm ((Equiv.cast (congrArg (WordIdx Rr.letterDim) hu₁.symm)).trans eu)
        ((Equiv.cast (congrArg (WordIdx Rr.letterDim) hv₁.symm)).trans ev) hK hu hf := by
  subst hu₁ hv₁
  rfl

/-- **A realized matrix followed by the identity beside the matrix of a bijection** is the realization of the matrix
in the coordinates moved by the bijection. -/
theorem recordWordRealizeAtL_mul_ofEquiv {u v : List (Fin Rr.letters)} (eu : WordIdx Rr.letterDim u ≃ Y')
    (ev : WordIdx Rr.letterDim v ≃ Z) (τ : Y' ≃ Y) {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : MatOverL L f)
    (hf' : MatOverL L (f * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ofEquiv τ))) :
    recordWordRealizeAtL laws C hm eu ev hK hu hf' = recordWordRealizeAtL laws C hm (eu.trans τ) ev hK hu hf := by
  have hfe : f * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ofEquiv τ) = reix τ (Equiv.refl Z) f :=
    (mul_one_kronecker_ofEquiv f τ).trans rfl
  have hf'' : MatOverL L (reix τ (Equiv.refl Z) f) := hfe ▸ hf'
  refine (recordWordRealizeAtL_congr laws C hm hK hu rfl rfl hfe hf' hf'').trans ?_
  exact recordWordRealizeAtL_reix laws C hm hK hu eu ev τ (Equiv.refl Z) hf hf''

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

/-! ### The realization of the inverse associator and the inverse right unitor -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {L : Type} (A : Realized D L)

/-- **The comparison of the realization words of `U (V W)` and `(U V) W`** through the append isomorphisms. -/
abbrev assocWordIso (a b c : List Bool) : D.wordObj (a ++ (b ++ c)) ⟶ D.wordObj (a ++ b ++ c) :=
  (D.appendIso a (b ++ c)).hom ≫ (D.wordObj a ◁ (D.appendIso b c).hom) ≫ (α_ _ _ _).inv ≫
    ((D.appendIso a b).inv ▷ D.wordObj c) ≫ (D.appendIso (a ++ b) c).inv

/-- **The comparison of the realization word of `U` with that of `U 𝟙`** through the append isomorphism. -/
abbrev unitWordIso (a : List Bool) : D.wordObj a ⟶ D.wordObj (a ++ []) :=
  (ρ_ (D.wordObj a)).inv ≫ (D.appendIso a []).inv

/-- **The realization of a map after the inverse associator** is the realization of the map after the comparison of
the realization words. -/
theorem realize_associator_inv_comp {U V W Z : FreeMonoidalCategory L}
    (g : aread A.obj ((U.tensor V).tensor W) ⟶ aread A.obj Z) :
    A.realize (U := U.tensor (V.tensor W)) ((α_ (aread A.obj U) (aread A.obj V) (aread A.obj W)).inv ≫ g) =
      assocWordIso (D := D) (A.rword U) (A.rword V) (A.rword W) ≫ A.realize g := by
  have key : d.adjoint (A.rincl (U.tensor (V.tensor W))) ≫ (α_ (aread A.obj U) (aread A.obj V) (aread A.obj W)).inv =
      assocWordIso (D := D) (A.rword U) (A.rword V) (A.rword W) ≫ d.adjoint (A.rincl ((U.tensor V).tensor W)) := by
    show d.adjoint ((A.rincl U ⊗ₘ ((A.rincl V ⊗ₘ A.rincl W) ≫ (D.appendIso _ _).inv)) ≫ (D.appendIso _ _).inv) ≫
        (α_ (aread A.obj U) (aread A.obj V) (aread A.obj W)).inv =
      assocWordIso (D := D) (A.rword U) (A.rword V) (A.rword W) ≫
        d.adjoint ((((A.rincl U ⊗ₘ A.rincl V) ≫ (D.appendIso _ _).inv) ⊗ₘ A.rincl W) ≫ (D.appendIso _ _).inv)
    have e1 : d.adjoint (A.rincl U) ⊗ₘ ((D.appendIso (A.rword V) (A.rword W)).hom ≫
        (d.adjoint (A.rincl V) ⊗ₘ d.adjoint (A.rincl W))) =
        (D.wordObj (A.rword U) ◁ (D.appendIso (A.rword V) (A.rword W)).hom) ≫
          (d.adjoint (A.rincl U) ⊗ₘ (d.adjoint (A.rincl V) ⊗ₘ d.adjoint (A.rincl W))) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    have e2 : ((D.appendIso (A.rword U) (A.rword V)).inv ▷ D.wordObj (A.rword W)) ≫
        (((D.appendIso (A.rword U) (A.rword V)).hom ≫ (d.adjoint (A.rincl U) ⊗ₘ d.adjoint (A.rincl V))) ⊗ₘ
          d.adjoint (A.rincl W)) = (d.adjoint (A.rincl U) ⊗ₘ d.adjoint (A.rincl V)) ⊗ₘ d.adjoint (A.rincl W) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Iso.inv_hom_id_assoc, Category.id_comp]
    simp only [adjoint_comp', D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom']
    rw [e1]
    simp only [assocWordIso, Category.assoc, Iso.inv_hom_id_assoc]
    rw [e2, associator_inv_naturality]
  have h1 : A.realize (U := U.tensor (V.tensor W)) (V := (U.tensor V).tensor W)
      (α_ (aread A.obj U) (aread A.obj V) (aread A.obj W)).inv =
      assocWordIso (D := D) (A.rword U) (A.rword V) (A.rword W) ≫ A.rproj ((U.tensor V).tensor W) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.rincl ((U.tensor V).tensor W)) key).trans
      (Category.assoc _ _ _))
  exact (realize_comp A (U := U.tensor (V.tensor W)) (V := (U.tensor V).tensor W) _ g).trans
    ((congrArg (· ≫ A.realize g) h1).trans ((Category.assoc _ _ _).trans
      (congrArg (assocWordIso (D := D) (A.rword U) (A.rword V) (A.rword W) ≫ ·)
        (SymPlGH.Evaluation.Odd.Record.rproj_comp_realize A g))))

/-- **The realization of a map after the inverse right unitor** is the realization of the map after the comparison of
the realization words. -/
theorem realize_rightUnitor_inv_comp {U Z : FreeMonoidalCategory L}
    (g : aread A.obj (U.tensor FreeMonoidalCategory.unit) ⟶ aread A.obj Z) :
    A.realize (U := U) ((ρ_ (aread A.obj U)).inv ≫ g) = unitWordIso (D := D) (A.rword U) ≫ A.realize g := by
  have key : d.adjoint (A.rincl U) ≫ (ρ_ (aread A.obj U)).inv =
      unitWordIso (D := D) (A.rword U) ≫ d.adjoint (A.rincl (U.tensor FreeMonoidalCategory.unit)) := by
    have hadj : d.adjoint (A.rincl (U.tensor FreeMonoidalCategory.unit)) = (D.appendIso (A.rword U) []).hom ≫
        (d.adjoint (A.rincl U) ⊗ₘ d.adjoint (A.rincl FreeMonoidalCategory.unit)) := by
      show d.adjoint ((A.rincl U ⊗ₘ A.rincl FreeMonoidalCategory.unit) ≫ (D.appendIso _ _).inv) = _
      rw [adjoint_comp', D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom']
      rfl
    have h0 : d.adjoint (A.rincl FreeMonoidalCategory.unit) = 𝟙 _ := d.adjoint_id _
    erw [hadj, h0]
    exact (rightUnitor_inv_naturality (d.adjoint (A.rincl U))).trans
      ((congrArg ((ρ_ (D.wordObj (A.rword U))).inv ≫ ·) ((tensorHom_id _ _).symm.trans
        (Iso.inv_hom_id_assoc (D.appendIso (A.rword U) []) _).symm)).trans (Category.assoc _ _ _).symm)
  have h1 : A.realize (U := U) (V := U.tensor FreeMonoidalCategory.unit) (ρ_ (aread A.obj U)).inv =
      unitWordIso (D := D) (A.rword U) ≫ A.rproj (U.tensor FreeMonoidalCategory.unit) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.rincl (U.tensor FreeMonoidalCategory.unit)) key).trans
      (Category.assoc _ _ _))
  exact (realize_comp A (U := U) (V := U.tensor FreeMonoidalCategory.unit) _ g).trans
    ((congrArg (· ≫ A.realize g) h1).trans ((Category.assoc _ _ _).trans
      (congrArg (unitWordIso (D := D) (A.rword U) ≫ ·)
        (SymPlGH.Evaluation.Odd.Record.rproj_comp_realize A g))))

end SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

/-! ### The transport of the inverse right unitor at the whole reference -/

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

/-- The adjoint of the right unitor matrix is the matrix of the bijection `y ↦ (y, ())`. -/
theorem conjTranspose_rightUnitorMat (Y : Type) [DecidableEq Y] :
    (CodeFamily.Carrier.rightUnitorMat Y)ᴴ = ofEquiv (Equiv.prodPUnit Y).symm := by
  ext ⟨y, u⟩ y'
  simp only [conjTranspose_apply, CodeFamily.Carrier.rightUnitorMat, of_apply, ofEquiv_apply,
    Equiv.prodPUnit_symm_apply, Prod.mk.injEq, apply_ite (Star.star : ℂ → ℂ), star_one, star_zero]
  by_cases h : y = y' <;> simp [h]

/-- The right unitor beside the reference has orthonormal columns. -/
theorem one_kron_rightUnitorMat_adj_mul {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] :
    ((1 : Matrix A A ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat X)ᴴ *
      ((1 : Matrix A A ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat X) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, conjTranspose_rightUnitorMat]
  have h : CodeFamily.Carrier.rightUnitorMat X = ofEquiv (Equiv.prodPUnit X) := by
    rw [← conjTranspose_conjTranspose (CodeFamily.Carrier.rightUnitorMat X), conjTranspose_rightUnitorMat,
      ofEquiv_adj, Equiv.symm_symm]
  rw [h, ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl, one_kronecker_one]

section WholeTransport

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) ((1 : Matrix (Fin k) (Fin k) ℂ) * (1 : Matrix (Fin k) (Fin k) ℂ)ᴴ))

local notation "rd" => Words.real (letterRead R (corner_one R) (one_mem_refAlg' R) P pass)

/-- **The transport of the inverse right unitor at the whole reference** is the adjoint of the unit map, beside the
reference. -/
theorem mat_wordTransport_rightUnitor_inv (u : Word L) :
    OpenedCarrierData.wmat (wordTransport R (corner_one R) (one_mem_refAlg' R) P pass (u := u) (v := .tensor u .empty)
      (ρ_ (rd u)).inv) = ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (wordTy Y u))ᴴ := by
  have h1 : OpenedCarrierData.wmat (wordTransport R (corner_one R) (one_mem_refAlg' R) P pass (u := .tensor u .empty)
      (v := u) (ρ_ (rd u)).hom) = (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (wordTy Y u) :=
    (congrArg BimCat.mat (wordTransport_rightUnitor (word_coherence R (corner_one R) (one_mem_refAlg' R) P pass) u)).trans
      (mat_carrierHom _ _ _ _ _ _)
  have h2 : OpenedCarrierData.wmat (wordTransport R (corner_one R) (one_mem_refAlg' R) P pass (u := .tensor u .empty)
      (v := u) (ρ_ (rd u)).hom) * OpenedCarrierData.wmat (wordTransport R (corner_one R) (one_mem_refAlg' R) P pass
        (u := u) (v := .tensor u .empty) (ρ_ (rd u)).inv) = 1 := by
    have e := wordTransport_comp (R := R) (hV := corner_one R) (hp := one_mem_refAlg' R) (P := P) (pass := pass)
      (u := u) (v := .tensor u .empty) (w := u) (ρ_ (rd u)).inv (ρ_ (rd u)).hom
    rw [Iso.inv_hom_id, wordTransport_id] at e
    exact ((BimCat.mat_comp _ _).symm.trans (congrArg BimCat.mat e.symm)).trans (BimCat.mat_id _)
  rw [h1] at h2
  exact eq_conjTranspose_of_mul_eq_one (one_kron_rightUnitorMat_adj_mul (A := Fin k) (X := wordTy Y u)) h2

end WholeTransport

end SymPlGH.Evaluation.Odd.Fine
