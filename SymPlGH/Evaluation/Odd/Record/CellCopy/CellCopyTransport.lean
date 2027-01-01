module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOld
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transport of the maps of the words of all the shores at the cell (Lemmas 15.17 and 13.19)

Lemma 15.17 (in its proof, the base change: the transport of the maps of words to the openings of
the base words, and the transported `X^c`), Lemma 13.19 (the opening of a carrier; the tensor rule).

On the words of all the shores at the cell (`CellCopyOld`), as for the words of the cell:

* `copy_letter_coiso`, `copy_wordObj_coiso`: the words in `W`, `Wᵛ` have unitary isometries into their base words;
* `copyTransportE` with `copyTransportE_comp`, `copyTransportE_tensorHom`, `copyTransportE_id_of_coiso`, the
  unitors and associators, `copyTransportE_appendIso_hom`, `_inv`, `_tensorHom`, `_tensorHom'`;
* `copyTransport_comp`: **the transport takes composites to products**; `copyTransport_realize_tensorHom`,
  `copyTransport_realize_tensorHom'`: **the tensor rule and its interchange** on the pairs of coordinates.
-/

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

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl

/-! ### The words in the wire -/

/-- **The letters `W` and `Wᵛ` of all the shores have unitary isometries into their base words.** -/
theorem copy_letter_coiso (b : Bool) : (FJCY) ((FExtY).letter b) := by
  cases b
  · have hW : (FExtY).letter false = Word.letter (Sum.inl ReadWords.ShoreLetter.W) := rfl
    rw [hW]
    exact extCoiso_letter_inl _ _ (adjoint_id_comp_id _)
  · have hW : (FExtY).letter true = Word.letter (Sum.inl ReadWords.ShoreLetter.Wd) := rfl
    have hι : BimCat.adj (sideDualW Y.M.leftSide Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)) ≫
        sideDualW Y.M.leftSide Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.L1)
          (cpass_whole Y.O.res Y.M.Lv) = 𝟙 _ :=
      dualCarrierHom_coiso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [hW]
    exact extCoiso_letter_inl _ _ (adjoint_comp_id_comp_comp_id _ hι)

/-- **The words in the letters `W` and `Wᵛ` of all the shores have unitary isometries into their base words.** -/
theorem copy_wordObj_coiso (T : List Bool) : (FJCY) ((FExtY).wordObj T) :=
  extCoiso_wordObj _ (FExtY) (copy_letter_coiso Y) T

/-! ### The transport of the maps of the words with projection letters -/

/-- **The transport of a map of the words with projection letters of all the shores to the openings of the base
words.** -/
def copyTransportE {u v : FEWY} (φ : u ⟶ v) :
    Matrix (Fin Y.O.k × Fine.wordTy (YB) ((FBWY) v)) (Fin Y.O.k × Fine.wordTy (YB) ((FBWY) u)) ℂ :=
  OpenedCarrierData.wmat (Fine.wordTransport Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _ _
    (ReadWords.extHom (fun a => ((FRngY) a).j) φ).hom)

/-- The transport of a composite is the product of the transports. -/
theorem copyTransportE_comp {u v w : FEWY} (φ : u ⟶ v) (ψ : v ⟶ w) :
    copyTransportE Y (φ ≫ ψ) = copyTransportE Y ψ * copyTransportE Y φ := by
  have e := ReadWords.extHom_comp (fun a => ((FRngY) a).iso) φ ψ
  have e2 := congrArg (fun f => OpenedCarrierData.wmat (Fine.wordTransport Y.O.res (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) _ _ f.hom)) e
  exact e2.trans ((congrArg BimCat.mat (Fine.wordTransport_comp _ _)).trans (BimCat.mat_comp _ _))

/-- The transport of `φ ⊗ ψ` is the left tensor of the transport of `ψ` times the right tensor of
    the transport of `φ`. -/
theorem copyTransportE_tensorHom {u v u' v' : FEWY} (φ : u ⟶ v) (ψ : u' ⟶ v') :
    copyTransportE Y (φ ⊗ₘ ψ) = Fine.ltensor Y.O.res (PcY) ((FBWY) v) (copyTransportE Y ψ) *
      Fine.rtensor ((FBWY) u') (copyTransportE Y φ) := by
  have e := extHom_tensorHom (fun a => ((FRngY) a).j) φ ψ
  have e2 := congrArg (fun f => OpenedCarrierData.wmat (Fine.wordTransport Y.O.res (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) _ _ f.hom)) e
  exact e2.trans (Fine.mat_wordTransport_tensorHom Y.O.res (PcY) _ _ _)

/-- The transport of the identity of a coisometric word is the identity. -/
theorem copyTransportE_id_of_coiso {u : FEWY} (h : (FJCY) u) : copyTransportE Y (𝟙 u) = 1 := by
  have e := extHom_id_of_coiso _ h
  have e2 := congrArg (fun f => OpenedCarrierData.wmat (Fine.wordTransport Y.O.res (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) _ _ f.hom)) e
  exact e2.trans ((congrArg BimCat.mat (Fine.wordTransport_id _)).trans (BimCat.mat_id _))

/-- The transport of the inverse left unitor is the adjoint of the left unitor matrix beside the
    identity. -/
theorem copyTransportE_leftUnitor_inv {u : FEWY} (hu : (FJCY) u) :
    copyTransportE Y (λ_ u).inv = ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
      CodeFamily.Carrier.leftUnitorMat (Fine.wordTy (YB) ((FBWY) u)))ᴴ := by
  have e1 := extHom_id_of_coiso (fun a => ((FRngY) a).j) (u := 𝟙_ (FEWY) ⊗ u) ((extCoiso_empty _).tensor _ hu)
  have e := extHom_leftUnitor_inv_comp (fun a => ((FRngY) a).j) (𝟙 (𝟙_ (FEWY) ⊗ u))
  have e3 := ((congrArg (ReadWords.extHom (fun a => ((FRngY) a).j)) (Category.comp_id (λ_ u).inv).symm).trans
    e).trans ((congrArg (_ ≫ ·) e1).trans (Category.comp_id _))
  have e2 := congrArg (fun f => OpenedCarrierData.wmat (Fine.wordTransport Y.O.res (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) _ _ f.hom)) e3
  exact e2.trans (Fine.mat_wordTransport_leftUnitor_inv Y.O.res (PcY) _ ((FBWY) u))

/-- The transport of the inverse associator. -/
theorem copyTransportE_associator_inv {u v x : FEWY} (hu : (FJCY) u) (hv : (FJCY) v) (hx : (FJCY) x) :
    copyTransportE Y (α_ u v x).inv = ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat
      (Fine.wordTy (YB) ((FBWY) u)) (Fine.wordTy (YB) ((FBWY) v)) (Fine.wordTy (YB) ((FBWY) x)))ᴴ)ᴴ := by
  have e1 := extHom_id_of_coiso (fun a => ((FRngY) a).j) (u := (u ⊗ v) ⊗ x) ((hu.tensor _ hv).tensor _ hx)
  have e := extHom_associator_inv_comp (fun a => ((FRngY) a).j) (𝟙 ((u ⊗ v) ⊗ x))
  have e3 := ((congrArg (ReadWords.extHom (fun a => ((FRngY) a).j)) (Category.comp_id (α_ u v x).inv).symm).trans
    e).trans ((congrArg (_ ≫ ·) e1).trans (Category.comp_id _))
  have e2 := congrArg (fun f => OpenedCarrierData.wmat (Fine.wordTransport Y.O.res (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) _ _ f.hom)) e3
  exact e2.trans (Fine.mat_wordTransport_associator_inv Y.O.res (PcY) _ ((FBWY) u) ((FBWY) v) ((FBWY) x))

/-- The transport of `X ◁ φ` is the left tensor of the transport of `φ` by the word of `X`. -/
theorem copyTransportE_whiskerLeft {X u v : FEWY} (hX : (FJCY) X) (φ : u ⟶ v) :
    copyTransportE Y (X ◁ φ) = Fine.ltensor Y.O.res (PcY) ((FBWY) X) (copyTransportE Y φ) := by
  have h := copyTransportE_tensorHom Y (𝟙 X) φ
  have hi := copyTransportE_id_of_coiso Y hX
  have h1 : Fine.rtensor ((FBWY) u) (copyTransportE Y (𝟙 X)) = 1 :=
    (congrArg (Fine.rtensor ((FBWY) u)) hi).trans (rtensor_one_eq _)
  exact (congrArg (copyTransportE Y) (MonoidalCategory.id_tensorHom X φ).symm).trans (h.trans
    ((congrArg (fun M => Fine.ltensor Y.O.res (PcY) ((FBWY) X) (copyTransportE Y φ) * M) h1).trans
      (Matrix.mul_one _)))

/-- The transport of the concatenation comparison with the empty word is the permutation matrix of
    the word identification beside the identity. -/
theorem copyTransportE_appendIso_hom_nil (T' : List Bool) :
    copyTransportE Y ((FExtY).appendIso [] T').hom =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv ((FWAY) [] T') :=
  (copyTransportE_leftUnitor_inv Y (copy_wordObj_coiso Y T')).trans conjTranspose_one_kronecker_leftUnitorMat

/-- The transport of the concatenation comparison with a word headed by `b`. -/
theorem copyTransportE_appendIso_hom_cons (b : Bool) (T T' : List Bool)
    (ih : copyTransportE Y ((FExtY).appendIso T T').hom =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv ((FWAY) T T')) :
    copyTransportE Y ((FExtY).appendIso (b :: T) T').hom =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv ((FWAY) (b :: T) T') := by
  have hC := copyTransportE_comp Y ((FExtY).letter b ◁ ((FExtY).appendIso T T').hom)
    (α_ ((FExtY).letter b) ((FExtY).wordObj T) ((FExtY).wordObj T')).inv
  have hA := copyTransportE_associator_inv Y (copy_letter_coiso Y b) (copy_wordObj_coiso Y T)
    (copy_wordObj_coiso Y T')
  have hW := copyTransportE_whiskerLeft Y (copy_letter_coiso Y b) ((FExtY).appendIso T T').hom
  exact hC.trans ((congrArg₂ (· * ·) hA (hW.trans ((congrArg (Fine.ltensor Y.O.res (PcY) _) ih).trans
    (ltensor_eq_ltensorMat Y _ _)))).trans
    (assoc_ltensorMat_ofEquiv _ (Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) _)).1 ((FWAY) T T')))

/-- The transport of the concatenation comparison is the permutation matrix of the word
    identification beside the identity. -/
theorem copyTransportE_appendIso_hom (T T' : List Bool) :
    copyTransportE Y ((FExtY).appendIso T T').hom =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv ((FWAY) T T') := by
  induction T with
  | nil => exact copyTransportE_appendIso_hom_nil Y T'
  | cons b T ih => exact copyTransportE_appendIso_hom_cons Y b T T' ih

/-- A left inverse of the matrix of a bijection beside the identity is the matrix of the inverse bijection. -/
theorem eq_one_kronecker_ofEquiv_symm_of_mul {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (e : A ≃ B) {M : Matrix (X × A) (X × B) ℂ}
    (h : M * ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e) = 1) : M = (1 : Matrix X X ℂ) ⊗ₖ ofEquiv e.symm := by
  rw [← conjTranspose_one_kronecker_ofEquiv, ← Matrix.one_mul (((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e)ᴴ), ← h,
    Matrix.mul_assoc, one_kronecker_ofEquiv_mul_adj, Matrix.mul_one]

/-- The transport of the inverse concatenation comparison is the permutation matrix of the inverse
    word identification beside the identity. -/
theorem copyTransportE_appendIso_inv (T T' : List Bool) :
    copyTransportE Y ((FExtY).appendIso T T').inv =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv ((FWAY) T T').symm := by
  refine eq_one_kronecker_ofEquiv_symm_of_mul _ ?_
  have h1 : copyTransportE Y ((FExtY).appendIso T T').inv * copyTransportE Y ((FExtY).appendIso T T').hom = 1 :=
    (copyTransportE_comp Y _ _).symm.trans ((congrArg (copyTransportE Y) ((FExtY).appendIso T T').hom_inv_id).trans
      (copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y (T ++ T'))))
  exact (congrArg (copyTransportE Y ((FExtY).appendIso T T').inv * ·)
    (copyTransportE_appendIso_hom Y T T')).symm.trans h1

/-- The transport of a tensor product conjugated by the concatenation comparisons. -/
theorem copyTransportE_appendIso_tensorHom {T T' V V' : List Bool} (φ : (FExtY).wordObj T ⟶ (FExtY).wordObj V)
    (ψ : (FExtY).wordObj T' ⟶ (FExtY).wordObj V') :
    (copyTransportE Y (((FExtY).appendIso T T').hom ≫ (φ ⊗ₘ ψ) ≫ ((FExtY).appendIso V V').inv)).submatrix
        (Prod.map id ((FWAY) V V').symm) (Prod.map id ((FWAY) T T').symm) =
      Fine.ltensor Y.O.res (PcY) ((FBWY) ((FExtY).wordObj V)) (copyTransportE Y ψ) *
        Fine.rtensor ((FBWY) ((FExtY).wordObj T')) (copyTransportE Y φ) := by
  have H := (copyTransportE_comp Y _ _).trans (congrArg₂ (· * ·) ((copyTransportE_comp Y _ _).trans
    (congrArg₂ (· * ·) (copyTransportE_appendIso_inv Y V V') (copyTransportE_tensorHom Y φ ψ)))
    (copyTransportE_appendIso_hom Y T T'))
  exact (congrArg (fun N => N.submatrix (Prod.map id ((FWAY) V V').symm) (Prod.map id ((FWAY) T T').symm)) H).trans
    (one_kronecker_ofEquiv_conj_submatrix _ _ _)

/-- The transport of a tensor product conjugated by the concatenation comparisons, other form. -/
theorem copyTransportE_appendIso_tensorHom' {T T' V V' : List Bool} (φ : (FExtY).wordObj T ⟶ (FExtY).wordObj V)
    (ψ : (FExtY).wordObj T' ⟶ (FExtY).wordObj V') :
    (copyTransportE Y (((FExtY).appendIso T T').hom ≫ (φ ⊗ₘ ψ) ≫ ((FExtY).appendIso V V').inv)).submatrix
        (Prod.map id ((FWAY) V V').symm) (Prod.map id ((FWAY) T T').symm) =
      Fine.rtensor ((FBWY) ((FExtY).wordObj V')) (copyTransportE Y φ) *
        Fine.ltensor Y.O.res (PcY) ((FBWY) ((FExtY).wordObj T)) (copyTransportE Y ψ) := by
  have e : ((FExtY).appendIso T T').hom ≫ (φ ⊗ₘ ψ) ≫ ((FExtY).appendIso V V').inv =
      (((FExtY).appendIso T T').hom ≫ (𝟙 _ ⊗ₘ ψ) ≫ ((FExtY).appendIso T V').inv) ≫
        (((FExtY).appendIso T V').hom ≫ (φ ⊗ₘ 𝟙 _) ≫ ((FExtY).appendIso V V').inv) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      Category.comp_id]
  have h1 := copyTransportE_appendIso_tensorHom Y (𝟙 ((FExtY).wordObj T)) ψ
  have h2 := copyTransportE_appendIso_tensorHom Y φ (𝟙 ((FExtY).wordObj V'))
  have i1 : copyTransportE Y (𝟙 ((FExtY).wordObj T)) = 1 := copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y T)
  have i2 : copyTransportE Y (𝟙 ((FExtY).wordObj V')) = 1 := copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y V')
  have h1' := h1.trans ((congrArg (fun M => Fine.ltensor Y.O.res (PcY) ((FBWY) ((FExtY).wordObj T))
    (copyTransportE Y ψ) * M) ((congrArg (Fine.rtensor ((FBWY) ((FExtY).wordObj T'))) i1).trans
      (rtensor_one_eq _))).trans (Matrix.mul_one _))
  have h2' := h2.trans ((congrArg (fun M => M * Fine.rtensor ((FBWY) ((FExtY).wordObj V')) (copyTransportE Y φ))
    ((congrArg (Fine.ltensor Y.O.res (PcY) ((FBWY) ((FExtY).wordObj V))) i2).trans (ltensor_one_cell Y _))).trans
      (Matrix.one_mul _))
  refine (congrArg (fun φ => (copyTransportE Y φ).submatrix (Prod.map id ((FWAY) V V').symm)
    (Prod.map id ((FWAY) T T').symm)) e).trans ?_
  refine (congrArg (fun M => M.submatrix (Prod.map id ((FWAY) V V').symm) (Prod.map id ((FWAY) T T').symm))
    (copyTransportE_comp Y _ _)).trans ?_
  refine (Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodCongr (Equiv.refl _) ((FWAY) T V').symm) _).symm.trans ?_
  exact congrArg₂ (· * ·) h2' h1'

/-- The transport of a map over the alphabet of all the shores is the transport of its realization. -/
theorem copyTransport_eq_copyTransportE {U W : Detectors.Alpha.AWords (FObjY)} (g : U ⟶ W) :
    (FCTY) g = copyTransportE Y ((FAlphY).realize g.hom) :=
  rfl

/-- The transport of `g ≫ h` is the transport of `h` times the transport of `g`. -/
theorem copyTransport_comp {U U' W : Detectors.Alpha.AWords (FObjY)} (g : U ⟶ U') (h : U' ⟶ W) :
    (FCTY) (g ≫ h) = (FCTY) h * (FCTY) g :=
  (congrArg (copyTransportE Y) (Detectors.Alpha.Realized.realize_comp (FAlphY) g.hom h.hom)).trans
    (copyTransportE_comp Y _ _)

/-- The transport of the realization of a tensor product. -/
theorem copyTransport_realize_tensorHom {U U' W W' : Detectors.Alpha.AWords (FObjY)} (g : U ⟶ W) (h : U' ⟶ W') :
    ((FCTY) (g ⊗ₘ h)).submatrix (Prod.map id (copyAppendEquiv Y W W').symm)
        (Prod.map id (copyAppendEquiv Y U U').symm) =
      Fine.ltensor Y.O.res (PcY) ((FBaseY) W) ((FCTY) h) * Fine.rtensor ((FBaseY) U') ((FCTY) g) := by
  have e1 := congrArg (fun φ : (FExtY).wordObj ((FAlphY).rword (U ⊗ U')) ⟶ (FExtY).wordObj ((FAlphY).rword (W ⊗ W')) =>
    (copyTransportE Y φ).submatrix (Prod.map id ((FWAY) ((FAlphY).rword W) ((FAlphY).rword W')).symm)
      (Prod.map id ((FWAY) ((FAlphY).rword U) ((FAlphY).rword U')).symm))
    (Detectors.Alpha.Realized.realize_tensor (FAlphY) g.hom h.hom)
  exact e1.trans (copyTransportE_appendIso_tensorHom Y _ _)

/-- The transport of the realization of a tensor product, other form. -/
theorem copyTransport_realize_tensorHom' {U U' W W' : Detectors.Alpha.AWords (FObjY)} (g : U ⟶ W) (h : U' ⟶ W') :
    ((FCTY) (g ⊗ₘ h)).submatrix (Prod.map id (copyAppendEquiv Y W W').symm)
        (Prod.map id (copyAppendEquiv Y U U').symm) =
      Fine.rtensor ((FBaseY) W') ((FCTY) g) * Fine.ltensor Y.O.res (PcY) ((FBaseY) U) ((FCTY) h) := by
  have e1 := congrArg (fun φ : (FExtY).wordObj ((FAlphY).rword (U ⊗ U')) ⟶ (FExtY).wordObj ((FAlphY).rword (W ⊗ W')) =>
    (copyTransportE Y φ).submatrix (Prod.map id ((FWAY) ((FAlphY).rword W) ((FAlphY).rword W')).symm)
      (Prod.map id ((FWAY) ((FAlphY).rword U) ((FAlphY).rword U')).symm))
    (Detectors.Alpha.Realized.realize_tensor (FAlphY) g.hom h.hom)
  exact e1.trans (copyTransportE_appendIso_tensorHom' Y _ _)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
