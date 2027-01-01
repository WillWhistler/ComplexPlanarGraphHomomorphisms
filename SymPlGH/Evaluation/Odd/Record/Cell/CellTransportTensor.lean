module

public import SymPlGH.Evaluation.Odd.Fine.WordTransportTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The tensor rule of the transport at the cell (Lemmas 15.17 and 13.25)

Lemma 15.17 (in its proof, the base change: the transport of the maps of words to the openings of
the base words), Lemma 13.25 (the tensor rule).

The transport of a map of the words with projection letters of the cell to the openings of the base words
(`cellTransportE`, of which `cellTransport` is the value at a realization) takes composites to products
(`cellTransportE_comp`) and tensor products to the left tensor rule of the second factor after the right tensor rule of
the first (`cellTransportE_tensorHom`); the identity, the inverse left unitor and the inverse associator of words with
unitary isometries into their base words transport to `1`, the adjoint of the unit map and the reassociation. So the
comparison `T T' ≅ T ⊗ T'` of the words in the wire and its inverse transport to the matrices of the bijection of the
coordinates of the base words and of its inverse (`cellTransportE_appendIso_hom`, `cellTransportE_appendIso_inv`, by
induction on `T`), and on these coordinates the transport of the realization of a tensor product of maps of words over
the alphabet of the two vacuum lifts is the left tensor rule after the right tensor rule
(`cellTransportE_appendIso_tensorHom`, `cellTransportE_realize_tensorHom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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

open scoped Notation.RngY Notation.EWY Notation.BWY Notation.YB Notation.PcY Notation.JCY_2 Notation.ExtCY_2
  Notation.WAY Notation.crWord Notation.crLetter

/-- **The transport of a map of the words with projection letters of the cell to the openings of the base words**
(Lemma 15.17 of the base change). -/
def cellTransportE {u v : EWY} (φ : u ⟶ v) :
    Matrix (Fin Y.O.k × Fine.wordTy (YB) ((BWY) v)) (Fin Y.O.k × Fine.wordTy (YB) ((BWY) u)) ℂ :=
  OpenedCarrierData.wmat (Fine.wordTransport Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _ _
    (ReadWords.extHom (fun a => ((RngY) a).j) φ).hom)

/-- **The transport takes composites to products.** -/
theorem cellTransportE_comp {u v w : EWY} (φ : u ⟶ v) (ψ : v ⟶ w) :
    cellTransportE Y (φ ≫ ψ) = cellTransportE Y ψ * cellTransportE Y φ := by
  unfold cellTransportE
  rw [ReadWords.extHom_comp (fun a => ((RngY) a).iso)]
  exact (congrArg BimCat.mat (Fine.wordTransport_comp _ _)).trans (BimCat.mat_comp _ _)

/-- **The tensor rule of the transport** (Lemma 13.25): the left tensor rule of the transport of the second map through
the passage of the frame past the base word of the first target, after the right tensor rule of the transport of the
first map. -/
theorem cellTransportE_tensorHom {u v u' v' : EWY} (φ : u ⟶ v) (ψ : u' ⟶ v') :
    cellTransportE Y (φ ⊗ₘ ψ) = Fine.ltensor Y.O.res (PcY) ((BWY) v) (cellTransportE Y ψ) *
      Fine.rtensor ((BWY) u') (cellTransportE Y φ) := by
  unfold cellTransportE
  rw [extHom_tensorHom]
  exact Fine.mat_wordTransport_tensorHom Y.O.res (PcY) _ _ _

/-- **The identity of a word with a unitary isometry into its base word transports to `1`.** -/
theorem cellTransportE_id_of_coiso {u : EWY} (h : (JCY) u) : cellTransportE Y (𝟙 u) = 1 := by
  unfold cellTransportE
  rw [extHom_id_of_coiso _ h]
  erw [Fine.wordTransport_id]
  exact BimCat.mat_id _

set_option maxHeartbeats 240000 in
/-- **The inverse left unitor of a word with a unitary isometry transports to the adjoint of the unit map.** -/
theorem cellTransportE_leftUnitor_inv {u : EWY} (hu : (JCY) u) :
    cellTransportE Y (λ_ u).inv = ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
      CodeFamily.Carrier.leftUnitorMat (Fine.wordTy (YB) ((BWY) u)))ᴴ := by
  have e1 := extHom_id_of_coiso (fun a => ((RngY) a).j) (u := 𝟙_ (EWY) ⊗ u) ((extCoiso_empty _).tensor _ hu)
  have e := extHom_leftUnitor_inv_comp (fun a => ((RngY) a).j) (𝟙 (𝟙_ (EWY) ⊗ u))
  rw [Category.comp_id, e1] at e
  erw [Category.comp_id] at e
  unfold cellTransportE
  rw [e]
  exact Fine.mat_wordTransport_leftUnitor_inv Y.O.res (PcY) _ ((BWY) u)

set_option maxHeartbeats 410000 in
/-- **The inverse associator of words with unitary isometries transports to the reassociation.** -/
theorem cellTransportE_associator_inv {u v x : EWY} (hu : (JCY) u) (hv : (JCY) v) (hx : (JCY) x) :
    cellTransportE Y (α_ u v x).inv = ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat
      (Fine.wordTy (YB) ((BWY) u)) (Fine.wordTy (YB) ((BWY) v)) (Fine.wordTy (YB) ((BWY) x)))ᴴ)ᴴ := by
  have e1 := extHom_id_of_coiso (fun a => ((RngY) a).j) (u := (u ⊗ v) ⊗ x) ((hu.tensor _ hv).tensor _ hx)
  have e := extHom_associator_inv_comp (fun a => ((RngY) a).j) (𝟙 ((u ⊗ v) ⊗ x))
  rw [Category.comp_id, e1] at e
  erw [Category.comp_id] at e
  unfold cellTransportE
  rw [e]
  exact Fine.mat_wordTransport_associator_inv Y.O.res (PcY) _ ((BWY) u) ((BWY) v) ((BWY) x)

/-- The right tensor rule of the identity. -/
theorem rtensor_one_eq {L : Type} {Yf : L → Type} [∀ a, Fintype (Yf a)] [∀ a, DecidableEq (Yf a)] {k : ℕ}
    {u : Word L} (w : Word L) :
    Fine.rtensor (Y := Yf) (k := k) (u := u) (v := u) w 1 = 1 :=
  Fine.rtensorMat_one

/-- **The left whiskering by a word with a unitary isometry transports to the left tensor rule.** -/
theorem cellTransportE_whiskerLeft {X u v : EWY} (hX : (JCY) X) (φ : u ⟶ v) :
    cellTransportE Y (X ◁ φ) = Fine.ltensor Y.O.res (PcY) ((BWY) X) (cellTransportE Y φ) := by
  rw [← MonoidalCategory.id_tensorHom, cellTransportE_tensorHom, cellTransportE_id_of_coiso Y hX, rtensor_one_eq,
    Matrix.mul_one]

/-- The left tensor rule of the frame at the whole reference is the left tensor rule of the compressed passage. -/
theorem ltensor_eq_ltensorMat {u v : Word (ShoreCharged ⊕ Bool)} (w : Word (ShoreCharged ⊕ Bool))
    (g : Matrix (Fin Y.O.k × Fine.wordTy (YB) v) (Fin Y.O.k × Fine.wordTy (YB) u) ℂ) :
    Fine.ltensor Y.O.res (PcY) w g = ltensorMat (S.outer.compPass (Fine.wordCar (PcY) w) Y.O.sort Y.O.res.ι) g := by
  unfold Fine.ltensor ltensorMat Fine.passIn passInMat
  rfl

/-- **The comparison `[] T' ≅ [] ⊗ T'` transports to the matrix of `y ↦ ((), y)`.** -/
theorem cellTransportE_appendIso_hom_nil (T' : List Bool) :
    cellTransportE Y ((ExtCY).appendIso [] T').hom =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv ((WAY) [] T') :=
  (cellTransportE_leftUnitor_inv Y (crWord T')).trans conjTranspose_one_kronecker_leftUnitorMat

/-- **The comparison `(b T) T' ≅ (b T) ⊗ T'` transports to the matrix of the bijection**, given the transport for
`T`. -/
theorem cellTransportE_appendIso_hom_cons (b : Bool) (T T' : List Bool)
    (ih : cellTransportE Y ((ExtCY).appendIso T T').hom =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv ((WAY) T T')) :
    cellTransportE Y ((ExtCY).appendIso (b :: T) T').hom =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv ((WAY) (b :: T) T') := by
  have hC := cellTransportE_comp Y ((ExtCY).letter b ◁ ((ExtCY).appendIso T T').hom)
    (α_ ((ExtCY).letter b) ((ExtCY).wordObj T) ((ExtCY).wordObj T')).inv
  have hA := cellTransportE_associator_inv Y (crLetter b) (crWord T) (crWord T')
  have hW := cellTransportE_whiskerLeft Y (crLetter b) ((ExtCY).appendIso T T').hom
  exact hC.trans ((congrArg₂ (· * ·) hA (hW.trans ((congrArg (Fine.ltensor Y.O.res (PcY) _) ih).trans
    (ltensor_eq_ltensorMat Y _ _)))).trans
    (assoc_ltensorMat_ofEquiv _ (Y.O.res.compPass_unitary' (P := Fine.wordCar (PcY) _)).1 ((WAY) T T')))

/-- **The comparison `T T' ≅ T ⊗ T'` of the words in the wire transports to the matrix of the bijection of the
coordinates of the base words** (Lemma 13.19). -/
theorem cellTransportE_appendIso_hom : ∀ T T' : List Bool,
    cellTransportE Y ((ExtCY).appendIso T T').hom =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv ((WAY) T T')
  | [], T' => cellTransportE_appendIso_hom_nil Y T'
  | b :: T, T' => cellTransportE_appendIso_hom_cons Y b T T' (cellTransportE_appendIso_hom T T')

/-- The matrix of a bijection beside the identity is unitary. -/
theorem one_kronecker_ofEquiv_mul_adj {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (e : A ≃ B) :
    ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e) * ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e)ᴴ = 1 := by
  rw [conjTranspose_one_kronecker_ofEquiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ofEquiv_trans,
    Equiv.symm_trans_self, ofEquiv_refl, Matrix.one_kronecker_one]

set_option maxHeartbeats 2400000 in
/-- **The inverse comparison transports to the matrix of the inverse bijection.** -/
theorem cellTransportE_appendIso_inv (T T' : List Bool) :
    cellTransportE Y ((ExtCY).appendIso T T').inv =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv ((WAY) T T').symm := by
  have hH := cellTransportE_appendIso_hom Y T T'
  have h1 : cellTransportE Y ((ExtCY).appendIso T T').inv * cellTransportE Y ((ExtCY).appendIso T T').hom = 1 :=
    (cellTransportE_comp Y _ _).symm.trans ((congrArg (cellTransportE Y) ((ExtCY).appendIso T T').hom_inv_id).trans
      (cellTransportE_id_of_coiso Y (crWord (T ++ T'))))
  have h3 : cellTransportE Y ((ExtCY).appendIso T T').hom * (cellTransportE Y ((ExtCY).appendIso T T').hom)ᴴ = 1 := by
    rw [hH]
    exact one_kronecker_ofEquiv_mul_adj _
  have h4 : cellTransportE Y ((ExtCY).appendIso T T').inv = (cellTransportE Y ((ExtCY).appendIso T T').hom)ᴴ :=
    calc cellTransportE Y ((ExtCY).appendIso T T').inv
        = cellTransportE Y ((ExtCY).appendIso T T').inv * (cellTransportE Y ((ExtCY).appendIso T T').hom *
            (cellTransportE Y ((ExtCY).appendIso T T').hom)ᴴ) := by rw [h3, Matrix.mul_one]
      _ = cellTransportE Y ((ExtCY).appendIso T T').inv * cellTransportE Y ((ExtCY).appendIso T T').hom *
            (cellTransportE Y ((ExtCY).appendIso T T').hom)ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = (cellTransportE Y ((ExtCY).appendIso T T').hom)ᴴ := by rw [h1, Matrix.one_mul]
  rw [h4, hH]
  exact conjTranspose_one_kronecker_ofEquiv _

/-- **The tensor rule of the transport of a tensor product of maps in the words of the wire** (Lemmas 15.17 and 13.25):
on the pairs of coordinates of the base words, the transport of `(T T' ≅ T ⊗ T') ≫ (φ ⊗ ψ) ≫ (V ⊗ V' ≅ V V')` is the
left tensor rule of the transport of `ψ` after the right tensor rule of the transport of `φ`. -/
theorem cellTransportE_appendIso_tensorHom {T T' V V' : List Bool} (φ : (ExtCY).wordObj T ⟶ (ExtCY).wordObj V)
    (ψ : (ExtCY).wordObj T' ⟶ (ExtCY).wordObj V') :
    (cellTransportE Y (((ExtCY).appendIso T T').hom ≫ (φ ⊗ₘ ψ) ≫ ((ExtCY).appendIso V V').inv)).submatrix
        (Prod.map id ((WAY) V V').symm) (Prod.map id ((WAY) T T').symm) =
      Fine.ltensor Y.O.res (PcY) ((BWY) ((ExtCY).wordObj V)) (cellTransportE Y ψ) *
        Fine.rtensor ((BWY) ((ExtCY).wordObj T')) (cellTransportE Y φ) := by
  have H := (cellTransportE_comp Y _ _).trans (congrArg₂ (· * ·) ((cellTransportE_comp Y _ _).trans
    (congrArg₂ (· * ·) (cellTransportE_appendIso_inv Y V V') (cellTransportE_tensorHom Y φ ψ)))
    (cellTransportE_appendIso_hom Y T T'))
  exact (congrArg (fun N => N.submatrix (Prod.map id ((WAY) V V').symm) (Prod.map id ((WAY) T T').symm)) H).trans
    (one_kronecker_ofEquiv_conj_submatrix _ _ _)

open scoped Notation.LObjY Notation.AlphY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
