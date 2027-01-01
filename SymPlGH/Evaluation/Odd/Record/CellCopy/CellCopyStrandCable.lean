module

public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyAssoc
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The cable of the strand of the lift through a tensor product of words of all the shores (Lemmas 15.16 and 13.19)

Lemma 15.16 (the passage through a word is the cable of the passages through its letters),
Lemma 13.19 (for a word take successive passages; successive tensorators agree by associativity),
Lemma 15.17.

* `realize_strand_cable`: over any realized alphabet, the realization of a passage through `U ⊗ U'` that is the cable
  of passages through `U` and `U'` is the comparison of the realization words, the realization of the passage through
  `U` beside `U'`, the inverse comparison (`assocWordHom`), the realization of the passage through `U'` beside `U`,
  and the comparison;
* `copyTransportE_assocWordHom`: the inverse comparison transports to the matrix of the inverse bijection;
* `copyTransport_strandPass_tensor`, `copyLetterPass_tensor`: **the transported passage of the strand of the lift of
  the cell through `U ⊗ U'` is the product of the transports of `p U ⊗ 1` and `1 ⊗ p U'`**, read through the
  reassociations of the coordinates (`copyAssocCoords`), in the coordinates of the transport and of
  `copyLetterPass`.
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

/-- **A cable of two maps between three reassociations of the coordinates**: the product of the matrices of the
bijections and of the two maps, read through the bijections of the coordinates of the middle words. -/
theorem cable_of_ofEquiv {K S₀ S₁ S₂ S₃ S₄ S₅ : Type} [Fintype K] [DecidableEq K] [Fintype S₁]
    [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂] [Fintype S₃] [DecidableEq S₃] [Fintype S₄] [DecidableEq S₄]
    [DecidableEq S₅] {T : Matrix (K × S₅) (K × S₀) ℂ} {R₁ : Matrix (K × S₅) (K × S₁) ℂ}
    {R₂ : Matrix (K × S₅) (K × S₂) ℂ} {R₃ : Matrix (K × S₅) (K × S₃) ℂ} {Q₁ : Matrix (K × S₁) (K × S₀) ℂ}
    {Q₂ : Matrix (K × S₃) (K × S₂) ℂ} {Q₃ : Matrix (K × S₅) (K × S₄) ℂ} {MA : Matrix (K × S₂) (K × S₁) ℂ}
    {MB : Matrix (K × S₄) (K × S₃) ℂ} (c₁ : S₀ ≃ S₁) (c₂ : S₃ ≃ S₂) (c₃ : S₄ ≃ S₅)
    (h₁ : T = R₁ * Q₁) (h₂ : R₁ = R₂ * MA) (h₃ : R₂ = R₃ * Q₂) (h₄ : R₃ = Q₃ * MB)
    (q₁ : Q₁ = (1 : Matrix K K ℂ) ⊗ₖ ofEquiv c₁) (q₂ : Q₂ = (1 : Matrix K K ℂ) ⊗ₖ ofEquiv c₂.symm)
    (q₃ : Q₃ = (1 : Matrix K K ℂ) ⊗ₖ ofEquiv c₃) :
    T = MB.submatrix ((Equiv.refl K).prodCongr c₃).symm id *
      MA.submatrix ((Equiv.refl K).prodCongr c₂) ((Equiv.refl K).prodCongr c₁) := by
  subst h₁ h₂ h₃ h₄ q₁ q₂ q₃
  simp only [← ofEquiv_refl, ofEquiv_prod, mul_ofEquiv, ofEquiv_mul]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, id]
  exact Fintype.sum_equiv ((Equiv.refl K).prodCongr c₂).symm _ _ (fun s => by rcases s with ⟨k, t⟩; simp)

end Generic

section RealizeCable

variable {Cc : Type*} [Category Cc] [MonoidalCategory Cc] [Preadditive Cc] [Linear ℂ Cc] [MonoidalPreadditive Cc]
  [MonoidalLinear ℂ Cc] {d : MonoidalDagger Cc} {act : ActualClass d}

/-- **The inverse comparison of the realization words of `(U V) W` and `U (V W)`** through the append
isomorphisms. -/
def assocWordHom (D : ChainData d act) (a b c : List Bool) :
    D.wordObj (a ++ b ++ c) ⟶ D.wordObj (a ++ (b ++ c)) :=
  (D.appendIso (a ++ b) c).hom ≫ ((D.appendIso a b).hom ▷ D.wordObj c) ≫ (α_ _ _ _).hom ≫
    (D.wordObj a ◁ (D.appendIso b c).inv) ≫ (D.appendIso a (b ++ c)).inv

/-- The comparison of the realization words, then its inverse, is the identity. -/
theorem assocWordIso_hom (D : ChainData d act) (a b c : List Bool) :
    Detectors.Alpha.Realized.assocWordIso (D := D) a b c ≫ assocWordHom D a b c = 𝟙 _ := by
  simp only [Detectors.Alpha.Realized.assocWordIso, assocWordHom, Category.assoc, Iso.inv_hom_id_assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp, ← whiskerLeft_comp_assoc,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id]

/-- The inverse comparison of the realization words, then the comparison, is the identity. -/
theorem assocWordHom_iso (D : ChainData d act) (a b c : List Bool) :
    assocWordHom D a b c ≫ Detectors.Alpha.Realized.assocWordIso (D := D) a b c = 𝟙 _ := by
  simp only [Detectors.Alpha.Realized.assocWordIso, assocWordHom, Category.assoc, Iso.inv_hom_id_assoc,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp, ← whiskerLeft_comp_assoc,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Iso.hom_inv_id_assoc]

variable {D : ChainData d act} {L : Type} (A : Detectors.Alpha.Realized D L)

/-- **The realization of a map after the associator** is the inverse comparison of the realization words followed
by the realization of the map. -/
theorem realize_associator_hom_comp_eq {U V W Z : FreeMonoidalCategory L}
    (h : Detectors.Alpha.aread A.obj (U.tensor (V.tensor W)) ⟶ Detectors.Alpha.aread A.obj Z) :
    A.realize (U := (U.tensor V).tensor W)
        ((α_ (Detectors.Alpha.aread A.obj U) (Detectors.Alpha.aread A.obj V)
          (Detectors.Alpha.aread A.obj W)).hom ≫ h) =
      assocWordHom D (A.rword U) (A.rword V) (A.rword W) ≫ A.realize (U := U.tensor (V.tensor W)) h := by
  have e := realize_eq_assocWordIso_comp A (U := U) (V := V) (W := W) (Z := Z) h
  rw [e, ← Category.assoc, assocWordHom_iso, Category.id_comp]

/-- **The realization of the passage of a strand through a tensor product of words** (Lemma 15.16 (the passage through a
word is the cable of the passages through its letters), Lemma 13.19): the comparison of the realization words, the
realization of the passage through `U` beside `U'`, the inverse comparison, the realization of the passage through
`U'` beside `U`, and the comparison. -/
theorem realize_strand_cable {Lw U U' : FreeMonoidalCategory L}
    (P : Detectors.Alpha.aread A.obj (Lw.tensor (U.tensor U')) ⟶
      Detectors.Alpha.aread A.obj ((U.tensor U').tensor Lw))
    (pu : Detectors.Alpha.aread A.obj (Lw.tensor U) ⟶ Detectors.Alpha.aread A.obj (U.tensor Lw))
    (pu' : Detectors.Alpha.aread A.obj (Lw.tensor U') ⟶ Detectors.Alpha.aread A.obj (U'.tensor Lw))
    (PA : Detectors.Alpha.aread A.obj ((Lw.tensor U).tensor U') ⟶ Detectors.Alpha.aread A.obj ((U.tensor Lw).tensor U'))
    (PB : Detectors.Alpha.aread A.obj (U.tensor (Lw.tensor U')) ⟶ Detectors.Alpha.aread A.obj (U.tensor (U'.tensor Lw)))
    (hA : PA = pu ⊗ₘ 𝟙 (Detectors.Alpha.aread A.obj U')) (hB : PB = 𝟙 (Detectors.Alpha.aread A.obj U) ⊗ₘ pu')
    (h : P = (α_ (Detectors.Alpha.aread A.obj Lw) (Detectors.Alpha.aread A.obj U)
        (Detectors.Alpha.aread A.obj U')).inv ≫ (pu ▷ Detectors.Alpha.aread A.obj U') ≫
      (α_ (Detectors.Alpha.aread A.obj U) (Detectors.Alpha.aread A.obj Lw) (Detectors.Alpha.aread A.obj U')).hom ≫
        (Detectors.Alpha.aread A.obj U ◁ pu') ≫
          (α_ (Detectors.Alpha.aread A.obj U) (Detectors.Alpha.aread A.obj U')
            (Detectors.Alpha.aread A.obj Lw)).inv) :
    A.realize (U := Lw.tensor (U.tensor U')) (V := (U.tensor U').tensor Lw) P =
      Detectors.Alpha.Realized.assocWordIso (D := D) (A.rword Lw) (A.rword U) (A.rword U') ≫
        (A.realize (U := (Lw.tensor U).tensor U') (V := (U.tensor Lw).tensor U') PA ≫
          (assocWordHom D (A.rword U) (A.rword Lw) (A.rword U') ≫
            (A.realize (U := U.tensor (Lw.tensor U')) (V := U.tensor (U'.tensor Lw)) PB ≫
              Detectors.Alpha.Realized.assocWordIso (D := D) (A.rword U) (A.rword U') (A.rword Lw)))) := by
  subst h hA hB
  have e₁ := Detectors.Alpha.Realized.realize_associator_inv_comp A (U := Lw) (V := U) (W := U')
    (Z := (U.tensor U').tensor Lw) ((pu ▷ Detectors.Alpha.aread A.obj U') ≫
      (α_ (Detectors.Alpha.aread A.obj U) (Detectors.Alpha.aread A.obj Lw) (Detectors.Alpha.aread A.obj U')).hom ≫
        (Detectors.Alpha.aread A.obj U ◁ pu') ≫
          (α_ (Detectors.Alpha.aread A.obj U) (Detectors.Alpha.aread A.obj U')
            (Detectors.Alpha.aread A.obj Lw)).inv)
  have e₂ := Detectors.Alpha.Realized.realize_comp A (U := (Lw.tensor U).tensor U') (V := (U.tensor Lw).tensor U')
    (W := (U.tensor U').tensor Lw) (pu ▷ Detectors.Alpha.aread A.obj U')
    ((α_ (Detectors.Alpha.aread A.obj U) (Detectors.Alpha.aread A.obj Lw) (Detectors.Alpha.aread A.obj U')).hom ≫
        (Detectors.Alpha.aread A.obj U ◁ pu') ≫
          (α_ (Detectors.Alpha.aread A.obj U) (Detectors.Alpha.aread A.obj U')
            (Detectors.Alpha.aread A.obj Lw)).inv)
  have e₃ := realize_associator_hom_comp_eq A (U := U) (V := Lw) (W := U') (Z := (U.tensor U').tensor Lw)
    ((Detectors.Alpha.aread A.obj U ◁ pu') ≫
      (α_ (Detectors.Alpha.aread A.obj U) (Detectors.Alpha.aread A.obj U') (Detectors.Alpha.aread A.obj Lw)).inv)
  have e₄ := realize_comp_assocInv_eq A (U := U) (V := U') (W := Lw) (X := U.tensor (Lw.tensor U'))
    (Detectors.Alpha.aread A.obj U ◁ pu')
  have w₁ : (pu ▷ Detectors.Alpha.aread A.obj U') = pu ⊗ₘ 𝟙 (Detectors.Alpha.aread A.obj U') :=
    (tensorHom_id _ _).symm
  have w₂ : (Detectors.Alpha.aread A.obj U ◁ pu') = 𝟙 (Detectors.Alpha.aread A.obj U) ⊗ₘ pu' :=
    (id_tensorHom _ _).symm
  have v₁ := congrArg (A.realize (U := (Lw.tensor U).tensor U') (V := (U.tensor Lw).tensor U')) w₁
  have v₂ := congrArg (A.realize (U := U.tensor (Lw.tensor U')) (V := U.tensor (U'.tensor Lw))) w₂
  exact e₁.trans (congrArg (_ ≫ ·) (e₂.trans (congrArg₂ (· ≫ ·) v₁ (e₃.trans (congrArg (_ ≫ ·)
    (e₄.trans (congrArg (· ≫ _) v₂)))))))

end RealizeCable

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl





set_option hygiene false in
local notation "FLl[" x "]" => copyLiftLetter Y x

/-- **The inverse comparison of the realization words of `(U V) W` and `U (V W)`** in the words of the wire of all
the shores transports to the matrix of the inverse bijection of the coordinates. -/
theorem copyTransportE_assocWordHom (a b c : List Bool) :
    copyTransportE Y (assocWordHom (FExtY) a b c) =
      (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv (copyAssocEquiv Y a b c).symm := by
  have h₁ := (copyTransportE_comp Y (Detectors.Alpha.Realized.assocWordIso (D := FExtY) a b c)
    (assocWordHom (FExtY) a b c)).symm.trans ((congrArg (copyTransportE Y) (assocWordIso_hom (FExtY) a b c)).trans
      (copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y (a ++ (b ++ c)))))
  have h₂ := (congrArg (copyTransportE Y (assocWordHom (FExtY) a b c) * ·)
    (copyTransportE_assocWordIso Y a b c)).symm.trans h₁
  exact eq_one_kronecker_ofEquiv_symm_of_mul _ h₂

set_option maxHeartbeats 530000 in
/-- **The transport of the passage of the strand of the lift through a tensor product of words is the cable of the
transports of its passages through the factors** (Lemmas 15.16 and 13.19): the transport of the passage through `U'`
beside `U` after that of the passage through `U` beside `U'`, read through the reassociations of the coordinates. -/
theorem strandCopyTransport_pass_tensor (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z)
    (htens : CopyPassesTensor Y (Z := Z) p) (U U' : Detectors.Alpha.AWords (FObjY)) :
    copyTransport Y (p (U ⊗ U')) =
      (copyTransport Y (𝟙 U ⊗ₘ p U')).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAssocCoords Y U U' Z)).symm id *
        (copyTransport Y (p U ⊗ₘ 𝟙 U')).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAssocCoords Y U Z U'))
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAssocCoords Y Z U U')) := by
  have r := realize_strand_cable (FAlphY) (Lw := Z) (U := U) (U' := U')
    (p (U ⊗ U')).hom (p U).hom (p U').hom
    (p U ⊗ₘ 𝟙 U').hom (𝟙 U ⊗ₘ p U').hom rfl rfl
    (congrArg InducedCategory.Hom.hom (htens U U'))
  have c₁ := (congrArg (copyTransportE Y) r).trans (copyTransportE_comp Y _ _)
  have c₂ := copyTransportE_comp Y
    ((FAlphY).realize (U := (Z.tensor U).tensor U') (V := (U.tensor Z).tensor U')
      (p U ⊗ₘ 𝟙 U').hom)
    (assocWordHom (FExtY) ((FAlphY).rword U) ((FAlphY).rword Z) ((FAlphY).rword U') ≫
      ((FAlphY).realize (U := U.tensor (Z.tensor U')) (V := U.tensor (U'.tensor Z))
          (𝟙 U ⊗ₘ p U').hom ≫
        Detectors.Alpha.Realized.assocWordIso (D := FExtY) ((FAlphY).rword U) ((FAlphY).rword U')
          ((FAlphY).rword Z)))
  have c₃ := copyTransportE_comp Y (assocWordHom (FExtY) ((FAlphY).rword U) ((FAlphY).rword Z)
    ((FAlphY).rword U'))
    ((FAlphY).realize (U := U.tensor (Z.tensor U')) (V := U.tensor (U'.tensor Z))
          (𝟙 U ⊗ₘ p U').hom ≫
        Detectors.Alpha.Realized.assocWordIso (D := FExtY) ((FAlphY).rword U) ((FAlphY).rword U')
          ((FAlphY).rword Z))
  have c₄ := copyTransportE_comp Y
    ((FAlphY).realize (U := U.tensor (Z.tensor U')) (V := U.tensor (U'.tensor Z))
      (𝟙 U ⊗ₘ p U').hom)
    (Detectors.Alpha.Realized.assocWordIso (D := FExtY) ((FAlphY).rword U) ((FAlphY).rword U')
      ((FAlphY).rword Z))
  exact cable_of_ofEquiv _ _ _ c₁ c₂ c₃ c₄
    (copyTransportE_assocWordIso Y ((FAlphY).rword Z) ((FAlphY).rword U) ((FAlphY).rword U'))
    (copyTransportE_assocWordHom Y ((FAlphY).rword U) ((FAlphY).rword Z) ((FAlphY).rword U'))
    (copyTransportE_assocWordIso Y ((FAlphY).rword U) ((FAlphY).rword U') ((FAlphY).rword Z))

set_option maxHeartbeats 530000 in
/-- **The transport of the passage of the strand of the lift through a tensor product of words is the cable of the
transports of its passages through the factors** (Lemmas 15.16 and 13.19): the transport of the passage through `U'`
beside `U` after that of the passage through `U` beside `U'`, read through the reassociations of the coordinates. -/
theorem copyTransport_strandPass_tensor (x : Bool) (U U' : Detectors.Alpha.AWords (FObjY)) :
    copyTransport Y (copyStrandPassF Y x (U ⊗ U')) =
      (copyTransport Y (𝟙 U ⊗ₘ copyStrandPassF Y x U')).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAssocCoords Y U U' FLl[x])).symm id *
        (copyTransport Y (copyStrandPassF Y x U ⊗ₘ 𝟙 U')).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAssocCoords Y U FLl[x] U'))
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAssocCoords Y FLl[x] U U')) :=
  by kernel_exact strandCopyTransport_pass_tensor (Z := copyLiftLetter Y x) (p := copyStrandPassF Y x) (U := U) (U' := U') (htens := vacStrand_copyPassesTensor Y x) ..

end RNatCell

end SymPlGH.Evaluation.Odd.Record
