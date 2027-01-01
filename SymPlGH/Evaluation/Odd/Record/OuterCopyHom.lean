module

public import SymPlGH.Evaluation.Odd.Record.PinCable
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBaseChange
public import SymPlGH.Even.Record.ActionReaderLine
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadTensor

/-!
# The COPY product of the lines of a code family is natural for the codes (Lemma 15.17, old naturality)

Lemmas 13.19 and 15.17 and Section 44 (the blocks of a crossing form
a magic array: the crossing is natural for the COPY of both codes).

* `lineCarrier_copy_hom`: the COPY product of the line of a code is natural for every code passing it: the blocks of
  the crossing `cross t s` are the adjoints of those of `cross s t`, whose products at a common input vanish off the
  diagonal (the column product law of a magic array).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The COPY product of the line of a code is natural for the codes**: `B_ab m = m Σ_h B_hb ⊗ B_ah` for the blocks
`B` of every crossing through the line. -/
theorem lineCarrier_copy_hom (s : σ) :
    CodeFamily.Carrier.Hom ((F.lineCarrier s).tensor (F.lineCarrier s)) (F.lineCarrier s)
      (SymPlGH.Record.Direct.copyProduct (F.X s)) := by
  intro t a b
  rw [CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage, CodeFamily.lineCarrier_pass,
    F.opposite s t]
  ext z ⟨x, y⟩
  have hc := congrFun (congrFun ((F.magic s t).columnProduct z x y) b) a
  simp only [Matrix.mul_apply, passageBlock] at hc
  simp only [Matrix.mul_apply, SymPlGH.Record.Direct.copyProduct, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    passageBlock, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  have hR : (∑ x₁, ∑ x₂, (if x₁ = z ∧ x₂ = z then (1 : ℂ) else 0) *
      ∑ x₃, star (F.cross s t (b, x) (x₁, x₃)) * star (F.cross s t (x₃, y) (x₂, a))) =
      star (∑ j, F.cross s t (b, x) (z, j) * F.cross s t (j, y) (z, a)) := by
    rw [Finset.sum_eq_single z (fun x₁ _ h => Finset.sum_eq_zero (fun x₂ _ => by simp [h]))
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single z (fun x₂ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [star_sum]
    simp only [and_self, ite_true, one_mul, star_mul']
  rw [hR, hc]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x (fun j _ h => by simp [Ne.symm h]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [passageBlock]
  · rw [Finset.sum_eq_zero (fun j _ => by
      by_cases hj : x = j
      · subst hj; simp [Ne.symm hxy]
      · simp [hj])]
    simp [hxy]


section MiddleFour

open SymPlGH.OrderedCoordinateMatrix

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The middle exchange of the coordinates of two pairs. -/
def middleFourEquiv (X Y : Type) : (X × Y) × (X × Y) ≃ (X × X) × (Y × Y) where
  toFun r := ((r.1.1, r.2.1), (r.1.2, r.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The associator of the tensor product of carriers is the matrix of the associator of the coordinates. -/
theorem carrier_assocMat_eq (X Y Z : Type) [DecidableEq X] [DecidableEq Y] [DecidableEq Z] :
    CodeFamily.Carrier.assocMat X Y Z = ofEquiv (Equiv.prodAssoc X Y Z).symm := by
  ext ⟨⟨a, b⟩, c⟩ ⟨a', ⟨b', c'⟩⟩
  simp only [CodeFamily.Carrier.assocMat, Matrix.of_apply, ofEquiv_apply, Equiv.prodAssoc_symm_apply,
    Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : c = c' <;> simp [h1, h2, h3]

/-- The literal exchange is the matrix of the exchange of the coordinates. -/
theorem coordinateCodeExchange_eq_ofEquiv :
    coordinateCodeExchange (D := Y) (X := X) = ofEquiv (Equiv.prodComm Y X) := by
  ext ⟨x, y⟩ ⟨y', x'⟩
  simp only [coordinateCodeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id,
    Matrix.one_apply, ofEquiv_apply, Prod.mk.injEq]
  by_cases h1 : y = y' <;> by_cases h2 : x = x' <;> simp [h1, h2]

/-- The COPY product of a product of two types is the product of the COPY products after the middle exchange. -/
theorem copyProduct_prod :
    SymPlGH.Record.Direct.copyProduct (X × Y) =
      (SymPlGH.Record.Direct.copyProduct X ⊗ₖ SymPlGH.Record.Direct.copyProduct Y) *
        ofEquiv (middleFourEquiv X Y) := by
  rw [mul_ofEquiv]
  ext ⟨zx, zy⟩ ⟨⟨x, y⟩, ⟨x', y'⟩⟩
  simp only [SymPlGH.Record.Direct.copyProduct, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id,
    middleFourEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
  by_cases h1 : x = zx <;> by_cases h2 : x' = zx <;> by_cases h3 : y = zy <;> by_cases h4 : y' = zy <;>
    simp [h1, h2, h3, h4]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The middle exchange of two pairs of carriers is natural** when the exchange of the two carriers is. -/
theorem middleFour_hom (P : F.Carrier X) (Q : F.Carrier Y)
    (hswap : CodeFamily.Carrier.Hom (Q.tensor P) (P.tensor Q) (coordinateCodeExchange (D := Y) (X := X))) :
    CodeFamily.Carrier.Hom ((P.tensor Q).tensor (P.tensor Q)) ((P.tensor P).tensor (Q.tensor Q))
      (ofEquiv (middleFourEquiv X Y)) := by
  have h1 := (CodeFamily.Carrier.Hom.assoc P Q (P.tensor Q)).adjoint
  have h2 := (CodeFamily.Carrier.Hom.id P).kron (CodeFamily.Carrier.Hom.assoc Q P Q)
  have h3 := (CodeFamily.Carrier.Hom.id P).kron (hswap.kron (CodeFamily.Carrier.Hom.id Q))
  have h4 := (CodeFamily.Carrier.Hom.id P).kron (CodeFamily.Carrier.Hom.assoc P Q Q).adjoint
  have h5 := CodeFamily.Carrier.Hom.assoc P P (Q.tensor Q)
  have h := (((h1.comp h2).comp h3).comp h4).comp h5
  convert h using 1
  simp only [carrier_assocMat_eq, coordinateCodeExchange_eq_ofEquiv, ofEquiv_adj, ← ofEquiv_refl, ofEquiv_prod,
    ofEquiv_trans]
  congr 1

end MiddleFour

/-- **The COPY product of the pins is natural for the outer codes**: the middle exchange of the two pairs of lines by
the literal mixed crossing (`linePass_hom`), then the COPY products of the two lines. -/
theorem pinCarrier_copy_hom {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
    {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    (S : ChargedSupportInputs D period pair) :
    CodeFamily.Carrier.Hom ((pinCarrier S).tensor (pinCarrier S)) (pinCarrier S)
      (SymPlGH.Record.Direct.copyProduct (oneSlotPt S)) := by
  rw [copyProduct_prod]
  exact (middleFour_hom (S.outer.lineCarrier false) (S.outer.lineCarrier true)
    (linePass_hom (S.outer.lineCarrier false) true)).comp
    ((lineCarrier_copy_hom S.outer false).kron (lineCarrier_copy_hom S.outer true))

section BaseChange

open SymPlGH.OrderedCoordinateMatrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

/-- A matrix reindexed by two equivalences is the matrix between the two permutation matrices. -/
theorem submatrix_eq_ofEquiv_mul {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [DecidableEq A'] (M : Matrix A B ℂ) (e₁ : A' ≃ A) (e₂ : B' ≃ B) :
    M.submatrix e₁ e₂ = ofEquiv e₁.symm * M * ofEquiv e₂ := by
  rw [ofEquiv_mul, mul_ofEquiv, Equiv.symm_symm]
  rfl

/-- **The base change of two opened words is natural for the outer codes** (Lemma 15.17 of (b)): the pins of the
second word move back across the first word by the inverse passage of the pins (`lineCable_hom`), between the
reorderings of the factors. -/
theorem baseChange_hom (w w' : List (Fin (Charged.dLetters period))) :
    CodeFamily.Carrier.Hom ((oldCarrier S w).tensor (oldCarrier S w'))
      (((pinCarrier S).tensor (pinCarrier S)).tensor ((oldWordCarrier S w).tensor (oldWordCarrier S w')))
      (baseChange S w w') := by
  have hs : CodeFamily.Carrier.Hom ((oldCarrier S w).tensor (oldCarrier S w'))
      ((pinCarrier S).tensor (((oldWordCarrier S w).tensor (pinCarrier S)).tensor (oldWordCarrier S w')))
      (ofEquiv (openedPairSource (oneSlotPt S) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w)
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w'))) := by
    convert ((CodeFamily.Carrier.Hom.assoc _ _ _).adjoint).comp
      ((CodeFamily.Carrier.Hom.id (pinCarrier S)).kron (CodeFamily.Carrier.Hom.assoc (oldWordCarrier S w)
        (pinCarrier S) (oldWordCarrier S w'))) using 1
    simp only [carrier_assocMat_eq, ofEquiv_adj, ← ofEquiv_refl, ofEquiv_prod, ofEquiv_trans]
    congr 1
  have hm := (CodeFamily.Carrier.Hom.id (pinCarrier S)).kron
    ((lineCable_hom false true (oldWordCarrier S w)).adjoint.kron (CodeFamily.Carrier.Hom.id (oldWordCarrier S w')))
  have ht : CodeFamily.Carrier.Hom
      ((pinCarrier S).tensor (((pinCarrier S).tensor (oldWordCarrier S w)).tensor (oldWordCarrier S w')))
      (((pinCarrier S).tensor (pinCarrier S)).tensor ((oldWordCarrier S w).tensor (oldWordCarrier S w')))
      (ofEquiv (openedPairTarget (oneSlotPt S) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w)
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w')).symm) := by
    convert ((CodeFamily.Carrier.Hom.id (pinCarrier S)).kron (CodeFamily.Carrier.Hom.assoc (pinCarrier S)
      (oldWordCarrier S w) (oldWordCarrier S w')).adjoint).comp (CodeFamily.Carrier.Hom.assoc _ _ _) using 1
    simp only [carrier_assocMat_eq, ofEquiv_adj, ← ofEquiv_refl, ofEquiv_prod, ofEquiv_trans]
    congr 1
  have h := (hs.comp hm).comp ht
  convert h using 1
  unfold baseChange
  rw [submatrix_eq_ofEquiv_mul, Matrix.mul_assoc]

end BaseChange

section WireAppend

open SymPlGH.OrderedCoordinateMatrix

universe u v

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Structure

variable {C₀ : Type u} [Category.{v} C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀]
  [MonoidalPreadditive C₀] [MonoidalLinear ℂ C₀] {Lx L₀ : Type} {read : Lx → C₀}
  {d : MonoidalDagger (ReadWords.Words read)} {act : ActualClass d} (D : ChainData d act)
  (Y : L₀ → Type) [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (β : Lx → Word L₀)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (P : ∀ a, F.Carrier (Y a))

/-- The left unitor of the tensor product of carriers is the matrix of the unit factor removed. -/
theorem leftUnitorMat_eq_punitProd (Z : Type) [Fintype Z] [DecidableEq Z] :
    CodeFamily.Carrier.leftUnitorMat Z = ofEquiv (Equiv.punitProd Z) := by
  ext z ⟨u, z'⟩
  simp only [CodeFamily.Carrier.leftUnitorMat, Matrix.of_apply, ofEquiv_apply, Equiv.punitProd_apply]
  by_cases h : z' = z
  · simp [h]
  · simp [h, Ne.symm h]

/-- **The carrier of the base word of a concatenation of words in the wire is the tensor of the carriers**: the
coordinates of the base word of `T T'` are the pairs of coordinates of the base words of `T` and `T'`, naturally for
the codes. -/
theorem wordCar_wireAppend_hom : ∀ T T' : List Bool,
    CodeFamily.Carrier.Hom ((Fine.wordCar P (ReadWords.baseWord β (D.wordObj T))).tensor
        (Fine.wordCar P (ReadWords.baseWord β (D.wordObj T'))))
      (Fine.wordCar P (ReadWords.baseWord β (D.wordObj (T ++ T'))))
      (ofEquiv (wireAppendEquiv D Y β T T').symm)
  | [], T' => by
    have h := CodeFamily.Carrier.hom_unitor (Fine.wordCar P (ReadWords.baseWord β (D.wordObj T')))
    rw [leftUnitorMat_eq_punitProd] at h
    exact h
  | b :: T, T' => by
    have h := (CodeFamily.Carrier.Hom.assoc _ _ _).adjoint.comp
      ((CodeFamily.Carrier.Hom.id (Fine.wordCar P (ReadWords.baseWord β (D.letter b)))).kron
        (wordCar_wireAppend_hom T T'))
    rw [carrier_assocMat_eq, ofEquiv_adj, ← ofEquiv_refl, ofEquiv_prod, ofEquiv_trans] at h
    exact h

end WireAppend

end SymPlGH.Evaluation.Odd.Record
