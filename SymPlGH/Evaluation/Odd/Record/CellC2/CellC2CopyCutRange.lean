module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutTail
public import SymPlGH.Evaluation.Odd.Structure.OuterStepSpectators
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.MixedMatrixWord
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation


/-!
# The range condition of the tail of the cell-level cut (Lemmas 15.17 and 13.19)

Lemma 15.17 (the merges one pair at a time, the later pairs as spectators), Lemma 13.19
(the passage through a word is the successive passage through its letters).

* `fusedCable_pairStep`, `adjoinedPass_stepCoord`, `adjoinedPass_adjoint_stepCoord`: **the passage of the frame with
  pairs through a carrier is natural for the step merge** of the first pair, in both directions;
* `carrierPassage_cable_reindex`, `slotPairsPass_tensor`: the pairs pass a tensor carrier as they pass the first
  carrier, then the second;
* `wordConjProj`, `wordConjProj_step`, `wordConjProj_tensor` (matrix algebra): the realized projection of a frame
  passing a word commutes with a step merge, and for a juxtaposition it is the projection of the second word beside
  the first, conjugated by the passage of the first word;
* `rangeStep_algebra`, `copyCutRange_algebra`: the passage of the first word through the frame with the later pairs,
  after the first merge of the realized projection on the regrouped isometries of the codes, is the realized
  projection of the later codes beside the first word, after an explicit `Ψ` (the later pairs pass the first word and
  back, `Sp Spᴴ = 1`); `regroupStep_entry`: the entries of the regrouping step;
* `strandCopyCut_tailRange`: **the range condition `hR` of `strandCopyCut_tail` holds** at every `t :: ts` and `cs`,
  for the realized cut of a strand `A` with the cut `e`; `copyCut_tailRange` is its instance at the lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition CodeFamilyTuples
open scoped Kronecker

section StepNatural

variable (F : CodeFamily Bool) (O : OuterOpening F) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

local notation "PS" => pairStep (n := O.n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural

/-- The fused cable is natural for the copy of a position pair into the first of `p + 1` pairs. -/
theorem fusedCable_pairStep (p : ℕ) (x : PositionPair F O) :
    MatrixPassNatural (F.fusedCable P (O.n + 2 * p)) (F.fusedCable P (O.n + 2 * (p + 1)))
      (PS (2 * p) (pairSlots F O x).1 (pairSlots F O x).2) := by
  rw [pairStep_eq_raw F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural,
    localizeMatrix_castLE_eq (2 * p) (by omega : O.n + 2 + 2 * p = O.n + 2 * p + 2)]
  exact (MatrixPassNatural.rawPairStep F.fR F.fR_square F.fR_braid F.fR_adjoint (F.fusedPass P)
    (F.fusedPass_magic P) (fun _ π => F.fusedCable_exchange P π) (2 * p) _ _).mul
    (MatrixPassNatural.withSpectators (F.fusedPass P) (2 * p) _ _
      (show MatrixPassNatural _ _ _ from F.fusedCable_regular P))

/-- **The passage of the frame with pairs is natural for the step merge** (Lemma 15.17, the merges one pair at a
time): `adjoinedPass (p + 1) (s_x ⊗ 1) = (1 ⊗ s_x) adjoinedPass p`. -/
theorem adjoinedPass_stepCoord (p : ℕ) (x : PositionPair F O) :
    adjoinedPass F O P (p + 1) * (stepCoord F O p x ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ stepCoord F O p x) * adjoinedPass F O P p := by
  have hM := fusedCable_pairStep F O P p x
  unfold MatrixPassNatural at hM
  have hr := fusedAdjoinedIota_proj_pairStep F O p x
  have hc := fusedCable_adjoinedRange F O P p
  have hiso := fusedAdjoinedIota_iso F O p
  have ko : ∀ {A B C : Type} [Fintype B] (X : Matrix A B ℂ) (Z : Matrix B C ℂ),
      (X ⊗ₖ (1 : Matrix Y Y ℂ)) * (Z ⊗ₖ (1 : Matrix Y Y ℂ)) = (X * Z) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    intros; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have ok : ∀ {A B C : Type} [Fintype B] (X : Matrix A B ℂ) (Z : Matrix B C ℂ),
      ((1 : Matrix Y Y ℂ) ⊗ₖ X) * ((1 : Matrix Y Y ℂ) ⊗ₖ Z) = (1 : Matrix Y Y ℂ) ⊗ₖ (X * Z) := by
    intros; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  unfold stepCoord adjoinedPass
  set J := fusedAdjoinedIota F O p
  set J' := fusedAdjoinedIota F O (p + 1)
  set M := PS (2 * p) (pairSlots F O x).1 (pairSlots F O x).2
  have lhs : ((1 : Matrix Y Y ℂ) ⊗ₖ J'ᴴ) * F.fusedCable P (O.n + 2 * (p + 1)) * (J' ⊗ₖ (1 : Matrix Y Y ℂ)) *
      ((J'ᴴ * M * J) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (J'ᴴ * M)) * F.fusedCable P (O.n + 2 * p) * (J ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [Matrix.mul_assoc _ (J' ⊗ₖ _), ko, Matrix.mul_assoc J'ᴴ, hr, ← ko, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (F.fusedCable P (O.n + 2 * (p + 1))), hM, ← Matrix.mul_assoc, ok]
  have rhs : ((1 : Matrix Y Y ℂ) ⊗ₖ (J'ᴴ * M * J)) *
      (((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * F.fusedCable P (O.n + 2 * p) * (J ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (J'ᴴ * M)) * F.fusedCable P (O.n + 2 * p) * (J ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ok, Matrix.mul_assoc (J'ᴴ * M), ← ok, Matrix.mul_assoc _ _
      (F.fusedCable P (O.n + 2 * p)), ← hc, Matrix.mul_assoc, Matrix.mul_assoc, ko, Matrix.mul_assoc J, hiso,
      Matrix.mul_one, ← Matrix.mul_assoc]
  rw [lhs, rhs]

/-- **The step merge in the direction of the frame passing the carrier**:
`adjoinedPass (p + 1)ᴴ (1 ⊗ s_x) = (s_x ⊗ 1) adjoinedPass pᴴ`. -/
theorem adjoinedPass_adjoint_stepCoord (p : ℕ) (x : PositionPair F O) :
    (adjoinedPass F O P (p + 1))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ stepCoord F O p x) =
      (stepCoord F O p x ⊗ₖ (1 : Matrix Y Y ℂ)) * (adjoinedPass F O P p)ᴴ := by
  calc (adjoinedPass F O P (p + 1))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ stepCoord F O p x)
      = (adjoinedPass F O P (p + 1))ᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ stepCoord F O p x) * adjoinedPass F O P p) *
          (adjoinedPass F O P p)ᴴ := by
        simp only [Matrix.mul_assoc, (adjoinedPass_unitary F O P p).2, Matrix.mul_one]
    _ = ((adjoinedPass F O P (p + 1))ᴴ * adjoinedPass F O P (p + 1)) * (stepCoord F O p x ⊗ₖ
          (1 : Matrix Y Y ℂ)) * (adjoinedPass F O P p)ᴴ := by
        rw [← adjoinedPass_stepCoord]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [(adjoinedPass_unitary F O P (p + 1)).1, Matrix.one_mul]

end StepNatural

end SymPlGH.Evaluation.Odd

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition
open scoped Kronecker

section PairsTensor

variable {F : CodeFamily Bool}

/-- The successive passage of two carriers through a cable read on new coordinates of the cable. -/
theorem carrierPassage_cable_reindex {X Y U U' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [Fintype U'] (L : Matrix (X × U) (U × X) ℂ) (R : Matrix (Y × U) (U × Y) ℂ) (e : U' ≃ U) :
    (successiveCarrierPassage L R).submatrix (Prod.map id e) (Prod.map e id) =
      successiveCarrierPassage (L.submatrix (Prod.map id e) (Prod.map e id))
        (R.submatrix (Prod.map id e) (Prod.map e id)) := by
  ext ⟨⟨x, y⟩, u⟩ ⟨u', ⟨x', y'⟩⟩
  simp only [Matrix.submatrix_apply, Prod.map, id, successiveCarrierPassage_apply]
  exact (e.sum_comp (fun h => L (x, h) (e u', x') * R (y, e u) (h, y'))).symm

/-- **The pairs pass a tensor carrier as they pass the first carrier, then the second** (Lemma 13.19). -/
theorem slotPairsPass_tensor {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (P : F.Carrier Y) (Q : F.Carrier Z) (n : ℕ) :
    slotPairsPass (P.tensor Q) n = successiveCarrierPassage (slotPairsPass P n) (slotPairsPass Q n) := by
  induction n with
  | zero =>
    ext ⟨⟨y, z⟩, f⟩ ⟨f', ⟨y', z'⟩⟩
    simp only [slotPairsPass, successiveCarrierPassage_apply, Matrix.of_apply, Fintype.sum_unique, Prod.mk.injEq,
      mul_ite, mul_one, mul_zero, ite_and]
    split_ifs <;> simp_all
  | succ n ih =>
    have h1 : slotPairPass (P.tensor Q) = successiveCarrierPassage (slotPairPass P) (slotPairPass Q) :=
      (successiveCarrierPassage_successiveCablePassage _ _ _ _).symm
    show (successiveCablePassage (slotPairPass (P.tensor Q)) (slotPairsPass (P.tensor Q) n)).submatrix
        (Prod.map id (Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true).symm)
        (Prod.map (Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true).symm id) = _
    rw [h1, ih, ← successiveCarrierPassage_successiveCablePassage]
    exact carrierPassage_cable_reindex _ _ _

end PairsTensor

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section ProjAlgebra

variable {W F F0 X : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F] [Fintype F0] [DecidableEq F0]
  [Fintype X] [DecidableEq X]

/-- **The realized projection of a frame passing a word**: the word passes the frame, the map acts, and the word
passes back. -/
abbrev wordConjProj (B : Matrix (W × F) (F × W) ℂ) (M : Matrix (F × X) (F × X) ℂ) :
    Matrix ((F × W) × X) ((F × W) × X) ℂ :=
  ((B ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc W F X).symm id)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ M) *
    (B ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc W F X).symm id

omit [DecidableEq F] [DecidableEq F0] in
/-- A map beside two spectators, the first in front, read on reassociated coordinates. -/
theorem one_kron_reassoc' {A B : Type} (m : Matrix A B ℂ) :
    (((1 : Matrix W W ℂ) ⊗ₖ m) ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc W A X).symm
        (Equiv.prodAssoc W B X).symm = (1 : Matrix W W ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix X X ℂ)) := by
  ext ⟨z, a, y⟩ ⟨z', b, y'⟩
  simp only [Matrix.submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply]
  ring

/-- **The realized projection commutes with a step merge** (matrix algebra): from the naturality of the passages of
the word for the step merge `s`, in both directions, and that of the map. -/
theorem wordConjProj_step (B1 : Matrix (W × F) (F × W) ℂ) (B0 : Matrix (W × F0) (F0 × W) ℂ) (s : Matrix F F0 ℂ)
    (M1 : Matrix (F × X) (F × X) ℂ) (M0 : Matrix (F0 × X) (F0 × X) ℂ)
    (hS : B1 * (s ⊗ₖ (1 : Matrix W W ℂ)) = ((1 : Matrix W W ℂ) ⊗ₖ s) * B0)
    (hS' : B1ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ s) = (s ⊗ₖ (1 : Matrix W W ℂ)) * B0ᴴ)
    (hM : (s ⊗ₖ (1 : Matrix X X ℂ))ᴴ * M1 = M0 * (s ⊗ₖ (1 : Matrix X X ℂ))ᴴ) :
    ((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * wordConjProj B1 M1 =
      wordConjProj B0 M0 * ((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) := by
  have e1 : (s ⊗ₖ (1 : Matrix W W ℂ))ᴴ * B1ᴴ = B0ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ sᴴ) := by
    have h := congrArg Matrix.conjTranspose hS
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] using h
  have e2 : ((1 : Matrix W W ℂ) ⊗ₖ sᴴ) * B1 = B0 * (sᴴ ⊗ₖ (1 : Matrix W W ℂ)) := by
    have h := congrArg Matrix.conjTranspose hS'
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose]
      using h
  have hk : ∀ {A B C : Type} [Fintype B] (P : Matrix A B ℂ) (Q : Matrix B C ℂ),
      (P ⊗ₖ (1 : Matrix X X ℂ)) * (Q ⊗ₖ (1 : Matrix X X ℂ)) = (P * Q) ⊗ₖ (1 : Matrix X X ℂ) := fun P Q => by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have hw : ∀ {A B C : Type} [Fintype B] (P : Matrix A B ℂ) (Q : Matrix B C ℂ),
      ((1 : Matrix W W ℂ) ⊗ₖ P) * ((1 : Matrix W W ℂ) ⊗ₖ Q) = (1 : Matrix W W ℂ) ⊗ₖ (P * Q) := fun P Q => by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have hsx : (s ⊗ₖ (1 : Matrix X X ℂ))ᴴ = sᴴ ⊗ₖ (1 : Matrix X X ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one]
  have hsw : (s ⊗ₖ (1 : Matrix W W ℂ))ᴴ = sᴴ ⊗ₖ (1 : Matrix W W ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one]
  have hA : ∀ {A B C D : Type} [Fintype B] (P : Matrix A B ℂ) (Q : Matrix B C ℂ) (e : D → C),
      P * Q.submatrix id e = (P * Q).submatrix id e := fun P Q e => by
    ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  have hB : ∀ {A B C D : Type} [Fintype B] (P : Matrix A B ℂ) (Q : Matrix B C ℂ) (e : D → A),
      P.submatrix e id * Q = (P * Q).submatrix e id := fun P Q e => by
    ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  have L : ((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) *
      ((B1 ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc W F X).symm id)ᴴ =
      ((B0 ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc W F0 X).symm id)ᴴ *
        ((1 : Matrix W W ℂ) ⊗ₖ (sᴴ ⊗ₖ (1 : Matrix X X ℂ))) := by
    have e1' : (sᴴ ⊗ₖ (1 : Matrix W W ℂ)) * B1ᴴ = B0ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ sᴴ) := by rw [← hsw]; exact e1
    simp only [conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]
    rw [hA, hk, e1', ← hk, ← one_kron_reassoc' sᴴ, Matrix.submatrix_mul_equiv]
  have R : ((1 : Matrix W W ℂ) ⊗ₖ (sᴴ ⊗ₖ (1 : Matrix X X ℂ))) *
      (B1 ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc W F X).symm id =
      (B0 ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc W F0 X).symm id *
        ((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [← one_kron_reassoc' sᴴ, Matrix.submatrix_mul_equiv, hk, e2, ← hk, hsw, hB]
  have Mid : ((1 : Matrix W W ℂ) ⊗ₖ (sᴴ ⊗ₖ (1 : Matrix X X ℂ))) * ((1 : Matrix W W ℂ) ⊗ₖ M1) =
      ((1 : Matrix W W ℂ) ⊗ₖ M0) * ((1 : Matrix W W ℂ) ⊗ₖ (sᴴ ⊗ₖ (1 : Matrix X X ℂ))) := by
    rw [hw, hw, ← hsx, hM]
  unfold wordConjProj
  calc ((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) *
        (((B1 ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc W F X).symm id)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ M1) *
          (B1 ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc W F X).symm id)
      = ((B0 ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc W F0 X).symm id)ᴴ *
          (((1 : Matrix W W ℂ) ⊗ₖ (sᴴ ⊗ₖ (1 : Matrix X X ℂ))) * ((1 : Matrix W W ℂ) ⊗ₖ M1)) *
          (B1 ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc W F X).symm id := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, L]; simp only [Matrix.mul_assoc]
    _ = ((B0 ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc W F0 X).symm id)ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ M0) *
          (((1 : Matrix W W ℂ) ⊗ₖ (sᴴ ⊗ₖ (1 : Matrix X X ℂ))) *
            (B1 ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc W F X).symm id) := by
        rw [Mid]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [R]; simp only [Matrix.mul_assoc]

/-- **The realized projection of a frame passing a juxtaposition** (matrix algebra): when the passage of `W` is the
successive passage of `Wt` and then `Wr`, the realized projection is that of `Wr` beside `Wt`, conjugated by the
passage of `Wt` in front of `Wr` and the lift. -/
theorem wordConjProj_tensor {Wt Wr : Type} [Fintype Wt] [DecidableEq Wt] [Fintype Wr] [DecidableEq Wr]
    (eW : W ≃ Wt × Wr) (B0 : Matrix (W × F) (F × W) ℂ) (Bt : Matrix (Wt × F) (F × Wt) ℂ)
    (Br : Matrix (Wr × F) (F × Wr) ℂ)
    (hB : ∀ w f f' w', B0 (w, f) (f', w') = successiveCarrierPassage Bt Br ((eW w), f) (f', eW w'))
    (M : Matrix (F × X) (F × X) ℂ) :
    wordConjProj B0 M =
      ((passInMat Bt (Wr × X)).submatrix ((Equiv.refl Wt).prodCongr (Equiv.prodAssoc F Wr X))
          ((Equiv.prodAssoc F W X).trans ((Equiv.refl F).prodCongr ((eW.prodCongr (Equiv.refl X)).trans
            (Equiv.prodAssoc Wt Wr X)))))ᴴ *
        ((1 : Matrix Wt Wt ℂ) ⊗ₖ wordConjProj Br M) *
        (passInMat Bt (Wr × X)).submatrix ((Equiv.refl Wt).prodCongr (Equiv.prodAssoc F Wr X))
          ((Equiv.prodAssoc F W X).trans ((Equiv.refl F).prodCongr ((eW.prodCongr (Equiv.refl X)).trans
            (Equiv.prodAssoc Wt Wr X)))) := by
  set K := (passInMat Bt (Wr × X)).submatrix ((Equiv.refl Wt).prodCongr (Equiv.prodAssoc F Wr X))
    ((Equiv.prodAssoc F W X).trans ((Equiv.refl F).prodCongr ((eW.prodCongr (Equiv.refl X)).trans
      (Equiv.prodAssoc Wt Wr X)))) with hKdef
  set rR := (eW.prodCongr (Equiv.refl (F × X))).trans (Equiv.prodAssoc Wt Wr (F × X)) with hrR
  have hK0 : (B0 ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc W F X).symm id =
      ((1 : Matrix Wt Wt ℂ) ⊗ₖ (Br ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc Wr F X).symm id).submatrix
        rR id * K := by
    ext ⟨w, f, x⟩ ⟨⟨f', w'⟩, x'⟩
    have hBw := hB w f f' w'
    obtain ⟨⟨u, v⟩, hw⟩ : ∃ p, eW w = p := ⟨_, rfl⟩
    obtain ⟨⟨u', v'⟩, hw'⟩ : ∃ p, eW w' = p := ⟨_, rfl⟩
    rw [hw, hw'] at hBw
    simp only [hKdef, hrR, Matrix.submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_symm_apply, id, hBw, hw, hw',
      successiveCarrierPassage_apply, Matrix.mul_apply, Fintype.sum_prod_type, Equiv.trans_apply,
      Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.prodAssoc_apply, passInMat, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    split_ifs
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · rfl
  have hMw : (1 : Matrix W W ℂ) ⊗ₖ M =
      ((1 : Matrix Wt Wt ℂ) ⊗ₖ ((1 : Matrix Wr Wr ℂ) ⊗ₖ M)).submatrix rR rR := by
    ext ⟨w, f⟩ ⟨w', f'⟩
    simp only [hrR, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.one_apply, Equiv.trans_apply,
      Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.prodAssoc_apply]
    rcases hw : eW w with ⟨u, v⟩
    rcases hw' : eW w' with ⟨u', v'⟩
    have : w = w' ↔ u = u' ∧ v = v' := by
      rw [← eW.apply_eq_iff_eq, hw, hw', Prod.mk.injEq]
    by_cases h1 : u = u' <;> by_cases h2 : v = v' <;> simp [this, h1, h2]
  unfold wordConjProj
  rw [hK0, hMw, conjTranspose_mul, Matrix.conjTranspose_submatrix
    ((1 : Matrix Wt Wt ℂ) ⊗ₖ (Br ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc Wr F X).symm id) rR id]
  have hw : ∀ {A B C : Type} [Fintype B] (P : Matrix A B ℂ) (Q : Matrix B C ℂ),
      ((1 : Matrix Wt Wt ℂ) ⊗ₖ P) * ((1 : Matrix Wt Wt ℂ) ⊗ₖ Q) = (1 : Matrix Wt Wt ℂ) ⊗ₖ (P * Q) := fun P Q => by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have inner :
      ((1 : Matrix Wt Wt ℂ) ⊗ₖ (Br ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc Wr F X).symm id)ᴴ.submatrix
          id rR * ((1 : Matrix Wt Wt ℂ) ⊗ₖ ((1 : Matrix Wr Wr ℂ) ⊗ₖ M)).submatrix rR rR *
        ((1 : Matrix Wt Wt ℂ) ⊗ₖ (Br ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc Wr F X).symm id).submatrix
          rR id = (1 : Matrix Wt Wt ℂ) ⊗ₖ wordConjProj Br M := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, conjTranspose_kronecker,
      conjTranspose_one, hw, hw]
  rw [← inner]
  simp only [Matrix.mul_assoc]

end ProjAlgebra

section RangeAlgebra

variable {T P Wt Wr X Ht Hr W : Type} [Fintype T] [DecidableEq T] [Fintype P] [DecidableEq P] [Fintype Wt]
  [DecidableEq Wt] [Fintype Wr] [DecidableEq Wr] [Fintype X] [DecidableEq X] [Fintype Ht] [DecidableEq Ht]
  [Fintype Hr] [DecidableEq Hr] [Fintype W] [DecidableEq W]

/-- The entries of the lift of the first word past the pairs, after the first merge and the regrouped isometries. -/
theorem rangeStep_entry (n : ℕ) (s : Matrix (T × (Fin (n + 1) → P)) (T × (Fin n → P)) ℂ)
    (Λ1 : Matrix ((T × (Fin (n + 1) → P)) × W) (T × (Ht × Hr)) ℂ) (f : T × (Fin n → P)) (w : W) (x : X)
    (b : T) (h : Ht) (k : Hr) (x' : X) :
    (((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * (Λ1 ⊗ₖ (1 : Matrix X X ℂ))) ((f, w), x) ((b, (h, k)), x') =
      (∑ c : T, ∑ g : Fin (n + 1) → P, star (s (c, g) f) * Λ1 ((c, g), w) (b, (h, k))) *
        (if x = x' then 1 else 0) := by
  rw [← mul_kronecker_mul, Matrix.mul_one, kroneckerMap_apply, Matrix.one_apply]
  congr 1
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
    star_mul', apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The passage in front of `Y` after a matrix, entrywise. -/
theorem passInMat_mul_entry {Z F Y C : Type} [Fintype Z] [DecidableEq Z] [Fintype F] [Fintype Y] [DecidableEq Y]
    (c : Matrix (Z × F) (F × Z) ℂ) (N : Matrix (F × (Z × Y)) C ℂ) (u : Z) (a : F) (y : Y) (j : C) :
    (passInMat c Y * N) (u, (a, y)) j = ∑ f : F, ∑ u' : Z, c (u, a) (f, u') * N (f, (u', y)) j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, passInMat, Matrix.of_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A rearrangement of finite sums: the inner sums over `Z × U` gathered last. -/
theorem tail_sum_cancel {Z U I Pp W0 Z' : Type} [Fintype Z] [Fintype U] [Fintype I] [Fintype Pp] [Fintype W0]
    [Fintype Z'] (A : I → ℂ) (S : I → Z → U → ℂ) (S' : W0 → Z' → Z → U → ℂ) (B : Pp → W0 → Z' → ℂ) :
    ∑ z : Z, ∑ u : U, (∑ i : I, A i * S i z u) * (∑ p : Pp, ∑ w : W0, ∑ z' : Z', B p w z' * star (S' w z' z u)) =
      ∑ i : I, ∑ p : Pp, ∑ w : W0, ∑ z' : Z', A i * B p w z' * (∑ z : Z, ∑ u : U, S i z u * star (S' w z' z u)) := by
  have h1 : ∑ z : Z, ∑ u : U, (∑ i : I, A i * S i z u) *
      (∑ p : Pp, ∑ w : W0, ∑ z' : Z', B p w z' * star (S' w z' z u)) =
      ∑ q : Z × U × Pp × W0 × Z' × I, A q.2.2.2.2.2 * S q.2.2.2.2.2 q.1 q.2.1 *
        (B q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 * star (S' q.2.2.2.1 q.2.2.2.2.1 q.1 q.2.1)) := by
    simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  have h2 : ∑ i : I, ∑ p : Pp, ∑ w : W0, ∑ z' : Z', A i * B p w z' *
      (∑ z : Z, ∑ u : U, S i z u * star (S' w z' z u)) =
      ∑ q : I × Pp × W0 × Z' × Z × U, A q.1 * B q.2.1 q.2.2.1 q.2.2.2.1 *
        (S q.1 q.2.2.2.2.1 q.2.2.2.2.2 * star (S' q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)) := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
  rw [h1, h2]
  exact Fintype.sum_equiv
    { toFun := fun q => (q.2.2.2.2.2, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.1, q.2.1)
      invFun := fun q => (q.2.2.2.2.1, q.2.2.2.2.2, q.2.1, q.2.2.1, q.2.2.2.1, q.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun _ => by dsimp only [Equiv.coe_fn_mk]; ring)

/-- **The range of the first merge passed by the first word** (matrix algebra): the passage of the first word through
the frame with the later pairs, after the merge of the first pair and the regrouped isometries of the codes, is the
isometries of the later codes beside the passage of the first word through the old frame after the merge of its
pair; the later pairs pass the first word and back (`Sp Spᴴ = 1`). -/
theorem rangeStep_algebra (n : ℕ) (eW : W ≃ Wt × Wr) (Pw : Matrix (Wt × T) (T × Wt) ℂ)
    (Sp : Matrix (Wt × (Fin n → P)) ((Fin n → P) × Wt) ℂ) (hSp : Sp * Spᴴ = 1) (so1 : Matrix (T × P) T ℂ)
    (s : Matrix (T × (Fin (n + 1) → P)) (T × (Fin n → P)) ℂ)
    (hs : ∀ c g a z, s (c, g) (a, z) = so1 (c, g 0) a * if Fin.tail g = z then 1 else 0)
    (Rs : Matrix ((Fin (n + 1) → P) × W) ((P × Wt) × ((Fin n → P) × Wr)) ℂ)
    (hRs : ∀ g w p w0 z v, Rs (g, w) ((p, w0), (z, v)) =
      if g 0 = p ∧ (eW w).2 = v then star (Sp (w0, z) (Fin.tail g, (eW w).1)) else 0)
    (Et : Matrix (P × Wt) Ht ℂ) (Lr : Matrix ((Fin n → P) × Wr) Hr ℂ)
    (Λ1 : Matrix ((T × (Fin (n + 1) → P)) × W) (T × (Ht × Hr)) ℂ)
    (hΛ1 : Λ1 = ((1 : Matrix T T ℂ) ⊗ₖ (Rs * (Et ⊗ₖ Lr))).submatrix (Equiv.prodAssoc _ _ _) id)
    (Λr : Matrix ((T × (Fin n → P)) × Wr) (T × Hr) ℂ)
    (hΛr : Λr = ((1 : Matrix T T ℂ) ⊗ₖ Lr).submatrix (Equiv.prodAssoc _ _ _) id) :
    passInMat (successiveCablePassage Pw Sp) (Wr × X) *
        ((((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * (Λ1 ⊗ₖ (1 : Matrix X X ℂ))).submatrix
          (((Equiv.refl (T × (Fin n → P))).prodCongr ((Equiv.prodAssoc Wt Wr X).symm.trans
            (eW.symm.prodCongr (Equiv.refl X)))).trans (Equiv.prodAssoc (T × (Fin n → P)) W X).symm) id) =
      ((1 : Matrix Wt Wt ℂ) ⊗ₖ (Λr ⊗ₖ (1 : Matrix X X ℂ)).submatrix
          (Equiv.prodAssoc (T × (Fin n → P)) Wr X).symm id) *
        Matrix.of (fun (r : Wt × ((T × Hr) × X)) (q : (T × (Ht × Hr)) × X) =>
          (∑ a' : T, ∑ p : P, ∑ i : Wt, Pw (r.1, r.2.1.1) (a', i) * star (so1 (q.1.1, p) a') * Et (p, i) q.1.2.1) *
            ((if r.2.1.2 = q.1.2.2 then 1 else 0) * (if r.2.2 = q.2 then 1 else 0))) := by
  subst hΛ1 hΛr
  ext ⟨u, ⟨a, z⟩, v, x⟩ ⟨⟨b, h, k⟩, x'⟩
  have hU : ∀ i z' w0 z'', ∑ u' : Wt, Sp (i, z') (z'', u') * star (Sp (w0, z) (z'', u')) =
      ∑ u' : Wt, Sp (i, z') (z'', u') * star (Sp (w0, z) (z'', u')) := fun _ _ _ _ => rfl
  have hSpe : ∀ i w0 z', ∑ z'' : Fin n → P, ∑ u' : Wt, Sp (i, z) (z'', u') * star (Sp (w0, z') (z'', u')) =
      if i = w0 ∧ z = z' then 1 else 0 := by
    intro i w0 z'
    have e := congrFun (congrFun hSp (i, z)) (w0, z')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at e
    exact e
  -- the column factor: the first merge and the regrouped isometries
  have hcol : ∀ (f : T × (Fin n → P)) (u' : Wt),
      ∑ c : T, ∑ g : Fin (n + 1) → P, star (s (c, g) f) *
        (((1 : Matrix T T ℂ) ⊗ₖ (Rs * (Et ⊗ₖ Lr))).submatrix (Equiv.prodAssoc _ _ _) id) ((c, g), eW.symm (u', v))
          (b, (h, k)) =
      ∑ p : P, ∑ w0 : Wt, ∑ z' : Fin n → P,
        star (so1 (b, p) f.1) * star (Sp (w0, z') (f.2, u')) * Et (p, w0) h * Lr (z', v) k := by
    intro f u'
    have e0 : ∀ g : Fin (n + 1) → P, (Rs * (Et ⊗ₖ Lr)) (g, eW.symm (u', v)) (h, k) =
        ∑ w0 : Wt, ∑ z' : Fin n → P, star (Sp (w0, z') (Fin.tail g, u')) * Et (g 0, w0) h * Lr (z', v) k := by
      intro g
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, hRs, Equiv.apply_symm_apply,
        ite_mul, zero_mul, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
        Finset.sum_const_zero, mul_assoc]
    calc ∑ c : T, ∑ g : Fin (n + 1) → P, star (s (c, g) f) *
          (((1 : Matrix T T ℂ) ⊗ₖ (Rs * (Et ⊗ₖ Lr))).submatrix (Equiv.prodAssoc _ _ _) id) ((c, g), eW.symm (u', v))
            (b, (h, k))
        = ∑ g : Fin (n + 1) → P, star (s (b, g) f) * (Rs * (Et ⊗ₖ Lr)) (g, eW.symm (u', v)) (h, k) := by
          rw [Fintype.sum_eq_single b (fun c hc => Finset.sum_eq_zero fun g _ => by
            simp [Matrix.submatrix_apply, kroneckerMap_apply, Matrix.one_apply, hc])]
          simp [Matrix.submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
      _ = ∑ pt : P × (Fin n → P), star (s (b, Fin.cons pt.1 pt.2) f) *
            (Rs * (Et ⊗ₖ Lr)) (Fin.cons pt.1 pt.2, eW.symm (u', v)) (h, k) :=
          (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => P) _ _ (fun _ => rfl)).symm
      _ = _ := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Fintype.sum_eq_single f.2 (fun z hz => by rw [hs, Fin.tail_cons]; simp [hz])]
          rw [hs, e0, Fin.tail_cons, Fin.cons_zero, Finset.mul_sum]
          simp only [Fin.tail_cons, Fin.cons_zero, ite_true, star_one, mul_one, one_mul, Finset.mul_sum, star_mul',
            mul_assoc]
  have hAt : ∀ a' z'' u', successiveCablePassage Pw Sp (u, (a, z)) ((a', z''), u') =
      ∑ i : Wt, Pw (u, a) (a', i) * Sp (i, z) (z'', u') := fun _ _ _ => rfl
  rw [passInMat_mul_entry]
  have hL : ∀ (f : T × (Fin n → P)) (u' : Wt),
      successiveCablePassage Pw Sp (u, (a, z)) (f, u') *
        ((((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) *
          ((((1 : Matrix T T ℂ) ⊗ₖ (Rs * (Et ⊗ₖ Lr))).submatrix (Equiv.prodAssoc _ _ _) id) ⊗ₖ
            (1 : Matrix X X ℂ))).submatrix
          (((Equiv.refl (T × (Fin n → P))).prodCongr ((Equiv.prodAssoc Wt Wr X).symm.trans
            (eW.symm.prodCongr (Equiv.refl X)))).trans (Equiv.prodAssoc (T × (Fin n → P)) W X).symm) id)
          (f, (u', (v, x))) ((b, (h, k)), x') =
      (∑ i : Wt, Pw (u, a) (f.1, i) * Sp (i, z) (f.2, u')) *
        (∑ p : P, ∑ w0 : Wt, ∑ z' : Fin n → P,
          star (so1 (b, p) f.1) * Et (p, w0) h * Lr (z', v) k * (if x = x' then 1 else 0) *
            star (Sp (w0, z') (f.2, u'))) := by
    intro f u'
    have e := rangeStep_entry (X := X) n s
      (((1 : Matrix T T ℂ) ⊗ₖ (Rs * (Et ⊗ₖ Lr))).submatrix (Equiv.prodAssoc _ _ _) id) f (eW.symm (u', v)) x b h k x'
    rw [hcol] at e
    rw [show ((((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) *
          ((((1 : Matrix T T ℂ) ⊗ₖ (Rs * (Et ⊗ₖ Lr))).submatrix (Equiv.prodAssoc _ _ _) id) ⊗ₖ
            (1 : Matrix X X ℂ))).submatrix
          (((Equiv.refl (T × (Fin n → P))).prodCongr ((Equiv.prodAssoc Wt Wr X).symm.trans
            (eW.symm.prodCongr (Equiv.refl X)))).trans (Equiv.prodAssoc (T × (Fin n → P)) W X).symm) id)
          (f, (u', (v, x))) ((b, (h, k)), x') = _ from e]
    obtain ⟨a', z''⟩ := f
    rw [hAt]
    congr 1
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun w0 _ => Finset.sum_congr rfl fun z' _ => ?_
    ring
  simp only [hL]
  rw [Fintype.sum_prod_type]
  dsimp only
  have hstep : ∀ a' : T, ∑ y : Fin n → P, ∑ u' : Wt, (∑ i : Wt, Pw (u, a) (a', i) * Sp (i, z) (y, u')) *
      (∑ p : P, ∑ w0 : Wt, ∑ z' : Fin n → P,
        (star (so1 (b, p) a') * Et (p, w0) h * Lr (z', v) k * (if x = x' then 1 else 0)) *
          star (Sp (w0, z') (y, u'))) =
      ∑ i : Wt, ∑ p : P, Pw (u, a) (a', i) *
        (star (so1 (b, p) a') * Et (p, i) h * Lr (z, v) k * (if x = x' then 1 else 0)) := by
    intro a'
    rw [tail_sum_cancel (fun i => Pw (u, a) (a', i)) (fun i y u' => Sp (i, z) (y, u'))
      (fun w0 z' y u' => Sp (w0, z') (y, u'))
      (fun p w0 z' => star (so1 (b, p) a') * Et (p, w0) h * Lr (z', v) k * (if x = x' then 1 else 0))]
    simp only [hSpe, mul_ite, mul_one, mul_zero, ite_and]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_eq_single i (fun w hw => by simp [Ne.symm hw]),
      Fintype.sum_eq_single z (fun w hw => by simp [Ne.symm hw])]
    simp
  simp only [hstep]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, id, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hx : x = x'
  · subst hx
    simp only [ite_true, Finset.sum_ite_eq, Finset.mem_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by ring
  · simp [hx]

end RangeAlgebra

section RangeAssembly

variable {T P Wt Wr X Ht Hr W : Type} [Fintype T] [DecidableEq T] [Fintype P] [DecidableEq P] [Fintype Wt]
  [DecidableEq Wt] [Fintype Wr] [DecidableEq Wr] [Fintype X] [DecidableEq X] [Fintype Ht] [DecidableEq Ht]
  [Fintype Hr] [DecidableEq Hr] [Fintype W] [DecidableEq W]

/-- A product read through a bijection of the inner coordinates on the left factor. -/
theorem range_submatrix_id_mul {A B B' D : Type} [Fintype B] [Fintype B'] (M : Matrix A B ℂ) (e : B' ≃ B)
    (N : Matrix B' D ℂ) : M.submatrix id e * N = M * N.submatrix e.symm id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  rw [← e.sum_comp]
  simp

/-- A matrix beside the identity of a first word, read through coordinates fixing that word. -/
theorem one_kron_submatrix_refl {A B A' B' : Type} (M : Matrix A B ℂ) (e : A' ≃ A) (f : B' ≃ B) :
    ((1 : Matrix Wt Wt ℂ) ⊗ₖ M).submatrix ((Equiv.refl Wt).prodCongr e) ((Equiv.refl Wt).prodCongr f) =
      (1 : Matrix Wt Wt ℂ) ⊗ₖ M.submatrix e f := by
  ext ⟨u, a⟩ ⟨u', b⟩
  rfl

/-- **The range condition of the tail of the cut** (matrix algebra): the passage of the first word through the frame
with the later pairs, after the first merge of the realized projection at `t :: ts` on the isometries of the codes, is
the realized projection at `ts` on the isometries of the later codes beside the first word, after `Ψ`. -/
theorem copyCutRange_algebra (n : ℕ) (eW : W ≃ Wt × Wr)
    (B1 : Matrix (W × (T × (Fin (n + 1) → P))) ((T × (Fin (n + 1) → P)) × W) ℂ)
    (B0 : Matrix (W × (T × (Fin n → P))) ((T × (Fin n → P)) × W) ℂ)
    (Br : Matrix (Wr × (T × (Fin n → P))) ((T × (Fin n → P)) × Wr) ℂ) (Pw : Matrix (Wt × T) (T × Wt) ℂ)
    (Sp : Matrix (Wt × (Fin n → P)) ((Fin n → P) × Wt) ℂ) (hSp : Sp * Spᴴ = 1)
    (hBt : successiveCablePassage Pw Sp * (successiveCablePassage Pw Sp)ᴴ = 1)
    (so1 : Matrix (T × P) T ℂ) (s : Matrix (T × (Fin (n + 1) → P)) (T × (Fin n → P)) ℂ)
    (hs : ∀ c g a z, s (c, g) (a, z) = so1 (c, g 0) a * if Fin.tail g = z then 1 else 0)
    (M1 : Matrix ((T × (Fin (n + 1) → P)) × X) ((T × (Fin (n + 1) → P)) × X) ℂ)
    (M0 : Matrix ((T × (Fin n → P)) × X) ((T × (Fin n → P)) × X) ℂ)
    (hS : B1 * (s ⊗ₖ (1 : Matrix W W ℂ)) = ((1 : Matrix W W ℂ) ⊗ₖ s) * B0)
    (hS' : B1ᴴ * ((1 : Matrix W W ℂ) ⊗ₖ s) = (s ⊗ₖ (1 : Matrix W W ℂ)) * B0ᴴ)
    (hM : (s ⊗ₖ (1 : Matrix X X ℂ))ᴴ * M1 = M0 * (s ⊗ₖ (1 : Matrix X X ℂ))ᴴ)
    (hB : ∀ w f f' w', B0 (w, f) (f', w') =
      successiveCarrierPassage (successiveCablePassage Pw Sp) Br ((eW w), f) (f', eW w'))
    (Rs : Matrix ((Fin (n + 1) → P) × W) ((P × Wt) × ((Fin n → P) × Wr)) ℂ)
    (hRs : ∀ g w p w0 z v, Rs (g, w) ((p, w0), (z, v)) =
      if g 0 = p ∧ (eW w).2 = v then star (Sp (w0, z) (Fin.tail g, (eW w).1)) else 0)
    (Et : Matrix (P × Wt) Ht ℂ) (Lr : Matrix ((Fin n → P) × Wr) Hr ℂ)
    (Λ1 : Matrix ((T × (Fin (n + 1) → P)) × W) (T × (Ht × Hr)) ℂ)
    (hΛ1 : Λ1 = ((1 : Matrix T T ℂ) ⊗ₖ (Rs * (Et ⊗ₖ Lr))).submatrix (Equiv.prodAssoc _ _ _) id)
    (Λr : Matrix ((T × (Fin n → P)) × Wr) (T × Hr) ℂ)
    (hΛr : Λr = ((1 : Matrix T T ℂ) ⊗ₖ Lr).submatrix (Equiv.prodAssoc _ _ _) id)
    (V' : Matrix (((T × (Fin (n + 1) → P)) × W) × X) ((T × (Ht × Hr)) × X) ℂ)
    (hV' : V' = wordConjProj B1 M1 * (Λ1 ⊗ₖ (1 : Matrix X X ℂ)))
    (Vr : Matrix (((T × (Fin n → P)) × Wr) × X) ((T × Hr) × X) ℂ)
    (hVr : Vr = wordConjProj Br M0 * (Λr ⊗ₖ (1 : Matrix X X ℂ))) :
    passInMat (successiveCablePassage Pw Sp) (Wr × X) *
        ((((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * V').submatrix
          (((Equiv.refl (T × (Fin n → P))).prodCongr ((Equiv.prodAssoc Wt Wr X).symm.trans
            (eW.symm.prodCongr (Equiv.refl X)))).trans (Equiv.prodAssoc (T × (Fin n → P)) W X).symm) id) =
      ((1 : Matrix Wt Wt ℂ) ⊗ₖ Vr.submatrix (Equiv.prodAssoc (T × (Fin n → P)) Wr X).symm id) *
        Matrix.of (fun (r : Wt × ((T × Hr) × X)) (q : (T × (Ht × Hr)) × X) =>
          (∑ a' : T, ∑ p : P, ∑ i : Wt, Pw (r.1, r.2.1.1) (a', i) * star (so1 (q.1.1, p) a') * Et (p, i) q.1.2.1) *
            ((if r.2.1.2 = q.1.2.2 then 1 else 0) * (if r.2.2 = q.2 then 1 else 0))) := by
  have hρ : ((Equiv.prodAssoc (T × (Fin n → P)) W X).trans ((Equiv.refl (T × (Fin n → P))).prodCongr
      ((eW.prodCongr (Equiv.refl X)).trans (Equiv.prodAssoc Wt Wr X)))).symm =
      ((Equiv.refl (T × (Fin n → P))).prodCongr ((Equiv.prodAssoc Wt Wr X).symm.trans
        (eW.symm.prodCongr (Equiv.refl X)))).trans (Equiv.prodAssoc (T × (Fin n → P)) W X).symm := by
    ext q <;> simp
  set Bt := successiveCablePassage Pw Sp with hBtdef
  set Z := ((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * (Λ1 ⊗ₖ (1 : Matrix X X ℂ)) with hZ
  have hG5 := rangeStep_algebra (X := X) n eW Pw Sp hSp so1 s hs Rs hRs Et Lr Λ1 hΛ1 Λr hΛr
  have hstep := wordConjProj_step B1 B0 s M1 M0 hS hS' hM
  have hsplit := wordConjProj_tensor (X := X) eW B0 Bt Br hB M0
  have hpk : passInMat Bt (Wr × X) = (Bt ⊗ₖ (1 : Matrix (Wr × X) (Wr × X) ℂ)).submatrix
      (Equiv.prodAssoc Wt (T × (Fin n → P)) (Wr × X)).symm (Equiv.prodAssoc (T × (Fin n → P)) Wt (Wr × X)).symm := by
    ext ⟨z, a, y⟩ ⟨a', z', y'⟩
    simp [passInMat, Matrix.kroneckerMap_apply]
  have hu : passInMat Bt (Wr × X) * (passInMat Bt (Wr × X))ᴴ = 1 := by
    rw [hpk, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, hBt, Matrix.one_mul, Matrix.one_kronecker_one,
      Matrix.submatrix_one_equiv]
  have hY0 : ((s ⊗ₖ (1 : Matrix W W ℂ))ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * V' = wordConjProj B0 M0 * Z := by
    rw [hV', ← Matrix.mul_assoc, hstep, Matrix.mul_assoc]
  rw [hY0, hsplit]
  have hsubL : ∀ {A B C D E G : Type} [Fintype C] (M : Matrix A B ℂ) (r : D → A) (c : C → B)
      (N : Matrix C E ℂ) (e : G → D),
      (M.submatrix r c * N).submatrix e id = M.submatrix (r ∘ e) c * N := fun M r c N e => by
    ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Function.comp]
  have hcomp : ((Equiv.prodAssoc (T × (Fin n → P)) W X).trans ((Equiv.refl (T × (Fin n → P))).prodCongr
      ((eW.prodCongr (Equiv.refl X)).trans (Equiv.prodAssoc Wt Wr X)))) ∘
        (((Equiv.refl (T × (Fin n → P))).prodCongr ((Equiv.prodAssoc Wt Wr X).symm.trans
          (eW.symm.prodCongr (Equiv.refl X)))).trans (Equiv.prodAssoc (T × (Fin n → P)) W X).symm) = id := by
    funext q; rw [← hρ]; exact Equiv.apply_symm_apply _ q
  have hr1 : ((Equiv.refl Wt).prodCongr (Equiv.prodAssoc (T × (Fin n → P)) Wr X)).symm =
      (Equiv.refl Wt).prodCongr (Equiv.prodAssoc (T × (Fin n → P)) Wr X).symm := by
    rw [Equiv.prodCongr_symm, Equiv.refl_symm]
  rw [conjTranspose_submatrix]
  simp only [Matrix.mul_assoc]
  rw [hsubL, hcomp, range_submatrix_id_mul, ← Matrix.mul_assoc, hu, Matrix.one_mul,
    ← Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl Wt).prodCongr (Equiv.prodAssoc (T × (Fin n → P)) Wr X)).symm _,
    hsubL]
  rw [show ((Equiv.refl Wt).prodCongr (Equiv.prodAssoc (T × (Fin n → P)) Wr X)) ∘
      ((Equiv.refl Wt).prodCongr (Equiv.prodAssoc (T × (Fin n → P)) Wr X)).symm = id from
        funext fun q => Equiv.apply_symm_apply _ q]
  rw [range_submatrix_id_mul, hρ, hr1, one_kron_submatrix_refl, hG5, ← Matrix.mul_assoc]
  first | refine congrArg (fun t => t * _) ?_ | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [← mul_kronecker_mul, Matrix.one_mul, hVr, hΛr]
  congr 1
  rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (T × (Fin n → P)) Wr X).symm _]
  simp only [wordConjProj, Matrix.mul_assoc]

end RangeAssembly

section RegroupEntry

open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_mul mul_ofEquiv)

/-- **The entries of the regrouping step**: the pair of the first code in front, the later pairs passed back through
the first cell word. -/
theorem regroupStep_entry {P Wt Wr : Type} [Fintype P] [DecidableEq P] [Fintype Wt] [DecidableEq Wt] [Fintype Wr]
    [DecidableEq Wr] (n : ℕ) (Sp : Matrix (Wt × (Fin n → P)) ((Fin n → P) × Wt) ℂ) (g : Fin (n + 1) → P)
    (w : Wt × Wr) (p : P) (w0 : Wt) (z : Fin n → P) (v : Wr) :
    (ofEquiv (((Equiv.refl P).prodCongr (Equiv.prodAssoc (Fin n → P) Wt Wr)).trans
        ((Equiv.prodAssoc P (Fin n → P) (Wt × Wr)).symm.trans
          ((Fin.consEquiv fun _ : Fin (n + 1) => P).prodCongr (Equiv.refl (Wt × Wr))))) *
      ((1 : Matrix P P ℂ) ⊗ₖ (Spᴴ ⊗ₖ (1 : Matrix Wr Wr ℂ))) *
      ofEquiv ((Equiv.prodAssoc P Wt ((Fin n → P) × Wr)).trans
        ((Equiv.refl P).prodCongr (Equiv.prodAssoc Wt (Fin n → P) Wr).symm))) (g, w) ((p, w0), (z, v)) =
      if g 0 = p ∧ w.2 = v then star (Sp (w0, z) (Fin.tail g, w.1)) else 0 := by
  rw [ofEquiv_mul, mul_ofEquiv]
  obtain ⟨u, v'⟩ := w
  simp only [Matrix.submatrix_apply, id, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm, Equiv.refl_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply]
  show (if g 0 = p then 1 else 0) * (star (Sp (w0, z) (Fin.tail g, u)) * if v' = v then 1 else 0) = _
  by_cases h1 : g 0 = p <;> by_cases h2 : v' = v <;> simp [h1, h2]

end RegroupEntry

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FUnitY
  Notation.FVacY Notation.FRngY Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY
  Notation.FFamY Notation.FEWY Notation.FBWY Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw
  Notation.FXl Notation.XC Notation.WT_WR_etc Notation.ZR_ZT Notation.UT_VR Notation.LObjY


section Range

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

open scoped Notation.ONEX_2 Notation.GR Notation.VTT_VRR_etc_2

set_option hygiene false in
local notation "XCA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "ONEA" => (1 : Matrix XCA XCA ℂ)

set_option hygiene false in
local notation "VRA" => strandListPresentProj Y N Sw e ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA)

set_option hygiene false in
local notation "VTA" => strandListPresentProj Y N Sw e (t :: ts) * (listCodesIncl Y N Sw eI emb (t :: ts) ⊗ₖ ONEA)

set_option hygiene false in
local notation "RHOA" => ((Equiv.refl (Fin Y.O.k × ZR)).prodCongr ((Equiv.prodAssoc WT WR XCA).symm.trans
  ((Equiv.refl WTT).symm.prodCongr (Equiv.refl XCA)))).trans (Equiv.prodAssoc (Fin Y.O.k × ZR) WTT XCA).symm

/-- **The range condition of the tail of the cut at `t :: ts`, at a cut strand** (Lemmas 15.17 and 13.19): the passage
of the cell word of `t` through the frame with the later pairs, after the merge of the first pair of the realized
projection at `t :: ts` on the coordinates of the codes, lies beside the realized projection at `ts` on the coordinates
of the later codes. -/
theorem strandCopyCut_tailRange {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (t : N.τ) (ts : List N.τ)
    (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O) :
    ∃ Ψ : Matrix (WT × ((Fin Y.O.k × N.G.word ts) × XCA)) ((Fin Y.O.k × N.G.word (t :: ts)) × XCA) ℂ,
      passInMat (AT) (WR × XCA) * (((((ST) ⊗ₖ (1 : Matrix WTT WTT ℂ))ᴴ ⊗ₖ ONEA) * (VTA)).submatrix (RHOA) id) =
        ((1 : Matrix WT WT ℂ) ⊗ₖ (VRA).submatrix (Equiv.prodAssoc (Fin Y.O.k × ZR) WR XCA).symm id) * Ψ := by
  have hAe := adjoinedPass_eq_successive S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length
  have hBt := (adjoinedPass_unitary S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length).2
  rw [hAe] at hBt
  have hSp := (slotPairsPass_unitary (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length).2
  have hS := adjoinedPass_stepCoord S.outer Y.O (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t))
    (t :: ts))) ts.length (cs 0)
  rw [adjoinedPass_eq_successive, adjoinedPass_eq_successive] at hS
  have hS' := adjoinedPass_adjoint_stepCoord S.outer Y.O (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t))
    (t :: ts))) ts.length (cs 0)
  rw [adjoinedPass_eq_successive, adjoinedPass_eq_successive] at hS'
  have hM := stepCoord_adjoint_mergedMap S.outer Y.O ts.length (cs 0) ((CTY) e)
  have hB0 : successiveCablePassage (S.outer.compPass ((Fine.wordCar (PcY) ((CBaseY) (Sw t))).tensor
        (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts))) Y.O.sort Y.O.res.ι)
        (slotPairsPass ((Fine.wordCar (PcY) ((CBaseY) (Sw t))).tensor
          (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts))) ts.length) =
      successiveCarrierPassage (successiveCablePassage (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (Sw t)))
          Y.O.sort Y.O.res.ι) (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length))
        (listCellPass Y N Sw ts) := by
    rw [CodeFamily.compPass_tensor Y.O.res, slotPairsPass_tensor, ← successiveCarrierPassage_successiveCablePassage]
  have hreg : regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI (t :: ts) * FrameChain.listEmb emb (t :: ts) =
      regroupStep Y N Sw t ts * ((ofEquiv (eI t) * emb t) ⊗ₖ
        (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts * FrameChain.listEmb emb ts)) := by
    rw [regroupMat_cons Y N Sw eI t ts]
    exact (Matrix.mul_assoc _ _ _).trans (congrArg (fun M => regroupStep Y N Sw t ts * M)
      (mul_kronecker_mul (ofEquiv (eI t)) (emb t) (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts)
        (FrameChain.listEmb emb ts)).symm)
  have hΛ1 := congrArg (fun M => ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ M).submatrix (Equiv.prodAssoc _ _ _) id)
    hreg
  rw [hAe]
  exact ⟨_, copyCutRange_algebra (T := Fin Y.O.k) (P := S.outer.X false × S.outer.X true) (Wt := WT) (Wr := WR)
    (X := XCA) (W := WTT) ts.length (Equiv.refl WTT) (listCellPass Y N Sw (t :: ts))
    (successiveCablePassage (S.outer.compPass (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t))
      (t :: ts))) Y.O.sort Y.O.res.ι) (slotPairsPass (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t))
        (t :: ts))) ts.length))
    (listCellPass Y N Sw ts) (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) Y.O.sort Y.O.res.ι)
    (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length) hSp hBt (stepOne S.outer Y.O (cs 0)) (ST)
    (stepCoord_apply_spectators S.outer Y.O ts.length (cs 0))
    (mergedMap (mergeCoordOn S.outer Y.O (ts.length + 1)) ((CTY) e))
    (mergedMap (mergeCoordOn S.outer Y.O ts.length) ((CTY) e)) hS hS' hM
    (fun w f f' w' => congrFun (congrFun hB0 (w, f)) (f', w')) (regroupStep Y N Sw t ts)
    (fun g w p w0 z v => regroupStep_entry ts.length (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length)
      g w p w0 z v)
    (ofEquiv (eI t) * emb t) (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts * FrameChain.listEmb emb ts)
    (listCodesIncl Y N Sw eI emb (t :: ts)) hΛ1 (listCodesIncl Y N Sw eI emb ts) rfl (VTA) rfl (VRA) rfl⟩

/-- **The range condition of the tail of the cut at `t :: ts`** (Lemmas 15.17 and 13.19), at the vacuum lift `x`. -/
theorem copyCut_tailRange (x : Bool) (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O) :
    ∃ Ψ : Matrix (WT × ((Fin Y.O.k × N.G.word ts) × XC)) ((Fin Y.O.k × N.G.word (t :: ts)) × XC) ℂ,
      passInMat (AT) (WR × XC) * (((((ST) ⊗ₖ (1 : Matrix WTT WTT ℂ))ᴴ ⊗ₖ ONEX) * (VTT)).submatrix (RHOY) id) =
        ((1 : Matrix WT WT ℂ) ⊗ₖ (VRR).submatrix (Equiv.prodAssoc (Fin Y.O.k × ZR) WR XC).symm id) * Ψ :=
  strandCopyCut_tailRange Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) t ts cs

end Range

end RNatCell

end SymPlGH.Evaluation.Odd.Record
