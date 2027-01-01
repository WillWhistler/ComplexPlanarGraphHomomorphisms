module

public import SymPlGH.Paper.Section15Lemma1572AdjoinedProjectionBundle
public import SymPlGH.Paper.Section15BundlesPlacement
public import SymPlGH.Paper.Section15PaidCodesPlacement
public import SymPlGH.Paper.Section15StepsShoreChartsGluing
public import SymPlGH.Paper.Section15StepsShoreChartsBridge
public import SymPlGH.Paper.Section15StepsWordChartBank
public import SymPlGH.Paper.Section15Lemma1567Printed
public import SymPlGH.Evaluation.Odd.Record.OuterCodeLocal
public import SymPlGH.Paper.Section15Lemma1572WholeListPrinted

/-!
# The realisable maps of the numbering `𝒩` and of its lifts (Lemma 13.28)

The numbering `𝒩` of the family of Lemma 15.67(a) sits in the full lists of the frame word by the isometry `ι`, with
the range projection `p = ι ι^*` of the regular frame. The projection `p` is a signed sum of realisable maps and is
not one itself; the lists are built realisably and the restriction `p` is applied once, at the end (Lemma
13.28). So a map `A` of `𝒩` is **realisable** when `ι A ι^*` is the restriction `p F` of a realisable map `F`
of the full lists commuting with `p`; the same with `p ⊗ 1` for the lifts `𝒩 ⊗ Y` beside a wire `Y`.

* `frameWC`: the frame word of the family as a wire; `frameWC_wire`: its identity is realisable;
* `NumberingRealisable`: the realisable maps of `𝒩`; `numberingRealisable_one`, `numberingRealisable_mul`,
  `numberingRealisable_smul`, `numberingRealisable_adjoint`, `fullListRealisable_numberingRealisable`;
* `LiftNumberingRealisable`: the realisable maps of the lifts `𝒩 ⊗ Y → 𝒩 ⊗ Y'` beside wires `Y`, `Y'`, with the same
  closure rules;
* `DoubledNumberingRealisable`, `DoubledNumberingRealisableL`: the realisable maps of `𝒩 ⊗ Vᵛ V` and `Vᵛ V ⊗ 𝒩`.

Paper: Lemma 13.28; Lemmas 15.67, 15.72.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The range projection of an isometry -/

section Proj

variable {H K : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]

theorem isoProj_herm (ι : Matrix H K ℂ) : (ι * ιᴴ)ᴴ = ι * ιᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem isoProj_left {ι : Matrix H K ℂ} (hι : ιᴴ * ι = 1) {Y : Type} [Fintype Y] (A : Matrix K Y ℂ) :
    ι * ιᴴ * (ι * A) = ι * A := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ιᴴ, hι, Matrix.one_mul]

theorem isoProj_right {ι : Matrix H K ℂ} (hι : ιᴴ * ι = 1) {Y : Type} [Fintype Y] (A : Matrix Y K ℂ) :
    A * ιᴴ * (ι * ιᴴ) = A * ιᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ιᴴ, hι, Matrix.one_mul]

/-- The restriction of a product of maps commuting with the projection: `(p F)(p G) = p (F G)`. -/
theorem proj_mul_proj {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {p : Matrix Y Y ℂ} {p' : Matrix X X ℂ}
    (hp : p * p = p) {F : Matrix Y X ℂ} {G : Matrix X Z ℂ} (hF : F * p' = p * F) :
    p * F * (p' * G) = p * (F * G) := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc p F p', hF, ← Matrix.mul_assoc, hp, Matrix.mul_assoc]

theorem isoProj_idem {ι : Matrix H K ℂ} (hι : ιᴴ * ι = 1) : ι * ιᴴ * (ι * ιᴴ) = ι * ιᴴ := by
  rw [isoProj_left hι]

theorem iso_cancel {ι : Matrix H K ℂ} (hι : ιᴴ * ι = 1) {Y : Type} [Fintype Y] (A : Matrix K Y ℂ) :
    ιᴴ * (ι * A) = A := by
  rw [← Matrix.mul_assoc, hι, Matrix.one_mul]

/-- The restriction of the extension of a map is the extension: `p (ι A ι^*) = ι A ι^* = (ι A ι^*) p`. -/
theorem isoProj_ext {ι : Matrix H K ℂ} (hι : ιᴴ * ι = 1) (A : Matrix K K ℂ) :
    ι * A * ιᴴ * (ι * ιᴴ) = ι * ιᴴ * (ι * A * ιᴴ) ∧ ι * ιᴴ * (ι * A * ιᴴ) = ι * A * ιᴴ := by
  constructor <;> simp only [Matrix.mul_assoc, iso_cancel hι]

theorem isoProj_ext₂ {H' K' : Type} [Fintype H'] [DecidableEq H'] [Fintype K'] [DecidableEq K']
    {ι : Matrix H K ℂ} (hι : ιᴴ * ι = 1) {ι' : Matrix H' K' ℂ} (hι' : ι'ᴴ * ι' = 1) (A : Matrix K' K ℂ) :
    ι' * A * ιᴴ * (ι * ιᴴ) = ι' * ι'ᴴ * (ι' * A * ιᴴ) ∧ ι' * ι'ᴴ * (ι' * A * ιᴴ) = ι' * A * ιᴴ := by
  constructor <;> simp only [Matrix.mul_assoc, iso_cancel hι, iso_cancel hι']

theorem kronOne_iso {ι : Matrix H K ℂ} (hι : ιᴴ * ι = 1) (Y : Type) [Fintype Y] [DecidableEq Y] :
    (ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hι, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.one_kronecker_one]

theorem kronOne_proj (ι : Matrix H K ℂ) (Y : Type) [Fintype Y] [DecidableEq Y] :
    (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * (ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ = (ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul]

theorem oneKron_iso {ι : Matrix H K ℂ} (hι : ιᴴ * ι = 1) (Y : Type) [Fintype Y] [DecidableEq Y] :
    ((1 : Matrix Y Y ℂ) ⊗ₖ ι)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ ι) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hι, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.one_kronecker_one]

theorem oneKron_proj (ι : Matrix H K ℂ) (Y : Type) [Fintype Y] [DecidableEq Y] :
    ((1 : Matrix Y Y ℂ) ⊗ₖ ι) * ((1 : Matrix Y Y ℂ) ⊗ₖ ι)ᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul]

theorem kronOne_herm (p : Matrix H H ℂ) (hp : pᴴ = p) (Y : Type) [Fintype Y] [DecidableEq Y] :
    (p ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ = p ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [Matrix.conjTranspose_kronecker, hp, Matrix.conjTranspose_one]

theorem kronOne_idem (p : Matrix H H ℂ) (hp : p * p = p) (Y : Type) [Fintype Y] [DecidableEq Y] :
    (p ⊗ₖ (1 : Matrix Y Y ℂ)) * (p ⊗ₖ (1 : Matrix Y Y ℂ)) = p ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [← Matrix.mul_kronecker_mul, hp, Matrix.one_mul]

/-- Composites of maps intertwining two operators intertwine them. -/
theorem intertwine_mul {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {a : Matrix X X ℂ} {b : Matrix Y Y ℂ}
    {e : Matrix Z Z ℂ} {F : Matrix Z Y ℂ} {G : Matrix Y X ℂ} (hF : e * F = F * b) (hG : b * G = G * a) :
    e * (F * G) = F * G * a := by
  rw [← Matrix.mul_assoc, hF, Matrix.mul_assoc, hG, Matrix.mul_assoc]

/-- Adjoint of a restriction: from `F p = p' F` and `p' F = X`, `p Fᴴ = Xᴴ` and `Fᴴ p' = p Fᴴ`. -/
theorem proj_adjoint {X Y : Type} [Fintype X] [Fintype Y] {p : Matrix X X ℂ} {p' : Matrix Y Y ℂ}
    (hp : pᴴ = p) (hp' : p'ᴴ = p') {F E : Matrix Y X ℂ} (hFc : F * p = p' * F) (hF : p' * F = E) :
    Fᴴ * p' = p * Fᴴ ∧ p * Fᴴ = Eᴴ := by
  have e1 : Fᴴ * p' = (p' * F)ᴴ := by rw [Matrix.conjTranspose_mul, hp']
  have e2 : p * Fᴴ = (F * p)ᴴ := by rw [Matrix.conjTranspose_mul, hp]
  refine ⟨by rw [e1, e2, hFc], by rw [e2, hFc, hF]⟩

end Proj

/-! ### The list algebra of the frame word: adjoints of its multiplications -/

section ListAlgebra

variable {τ : Type} [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily τ} (Cd : F.Coords)

section Laws

variable {H : Type} [Fintype H] [DecidableEq H] {m : Matrix H (H × H) ℂ} {η : Matrix H Unit ℂ} {P : Matrix H H ℂ}

theorem unit_mul_of_laws (laws : SpecialDaggerFrobeniusMatrix m η P) (t b : H) :
    ∑ c, η c () * m t (c, b) = P t b := by
  rw [← laws.leftUnit, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [insertLeftUnit, Matrix.submatrix_apply, id_eq, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem mul_unit_of_laws (laws : SpecialDaggerFrobeniusMatrix m η P) (t a : H) :
    ∑ c, η c () * m t (a, c) = P t a := by
  rw [← laws.rightUnit, Matrix.mul_apply, Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_eq_single a (fun u hu => Finset.sum_eq_zero fun v _ => by
    simp [insertRightUnit, Matrix.one_apply, hu])]
  simp only [insertRightUnit, Matrix.submatrix_apply, id_eq, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_true,
    one_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem star_proj_mul (hPh : Pᴴ = P) (hPm : P * m = m) (b : H) (p : H × H) :
    ∑ t, star (m t p) * P t b = star (m b p) := by
  have e := congrFun (congrFun hPm b) p
  rw [← e, Matrix.mul_apply, star_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [star_mul', mul_comm]
  congr 1
  have h := congrFun (congrFun hPh t) b
  rw [Matrix.conjTranspose_apply] at h
  rw [← h]

/-- **The adjoint of a left multiplication** in a special dagger Frobenius algebra with a self-adjoint support `P`,
`P m = m`: `L_x^* = L_{x^♯}`, `x^♯ = L_x^* η`. -/
theorem leftMulM_conjTranspose_of_laws (laws : SpecialDaggerFrobeniusMatrix m η P) (hPh : Pᴴ = P)
    (hPm : P * m = m) (x : H → ℂ) :
    (leftMulM m x)ᴴ = leftMulM m ((leftMulM m x)ᴴ *ᵥ fun h => η h ()) := by
  have hF := frobMatrix_entry m laws.frobenius
  have F2 : ∀ e i c b, ∑ q, star (m c (e, q)) * m i (q, b) = ∑ t, star (m t (e, i)) * m t (c, b) := by
    intro e i c b
    have k := congrArg star (hF c b e i)
    simp only [star_sum, star_mul', star_star] at k
    rw [← k]
    exact Finset.sum_congr rfl fun _ _ => by ring
  ext i b
  simp only [Matrix.conjTranspose_apply, leftMulM, Matrix.of_apply, Matrix.mulVec, dotProduct,
    star_sum, star_mul']
  calc ∑ a, star (m b (a, i)) * star (x a)
      = ∑ e, star (x e) * ∑ t, star (m t (e, i)) * ∑ c, η c () * m t (c, b) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [unit_mul_of_laws laws, star_proj_mul hPh hPm]
        ring
    _ = ∑ e, star (x e) * ∑ c, η c () * ∑ q, star (m c (e, q)) * m i (q, b) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        congr 1
        simp only [F2, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, m i (a, b) * ∑ c, (∑ e, star (m c (e, a)) * star (x e)) * η c () := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]; arg 2; ext c; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The adjoint of a right multiplication** in a special dagger Frobenius algebra with a self-adjoint support `P`,
`P m = m`: `R_z^* = R_{z^♯}`, `z^♯ = R_z^* η`. -/
theorem rightMulM_conjTranspose_of_laws (laws : SpecialDaggerFrobeniusMatrix m η P) (hPh : Pᴴ = P)
    (hPm : P * m = m) (z : H → ℂ) :
    (rightMulM m z)ᴴ = rightMulM m ((rightMulM m z)ᴴ *ᵥ fun h => η h ()) := by
  have hF := frobMatrix_entry m laws.frobenius
  ext i a
  simp only [Matrix.conjTranspose_apply, rightMulM, Matrix.of_apply, Matrix.mulVec, dotProduct,
    star_sum, star_mul']
  calc ∑ b, star (m a (i, b)) * star (z b)
      = ∑ e, star (z e) * ∑ t, star (m t (i, e)) * ∑ c, η c () * m t (a, c) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [mul_unit_of_laws laws, star_proj_mul hPh hPm]
        ring
    _ = ∑ e, star (z e) * ∑ c, η c () * ∑ b, m i (a, b) * star (m c (b, e)) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        congr 1
        simp only [← hF, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ b, m i (a, b) * ∑ c, (∑ e, star (m c (b, e)) * star (z e)) * η c () := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]; arg 2; ext c; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Laws

open CategoryTheory in
theorem frameSupport_herm :
    (FrobCodeFamily.mat (𝟙 (⟨Cd.frameWord⟩ : F.Diag)))ᴴ = FrobCodeFamily.mat (𝟙 (⟨Cd.frameWord⟩ : F.Diag)) :=
  F.wordProj_conjTranspose Cd.frameWord

open CategoryTheory in
theorem frameSupport_fullMul (i : Cd.frameCode.H) (j : Cd.frameCode.H × Cd.frameCode.H) :
    ∑ t, FrobCodeFamily.mat (𝟙 (⟨Cd.frameWord⟩ : F.Diag)) i t * Cd.fullMul t j = Cd.fullMul i j := by
  have e := congrFun (congrFun (F.wordProj_mul (FrobCodeFamily.mat_isDiagram (F.wordMul Cd.frameWord))) i)
    ((wordAppend (fun t => (F.code t).H) Cd.frameWord Cd.frameWord).symm j)
  rw [Matrix.mul_apply] at e
  exact e

/-- **The adjoint in the list algebra**, read through the left multiplication: `x^♯ = L_x^* 1`. -/
def frameStar (x : Cd.frameCode.H → ℂ) : Cd.frameCode.H → ℂ :=
  (leftMulM Cd.fullMul x)ᴴ *ᵥ fun h => Cd.fullUnit h ()

/-- **The adjoint in the list algebra**, read through the right multiplication: `z^♯ = R_z^* 1`. -/
def frameRightStar (z : Cd.frameCode.H → ℂ) : Cd.frameCode.H → ℂ :=
  (rightMulM Cd.fullMul z)ᴴ *ᵥ fun h => Cd.fullUnit h ()

/-- **The left multiplications of the list algebra are closed under adjoints**: `L_x^* = L_{x^♯}`. -/
theorem leftMulM_conjTranspose_frame (x : Cd.frameCode.H → ℂ) :
    (leftMulM Cd.fullMul x)ᴴ = leftMulM Cd.fullMul (frameStar Cd x) :=
  leftMulM_conjTranspose_of_laws Cd.fullMul_laws (frameSupport_herm Cd)
    (Matrix.ext fun i j => by rw [Matrix.mul_apply]; exact frameSupport_fullMul Cd i j) x

/-- **The right multiplications of the list algebra are closed under adjoints**: `R_z^* = R_{z^♯}`. -/
theorem rightMulM_conjTranspose_frame (z : Cd.frameCode.H → ℂ) :
    (rightMulM Cd.fullMul z)ᴴ = rightMulM Cd.fullMul (frameRightStar Cd z) :=
  rightMulM_conjTranspose_of_laws Cd.fullMul_laws (frameSupport_herm Cd)
    (Matrix.ext fun i j => by rw [Matrix.mul_apply]; exact frameSupport_fullMul Cd i j) z

/-- A map commuting with the left multiplications commutes with them after the adjoint. -/
theorem leftMulM_comm_conjTranspose {F' : Matrix Cd.frameCode.H Cd.frameCode.H ℂ}
    (h : ∀ x, leftMulM Cd.fullMul x * F' = F' * leftMulM Cd.fullMul x) (x : Cd.frameCode.H → ℂ) :
    leftMulM Cd.fullMul x * F'ᴴ = F'ᴴ * leftMulM Cd.fullMul x := by
  have e := congrArg Matrix.conjTranspose (h (frameStar Cd x))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← leftMulM_conjTranspose_frame,
    Matrix.conjTranspose_conjTranspose] at e
  exact e.symm

/-- A map commuting with the right multiplications commutes with them after the adjoint. -/
theorem rightMulM_comm_conjTranspose {F' : Matrix Cd.frameCode.H Cd.frameCode.H ℂ}
    (h : ∀ z, rightMulM Cd.fullMul z * F' = F' * rightMulM Cd.fullMul z) (z : Cd.frameCode.H → ℂ) :
    rightMulM Cd.fullMul z * F'ᴴ = F'ᴴ * rightMulM Cd.fullMul z := by
  have e := congrArg Matrix.conjTranspose (h (frameRightStar Cd z))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← rightMulM_conjTranspose_frame,
    Matrix.conjTranspose_conjTranspose] at e
  exact e.symm

/-- The cable of the unit carrier over a word is the coordinate exchange. -/
theorem unitC_cable : ∀ w : List τ,
    (FrobCodeFamily.Carrier.unitC F).cable w = coordinateCodeExchange (D := F.word w) (X := Unit)
  | [] => by
    refine passage_ext_blocks fun a b => ?_
    rw [FrobCodeFamily.Carrier.cable_nil, passageBlock_unitCarrierPassage, coordinateCodeExchange_block]
  | s :: w => by
    rw [FrobCodeFamily.Carrier.cable_cons, unitC_cable w, FrobCodeFamily.Carrier.unitC_pass]
    refine passage_ext_blocks fun a b => ?_
    rw [passageBlock_successiveCablePassage_literal, coordinateCodeExchange_block]

/-- **The right action through the passage of the frame word through the unit carrier** is the right
multiplication beside the empty wire. -/
theorem framePass_unitC_rightThrough (z : Cd.frameCode.H → ℂ) :
    (Cd.framePass (FrobCodeFamily.Carrier.unitC F))ᴴ * ((1 : Matrix Unit Unit ℂ) ⊗ₖ rightMulM Cd.fullMul z) *
        Cd.framePass (FrobCodeFamily.Carrier.unitC F) = rightMulM Cd.fullMul z ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  have e : Cd.framePass (FrobCodeFamily.Carrier.unitC F) =
      coordinateCodeExchange (D := Cd.frameCode.H) (X := Unit) := unitC_cable Cd.frameWord
  rw [e]
  ext ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  simp [coordinateCodeExchange, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- **The two forms of the right action agree**: a map commutes with the right multiplications exactly when, beside
the empty wire, it commutes with the right action through the passage of the frame word through the unit carrier. -/
theorem rightMulM_comm_iff_unitC {F' : Matrix Cd.frameCode.H Cd.frameCode.H ℂ} :
    (∀ z, rightMulM Cd.fullMul z * F' = F' * rightMulM Cd.fullMul z) ↔
      ∀ z, (Cd.framePass (FrobCodeFamily.Carrier.unitC F))ᴴ *
          ((1 : Matrix Unit Unit ℂ) ⊗ₖ rightMulM Cd.fullMul z) * Cd.framePass (FrobCodeFamily.Carrier.unitC F) *
          (F' ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
        (F' ⊗ₖ (1 : Matrix Unit Unit ℂ)) * ((Cd.framePass (FrobCodeFamily.Carrier.unitC F))ᴴ *
          ((1 : Matrix Unit Unit ℂ) ⊗ₖ rightMulM Cd.fullMul z) * Cd.framePass (FrobCodeFamily.Carrier.unitC F)) := by
  simp only [framePass_unitC_rightThrough, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  constructor
  · intro h z; rw [h z]
  · intro h z
    have e := congrArg (fun X : Matrix (Cd.frameCode.H × Unit) (Cd.frameCode.H × Unit) ℂ => X.submatrix
      (fun i => (i, ())) (fun i => (i, ()))) (h z)
    ext i j
    simpa [Matrix.kroneckerMap_apply] using congrFun (congrFun e i) j

end ListAlgebra

/-! ### At the family of Lemma 15.67(a) -/

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "FW" => frameWC M xfer roots conj keep positive d lxfer hpc hper Cs

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cr" => (bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges
  xfer roots C conj keep

local notation "Ls" => KindCharts.legString (shoreKindCharts M)

/-- **The frame word of the family as a wire**: its chart at the placement of the family. -/
def frameWC (Cs : (Fp).Coords) :
    WordChart (FramedCyclicPresentation.localPalette D period) Cs.frameCode.H where
  k := len ((Cr).wordAmb Cs.frameWord)
  side := shores ((Cr).wordAmb Cs.frameWord)
  current := currents ((Cr).wordAmb Cs.frameWord)
  chart := (Cr).wordChart Cs.frameWord
  iso := (Cr).wordChart_iso Cs.frameWord

/-- The identity of the frame word is realisable. -/
theorem frameWC_wire (Cs : (Fp).Coords) :
    (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).Realisable
      (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs) 1 :=
  (Cr).wordChart_wire ((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges_full
    xfer roots C conj keep) (local_emptyWire (xfer := xfer) (roots := roots) (charts := S.charts) C conj keep)
    Cs.frameWord

/-- A map of the full lists is realisable exactly when it is realisable at the frame word as a wire. -/
theorem fullListRealisable_iff_frameWC {Cs : (Fp).Coords} (F : Matrix Cs.frameCode.H Cs.frameCode.H ℂ) :
    FullListRealisable (Cr) Cs.frameWord F ↔ ∃ c : ℂ, c ≠ 0 ∧
      (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).Realisable
        (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs) (c • F) := Iff.rfl

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-! ### The realisable maps of `𝒩` -/

/-- **A realisable map of `𝒩`** (Lemma 13.28; Section 15, the head of Part D): `ι A ι^*` is the restriction
`p F` of a realisable map `F` of the full lists of the family that commutes with the two actions of the list algebra
(left and right multiplication by the full slotwise product) and with the range projection `p = ι ι^*`. -/
def NumberingRealisable (A : Matrix (Fin k) (Fin k) ℂ) : Prop :=
  ∃ F : Matrix Cs.frameCode.H Cs.frameCode.H ℂ, F * (R.ι * R.ιᴴ) = R.ι * R.ιᴴ * F ∧
    R.ι * R.ιᴴ * F = R.ι * A * R.ιᴴ ∧ FullListRealisable (Cr) Cs.frameWord F ∧
    (∀ x, leftMulM Cs.fullMul x * F = F * leftMulM Cs.fullMul x) ∧
    (∀ z, rightMulM Cs.fullMul z * F = F * rightMulM Cs.fullMul z)

/-- **A map realisable on the full lists and commuting there with the two actions is a realisable map of `𝒩`.** -/
theorem fullListRealisable_numberingRealisable {A : Matrix (Fin k) (Fin k) ℂ}
    (h : FullListRealisable (Cr) Cs.frameWord (R.ι * A * R.ιᴴ))
    (hl : ∀ x, leftMulM Cs.fullMul x * (R.ι * A * R.ιᴴ) = R.ι * A * R.ιᴴ * leftMulM Cs.fullMul x)
    (hr : ∀ z, rightMulM Cs.fullMul z * (R.ι * A * R.ιᴴ) = R.ι * A * R.ιᴴ * rightMulM Cs.fullMul z) :
    NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R A :=
  ⟨R.ι * A * R.ιᴴ, (isoProj_ext R.iso A).1, (isoProj_ext R.iso A).2, h, hl, hr⟩

/-- **The unit of `𝒩` is realisable**: `ι ι^* = p 1`. -/
theorem numberingRealisable_one : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R 1 := by
  refine ⟨1, by rw [Matrix.one_mul, Matrix.mul_one], by rw [Matrix.mul_one, Matrix.mul_one], ⟨1, one_ne_zero, ?_⟩,
    fun x => by rw [Matrix.one_mul, Matrix.mul_one], fun z => by rw [Matrix.one_mul, Matrix.mul_one]⟩
  rw [one_smul]
  exact frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs

/-- **Products of realisable maps of `𝒩` are realisable**: `(p F)(p G) = p (F G)`. -/
theorem numberingRealisable_mul {A B : Matrix (Fin k) (Fin k) ℂ}
    (hA : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R A)
    (hB : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R B) :
    NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (A * B) := by
  obtain ⟨F, hFc, hF, ⟨c, hc, hFr⟩, hFl, hFrt⟩ := hA
  obtain ⟨G, hGc, hG, ⟨c', hc', hGr⟩, hGl, hGrt⟩ := hB
  refine ⟨F * G, ?_, ?_, ⟨c * c', mul_ne_zero hc hc', ?_⟩, fun x => intertwine_mul (hFl x) (hGl x),
    fun z => intertwine_mul (hFrt z) (hGrt z)⟩
  · rw [Matrix.mul_assoc, hGc, ← Matrix.mul_assoc, hFc, Matrix.mul_assoc]
  · rw [← proj_mul_proj (isoProj_idem R.iso) hFc, hF, hG]
    calc R.ι * A * R.ιᴴ * (R.ι * B * R.ιᴴ) = R.ι * A * (R.ιᴴ * R.ι) * B * R.ιᴴ := by
          simp only [Matrix.mul_assoc]
      _ = R.ι * (A * B) * R.ιᴴ := by rw [R.iso, Matrix.mul_one, Matrix.mul_assoc R.ι A B]
  · have h := WordChart.Realisable.comp (A := FW) (B := FW) (C := FW) hGr hFr
    have e : (c • F) * (c' • G) = (c * c') • (F * G) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [e] at h
    exact h

/-- **Nonzero multiples of realisable maps of `𝒩` are realisable.** -/
theorem numberingRealisable_smul {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R A) {t : ℂ} (ht : t ≠ 0) :
    NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (t • A) := by
  obtain ⟨F, hFc, hF, ⟨c, hc, hFr⟩, hFl, hFrt⟩ := hA
  refine ⟨t • F, ?_, ?_, ⟨c * t⁻¹, mul_ne_zero hc (inv_ne_zero ht), ?_⟩, fun x => ?_, fun z => ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, hFc]
  · rw [Matrix.mul_smul, hF, Matrix.mul_smul, Matrix.smul_mul]
  · rw [smul_smul, mul_assoc, inv_mul_cancel₀ ht, mul_one]
    exact hFr
  · rw [Matrix.mul_smul, Matrix.smul_mul, hFl]
  · rw [Matrix.mul_smul, Matrix.smul_mul, hFrt]

/-- **Adjoints of realisable maps of `𝒩` are realisable.** -/
theorem numberingRealisable_adjoint {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R A) :
    NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R Aᴴ := by
  obtain ⟨F, hFc, hF, ⟨c, hc, hFr⟩, hFl, hFrt⟩ := hA
  have e := proj_adjoint (isoProj_herm R.ι) (isoProj_herm R.ι) hFc hF
  refine ⟨Fᴴ, e.1, ?_, ⟨star c, star_ne_zero.mpr hc, ?_⟩, leftMulM_comm_conjTranspose Cs hFl,
    rightMulM_comm_conjTranspose Cs hFrt⟩
  · rw [e.2]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  · have h := WordChart.Realisable.adjoint (A := FW) (B := FW) C conj keep hFr
    rw [Matrix.conjTranspose_smul] at h
    exact h

/-! ### The realisable maps of the lifts `𝒩 ⊗ Y` -/

section Lift

variable {Y Y' Y'' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Y''] [DecidableEq Y'']

/-- **The right action of the list algebra on the full lists beside a carrier**, through the passage of the frame
word: `c^* (1 ⊗ R_z) c`. -/
def listRightThrough (V : (Fp).Carrier Y) (z : Cs.frameCode.H → ℂ) :
    Matrix (Cs.frameCode.H × Y) (Cs.frameCode.H × Y) ℂ :=
  (Cs.framePass V)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM Cs.fullMul z) * Cs.framePass V

/-- **A realisable map of lifts** `𝒩 ⊗ Y → 𝒩 ⊗ Y'` beside wires `W`, `W'` that are carriers `V`, `V'` of the family
(Lemma 13.28; Section 15, the head of Part D): `(ι ⊗ 1) T (ι ⊗ 1)^*` is the restriction `(p ⊗ 1) F` of a
map `F`, realisable up to a nonzero multiple from the frame word beside `W` to the frame word beside `W'`, that
commutes with `p ⊗ 1` and with the two actions of the list algebra: the left multiplications `L_x ⊗ 1` and the right
action through the passages. -/
def LiftNumberingRealisable (V : (Fp).Carrier Y) (V' : (Fp).Carrier Y')
    (W : WordChart (FramedCyclicPresentation.localPalette D period) Y)
    (W' : WordChart (FramedCyclicPresentation.localPalette D period) Y') (T : Matrix (Fin k × Y') (Fin k × Y) ℂ) :
    Prop :=
  ∃ F : Matrix (Cs.frameCode.H × Y') (Cs.frameCode.H × Y) ℂ,
    F * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * F ∧
    ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * F =
      (R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ)) * T * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ ∧
    (∃ c : ℂ, c ≠ 0 ∧ ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor W).Realisable
      ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor W') (c • F)) ∧
    (∀ x, (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix Y' Y' ℂ)) * F = F * (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix Y Y ℂ))) ∧
    (∀ z, listRightThrough M xfer roots conj keep positive d lxfer hpc V' z * F = F * listRightThrough M xfer roots conj keep positive d lxfer hpc V z)

/-- **A map of lifts whose extension is realisable and commutes with the two actions is a realisable map of
lifts.** -/
theorem liftNumberingRealisable_of {V : (Fp).Carrier Y} {V' : (Fp).Carrier Y'}
    {W : WordChart (FramedCyclicPresentation.localPalette D period) Y}
    {W' : WordChart (FramedCyclicPresentation.localPalette D period) Y'} {T : Matrix (Fin k × Y') (Fin k × Y) ℂ}
    {c : ℂ} (hc : c ≠ 0)
    (h : ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor W).Realisable
      ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor W')
      (c • ((R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ)) * T * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ)))
    (hl : ∀ x, (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
        ((R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ)) * T * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) =
      (R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ)) * T * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hr : ∀ z, listRightThrough M xfer roots conj keep positive d lxfer hpc V' z * ((R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ)) * T * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) =
      (R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ)) * T * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * listRightThrough M xfer roots conj keep positive d lxfer hpc V z) :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R V V' W W' T := by
  have e := isoProj_ext₂ (kronOne_iso R.iso Y) (kronOne_iso R.iso Y') T
  rw [kronOne_proj, kronOne_proj] at e
  exact ⟨_, e.1, e.2, ⟨c, hc, h⟩, hl, hr⟩

/-- **The identity of a lift is realisable.** -/
theorem liftNumberingRealisable_one {V : (Fp).Carrier Y} {W : WordChart (FramedCyclicPresentation.localPalette D period) Y}
    (hW : W.Realisable W 1) : LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R V V W W 1 := by
  refine ⟨1, by rw [Matrix.one_mul, Matrix.mul_one], ?_, ⟨1, one_ne_zero, ?_⟩,
    fun x => by rw [Matrix.one_mul, Matrix.mul_one], fun z => by rw [Matrix.one_mul, Matrix.mul_one]⟩
  · rw [Matrix.mul_one, Matrix.mul_one, kronOne_proj]
  · rw [one_smul]
    have h := (frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs).tensor hW
    rw [Matrix.one_kronecker_one] at h
    exact h

/-- **Composites of realisable maps of lifts are realisable.** -/
theorem liftNumberingRealisable_mul {V : (Fp).Carrier Y} {V' : (Fp).Carrier Y'} {V'' : (Fp).Carrier Y''}
    {W : WordChart (FramedCyclicPresentation.localPalette D period) Y}
    {W' : WordChart (FramedCyclicPresentation.localPalette D period) Y'}
    {W'' : WordChart (FramedCyclicPresentation.localPalette D period) Y''}
    {A : Matrix (Fin k × Y'') (Fin k × Y') ℂ} {B : Matrix (Fin k × Y') (Fin k × Y) ℂ}
    (hA : LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R V' V'' W' W'' A)
    (hB : LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R V V' W W' B) :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R V V'' W W'' (A * B) := by
  obtain ⟨F, hFc, hF, ⟨c, hc, hFr⟩, hFl, hFrt⟩ := hA
  obtain ⟨G, hGc, hG, ⟨c', hc', hGr⟩, hGl, hGrt⟩ := hB
  refine ⟨F * G, ?_, ?_, ⟨c * c', mul_ne_zero hc hc', ?_⟩, fun x => intertwine_mul (hFl x) (hGl x),
    fun z => intertwine_mul (hFrt z) (hGrt z)⟩
  · rw [Matrix.mul_assoc, hGc, ← Matrix.mul_assoc, hFc, Matrix.mul_assoc]
  · rw [← proj_mul_proj (kronOne_idem _ (isoProj_idem R.iso) Y'') hFc, hF, hG]
    calc (R.ι ⊗ₖ (1 : Matrix Y'' Y'' ℂ)) * A * (R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ))ᴴ *
          ((R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ)) * B * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ)
        = (R.ι ⊗ₖ (1 : Matrix Y'' Y'' ℂ)) * A * ((R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ))ᴴ * (R.ι ⊗ₖ (1 : Matrix Y' Y' ℂ))) *
          B * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [kronOne_iso R.iso, Matrix.mul_one, Matrix.mul_assoc _ A B]
  · have h := WordChart.Realisable.comp hGr hFr
    have e : (c • F) * (c' • G) = (c * c') • (F * G) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [e] at h
    exact h

/-- **Nonzero multiples of realisable maps of lifts are realisable.** -/
theorem liftNumberingRealisable_smul {V : (Fp).Carrier Y} {V' : (Fp).Carrier Y'}
    {W : WordChart (FramedCyclicPresentation.localPalette D period) Y}
    {W' : WordChart (FramedCyclicPresentation.localPalette D period) Y'} {T : Matrix (Fin k × Y') (Fin k × Y) ℂ}
    (hT : LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R V V' W W' T) {t : ℂ} (ht : t ≠ 0) :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R V V' W W' (t • T) := by
  obtain ⟨F, hFc, hF, ⟨c, hc, hFr⟩, hFl, hFrt⟩ := hT
  refine ⟨t • F, ?_, ?_, ⟨c * t⁻¹, mul_ne_zero hc (inv_ne_zero ht), ?_⟩, fun x => ?_, fun z => ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, hFc]
  · rw [Matrix.mul_smul, hF, Matrix.mul_smul, Matrix.smul_mul]
  · rw [smul_smul, mul_assoc, inv_mul_cancel₀ ht, mul_one]
    exact hFr
  · rw [Matrix.mul_smul, Matrix.smul_mul, hFl]
  · rw [Matrix.mul_smul, Matrix.smul_mul, hFrt]

theorem listRightThrough_conjTranspose (V : (Fp).Carrier Y) (z : Cs.frameCode.H → ℂ) :
    (listRightThrough M xfer roots conj keep positive d lxfer hpc V z)ᴴ =
      listRightThrough M xfer roots conj keep positive d lxfer hpc V (frameRightStar Cs z) := by
  unfold listRightThrough
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, rightMulM_conjTranspose_frame, Matrix.mul_assoc]

theorem leftMulM_kronOne_conjTranspose (x : Cs.frameCode.H → ℂ) :
    (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ = leftMulM Cs.fullMul (frameStar Cs x) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, leftMulM_conjTranspose_frame]

/-- **Adjoints of realisable maps of lifts are realisable.** -/
theorem liftNumberingRealisable_adjoint {V : (Fp).Carrier Y} {V' : (Fp).Carrier Y'}
    {W : WordChart (FramedCyclicPresentation.localPalette D period) Y}
    {W' : WordChart (FramedCyclicPresentation.localPalette D period) Y'} {T : Matrix (Fin k × Y') (Fin k × Y) ℂ}
    (hT : LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R V V' W W' T) :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R V' V W' W Tᴴ := by
  obtain ⟨F, hFc, hF, ⟨c, hc, hFr⟩, hFl, hFrt⟩ := hT
  have e := proj_adjoint (kronOne_herm _ (isoProj_herm R.ι) Y) (kronOne_herm _ (isoProj_herm R.ι) Y') hFc hF
  refine ⟨Fᴴ, e.1, ?_, ⟨star c, star_ne_zero.mpr hc, ?_⟩, fun x => ?_, fun z => ?_⟩
  · rw [e.2]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  · have h := WordChart.Realisable.adjoint C conj keep hFr
    rw [Matrix.conjTranspose_smul] at h
    exact h
  · have h := congrArg Matrix.conjTranspose (hFl (frameStar Cs x))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← leftMulM_kronOne_conjTranspose,
      ← leftMulM_kronOne_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
    exact h.symm
  · have h := congrArg Matrix.conjTranspose (hFrt (frameRightStar Cs z))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← listRightThrough_conjTranspose,
      ← listRightThrough_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
    exact h.symm

end Lift

/-! ### The realisable maps of `𝒩 ⊗ Vᵛ V` and `Vᵛ V ⊗ 𝒩` -/

/-- **The doubled wire `Vᵛ V` as a carrier of the family.** -/
abbrev doubledWireCarrier : (Fp).Carrier (strType q [false, true]) :=
  jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) [false, true]

/-- **A realisable map of `𝒩 ⊗ Vᵛ V`** (Lemma 13.28): `(ι ⊗ 1) T (ι ⊗ 1)^*` is the restriction `(p ⊗ 1) F`
of a map `F`, realisable up to a nonzero multiple at the frame word of the family with the doubled wire appended, that
commutes with `p ⊗ 1` and with the two actions of the list algebra (the right one through the passage of the frame
word through the doubled wire). -/
def DoubledNumberingRealisable
    (T : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ) : Prop :=
  LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
    (doubledWireCarrier M xfer roots conj keep positive d lxfer hpc)
    (doubledWireCarrier M xfer roots conj keep positive d lxfer hpc) (Ls [false, true]) (Ls [false, true]) T

/-- **The left action of the list algebra on `Vᵛ V ⊗ (full lists)`**, through the passage of the frame word through
the doubled wire: `c (L_x ⊗ 1) c^*`. -/
def listLeftThroughL (x : Cs.frameCode.H → ℂ) :
    Matrix (strType q [false, true] × Cs.frameCode.H) (strType q [false, true] × Cs.frameCode.H) ℂ :=
  Cs.framePass (doubledWireCarrier M xfer roots conj keep positive d lxfer hpc) *
    (leftMulM Cs.fullMul x ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
    (Cs.framePass (doubledWireCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ

/-- **A realisable map of `Vᵛ V ⊗ 𝒩`**: the mirror of `DoubledNumberingRealisable`, with `1 ⊗ p`, the right action
`1 ⊗ R_z` and the left action through the passage. -/
def DoubledNumberingRealisableL
    (T : Matrix (strType q [false, true] × Fin k) (strType q [false, true] × Fin k) ℂ) : Prop :=
  ∃ F : Matrix (strType q [false, true] × Cs.frameCode.H) (strType q [false, true] × Cs.frameCode.H) ℂ,
    F * ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ (R.ι * R.ιᴴ)) =
      ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * F ∧
    ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * F =
      ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ R.ι) * T *
        ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ R.ι)ᴴ ∧
    (∃ c : ℂ, c ≠ 0 ∧ ((Ls [false, true]).tensor (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs)).Realisable
      ((Ls [false, true]).tensor (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs)) (c • F)) ∧
    (∀ x, listLeftThroughL M xfer roots conj keep positive d lxfer hpc x * F =
      F * listLeftThroughL M xfer roots conj keep positive d lxfer hpc x) ∧
    (∀ z, ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ rightMulM Cs.fullMul z) * F =
      F * ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ rightMulM Cs.fullMul z))

/-- **A map of `Vᵛ V ⊗ 𝒩` whose extension is realisable and commutes with the two actions is realisable.** -/
theorem doubledNumberingRealisableL_of
    {T : Matrix (strType q [false, true] × Fin k) (strType q [false, true] × Fin k) ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : ((Ls [false, true]).tensor (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs)).Realisable
      ((Ls [false, true]).tensor (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs))
      (c • (((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ R.ι) * T *
        ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ R.ι)ᴴ)))
    (hl : ∀ x, listLeftThroughL M xfer roots conj keep positive d lxfer hpc x *
        (((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ R.ι) * T *
          ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ R.ι)ᴴ) =
      ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ R.ι) * T *
          ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ R.ι)ᴴ *
        listLeftThroughL M xfer roots conj keep positive d lxfer hpc x)
    (hr : ∀ z, ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ rightMulM Cs.fullMul z) *
        (((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ R.ι) * T *
          ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ R.ι)ᴴ) =
      ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ R.ι) * T *
          ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ R.ι)ᴴ *
        ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ rightMulM Cs.fullMul z)) :
    DoubledNumberingRealisableL M xfer roots conj keep positive d lxfer hpc hper R T := by
  have e := isoProj_ext₂ (oneKron_iso R.iso (strType q [false, true])) (oneKron_iso R.iso (strType q [false, true])) T
  rw [oneKron_proj] at e
  exact ⟨_, e.1, e.2, ⟨c, hc, h⟩, hl, hr⟩

end SymPlGH.Paper.Section15Steps
