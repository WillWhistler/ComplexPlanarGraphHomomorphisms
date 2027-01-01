module

public import SymPlGH.Paper.Section15GradeZeroCoproduct
public import SymPlGH.Paper.Section15GradeZeroSwapProjection

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii), the induction step: the Gram `1/s` of the doubled second letter

For a string `X = l l L` of three or more letters of one side, let `H = 1 ⊗ μ^* ⊗ 1` apply the coproduct to the second
letter of `X`, and let `Q = P_{l l} ⊗ P_{l L}` be the product of the part of grade zero of the first two of the letters
so obtained and the part of grade zero of the remaining ones. On the part of grade zero of `X` the map `Q H` has the
Gram `1/s`:

  `P_X H^* Q H P_X = s⁻¹ P_X`.

With the numbering adjoined at a component the proof runs on the numbered parts. The part of the first letter passes
`H`, the coproduct passes the numbering wire carried across the first letter, and the parts of the two copies of the
second letter fuse with the Gram `1/s` (`inner_gram`); the outer sum over the number of the first letter then sorts
the products of the numbered parts (`outer_parts`).

* `dupWire`, `dupMat_eq`: the coproduct of the first letter of a wire, `μ^* ⊗ 1`.
* `coproductSecond`: the coproduct of the second letter of `l l L`.
* `carry_coproductSecond`, `liftTail_coproductSecond`, `cutPk_coproductSecond`: the map passes the parts carried across
  the first letter, the parts of the first letter and the projection of the component.
* `liftB_numPartsOn_one`: the numbered parts of one letter beside a string.
* `numbered_product_parts`: `p ⊗ (P_A ⊗ P_B)` in numbered parts.
* `coproduct_gram_numbered`, `coproduct_gram_side`: the Gram `1/s`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.TwoSorted MarkedRectangularOperator
  SymPlGH.Paper.StepsFamilyNumbering
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Wire

variable {K Z D Tl Tl' : Type} [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z] [Fintype D] [DecidableEq D]
  [Fintype Tl] [DecidableEq Tl] [Fintype Tl'] [DecidableEq Tl']

/-- **The coproduct of the first letter of a wire** beside a tail, `μ^* ⊗ 1`, from the letter to two copies. -/
def dupWire (D Tl : Type) [DecidableEq D] [DecidableEq Tl] : Matrix (D × (D × Tl)) (D × Tl) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2.1 = q.1 ∧ p.2.2 = q.2 then 1 else 0

/-- A map of the tail beside the numbering wire and a letter passes a map of the numbered letter beside the tail. -/
theorem one_one_kron_liftTail (σ : Matrix Tl' Tl ℂ) (M : Matrix (K × Z) (K × Z) ℂ) :
    ((1 : Matrix K K ℂ) ⊗ₖ ((1 : Matrix Z Z ℂ) ⊗ₖ σ)) * (liftTail M : Matrix (K × (Z × Tl)) (K × (Z × Tl)) ℂ) =
      (liftTail M : Matrix (K × (Z × Tl')) (K × (Z × Tl')) ℂ) * ((1 : Matrix K K ℂ) ⊗ₖ ((1 : Matrix Z Z ℂ) ⊗ₖ σ)) := by
  unfold liftTail
  rw [one_one_kron, liftY_eq, liftY_eq, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]

/-- A map of the tail beside the numbering wire passes a projection of the numbering wire. -/
theorem one_kron_comm_kron_one (σ : Matrix Tl' Tl ℂ) (W : Matrix K K ℂ) :
    ((1 : Matrix K K ℂ) ⊗ₖ σ) * (W ⊗ₖ (1 : Matrix Tl Tl ℂ)) = (W ⊗ₖ (1 : Matrix Tl' Tl' ℂ)) * ((1 : Matrix K K ℂ) ⊗ₖ σ) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]

end Wire

section Outer

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  (c : FineCut d) (b : Bool)

theorem dupMat_eq (Tl : Type) [Fintype Tl] [DecidableEq Tl] :
    dupMat c b Tl = (1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ dupWire (fineWire d b) Tl := by
  ext ⟨k, z, y, u⟩ ⟨k', w, u'⟩
  simp only [dupMat, dupWire, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply]
  by_cases hk : k = k' <;> simp [hk]

variable (d) in
/-- **The coproduct of the second letter** of `l l L`, `1 ⊗ μ^* ⊗ 1`, for the letter `l` of the side `b`. -/
def coproductSecond (b : Bool) (L : List FineLetter) :
    Matrix (fineWire d b × (fineWire d b × (fineWire d b × stringWire d L))) (fineWire d b × (fineWire d b × stringWire d L)) ℂ :=
  (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ dupWire (fineWire d b) (stringWire d L)

/-- The coproduct of the second letter passes a map carried across the first letter, as the coproduct of the first
letter of the tail. -/
theorem carry_coproductSecond (L : List FineLetter)
    (A : Matrix (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L)))
      (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L))) ℂ) :
    ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ coproductSecond d b L)ᴴ * carryAcross (letterPn c b false) A *
        ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ coproductSecond d b L) =
      carryAcross (letterPn c b false) ((dupMat c b (stringWire d L))ᴴ * A * dupMat c b (stringWire d L)) := by
  have e1 : ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ coproductSecond d b L)ᴴ =
      (1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ
        (dupWire (fineWire d b) (stringWire d L))ᴴ) := by
    rw [coproductSecond, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_one]
  have e2 : (1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ coproductSecond d b L =
      ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ
        (dupWire (fineWire d b) (stringWire d L))ᴴ))ᴴ := by
    rw [← e1, Matrix.conjTranspose_conjTranspose]
  rw [e1, e2, carryAcross_conj, dupMat_eq, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]

/-- The coproduct of the second letter passes the numbered parts of the first letter. -/
theorem liftTail_coproductSecond (L : List FineLetter) (M : Matrix (Fin c.k × fineWire d b) (Fin c.k × fineWire d b) ℂ) :
    ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ coproductSecond d b L)ᴴ *
        (liftTail M : Matrix (Fin c.k × (fineWire d b × (fineWire d b × (fineWire d b × stringWire d L))))
          (Fin c.k × (fineWire d b × (fineWire d b × (fineWire d b × stringWire d L)))) ℂ) =
      (liftTail M : Matrix (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L)))
          (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L))) ℂ) *
        ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ coproductSecond d b L)ᴴ := by
  rw [coproductSecond, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_one, one_one_kron_liftTail]

/-- The coproduct of the second letter passes the projection of the component. -/
theorem cutPk_coproductSecond (L : List FineLetter) :
    ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ coproductSecond d b L)ᴴ *
        ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b × (fineWire d b × (fineWire d b × stringWire d L)))
          (fineWire d b × (fineWire d b × (fineWire d b × stringWire d L))) ℂ)) =
      ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b × (fineWire d b × stringWire d L))
          (fineWire d b × (fineWire d b × stringWire d L)) ℂ)) *
        ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ coproductSecond d b L)ᴴ := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  exact one_kron_comm_kron_one _ _

theorem liftTail_cutP₁_kron (Tl : Type) [Fintype Tl] [DecidableEq Tl] :
    (liftTail (cutP₁ c b) : Matrix (Fin c.k × (fineWire d b × Tl)) (Fin c.k × (fineWire d b × Tl)) ℂ) =
      (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b × Tl) (fineWire d b × Tl) ℂ) := by
  rw [cutP₁, liftTail_kron, Matrix.one_kronecker_one]

/-- **The numbered parts of one letter beside a string** are the parts of the letter. -/
theorem liftB_numPartsOn_one (B : List FineLetter) (g : CutNum c b) :
    liftB c [(b, false)] B (numPartsOn c b [(b, false)] g) = liftCA c (b, false) [] B (letterTheta c b false g) := by
  rw [liftB_numPartsOn_cons_side]
  have e : ∀ α : CutNum c b, numPartsOn c b [] α = if α = 0 then 1 else 0 := fun α => rfl
  simp only [e, liftB_nil_ind, Bool.false_eq_true, ↓reduceIte]
  have hu := letterPn_unitary c b false
  have e2 : ∀ h : CutNum c b, carryCA c (b, false) [] B
      (if g - h = 0 then (1 : Matrix (Fin c.k × stringWire d ([] ++ B)) (Fin c.k × stringWire d ([] ++ B)) ℂ) else 0) =
      if h = g then 1 else 0 := fun h => by
    by_cases hh : h = g
    · rw [if_pos (by rw [hh, sub_self]), if_pos hh]; exact carryAcross_one hu.1
    · rw [if_neg (fun h0 => hh (sub_eq_zero.mp h0).symm), if_neg hh]; exact carryAcross_zero
  simp only [e2, ite_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [Finset.sum_ite_eq']
  simp

/-- **The product of the parts of grade zero of two strings, numbered**: on the component,
`p ⊗ (P_A ⊗ P_B) = E (X(0) Y(0))` for the parts `X` of `A` beside `B` and the parts `Y` of `B` carried across `A`. -/
theorem numbered_product_parts (A B : List FineLetter) :
    (c.V * c.Vᴴ) ⊗ₖ (sideZeroProj d b A ⊗ₖ sideZeroProj d b B).submatrix
        (stringAppendEquiv d A B) (stringAppendEquiv d A B) =
      cutPk c (A ++ B) * (liftB c A B (numPartsOn c b A 0) * carryA c A (numPartsOn c b B 0)) := by
  have hNA := numPartsOn_cutParts c b A
  have liftE : ∀ M, cutPk c (A ++ B) * liftB c A B M = liftB c A B (cutPk c A * M) := fun M => by
    rw [liftB_mul, liftB_cutPk]
  have carryE : ∀ M, cutPk c (A ++ B) * carryA c A M = carryA c A (cutPk c B * M) := fun M => by
    rw [carryA_mul, carryA_cutPk]
  have hX : cutPk c (A ++ B) * liftB c A B (numPartsOn c b A 0) =
      liftB c A B (numPartsOn c b A 0) * cutPk c (A ++ B) := by
    rw [liftE, ← liftB_cutPk, ← liftB_mul, hNA.comm]
  rw [kron_submatrix_split, ← cutP_idem c, Matrix.mul_kronecker_mul, ← liftB_kron, ← carryA_kron,
    ← cutPk_numPartsOn_zero c b A, ← cutPk_numPartsOn_zero c b B, ← liftE, ← carryE]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (liftB c A B (numPartsOn c b A 0)) (cutPk c (A ++ B)), ← hX,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, cutPk_idem, Matrix.mul_assoc]

variable (L : List FineLetter)

/-- The numbered parts of `l l L`, in the coordinates of three factors. -/
abbrev numPartsX (γ : CutNum c b) :
    Matrix (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L)))
      (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L))) ℂ :=
  numPartsOn c b ((b, false) :: (b, false) :: L) γ

theorem numPartsX_eq (γ : CutNum c b) :
    numPartsX c b L γ = ∑ h, carryAcross (letterPn c b false) (numPartsCons c b L (γ - h)) *
      liftTail (letterTheta c b false h) :=
  numPartsOn_cons_side c b false ((b, false) :: L) γ

/-- The middle factor of the inner Gram: the parts of the second letter beside the parts of the tail carried across
it, read through the coproduct. -/
abbrev innerMid (γ : CutNum c b) :
    Matrix (Fin c.k × (fineWire d b × stringWire d L)) (Fin c.k × (fineWire d b × stringWire d L)) ℂ :=
  (dupMat c b (stringWire d L))ᴴ * ((liftTail (letterTheta c b false γ) :
    Matrix (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L)))
      (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L))) ℂ) *
    carryP c b L (numPartsOn c b ((b, false) :: L) 0)) * dupMat c b (stringWire d L)

/-- The parts of the first two letters of `l l l L` beside the rest, at the total grade zero. -/
abbrev firstPairParts :
    Matrix (Fin c.k × (fineWire d b × (fineWire d b × (fineWire d b × stringWire d L))))
      (Fin c.k × (fineWire d b × (fineWire d b × (fineWire d b × stringWire d L)))) ℂ :=
  ∑ h, carryAcross (letterPn c b false) (liftTail (letterTheta c b false (0 - h)) :
    Matrix (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L)))
      (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L))) ℂ) * liftTail (letterTheta c b false h)

theorem liftB_pair_eq :
    (liftB c [(b, false), (b, false)] ((b, false) :: L) (numPartsOn c b [(b, false), (b, false)] 0) :
      Matrix (Fin c.k × (fineWire d b × (fineWire d b × (fineWire d b × stringWire d L))))
        (Fin c.k × (fineWire d b × (fineWire d b × (fineWire d b × stringWire d L)))) ℂ) = firstPairParts c b L := by
  have e := liftB_numPartsOn_cons_side c b false [(b, false)] ((b, false) :: L) 0
  simp only [Bool.false_eq_true, ↓reduceIte, liftB_numPartsOn_one] at e
  exact e

theorem gblocks_innerMid (γ : CutNum c b) : GBlocks c (innerMid c b L γ) := by
  refine GBlocks.dup_sandwich c b (GBlocks.mul ?_ ?_)
  · exact GBlocks.liftT (l := (b, false)) (fun z z' => letterBlock_letterTheta b false γ z z')
  · exact GBlocks.carry (b, false) (numPartsOn_gblocks b ((b, false) :: L) 0)

theorem innerMid_comm (γ : CutNum c b) :
    (liftTail (cutP₁ c b) : Matrix (Fin c.k × (fineWire d b × stringWire d L))
        (Fin c.k × (fineWire d b × stringWire d L)) ℂ) * innerMid c b L γ =
      innerMid c b L γ * liftTail (cutP₁ c b) := by
  have hu := letterPn_unitary c b false
  set E3 : Matrix (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L)))
      (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L))) ℂ := liftTail (cutP₁ c b) with hE3
  have hCE : carryAcross (letterPn c b false) (cutPk c ((b, false) :: L)) = E3 := by
    rw [cutPk, carryAcross_kron, (letterShiftAt_all c b false).passV]; rfl
  have cA : CutParts E3 (fun g => carryAcross (letterPn c b false) (numPartsOn c b ((b, false) :: L) g)) :=
    CutParts.carry hu.2 (numPartsOn_cutParts c b ((b, false) :: L)) hCE
  have h1 : E3 * liftTail (letterTheta c b false γ) = liftTail (letterTheta c b false γ) * E3 := by
    rw [hE3, liftTail_mul, liftTail_mul, (cutParts_letterTheta c b false).comm]
  have h2 : E3 * carryP c b L (numPartsOn c b ((b, false) :: L) 0) =
      carryP c b L (numPartsOn c b ((b, false) :: L) 0) * E3 := cA.comm 0
  have hY : E3 * (liftTail (letterTheta c b false γ) * carryP c b L (numPartsOn c b ((b, false) :: L) 0)) =
      (liftTail (letterTheta c b false γ) * carryP c b L (numPartsOn c b ((b, false) :: L) 0)) * E3 := by
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, Matrix.mul_assoc]
  unfold innerMid
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← dupMat_adj_cut, Matrix.mul_assoc (dupMat c b (stringWire d L))ᴴ E3, hY,
    Matrix.mul_assoc, Matrix.mul_assoc, dupMat_cut]
  simp only [Matrix.mul_assoc]

/-- **The Gram of the doubled second letter, numbered** (on the component): with `E` the projection of the component,
`N` the numbered part of total grade zero of `l l L`, `H` the coproduct of the second letter and `X Y` the numbered
product of the parts of grade zero of `l l` and of `l L` on `l l l L`,
`E N (H^* (E X Y) H) N = s⁻¹ E N`. -/
theorem coproduct_gram_core :
    (liftTail (cutP₁ c b) : Matrix (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L)))
        (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L))) ℂ) *
      (numPartsX c b L 0 * (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ coproductSecond d b L)ᴴ *
        ((liftTail (cutP₁ c b) : Matrix (Fin c.k × (fineWire d b × (fineWire d b × (fineWire d b × stringWire d L))))
            (Fin c.k × (fineWire d b × (fineWire d b × (fineWire d b × stringWire d L)))) ℂ) *
          (firstPairParts c b L * carryAcross (letterPn c b false) (carryP c b L (numPartsOn c b ((b, false) :: L) 0)))) *
        ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ coproductSecond d b L)) * numPartsX c b L 0) =
      ((fineCount d b : ℂ))⁻¹ • ((liftTail (cutP₁ c b) : Matrix (Fin c.k × (fineWire d b × (fineWire d b ×
        stringWire d L))) (Fin c.k × (fineWire d b × (fineWire d b × stringWire d L))) ℂ) * numPartsX c b L 0) := by
  set Tl := stringWire d L
  set Pn := letterPn c b false
  have hu := letterPn_unitary c b false
  set HK : Matrix (Fin c.k × (fineWire d b × (fineWire d b × (fineWire d b × Tl))))
      (Fin c.k × (fineWire d b × (fineWire d b × Tl))) ℂ :=
    (1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ coproductSecond d b L with hHK
  set E2 : Matrix (Fin c.k × (fineWire d b × Tl)) (Fin c.k × (fineWire d b × Tl)) ℂ := liftTail (cutP₁ c b) with hE2
  set E3 : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Tl))) (Fin c.k × (fineWire d b × (fineWire d b × Tl))) ℂ :=
    liftTail (cutP₁ c b) with hE3
  set E4 : Matrix (Fin c.k × (fineWire d b × (fineWire d b × (fineWire d b × Tl))))
      (Fin c.k × (fineWire d b × (fineWire d b × (fineWire d b × Tl)))) ℂ := liftTail (cutP₁ c b) with hE4
  set Θ3 : CutNum c b → Matrix (Fin c.k × (fineWire d b × (fineWire d b × Tl)))
      (Fin c.k × (fineWire d b × (fineWire d b × Tl))) ℂ := fun h => liftTail (letterTheta c b false h) with hΘ3
  set U : CutNum c b → Matrix (Fin c.k × (fineWire d b × (fineWire d b × Tl)))
      (Fin c.k × (fineWire d b × (fineWire d b × Tl))) ℂ :=
    fun g => carryAcross Pn (numPartsCons c b L (0 - g)) with hU
  set V : CutNum c b → Matrix (Fin c.k × (fineWire d b × (fineWire d b × Tl)))
      (Fin c.k × (fineWire d b × (fineWire d b × Tl))) ℂ :=
    fun a => carryAcross Pn (innerMid c b L (0 - a)) with hV
  have hE3e : E3 * E3 = E3 := by rw [hE3, liftTail_mul, cutP₁_idem]
  have hCE2 : carryAcross Pn E2 = E3 := by
    rw [hE2, hE3, cutP₁, liftTail_kron, carryAcross_kron, (letterShiftAt_all c b false).passV,
      Matrix.one_kronecker_one]
  have hCE : carryAcross Pn (cutPk c ((b, false) :: L)) = E3 := by
    rw [cutPk, carryAcross_kron, (letterShiftAt_all c b false).passV]; rfl
  have cA : CutParts E3 (fun g => carryAcross Pn (numPartsOn c b ((b, false) :: L) g)) :=
    CutParts.carry hu.2 (numPartsOn_cutParts c b ((b, false) :: L)) hCE
  have cΘ : CutParts E3 Θ3 := CutParts.liftTail' (cutParts_letterTheta c b false)
  have hUc : ∀ g, E3 * U g = U g * E3 := fun g => cA.comm (0 - g)
  have hVc : ∀ a, E3 * V a = V a * E3 := fun a => by
    simp only [hV]
    rw [← hCE2, ← carryAcross_mul hu.2, ← carryAcross_mul hu.2, innerMid_comm]
  have cUΘ : ∀ g h, E3 * (U g * Θ3 h) = E3 * (Θ3 h * U g) := fun g h =>
    carry_numPartsOn_comm c b false ((b, false) :: L) (0 - g) h
  have cVΘ : ∀ a h, E3 * (V a * Θ3 h) = E3 * (Θ3 h * V a) := fun a h =>
    RightBlocksOn.carry_comm ((gblocks_innerMid c b L (0 - a)).rightBlocksOn (b, false) h)
  -- the inner Gram, carried across the first letter
  have inner : ∀ g, E3 * (U g * V g * U g) = (((fineCount d b : ℂ))⁻¹ • (1 : Matrix _ _ ℂ)) * (E3 * U g) := by
    intro g
    have h := congrArg (carryAcross Pn) (inner_gram c b L (0 - g))
    rw [carryAcross_smul, carryAcross_mul hu.2, carryAcross_mul hu.2, carryAcross_mul hu.2, carryAcross_mul hu.2] at h
    rw [Matrix.smul_mul, Matrix.one_mul]
    simp only [hU, hV]
    rw [← hCE2]
    simpa only [Matrix.mul_assoc] using h
  -- the expansion of the numbered parts of `l l L`
  have hNX : numPartsX c b L 0 = ∑ g, U g * Θ3 g := numPartsX_eq c b L 0
  -- the middle factor
  have hGA : ∀ h : CutNum c b, GBlocks c (liftTail (letterTheta c b false (0 - h)) :
      Matrix (Fin c.k × (fineWire d b × (fineWire d b × Tl))) (Fin c.k × (fineWire d b × (fineWire d b × Tl))) ℂ) :=
    fun h => GBlocks.liftT (l := (b, false)) (fun z z' => letterBlock_letterTheta b false (0 - h) z z')
  have hmid : HKᴴ * (E4 * (firstPairParts c b L * carryAcross Pn (carryP c b L (numPartsOn c b ((b, false) :: L) 0)))) *
      HK = ∑ h, E3 * (Θ3 h * V h) := by
    unfold firstPairParts
    rw [Finset.sum_mul, Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    have c1 : E4 * (carryAcross Pn (liftTail (letterTheta c b false (0 - h))) * liftTail (letterTheta c b false h)) =
        E4 * (liftTail (letterTheta c b false h) * carryAcross Pn (liftTail (letterTheta c b false (0 - h)))) :=
      RightBlocksOn.carry_comm ((hGA h).rightBlocksOn (b, false) h)
    have e1 : E4 * (carryAcross Pn (liftTail (letterTheta c b false (0 - h))) * liftTail (letterTheta c b false h) *
        carryAcross Pn (carryP c b L (numPartsOn c b ((b, false) :: L) 0))) =
        E4 * (liftTail (letterTheta c b false h) * carryAcross Pn (liftTail (letterTheta c b false (0 - h)) *
          carryP c b L (numPartsOn c b ((b, false) :: L) 0))) := by
      rw [← Matrix.mul_assoc, c1, carryAcross_mul hu.2]
      simp only [Matrix.mul_assoc]
      rfl
    rw [e1]
    have hHE : HKᴴ * E4 = E3 * HKᴴ := by
      rw [hE4, hE3, liftTail_cutP₁_kron, liftTail_cutP₁_kron]
      exact cutPk_coproductSecond c b L
    rw [← Matrix.mul_assoc, hHE, Matrix.mul_assoc E3, ← Matrix.mul_assoc HKᴴ, liftTail_coproductSecond]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc HKᴴ, carry_coproductSecond]
  -- the middle factor, sorted under the projection
  have hsort : E3 * (numPartsX c b L 0 * (∑ h, E3 * (Θ3 h * V h)) * numPartsX c b L 0) =
      E3 * ((∑ g, U g * Θ3 g) * (∑ a, V a * Θ3 a) * (∑ g, U g * Θ3 g)) := by
    have hNE : E3 * numPartsX c b L 0 = numPartsX c b L 0 * E3 := by
      rw [hNX, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Matrix.mul_assoc, hUc, Matrix.mul_assoc, cΘ.comm, Matrix.mul_assoc]
    have hM : E3 * (∑ h, E3 * (Θ3 h * V h)) = E3 * ∑ a, V a * Θ3 a := by
      rw [Matrix.mul_sum, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Matrix.mul_assoc, hE3e, (cVΘ h h).symm]
    calc E3 * (numPartsX c b L 0 * (∑ h, E3 * (Θ3 h * V h)) * numPartsX c b L 0)
        = numPartsX c b L 0 * (E3 * (∑ h, E3 * (Θ3 h * V h))) * numPartsX c b L 0 := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hNE, Matrix.mul_assoc (numPartsX c b L 0) E3]
      _ = numPartsX c b L 0 * (E3 * ∑ a, V a * Θ3 a) * numPartsX c b L 0 := by rw [hM]
      _ = _ := by
          rw [← Matrix.mul_assoc (numPartsX c b L 0) E3, ← hNE, hNX]
          simp only [Matrix.mul_assoc]
  have hout := outer_parts E3 hE3e U V Θ3 hUc hVc cΘ.comm cΘ.orth cUΘ cVΘ
    (((fineCount d b : ℂ))⁻¹ • (1 : Matrix _ _ ℂ)) inner
  rw [hmid, hsort, hout, Matrix.smul_mul, Matrix.one_mul, hNX]

/-- The part of grade zero of the side of `l l L`, in the coordinates of three factors. -/
abbrev sideProjX : Matrix (fineWire d b × (fineWire d b × stringWire d L)) (fineWire d b × (fineWire d b × stringWire d L)) ℂ :=
  sideZeroProj d b ((b, false) :: (b, false) :: L)

/-- The product `P_{l l} ⊗ P_{l L}` on `l l l L`, in the coordinates of four factors. -/
abbrev pairTailProj : Matrix (fineWire d b × (fineWire d b × (fineWire d b × stringWire d L)))
    (fineWire d b × (fineWire d b × (fineWire d b × stringWire d L))) ℂ :=
  (sideZeroProj d b [(b, false), (b, false)] ⊗ₖ sideZeroProj d b ((b, false) :: L)).submatrix
    (stringAppendEquiv d [(b, false), (b, false)] ((b, false) :: L))
    (stringAppendEquiv d [(b, false), (b, false)] ((b, false) :: L))

/-- **Lemma 15.44(iii), the Gram of the induction step**: for a string `X = l l L` of letters `l` of one side, the
coproduct `H` of the second letter followed by the projection `Q = P_{l l} ⊗ P_{l L}` has the Gram `1/s` on the part of
grade zero of the side: `P_X H^* Q H P_X = s⁻¹ P_X`. -/
theorem coproduct_gram_side :
    sideProjX (d := d) b L * ((coproductSecond d b L)ᴴ * pairTailProj (d := d) b L * coproductSecond d b L) *
      sideProjX (d := d) b L = ((fineCount d b : ℂ))⁻¹ • sideProjX (d := d) b L := by
  obtain ⟨c⟩ := FineCut.nonempty d
  set Tl := stringWire d L
  set P3 := sideProjX (d := d) b L with hP3
  set Q4 := pairTailProj (d := d) b L with hQ4
  set H := coproductSecond d b L
  set E3 : Matrix (Fin c.k × (fineWire d b × (fineWire d b × Tl))) (Fin c.k × (fineWire d b × (fineWire d b × Tl))) ℂ :=
    (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b × (fineWire d b × Tl)) (fineWire d b × (fineWire d b × Tl)) ℂ) with hE3
  have core := coproduct_gram_core c b L
  rw [liftTail_cutP₁_kron, liftTail_cutP₁_kron] at core
  have hP : (c.V * c.Vᴴ) ⊗ₖ P3 = E3 * numPartsX c b L 0 := (cutPk_numPartsOn_zero c b _).symm
  have h4 : (c.V * c.Vᴴ) ⊗ₖ Q4 = (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b × (fineWire d b × (fineWire d b × Tl)))
      (fineWire d b × (fineWire d b × (fineWire d b × Tl))) ℂ) *
      (firstPairParts c b L * carryAcross (letterPn c b false) (carryP c b L (numPartsOn c b ((b, false) :: L) 0))) := by
    rw [← liftB_pair_eq]
    exact numbered_product_parts c b [(b, false), (b, false)] ((b, false) :: L)
  have hM : (c.V * c.Vᴴ) ⊗ₖ (Hᴴ * Q4 * H) =
      ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ H)ᴴ * ((c.V * c.Vᴴ) ⊗ₖ Q4) * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ H) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hNE : E3 * numPartsX c b L 0 = numPartsX c b L 0 * E3 := (numPartsOn_cutParts c b ((b, false) :: (b, false) :: L)).comm 0
  have hME : (c.V * c.Vᴴ) ⊗ₖ (Hᴴ * Q4 * H) * E3 = (c.V * c.Vᴴ) ⊗ₖ (Hᴴ * Q4 * H) := by
    rw [hE3, ← Matrix.mul_kronecker_mul, cutP_idem, Matrix.mul_one]
  refine kron_cutP_cancel d c ?_
  have lhs : (c.V * c.Vᴴ) ⊗ₖ (P3 * (Hᴴ * Q4 * H) * P3) =
      ((c.V * c.Vᴴ) ⊗ₖ P3) * ((c.V * c.Vᴴ) ⊗ₖ (Hᴴ * Q4 * H)) * ((c.V * c.Vᴴ) ⊗ₖ P3) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, cutP_idem, cutP_idem]
  rw [lhs, Matrix.kronecker_smul, hP]
  calc E3 * numPartsX c b L 0 * ((c.V * c.Vᴴ) ⊗ₖ (Hᴴ * Q4 * H)) * (E3 * numPartsX c b L 0)
      = E3 * (numPartsX c b L 0 * ((c.V * c.Vᴴ) ⊗ₖ (Hᴴ * Q4 * H)) * numPartsX c b L 0) := by
        rw [Matrix.mul_assoc (E3 * numPartsX c b L 0), ← Matrix.mul_assoc _ E3, hME]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hM, h4, core]

end Outer

end SymPlGH.Paper.Section15Steps
