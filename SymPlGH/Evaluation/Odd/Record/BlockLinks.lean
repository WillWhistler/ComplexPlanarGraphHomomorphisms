module

public import SymPlGH.Evaluation.Odd.Record.SelectedTransport
public import SymPlGH.Evaluation.Odd.Record.MoritaRelTensor
public import SymPlGH.Evaluation.Odd.Record.RootColumn

/-!
# The blocks joined by the unselected carriers

Section 14 (for reachability the component of the exterior pair uses unselected carriers, and the relation of a
carrier joins its nonzero blocks; a nonzero summand of the block expansion uses only nonzero blocks along its path),
with the Morita lines of Lemma 13.23.

For a record datum with Morita lines `M` (blocks of the reference with central projections `z_b`):

* `MoritaLines.letterLinks x b c`: the letter `x` joins its left block `b` to its right block `c` when one of its
  readers has a line between them, `∃ i, 0 < mult x i b c`;
* `MoritaLines.blockPart P b c = (L_(z_b) ⊗ I) ∘ (right action of z_c)` on `F(Y)` through a passage `P`: the part of
  `F(Y)` between the left block `b` and the right block `c`;
* `MoritaLines.letterLinks_of_blockPart`: a nonzero part of a letter is joined by the letter (the readers sum to the
  identity and their lines span their ranges);
* `MoritaLines.exists_mid_of_blockPart_cable`: a nonzero part of a word `Y W` (the passage the cable of the two)
  passes through a middle block `d` with nonzero parts of `Y` between `b, d` and of `W` between `d, c`;
* `MoritaLines.eq_of_blockPart_trivial`: on the empty word the two blocks agree;
* `MoritaLines.readingBlock`, `MoritaLines.readRoot_ne_zero_blockUnit`: the record of a closed right-linear map is
  read at the right column of the reading's block: if the map vanishes on that column, its root reading vanishes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

private theorem firstOn_zero_aux {Y W : Type} [Fintype Y] [DecidableEq Y] [DecidableEq W] :
    firstOn (0 : Matrix (R.Reg × Y) (R.Reg × Y) L.K) W = 0 := by
  ext ⟨i, y, w⟩ ⟨b, z, x⟩
  simp [firstOn]

private theorem passOn_zero_aux {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (P : RefPassage R.Reg Y L.K) : passOn P (0 : Matrix (R.Reg × W) (R.Reg × W) L.K) = 0 := by
  have h : onSecond Y (0 : Matrix (R.Reg × W) (R.Reg × W) L.K) = 0 := by
    ext ⟨y, p⟩ ⟨y', q⟩
    simp [onSecond]
  rw [passOn, h, Matrix.mul_zero, Matrix.zero_mul]

private theorem passOn_sum_aux {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (P : RefPassage R.Reg Y L.K) {ι : Type} (s : Finset ι) (S : ι → Matrix (R.Reg × W) (R.Reg × W) L.K) :
    passOn P (∑ d ∈ s, S d) = ∑ d ∈ s, passOn P (S d) := by
  have h : onSecond Y (∑ d ∈ s, S d) = ∑ d ∈ s, onSecond Y (S d) := by
    ext ⟨y, p⟩ ⟨y', q⟩
    simp only [onSecond, Matrix.of_apply, Matrix.sum_apply]
    split_ifs <;> simp
  rw [passOn, h, Matrix.mul_sum, Matrix.sum_mul]
  rfl

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- **A letter joins two blocks** (Section 14: the relation of a carrier joins its nonzero blocks): one of its
readers has a line from the left block `b` to the right block `c`. -/
def letterLinks (x : Fin R.letters) (b c : Fin M.blocks) : Prop := ∃ i, 0 < M.mult x i b c

/-- **The part of `F(Y)` between the left block `b` and the right block `c`**, through the passage `P`:
`(L_(z_b) ⊗ I) ∘ (z_c acting on the right)`. -/
def blockPart {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K) (b c : Fin M.blocks) :
    Matrix (R.Reg × Y) (R.Reg × Y) L.K :=
  (leftMulR (R.regAlgebra laws) (M.blockUnit b) ⊗ₖ (1 : Matrix Y Y L.K)) *
    passRightAct (R.regAlgebra laws) P (M.blockUnit c)

/-- The central projections act on the left as on the right. -/
theorem leftMulR_blockUnit (c : Fin M.blocks) :
    leftMulR (R.regAlgebra laws) (M.blockUnit c) = rightMulR (R.regAlgebra laws) (M.blockUnit c) := by
  rw [R.leftMulR_eq laws, R.rightMulR_eq laws]
  exact M.blockUnit_central c

/-- The central projections sum to the identity. -/
theorem sum_leftMulR_blockUnit : ∑ c, leftMulR (R.regAlgebra laws) (M.blockUnit c) = 1 := by
  rw [← R.leftMulR_finsum laws, M.sum_blockUnit, R.leftMulR_eq laws, RecordDatum.leftMul_unit laws]

/-- The central projections are idempotent. -/
theorem leftMulR_blockUnit_mul_self (c : Fin M.blocks) :
    leftMulR (R.regAlgebra laws) (M.blockUnit c) * leftMulR (R.regAlgebra laws) (M.blockUnit c) =
      leftMulR (R.regAlgebra laws) (M.blockUnit c) := by
  rw [← R.leftMulR_prod laws, M.blockUnit_mul, ite_eq_left rfl]

/-- **A central projection on the second factor passes the first letter** as its right action there. -/
theorem passOn_blockUnit {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (P : RefPassage R.Reg Y L.K) (d : Fin M.blocks) :
    passOn P (leftMulR (R.regAlgebra laws) (M.blockUnit d) ⊗ₖ (1 : Matrix W W L.K)) =
      firstOn (passRightAct (R.regAlgebra laws) P (M.blockUnit d)) W := by
  ext ⟨i, y, w'⟩ ⟨b, z, w⟩
  have hσ : ∀ s t, (leftMulR (R.regAlgebra laws) (M.blockUnit d) ⊗ₖ (1 : Matrix W W L.K)) (s, w') (t, w) =
      rightMulR (R.regAlgebra laws) (if w' = w then M.blockUnit d else 0) s t := by
    intro s t
    rw [Matrix.kroneckerMap_apply, M.leftMulR_blockUnit, Matrix.one_apply]
    by_cases h : w' = w
    · simp [h]
    · simp [h, rightMulR]
  rw [R.passOn_apply P i y w' b z w _ hσ]
  simp only [firstOn, Matrix.of_apply]
  by_cases h : w' = w
  · simp [h]
  · have h0 : passRightAct (R.regAlgebra laws) P (0 : R.Reg → L.K) = 0 := by
      unfold passRightAct
      have : rightMulR (R.regAlgebra laws) (0 : R.Reg → L.K) = 0 := by
        ext; simp [rightMulR]
      rw [this, Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]
    simp [h, h0]

/-- **The part of a word `Y W` through a middle block**: the sum over the middle block `d` of the part of `Y` between
`b, d` beside the passed part of `W` between `d, c`. -/
theorem blockPart_cable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (P : RefPassage R.Reg Y L.K) (P' : RefPassage R.Reg W L.K) (b c : Fin M.blocks) :
    M.blockPart (P.cable P') b c = ∑ d, firstOn (M.blockPart P b d) W * passOn P (M.blockPart P' d c) := by
  have hsplit : passRightAct (R.regAlgebra laws) P' (M.blockUnit c) =
      ∑ d, M.blockPart P' d c := by
    unfold blockPart
    rw [← Finset.sum_mul, ← sum_kronecker', M.sum_leftMulR_blockUnit, Matrix.one_kronecker_one,
      Matrix.one_mul]
  have hterm : ∀ d, passOn P (M.blockPart P' d c) =
      firstOn (passRightAct (R.regAlgebra laws) P (M.blockUnit d)) W * passOn P (M.blockPart P' d c) := by
    intro d
    have hid : M.blockPart P' d c =
        (leftMulR (R.regAlgebra laws) (M.blockUnit d) ⊗ₖ (1 : Matrix W W L.K)) * M.blockPart P' d c := by
      unfold blockPart
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, M.leftMulR_blockUnit_mul_self, Matrix.one_mul]
    conv_lhs => rw [hid]
    rw [← passOn_mul, M.passOn_blockUnit]
  have hL : M.blockPart (P.cable P') b c =
      (leftMulR (R.regAlgebra laws) (M.blockUnit b) ⊗ₖ (1 : Matrix (Y × W) (Y × W) L.K)) *
        passOn P (passRightAct (R.regAlgebra laws) P' (M.blockUnit c)) := by
    unfold blockPart
    rw [rightAct_cable_eq]
    rfl
  rw [hL, hsplit, passOn_sum_aux, Matrix.mul_sum, RecordDatum.kron_one_eq_firstOn]
  refine Finset.sum_congr rfl fun d _ => ?_
  conv_lhs => rw [hterm d, ← Matrix.mul_assoc, firstOn_mul]
  rfl

/-- **A nonzero part of a word passes through a middle block** with nonzero parts of both factors. -/
theorem exists_mid_of_blockPart_cable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (P : RefPassage R.Reg Y L.K) (P' : RefPassage R.Reg W L.K) (b c : Fin M.blocks)
    (h : M.blockPart (P.cable P') b c ≠ 0) : ∃ d, M.blockPart P b d ≠ 0 ∧ M.blockPart P' d c ≠ 0 := by
  by_contra hno
  apply h
  rw [M.blockPart_cable]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hd : M.blockPart P b d = 0
  · rw [hd, firstOn_zero_aux, Matrix.zero_mul]
  · have h2 : M.blockPart P' d c = 0 := by
      by_contra h2
      exact hno ⟨d, hd, h2⟩
    rw [h2, passOn_zero_aux, Matrix.mul_zero]

/-- **On the empty word the two blocks agree**: `z_b z_c = 0` for `b ≠ c`. -/
theorem eq_of_blockPart_trivial (b c : Fin M.blocks) (h : M.blockPart (RefPassage.trivial R.Reg L.K) b c ≠ 0) :
    b = c := by
  by_contra hbc
  apply h
  have hR : passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (M.blockUnit c) =
      leftMulR (R.regAlgebra laws) (M.blockUnit c) ⊗ₖ (1 : Matrix Unit Unit L.K) := by
    ext ⟨s, u⟩ ⟨t, u'⟩
    rw [R.passRightAct_trivial laws, Matrix.kroneckerMap_apply, M.leftMulR_blockUnit, R.rightMulR_eq laws]
    cases u; cases u'
    simp
  unfold blockPart
  rw [hR, ← Matrix.mul_kronecker_mul, ← R.leftMulR_prod laws, M.blockUnit_mul, ite_eq_right hbc]
  have h0 : leftMulR (R.regAlgebra laws) (0 : R.Reg → L.K) = 0 := by
    ext; simp [leftMulR]
  rw [h0, Matrix.zero_kronecker]

/-! ## The parts of a letter from its lines -/

/-- The right action of a central projection on a line of a letter: the line, at its right block, or zero. -/
theorem passRightAct_blockUnit_line (x : Fin R.letters) (i : Fin (R.readerCount x)) (b c : Fin M.blocks)
    (μ : Fin (M.mult x i b c)) (j : Fin (M.size b)) (k : Fin (M.size c)) (c' : Fin M.blocks) :
    passRightAct (R.regAlgebra laws) (R.refPassage laws x) (M.blockUnit c') *ᵥ M.line x i b c μ j k =
      if c' = c then M.line x i b c μ j k else 0 := by
  unfold blockUnit
  rw [R.passRightAct_finsum laws, Matrix.sum_mulVec]
  by_cases hc : c' = c
  · subst hc
    rw [Finset.sum_eq_single k]
    · rw [M.line_rightAct_same, ite_eq_left rfl]
    · intro k'' _ hk
      exact M.line_rightAct_ne_row x i b c' μ j k hk k''
    · simp
  · rw [ite_eq_right hc]
    exact Finset.sum_eq_zero fun k'' _ => M.line_rightAct_ne x i b c μ j k hc k'' k''

/-- Left multiplication by a central projection on a line of a letter: the line, at its left block, or zero. -/
theorem leftMulR_blockUnit_line (x : Fin R.letters) (i : Fin (R.readerCount x)) (b c : Fin M.blocks)
    (μ : Fin (M.mult x i b c)) (j : Fin (M.size b)) (k : Fin (M.size c)) (b' : Fin M.blocks) :
    (leftMulR (R.regAlgebra laws) (M.blockUnit b') ⊗ₖ (1 : Matrix (Fin (R.letterDim x)) (Fin (R.letterDim x)) L.K)) *ᵥ
        M.line x i b c μ j k = if b' = b then M.line x i b c μ j k else 0 := by
  unfold blockUnit
  rw [R.leftMulR_finsum laws, sum_kronecker', Matrix.sum_mulVec]
  by_cases hb : b' = b
  · subst hb
    rw [ite_eq_left rfl, Finset.sum_eq_single j]
    · rw [← MoritaRel.actLeft_eq laws, M.line_left]
      simp
    · intro j'' _ hj
      rw [← MoritaRel.actLeft_eq laws, M.line_left]
      simp [hj]
    · simp
  · rw [ite_eq_right hb]
    refine Finset.sum_eq_zero fun j'' _ => ?_
    rw [← MoritaRel.actLeft_eq laws, M.line_left]
    simp [hb]

/-- **A nonzero part of a letter is joined by the letter** (Section 14): the readers of the letter sum to the
identity and the lines of each reader span its range, so a part with no line of any reader is zero. -/
theorem letterLinks_of_blockPart (x : Fin R.letters) (b c : Fin M.blocks)
    (h : M.blockPart (R.refPassage laws x) b c ≠ 0) : M.letterLinks x b c := by
  by_contra hno
  apply h
  have hzero : ∀ i, M.mult x i b c = 0 := by
    intro i
    by_contra hi
    exact hno ⟨i, Nat.pos_of_ne_zero hi⟩
  refine mat_ext_mulVec fun v => ?_
  rw [Matrix.zero_mulVec]
  have hv : v = ∑ i, R.reader x i *ᵥ v := by
    rw [← Matrix.sum_mulVec, laws.reader_sum, Matrix.one_mulVec]
  rw [hv, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [M.reader_expand x i v]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun μ _ =>
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  unfold blockPart
  rw [← Matrix.mulVec_mulVec, M.passRightAct_blockUnit_line]
  by_cases hc : c = c'
  · subst hc
    rw [ite_eq_left rfl, M.leftMulR_blockUnit_line]
    by_cases hb : b = b'
    · subst hb
      exact absurd μ.isLt (by have := hzero i; omega)
    · rw [ite_eq_right hb, smul_zero]
  · rw [ite_eq_right hc, Matrix.mulVec_zero, smul_zero]

/-! ## The reading block -/

/-- **The reading's block** (Lemma 14.34): the block whose central projection the reading reads as `1`. -/
def readingBlock : Fin M.blocks := Classical.choose M.exists_readingBlock

/-- The reading of the unit of the reading block is `1`. -/
theorem readOf_readingBlock : R.readOf (M.blockUnit M.readingBlock) = 1 :=
  (Classical.choose_spec M.exists_readingBlock).1

/-- The reading of the unit of any other block is `0`. -/
theorem readOf_blockUnit_ne (c : Fin M.blocks) (hc : c ≠ M.readingBlock) : R.readOf (M.blockUnit c) = 0 :=
  (Classical.choose_spec M.exists_readingBlock).2 c hc

/-- **The root reading of a closed right-linear map is that of its right column at the reading's block**
(Lemma 14.34): with `γ = X(1)`, the root reading is `ζ(E(γ) h)` (`readRoot_leftExtend`, `rootWeight_sum`), and the
column `X z_(c₀)` has `γ z_(c₀)`, whose reading is `ζ(z_(c₀)) ζ(E(γ) h) = ζ(E(γ) h)`. -/
theorem readRoot_blockUnit
    (X : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K)
    (hX : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K) X) :
    Expr.readRoot R.comul R.root R.reading (leftExtend (R.regAlgebra laws)
        (X * passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (M.blockUnit M.readingBlock))) =
      Expr.readRoot R.comul R.root R.reading (leftExtend (R.regAlgebra laws) X) := by
  set z := M.blockUnit M.readingBlock with hz
  have hzc : R.IsCentral z := M.blockUnit_central _
  have hX' : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K)
      (X * passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z) := by
    intro z'
    have hc : R.prod z z' = R.prod z' z := RecordDatum.IsCentral.prod_comm R hzc z'
    calc X * passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z *
          passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z'
          = X * passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (R.prod z' z) := by
            rw [Matrix.mul_assoc, R.passRightAct_prod laws]
      _ = X * passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z' *
            passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z := by
            rw [← hc, R.passRightAct_prod laws, Matrix.mul_assoc]
      _ = passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z' *
            (X * passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z) := by
            rw [hX z', Matrix.mul_assoc]
  rw [R.readRoot_leftExtend laws _ hX', R.readRoot_leftExtend laws _ hX]
  -- the values at the unit: `X' 1 = X(1) z`
  set γ : R.Reg → L.K := fun s => (X *ᵥ R.unitVec) (s, ()) with hγ
  have hγ' : (fun s => ((X * passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z) *ᵥ R.unitVec) (s, ())) =
      R.prod γ z := by
    funext s
    rw [hX z, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique]
    rw [R.prod_eq_rightMul_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [R.passRightAct_trivial laws, R.rightMulR_eq laws]
    simp only [hγ, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique]
  have e1 : ∑ s, ((X * passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z) *ᵥ R.unitVec) (s, ()) *
      R.rootWeight s = ∑ s, R.prod γ z s * R.rootWeight s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← congrFun hγ' s]
  rw [e1, R.rootWeight_sum laws, R.rootWeight_sum laws]
  rw [← RecordDatum.IsCentral.prod_comm R hzc γ, R.centralExpect_prod_central laws hzc, R.prod_assoc laws]
  unfold RecordDatum.readOf
  rw [laws.reading_mul _ _ hzc (R.isCentral_prod laws (R.centralExpect_central laws γ) laws.root_central)]
  have h1 : ∑ i, R.reading i * z i = 1 := M.readOf_readingBlock
  rw [h1, one_mul]

/-- **A closed right-linear map with a nonzero root reading is nonzero on the right column of the reading's block.** -/
theorem blockUnit_ne_zero_of_readRoot
    (X : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K)
    (hX : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K) X)
    (h : Expr.readRoot R.comul R.root R.reading (leftExtend (R.regAlgebra laws) X) ≠ 0) :
    X * passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (M.blockUnit M.readingBlock) ≠ 0 := by
  intro h0
  apply h
  rw [← M.readRoot_blockUnit X hX, h0]
  have : leftExtend (R.regAlgebra laws)
      (0 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K) = 0 := by
    ext p q
    simp [leftExtend]
  rw [this, map_zero]

end MoritaLines

end SymPlGH.Evaluation.Odd.Record
