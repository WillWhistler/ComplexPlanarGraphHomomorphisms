module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeDoubling
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestKeep
public import SymPlGH.Evaluation.Odd.Record.CupStates
public import SymPlGH.Evaluation.Odd.Record.SelectedTransport
public import SymPlGH.Evaluation.Odd.Record.RightLinVectors
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftKernelTest
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeFull
public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# The probe rows of one summand and the doubled test at the column

Section 14 (the test `M_λ = t_λ* S_λ t_λ`, positive exactly for parallel rows of one summand),
Lemma 14.37 (`x x^*` is the reading of a native test at a bounded boundary: the matrix units
of the selected line moved to the input through the twisted node).

At a node `e` of top label `τ`, read at the twist `h`, an output selected word `sv` of lines and an output column `c` of
left block `b'`, write `Y = S_sv t (α_h ⊗ 1)` for the node after the readers of `sv`, so that the doubled test is
`D_h = Y* Y`.

* `MultLines.selNode_mul_inUnits`: **the node after the readers sends the basis vector `b_q` moved by the units
  `(b', j₁, j₂; c, k₁, k₂)` to the coordinate `(q, j₂, k₁)` of the probe row times the line vector at `(j₁, k₂)`**
  (the core of `prowAt_doubled_on`, as a lemma).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace MultLines

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The node after the readers on the moved basis vectors** (Lemma 14.37): at an output column `c` whose left block
is `b'`, the node after the readers of the output selected word sends the basis vector `b_q` moved by the units
`(b', j₁, j₂; c, k₁, k₂)` to the coordinate of the probe row at `(q, (b', j₂), (c, k₁))` times the line vector at
`(j₁, k₂)`. -/
theorem selNode_mul_inUnits {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v)
    (hv : ∀ s ∈ sv, M.isLine s.1) (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b') (q : M.BasisIdx u)
    (j₁ j₂ : Fin (M.size b')) (k₁ k₂ : Fin (M.size c)) :
    (R.selAt laws v (R.posOf sv) * (R.unitOf laws e ℓ *
        (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)))) *ᵥ
        (M.inUnits u (R.topLabel e ℓ) h b' j₁ j₂ c k₁ k₂ *ᵥ M.basisVec hsize q) =
      M.prowAt u (ML.prow e ℓ h sv ev c) (q, ⟨b', j₂⟩, ⟨c, k₁⟩) •
        M.basisVec hsize ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, j₁, k₂⟩ := by
  have hx : M.prowAt u (ML.prow e ℓ h sv ev c) (q, ⟨b', j₂⟩, ⟨c, k₁⟩) =
      ML.basisCoef ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, j₂, k₁⟩
        ((R.unitOf laws e ℓ * (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) *ᵥ
          M.basisVec hsize q) := by
    unfold MoritaLines.prowAt
    rw [ML.prow_mk]
    simp only [↓reduceIte]
    rw [dite_eq_left hb]
    rfl
  rw [hx, Matrix.mulVec_mulVec, Matrix.mul_assoc, M.twisted_mul_inUnits e ℓ h b' j₁ j₂ c k₁ k₂, ← Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ML.selAt_units sv ev hv b' c hb j₁ j₂ k₁ k₂]

end MultLines

namespace MoritaLines

variable {laws : R.Laws} (M : MoritaLines R laws)

/-- **The slot action of the twist passes the units moved to the input** (Lemma 14.37, the twist of the disk): the units
moved through the top label `g` and the twist `h` become, after the slot action of `h`, the units moved through `g` at
the twist `1`. -/
theorem slotAction_mul_inUnits (u : List (Fin R.letters)) (g h : R.Perms) (b' : Fin M.blocks)
    (j₁ j₂ : Fin (M.size b')) (c : Fin M.blocks) (k₁ k₂ : Fin (M.size c)) :
    (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        M.inUnits u g h b' j₁ j₂ c k₁ k₂ =
      M.inUnits u g 1 b' j₁ j₂ c k₁ k₂ *
        (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) := by
  unfold inUnits
  rw [← Matrix.mul_assoc, R.slotAction_leftMul_kron laws, Matrix.mul_assoc,
    slot_passRightAct (R.slotNatural_wordPassage laws u) h, ← Matrix.mul_assoc, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← laws.slotAction_mul, ← laws.slotAction_mul]
  simp only [_root_.mul_inv_rev, mul_one, inv_one, mul_inv_cancel_left, mul_inv_cancel, laws.slotAction_one,
    Matrix.one_mulVec]

/-- **A bimodule map read at the diagonal units of a column** (Lemma 14.37: the matching matrix indices are summed):
a map
commuting with the right action and with the left multiplication by self-adjoint elements, after the units moved
through `g` at the twist `1` at the diagonal indices `(j, j; k, k)`, is the left unit and the right units around the
map at the first matrix unit `e_(c,0,0)` of the column: `W e = L_x r_(e_(c,0,k)) (W r_(e_(c,0,0))) r_(e_(c,k,0))`. -/
theorem mul_inUnits_diag {u : List (Fin R.letters)}
    (W : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K)
    (hR : ∀ z, W * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z * W)
    (hL : ∀ x, R.star x = x → W * (leftMulR (R.regAlgebra laws) x ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) * W)
    (g : R.Perms) (b' : Fin M.blocks) (j : Fin (M.size b')) (c : Fin M.blocks) (k : Fin (M.size c)) :
    W * M.inUnits u g 1 b' j j c k k =
      (leftMulR (R.regAlgebra laws) (R.slotAction (g * 1)⁻¹ *ᵥ M.unit b' j j) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c ⟨0, M.size_pos c⟩ k) *
          (W * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)) *
            passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c k ⟨0, M.size_pos c⟩) := by
  have hs : R.star (R.slotAction (g * 1)⁻¹ *ᵥ M.unit b' j j) = R.slotAction (g * 1)⁻¹ *ᵥ M.unit b' j j := by
    rw [← R.slotAction_star laws, M.unit_star]
  have hu : M.unit c k k =
      R.prod (R.prod (M.unit c k ⟨0, M.size_pos c⟩) (M.corner c)) (M.unit c ⟨0, M.size_pos c⟩ k) := by
    rw [M.prod_unit_same, ite_eq_left rfl, M.prod_unit_same, ite_eq_left rfl]
  have hr : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c k k) =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c ⟨0, M.size_pos c⟩ k) *
        passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) *
          passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c k ⟨0, M.size_pos c⟩) := by
    rw [hu, ← RightLinVec.passRightAct_mul laws, ← RightLinVec.passRightAct_mul laws, Matrix.mul_assoc]
  unfold inUnits
  rw [inv_one, laws.slotAction_one, Matrix.one_mulVec, hr, ← Matrix.mul_assoc, hL _ hs]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc W (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
    (M.unit c ⟨0, M.size_pos c⟩ k)), hR, Matrix.mul_assoc]

end MoritaLines

namespace RecordDatum

variable (laws : R.Laws)

/-- **The node after the readers is right-linear** (Lemma 13.19): the readers and the twisted node
commute with the right
action. -/
theorem selNode_rightLin {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (sv : SelWord R) (z : R.Reg → L.K) :
    (R.selAt laws v (R.posOf sv) * R.unitOf laws e ℓ) *
        passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) z *
        (R.selAt laws v (R.posOf sv) * R.unitOf laws e ℓ) := by
  rw [Matrix.mul_assoc, R.term_rightLin laws e ℓ z, ← Matrix.mul_assoc, R.selAt_rightLin laws v (R.posOf sv) z,
    Matrix.mul_assoc]

/-- **The doubled test at the twist `1` commutes with the right action** of the input word (Lemma 12.7: `M_λ = t* S t`
is right-linear): the adjoint of a right-linear map between unitary passages is right-linear. -/
theorem doubledTest_one_rightLin {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (sv : SelWord R) (z : R.Reg → L.K) :
    R.doubledTest laws e ℓ 1 sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z * R.doubledTest laws e ℓ 1 sv := by
  have h1 : R.slotAction 1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) = 1 := by
    rw [laws.slotAction_one, Matrix.one_kronecker_one]
  unfold doubledTest
  rw [h1, Matrix.mul_one]
  set Y := R.selAt laws v (R.posOf sv) * R.unitOf laws e ℓ with hY
  have hYr : Y * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) z * Y := R.selNode_rightLin laws e ℓ sv z
  have hadj : R.adj Y * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) z =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) z * R.adj Y := by
    have e1 : Y * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (R.rstar laws z) =
        passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) (R.rstar laws z) * Y :=
      R.selNode_rightLin laws e ℓ sv (R.rstar laws z)
    have e2 := congrArg R.adj e1
    have e3 : R.adj (Y * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (R.rstar laws z)) =
        R.adj (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (R.rstar laws z)) * R.adj Y :=
      R.adj_mul _ _
    have e4 : R.adj (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) (R.rstar laws z) * Y) =
        R.adj Y * R.adj (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) (R.rstar laws z)) :=
      R.adj_mul _ _
    rw [e3, e4, R.adj_passRightAct laws _ (R.unitary_word laws u),
      R.adj_passRightAct laws _ (R.unitary_word laws v), R.rstar_rstar laws] at e2
    exact e2.symm
  rw [Matrix.mul_assoc, hYr, ← Matrix.mul_assoc, hadj, Matrix.mul_assoc]

/-- **The doubled test at the twist `1` commutes with the left multiplication by a self-adjoint
element** (Lemma 12.7: the
node is twisted by its top label on the left, its adjoint by the inverse, and `N† N` by `1`). -/
theorem doubledTest_one_leftComm {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (sv : SelWord R) {x : R.Reg → L.K} (hx : R.star x = x) :
    R.doubledTest laws e ℓ 1 sv *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        R.doubledTest laws e ℓ 1 sv := by
  have h1 : R.slotAction 1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) = 1 := by
    rw [laws.slotAction_one, Matrix.one_kronecker_one]
  unfold doubledTest
  rw [h1, Matrix.mul_one]
  set Y := R.selAt laws v (R.posOf sv) * R.unitOf laws e ℓ with hY
  set y := R.slotAction (R.topLabel e ℓ) *ᵥ x with hy
  have hys : R.star y = y := by rw [hy, ← R.slotAction_star laws, hx]
  have hYl : Y * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
      (leftMulR (R.regAlgebra laws) y ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) * Y := by
    rw [hY, Matrix.mul_assoc, R.term_twistedLeft laws e ℓ x, ← Matrix.mul_assoc, ← R.selAt_leftLinear laws v
      (R.posOf sv) y, Matrix.mul_assoc]
  have hadj : R.adj Y * (leftMulR (R.regAlgebra laws) y ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) =
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        R.adj Y := by
    have e2 := congrArg R.adj hYl
    have e3 : R.adj (Y * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) =
        R.adj (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
          R.adj Y := R.adj_mul _ _
    have e4 : R.adj ((leftMulR (R.regAlgebra laws) y ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) * Y) =
        R.adj Y * R.adj (leftMulR (R.regAlgebra laws) y ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) := R.adj_mul _ _
    rw [e3, e4, R.leftMulR_eq laws, R.leftMulR_eq laws, R.adj_leftMul_kron laws hx u,
      R.adj_leftMul_kron laws hys v] at e2
    rw [R.leftMulR_eq laws, R.leftMulR_eq laws]
    exact e2.symm
  rw [Matrix.mul_assoc, hYl, ← Matrix.mul_assoc, hadj, Matrix.mul_assoc]

/-- **The doubled test at a twist is the doubled test at the twist `1` conjugated by the slot action** (Lemma 14.37). -/
theorem doubledTest_twist {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv : SelWord R) :
    R.doubledTest laws e ℓ h sv =
      R.adj (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        R.doubledTest laws e ℓ 1 sv *
          (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) := by
  have h1 : R.slotAction 1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) = 1 := by
    rw [laws.slotAction_one, Matrix.one_kronecker_one]
  unfold doubledTest
  rw [h1, Matrix.mul_one, ← Matrix.mul_assoc (R.selAt laws v (R.posOf sv)) (R.unitOf laws e ℓ), R.adj_mul]
  simp only [Matrix.mul_assoc]

end RecordDatum

namespace MoritaLines

variable {laws : R.Laws} (M : MoritaLines R laws)

/-- **The doubled test at a twist after the diagonal units of a column** is read off its column at the first matrix unit
`e_(c,0,0)` at the twist `1`: `D_h e = α_h† (L_x r_(e_(c,0,k)) (D_1 r_(e_(c,0,0))) r_(e_(c,k,0))) α_h`. -/
theorem doubledTest_mul_inUnits_diag {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (g h : R.Perms) (sv : SelWord R) (b' : Fin M.blocks)
    (j : Fin (M.size b')) (c : Fin M.blocks) (k : Fin (M.size c)) :
    R.doubledTest laws e ℓ h sv * M.inUnits u g h b' j j c k k =
      R.adj (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        ((leftMulR (R.regAlgebra laws) (R.slotAction (g * 1)⁻¹ *ᵥ M.unit b' j j) ⊗ₖ
            (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
          passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c ⟨0, M.size_pos c⟩ k) *
            (R.doubledTest laws e ℓ 1 sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
              (M.corner c)) *
              passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c k ⟨0, M.size_pos c⟩) *
          (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) := by
  rw [R.doubledTest_twist laws e ℓ h sv]
  simp only [Matrix.mul_assoc]
  rw [M.slotAction_mul_inUnits u g h b' j j c k k, ← Matrix.mul_assoc (R.doubledTest laws e ℓ 1 sv),
    M.mul_inUnits_diag _ (fun z => R.doubledTest_one_rightLin laws e ℓ sv z)
      (fun x hx => R.doubledTest_one_leftComm laws e ℓ sv hx)]
  simp only [Matrix.mul_assoc]

/-- **Parallel columns at the twist `1` give parallel doubled tests after the diagonal units** at one top label and
one twist. -/
theorem doubledTest_mul_inUnits_smul {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e) (g h : R.Perms) (sv sv' : SelWord R) (c : Fin M.blocks) (a : L.K)
    (hcol : R.doubledTest laws e ℓ 1 sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
        (M.corner c) =
      a • (R.doubledTest laws e ℓ' 1 sv' * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
        (M.corner c)))
    (b' : Fin M.blocks) (j : Fin (M.size b')) (k : Fin (M.size c)) :
    R.doubledTest laws e ℓ h sv * M.inUnits u g h b' j j c k k =
      a • (R.doubledTest laws e ℓ' h sv' * M.inUnits u g h b' j j c k k) := by
  rw [M.doubledTest_mul_inUnits_diag e ℓ g h sv b' j c k, M.doubledTest_mul_inUnits_diag e ℓ' g h sv' b' j c k, hcol]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- **The doubled test after the diagonal units at the right index `0`**: `D_h e_(j,j;0,0) = α_h† (L_x (D_1 r_c)) α_h`
with `r_c` the right action of `e_(c,0,0)`. -/
theorem doubledTest_mul_inUnits_zero {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (g h : R.Perms) (sv : SelWord R) (b' : Fin M.blocks)
    (j : Fin (M.size b')) (c : Fin M.blocks) :
    R.doubledTest laws e ℓ h sv * M.inUnits u g h b' j j c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ =
      R.adj (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        ((leftMulR (R.regAlgebra laws) (R.slotAction (g * 1)⁻¹ *ᵥ M.unit b' j j) ⊗ₖ
            (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
          (R.doubledTest laws e ℓ 1 sv *
            passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)) *
          (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) := by
  have hcc : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) *
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) := by
    rw [RightLinVec.passRightAct_mul laws, M.prod_unit_same, ite_eq_left rfl]
  rw [M.doubledTest_mul_inUnits_diag e ℓ g h sv b' j c ⟨0, M.size_pos c⟩]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c))
      (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)), hcc,
    ← Matrix.mul_assoc (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c))
      (R.doubledTest laws e ℓ 1 sv), ← R.doubledTest_one_rightLin laws e ℓ sv (M.corner c), Matrix.mul_assoc,
    ← Matrix.mul_assoc (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c))
      (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)), hcc]

variable (hsize : ∀ b, 0 < M.size b)

/-- **The doubled readings of parallel columns are proportional** (Lemma 14.37): at one top label and one twist, when
the doubled tests at the twist `1` have parallel columns at `e_(c,0,0)`, their doubled readings at every pair of
indices are proportional with the same factor. -/
theorem doubledRead_smul_of_col {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e) (g h : R.Perms) (sv sv' : SelWord R) (c b' : Fin M.blocks) (a : L.K)
    (hcol : R.doubledTest laws e ℓ 1 sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
        (M.corner c) =
      a • (R.doubledTest laws e ℓ' 1 sv' * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
        (M.corner c)))
    (i j : M.BasisIdx u × M.UnitIdx × M.UnitIdx) :
    M.doubledRead hsize g h c b' i j (R.doubledTest laws e ℓ h sv) =
      a * M.doubledRead hsize g h c b' i j (R.doubledTest laws e ℓ' h sv') := by
  unfold doubledRead
  split_ifs with hi hj
  · rw [Matrix.mulVec_mulVec, M.doubledTest_mul_inUnits_smul e ℓ ℓ' g h sv sv' c a hcol, Matrix.smul_mulVec,
      MultLines.inner_smul_right', Matrix.mulVec_mulVec]
  · rw [mul_zero]
  · rw [mul_zero]

end MoritaLines

/-- **A rank-one relation between two vectors makes them parallel**: if `x_i x̄_j = κ y_i ȳ_j` at all pairs with
`κ ≠ 0` and `y ≠ 0`, then `x = μ y` with `μ ≠ 0`. -/
theorem smul_of_outer_eq {X : Type} (conj : L.K →+* L.K) (hconj : ∀ a, conj a = 0 → a = 0) {x y : X → L.K} {κ : L.K}
    (hκ : κ ≠ 0) (h : ∀ i j, x i * conj (x j) = κ * (y i * conj (y j))) {j₀ : X} (hj₀ : y j₀ ≠ 0) :
    ∃ μ : L.K, μ ≠ 0 ∧ x = μ • y := by
  have hy : conj (y j₀) ≠ 0 := fun h0 => hj₀ (hconj _ h0)
  have hx : x j₀ ≠ 0 := by
    intro h0
    have e := h j₀ j₀
    rw [h0, zero_mul] at e
    exact mul_ne_zero hκ (mul_ne_zero hj₀ hy) e.symm
  have hxc : conj (x j₀) ≠ 0 := fun h0 => hx (hconj _ h0)
  refine ⟨κ * conj (y j₀) / conj (x j₀), div_ne_zero (mul_ne_zero hκ hy) hxc, ?_⟩
  funext i
  have e := h i j₀
  rw [Pi.smul_apply, smul_eq_mul]
  field_simp
  rw [e]
  ring

namespace MultLines

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The coordinates of a probe row are the coefficients of the twisted node** at the line of the column. -/
theorem prowAt_eq_basisCoef {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v)
    (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b') (q : M.BasisIdx u) (j : Fin (M.size b'))
    (k : Fin (M.size c)) :
    M.prowAt u (ML.prow e ℓ h sv ev c) (q, ⟨b', j⟩, ⟨c, k⟩) =
      ML.basisCoef ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, j, k⟩
        ((R.unitOf laws e ℓ * (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) *ᵥ
          M.basisVec hsize q) := by
  unfold MoritaLines.prowAt
  rw [ML.prow_mk]
  simp only [↓reduceIte]
  rw [dite_eq_left hb]
  rfl

/-- **The form of the doubled test on the basis vectors after the diagonal units** (the partial trace over the left
units of the line): at the column `c` with left block `b'` and the right unit index `0`,
`⟨b_q', D_h (e_(j,j; 0,0) b_q)⟩ = x(q, j, 0) · conj(n x(q', j, 0))`. -/
theorem inner_doubledTest_inUnits {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v)
    (hv : ∀ s ∈ sv, M.isLine s.1) (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b') (q q' : M.BasisIdx u)
    (j : Fin (M.size b')) :
    R.inner (M.basisVec hsize q') (R.doubledTest laws e ℓ h sv *ᵥ
        (M.inUnits u (R.topLabel e ℓ) h b' j j c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ *ᵥ M.basisVec hsize q)) =
      M.prowAt u (ML.prow e ℓ h sv ev c) (q, ⟨b', j⟩, ⟨c, ⟨0, M.size_pos c⟩⟩) *
        R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb) *
          M.prowAt u (ML.prow e ℓ h sv ev c) (q', ⟨b', j⟩, ⟨c, ⟨0, M.size_pos c⟩⟩)) := by
  unfold RecordDatum.doubledTest
  rw [← Matrix.mulVec_mulVec, R.inner_mulVec_adj laws, R.adj_adj laws,
    ML.selNode_mul_inUnits e ℓ h sv ev hv c b' hb q j j ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩,
    MultLines.inner_smul_right', R.inner_conj_symm laws, ← Matrix.mulVec_mulVec,
    ML.prowAt_eq_basisCoef e ℓ h sv ev c b' hb q' j ⟨0, M.size_pos c⟩]
  congr 2
  unfold MultLines.basisCoef MultLines.basisNorm
  field_simp [ML.norm_ne sv b' c (M.lineIdx sv b' c hb)]

include ML in
/-- **The block projection of the left block fixes a selected column** (the line of a word of lines at a column has
one left block): `L(1_b') r_(e_(c,0,0)) S_sv w = r_(e_(c,0,0)) S_sv w` when `leftOf sv c = some b'`. -/
theorem blockUnit_corner_sel (sv : SelWord R) (hv : ∀ s ∈ sv, M.isLine s.1) (c b' : Fin M.blocks)
    (hb : M.leftOf sv c = some b') (w : R.Reg × WordIdx R.letterDim sv.letters → L.K) :
    (leftMulR (R.regAlgebra laws) (M.blockUnit b') ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim sv.letters) (WordIdx R.letterDim sv.letters) L.K)) *ᵥ
        (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sv.letters) (M.corner c) *ᵥ
          (selProj R laws sv *ᵥ w)) =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sv.letters) (M.corner c) *ᵥ
        (selProj R laws sv *ᵥ w) := by
  have hkron : ∀ (b : Fin M.blocks) (y : R.Reg × WordIdx R.letterDim sv.letters → L.K),
      (leftMulR (R.regAlgebra laws) (M.blockUnit b) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim sv.letters) (WordIdx R.letterDim sv.letters) L.K)) *ᵥ y =
        ∑ j, (leftMulR (R.regAlgebra laws) (M.unit b j j) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim sv.letters) (WordIdx R.letterDim sv.letters) L.K)) *ᵥ y := by
    intro b y
    funext p
    simp only [MoritaLines.blockUnit, leftMulR, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.of_apply,
      Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hL : ∀ (b c' : Fin M.blocks) (ι : M.MIdx sv b c') (j : Fin (M.size b)) (k : Fin (M.size c')),
      (leftMulR (R.regAlgebra laws) (M.blockUnit b') ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim sv.letters) (WordIdx R.letterDim sv.letters) L.K)) *ᵥ
          (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sv.letters) (M.corner c) *ᵥ
            M.mline hsize sv b c' ι j k) =
        passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) sv.letters) (M.corner c) *ᵥ
          M.mline hsize sv b c' ι j k := by
    intro b c' ι j k
    rw [ML.line_right sv b c' ι j k c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩]
    split_ifs with h1 h2
    · subst h1
      have hbb : b = b' := by
        have e := (M.leftOf_eq_some_iff sv b c).mpr ⟨ι, M.leftIdx_of_isLine sv hv b c ι⟩
        rw [hb] at e
        exact (Option.some.inj e).symm
      subst hbb
      rw [hkron]
      simp only [ML.line_left]
      simp
    · simp
    · simp
  rw [ML.sel_expand sv w]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hL]

include ML in
/-- **A vector orthogonal to every basis vector is zero** (the basis vectors are selected). -/
theorem eq_zero_of_inner_basisVec {u : List (Fin R.letters)} {y : R.Reg × WordIdx R.letterDim u → L.K}
    (h : ∀ p, R.inner (M.basisVec hsize p) y = 0) : y = 0 := by
  apply ML.eq_of_basisCoef
  intro p
  rw [ML.basisCoef_eq_inner, ML.basisCoef_eq_inner, h p]
  simp [RecordDatum.inner]

include ML in
/-- **A matrix is determined by its forms on the basis vectors.** -/
theorem eq_of_inner_basisVec_mulVec {u : List (Fin R.letters)}
    {W W' : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K}
    (h : ∀ p q, R.inner (M.basisVec hsize p) (W *ᵥ M.basisVec hsize q) =
      R.inner (M.basisVec hsize p) (W' *ᵥ M.basisVec hsize q)) : W = W' := by
  refine mat_ext_mulVec fun y => ?_
  rw [ML.basis_expand y, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
  congr 1
  rw [← sub_eq_zero]
  refine ML.eq_zero_of_inner_basisVec fun p => ?_
  have hs : ∀ (w x z : R.Reg × WordIdx R.letterDim u → L.K), R.inner w (x - z) = R.inner w x - R.inner w z := by
    intro w x z
    simp only [RecordDatum.inner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hs, h p q, sub_self]

/-- **Parallel probe rows give proportional doubled tests after the diagonal units** (the partial
trace of Lemma 14.37 over
the left units at the right unit index `0`): at one top label and one twist, rows `x = μ x'` at the column `c` give
`D_h e_(j,j;0,0) = κ D'_h e_(j,j;0,0)` with `κ = μ μ̄ n̄ / n̄'`. -/
theorem doubledTest_inUnits_smul_of_prow {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e) (hτ : R.topLabel e ℓ = R.topLabel e ℓ') (h : R.Perms)
    (sv sv' : SelWord R) (ev : sv.letters = v) (ev' : sv'.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1)
    (hv' : ∀ s ∈ sv', M.isLine s.1) (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b')
    (hb' : M.leftOf sv' c = some b') (μ : L.K)
    (hx : M.prowAt u (ML.prow e ℓ h sv ev c) = μ • M.prowAt u (ML.prow e ℓ' h sv' ev' c)) (j : Fin (M.size b')) :
    R.doubledTest laws e ℓ h sv * M.inUnits u (R.topLabel e ℓ) h b' j j c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ =
      (μ * R.conj μ * R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb)) /
          R.conj (ML.norm sv' b' c (M.lineIdx sv' b' c hb'))) •
        (R.doubledTest laws e ℓ' h sv' *
          M.inUnits u (R.topLabel e ℓ) h b' j j c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩) := by
  have hn' : R.conj (ML.norm sv' b' c (M.lineIdx sv' b' c hb')) ≠ 0 := fun h0 =>
    ML.norm_ne sv' b' c (M.lineIdx sv' b' c hb') (R.conj.injective (h0.trans (map_zero R.conj).symm))
  apply ML.eq_of_inner_basisVec_mulVec
  intro p q
  rw [← Matrix.mulVec_mulVec, ML.inner_doubledTest_inUnits e ℓ h sv ev hv c b' hb q p j, Matrix.smul_mulVec,
    MultLines.inner_smul_right', ← Matrix.mulVec_mulVec, hτ,
    ML.inner_doubledTest_inUnits e ℓ' h sv' ev' hv' c b' hb' q p j, hx]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  field_simp

/-- The block projection is self-adjoint. -/
theorem star_blockUnit (b : Fin M.blocks) : R.star (M.blockUnit b) = M.blockUnit b := by
  unfold MoritaLines.blockUnit
  rw [PhaseMember.star_sum]
  exact Finset.sum_congr rfl fun j _ => M.unit_star b j j

include ML in
/-- **The doubled test at a column is supported on the left block of the line** (the line of the output at the column
has one left block `b'`, moved to the input by the top label): `L(α_τ⁻¹ 1_b') D_1 r_(e_(c,0,0)) = D_1 r_(e_(c,0,0))`. -/
theorem leftSupport_doubled {u v : List (Fin R.letters)} (sv : SelWord R) (ev : sv.letters = v)
    (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e) (hv : ∀ s ∈ sv, M.isLine s.1)
    (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b') :
    (leftMulR (R.regAlgebra laws) (R.slotAction (R.topLabel e ℓ)⁻¹ *ᵥ M.blockUnit b') ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
        (R.doubledTest laws e ℓ 1 sv *
          passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)) =
      R.doubledTest laws e ℓ 1 sv *
        passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c) := by
  subst ev
  have hp : R.star (R.slotAction (R.topLabel e ℓ)⁻¹ *ᵥ M.blockUnit b') =
      R.slotAction (R.topLabel e ℓ)⁻¹ *ᵥ M.blockUnit b' := by
    rw [← R.slotAction_star laws, star_blockUnit (M := M)]
  rw [← Matrix.mul_assoc, ← R.doubledTest_one_leftComm laws e ℓ sv hp, Matrix.mul_assoc]
  have h1 : R.slotAction 1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) = 1 := by
    rw [laws.slotAction_one, Matrix.one_kronecker_one]
  unfold RecordDatum.doubledTest
  rw [h1, Matrix.mul_one, Matrix.mul_assoc (R.adj _), Matrix.mul_assoc (R.adj _)]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  -- the node after the readers kills the other left blocks at the column
  have hY : (R.selAt laws sv.letters (R.posOf sv) * R.unitOf laws e ℓ) *
      (leftMulR (R.regAlgebra laws) (R.slotAction (R.topLabel e ℓ)⁻¹ *ᵥ M.blockUnit b') ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
      (leftMulR (R.regAlgebra laws) (M.blockUnit b') ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim sv.letters) (WordIdx R.letterDim sv.letters) L.K)) *
        (R.selAt laws sv.letters (R.posOf sv) * R.unitOf laws e ℓ) := by
    rw [Matrix.mul_assoc, R.term_twistedLeft laws e ℓ, Matrix.mulVec_mulVec, ← laws.slotAction_mul, mul_inv_cancel,
      laws.slotAction_one, Matrix.one_mulVec, ← Matrix.mul_assoc, ← R.selAt_leftLinear laws, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, hY, Matrix.mul_assoc, R.selNode_rightLin laws e ℓ sv (M.corner c)]
  refine mat_ext_mulVec fun w => ?_
  simp only [← Matrix.mulVec_mulVec]
  rw [← R.selProj_eq_selAt laws sv, ML.blockUnit_corner_sel sv hv c b' hb]

omit ML in
/-- The left multiplications by the diagonal units of a block, moved by a slot action, sum to that of the block
projection. -/
theorem sum_leftMulR_units_kron {u : List (Fin R.letters)} (φ : Matrix R.Reg R.Reg L.K) (b' : Fin M.blocks) :
    ∑ j, (leftMulR (R.regAlgebra laws) (φ *ᵥ M.unit b' j j) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
      leftMulR (R.regAlgebra laws) (φ *ᵥ M.blockUnit b') ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) := by
  ext p q
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, leftMulR, Matrix.of_apply, MoritaLines.blockUnit,
    Matrix.mulVec_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **Parallel probe rows of one summand give parallel columns of the doubled tests** (Lemma 14.37,
the partial trace over
the units of the line): at one top label and one twist, rows `x = μ x'` at the column `c` give
`D_1 r_(e_(c,0,0)) = κ D_1' r_(e_(c,0,0))`, `κ = μ μ̄ n̄ / n̄'`. -/
theorem col_smul_of_prow {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e) (hτ : R.topLabel e ℓ = R.topLabel e ℓ') (h : R.Perms)
    (sv sv' : SelWord R) (ev : sv.letters = v) (ev' : sv'.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1)
    (hv' : ∀ s ∈ sv', M.isLine s.1) (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b')
    (hb' : M.leftOf sv' c = some b') (μ : L.K)
    (hx : M.prowAt u (ML.prow e ℓ h sv ev c) = μ • M.prowAt u (ML.prow e ℓ' h sv' ev' c)) :
    R.doubledTest laws e ℓ 1 sv * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
        (M.corner c) =
      (μ * R.conj μ * R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb)) /
          R.conj (ML.norm sv' b' c (M.lineIdx sv' b' c hb'))) •
        (R.doubledTest laws e ℓ' 1 sv' * passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
          (M.corner c)) := by
  set κ := μ * R.conj μ * R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb)) /
    R.conj (ML.norm sv' b' c (M.lineIdx sv' b' c hb')) with hκ
  set A := R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) with hA
  have hAA : A * R.adj A = 1 := by
    rw [hA, R.adj_kronecker, R.adj_one, ← Matrix.mul_kronecker_mul, laws.slotAction_unitary, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hcancel : ∀ X : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K,
      A * (R.adj A * (X * A)) * R.adj A = X := by
    intro X
    rw [← Matrix.mul_assoc A, hAA, Matrix.one_mul, Matrix.mul_assoc, hAA, Matrix.mul_one]
  have hj : ∀ j : Fin (M.size b'),
      (leftMulR (R.regAlgebra laws) (R.slotAction (R.topLabel e ℓ * 1)⁻¹ *ᵥ M.unit b' j j) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
          (R.doubledTest laws e ℓ 1 sv *
            passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c)) =
        κ • ((leftMulR (R.regAlgebra laws) (R.slotAction (R.topLabel e ℓ * 1)⁻¹ *ᵥ M.unit b' j j) ⊗ₖ
          (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *
          (R.doubledTest laws e ℓ' 1 sv' *
            passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.corner c))) := by
    intro j
    have e1 := ML.doubledTest_inUnits_smul_of_prow e ℓ ℓ' hτ h sv sv' ev ev' hv hv' c b' hb hb' μ hx j
    rw [M.doubledTest_mul_inUnits_zero e ℓ (R.topLabel e ℓ) h sv b' j c,
      M.doubledTest_mul_inUnits_zero e ℓ' (R.topLabel e ℓ) h sv' b' j c] at e1
    have e2 := congrArg (fun Z => A * Z * R.adj A) e1
    simp only [Matrix.mul_smul, Matrix.smul_mul] at e2
    rw [hcancel, hcancel] at e2
    exact e2
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (M.size b')))) rfl fun j _ => hj j
  rw [← Finset.sum_mul, ← Finset.smul_sum, ← Finset.sum_mul, sum_leftMulR_units_kron, mul_one,
    ML.leftSupport_doubled sv ev e ℓ hv c b' hb, hτ, ML.leftSupport_doubled sv' ev' e ℓ' hv' c b' hb']
    at hsum
  exact hsum

end MultLines

end SymPlGH.Evaluation.Odd.Record
