module

public import SymPlGH.Evaluation.Odd.Record.ElemRepAt
public import SymPlGH.Evaluation.Odd.Record.NeutralRightAt
public import SymPlGH.Evaluation.Odd.Record.NeutralWireAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The neutral representation of the elements of the words at a member

Lemma 15.24 (the compressed neutral objects `C_I = D_I H_I D_I` with the full restricted tracial metric,
which makes sense for a reordered neutral list without forming a reordered physical word; right multiplication uses
the reversed direction and the other order of multiplication; the unit used in the recursion).

At a member `C` of the phase calculation over an abstract action the elements of a word `U` act on the neutral values
of `U` by left and by right multiplication in the neutral algebra of the word:

* `PhaseComp.nAct C U x`, `PhaseComp.nActR C U x`: the matrices at the unit of `y ↦ m (x ⊗ y)` and of `y ↦ m (y ⊗ x)`
  on the columns of `A.nw U`; `PhaseComp.neutralRep C`: the representation on the neutral word map, whose corner
  projection by `D` is `y ↦ D y D`.
* `PhaseComp.neutralRep_laws`: **the laws of the neutral representation** (`PhaseComp.NeutralLawsStmt`), with no guard:
  both actions are linear and keep right-linear columns right-linear; the left action is multiplicative and the right
  action anti-multiplicative on products with actual states (the associativity of the word product,
  `PhaseComp.lmul_assoc`, `PhaseComp.rmul_assoc`); the two actions commute (`PhaseComp.lmul_rmul`); the actual state
  with the conjugate-transposed operator is represented by the adjoint matrices (the tracial metric,
  `VerificationData.leftMulMat_conjTranspose`, `VerificationData.rightMulMat_conjTranspose`); the cut by the member is
  the left cut of the columns; and the left action is faithful on the corner elements of an idempotent actual state
  `D`: the column of `D` is fixed by the corner projection of `D` and sent to the column of `y D = y` by a corner
  element `y`.
* `PhaseComp.nrep_nWire`: the representation of a state through the opened neutral representation is its left
  multiplication.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

variable (C) in
/-- **The left multiplication by an element on the neutral values of its word** at the member (Lemma 15.24: the
compressed neutral objects `C_I`, used for a reordered neutral list without forming a reordered
physical word): `y ↦ C.sMul U x y` on the columns of `A.nw U`, through the cut identity of the word. -/
def nAct (U : List (Fin V.pieces)) (x : A.St U) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw U)) (R.Reg × WordIdx R.letterDim (A.nw U)) L.K :=
  atUnit (R.regAlgebra laws) (ocomp laws (NMor.wordMul C U).1
    (ocast R (by rw [A.nw_nil]; rfl) (A.nw_append U U).symm (otensor laws x (NMor.id C U).1)))

variable (C) in
/-- **The right multiplication by an element on the neutral values of its word** at the member (Lemma 15.24: the
reversed direction and the other order of multiplication): `y ↦ C.sMul U y x` on the columns of
`A.nw U`, through the cut identity of the word. -/
def nActR (U : List (Fin V.pieces)) (x : A.St U) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw U)) (R.Reg × WordIdx R.letterDim (A.nw U)) L.K :=
  atUnit (R.regAlgebra laws) (rmul C U x (NMor.id C U).1)

variable (C) in
/-- **The neutral representation** at the member: the neutral word map with the left and the right
multiplications. -/
def neutralRep : ElemRep A := ⟨WordMap.neut A, nAct C, nActR C⟩

/-- **The laws of the neutral representation with the trivial guard**: faithfulness on corner elements holds on every
word (the left multiplication by a corner element `y` of an idempotent actual state `D` sends the column of `D`, fixed
by the corner projection of `D`, to the column of `y D = y`); multiplicativity, commutation and adjointness come from
the associativity of the word product and from `ω`-faithfulness on the actual maps `m ∘ (p ⊗ 1)` and `m ∘ (1 ⊗ p)`. -/
def NeutralLawsStmt : Prop :=
  A.Laws → (neutralRep C).Laws C fun _ => True

/-- The neutral representation is the left multiplication on the identity of the word. -/
theorem nAct_eq (U : List (Fin V.pieces)) (x : A.St U) :
    nAct C U x = atUnit (R.regAlgebra laws) (lmul C U x (NMor.id C U).1) := rfl

/-- The right action is the right multiplication on the identity of the word. -/
theorem nActR_eq (U : List (Fin V.pieces)) (x : A.St U) :
    nActR C U x = atUnit (R.regAlgebra laws) (rmul C U x (NMor.id C U).1) := rfl

/-- The unit reading is multiplicative. -/
alias atUnit_ocomp' := SymPlGH.Evaluation.Odd.Record.PhaseMember.atU_ocomp

/-- The unit reading is additive. -/
theorem atUnit_add_omap {u v : List (Fin R.letters)} (f g : R.OMap u v) :
    atUnit (R.regAlgebra laws) (f + g) = atUnit (R.regAlgebra laws) f + atUnit (R.regAlgebra laws) g := by
  ext p q
  simp [atUnit, mul_add, Finset.sum_add_distrib]

/-- The unit reading commutes with scalar multiplication. -/
theorem atUnit_smul_omap {u v : List (Fin R.letters)} (c : L.K) (f : R.OMap u v) :
    atUnit (R.regAlgebra laws) (c • f) = c • atUnit (R.regAlgebra laws) f := by
  ext p q
  simp only [atUnit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- The unit reading of zero is zero. -/
theorem atUnit_zero_omap {u v : List (Fin R.letters)} : atUnit (R.regAlgebra laws) (0 : R.OMap u v) = 0 := by
  ext p q
  simp [atUnit]

/-- The unit reading commutes with linear combinations. -/
theorem atUnit_sum_smul_omap {u v : List (Fin R.letters)} {ι : Type} (s : Finset ι) (c : ι → L.K)
    (f : ι → R.OMap u v) :
    atUnit (R.regAlgebra laws) (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • atUnit (R.regAlgebra laws) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, atUnit_zero_omap]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, atUnit_add_omap, atUnit_smul_omap, ih]

/-- Neutral left multiplication is additive in the element. -/
theorem lmul_add_left (U : List (Fin V.pieces)) {B : List (Fin R.letters)} (x x' : A.St U)
    (w : R.OMap B (A.nw U)) : lmul C U (x + x') w = lmul C U x w + lmul C U x' w := by
  rw [lmul, lmul, lmul, otensor_add_left, ocast_add, ocomp_add_right]

/-- Neutral left multiplication commutes with scalars in the element. -/
theorem lmul_smul_left (U : List (Fin V.pieces)) {B : List (Fin R.letters)} (c : L.K) (x : A.St U)
    (w : R.OMap B (A.nw U)) : lmul C U (c • x) w = c • lmul C U x w := by
  rw [lmul, lmul, otensor_smul_left, ocast_smul, ocomp_smul_right]

/-- **The cut by the member passes the left multiplication on the left.** -/
theorem lmul_ocut (U : List (Fin V.pieces)) {B : List (Fin R.letters)} (x : A.St U) (w : R.OMap B (A.nw U)) :
    lmul C U (ocut R C.comp x) w = ocut R C.comp (lmul C U x w) := by
  have hm := C.actual_bimodule _ (NMor.wordMul C U).2
  rw [lmul, lmul, otensor_ocut_left laws C.comp_central, ← ocut_ocast,
    ocomp_ocut_right laws C.comp_central _ _ hm.1 hm.2.1]

/-- **Every element is represented inside the cut of the member.** -/
theorem colCut_mul_nAct (U : List (Fin V.pieces)) (x : A.St U) :
    PhaseWire.colCut R C.comp (A.nw U) * nAct C U x = nAct C U x := by
  rw [nAct_eq]
  conv_rhs => rw [← ocut_lmul (C := C) U x (NMor.id C U).1]
  rw [atUnit_ocut]

/-- **The cut by the member is the left cut of the columns.** -/
theorem nAct_ocut (U : List (Fin V.pieces)) (x : A.St U) :
    nAct C U (ocut R C.comp x) = PhaseWire.colCut R C.comp (A.nw U) * nAct C U x := by
  rw [nAct_eq, nAct_eq, lmul_ocut, atUnit_ocut]

/-- The composite of the representations of two elements is the left multiplication by the first on the left
multiplication by the second. -/
theorem nAct_mul_nAct (hA : A.Laws) (U : List (Fin V.pieces)) (x z : A.St U) :
    nAct C U x * nAct C U z = atUnit (R.regAlgebra laws) (lmul C U x (lmul C U z (NMor.id C U).1)) := by
  rw [nAct_eq, nAct_eq, ← atUnit_ocomp',
    lmul_ocomp U x _ _ (C.actual_bimodule _ (NMor.id C U).2).2.1 (leftLinear_lmul U z _), id_ocomp_lmul hA]

/-- **A product with an actual state on the left is represented by the product of the matrices.** -/
theorem nAct_sMul_left (hA : A.Laws) (U : List (Fin V.pieces)) (D : C.NMor [] U) (z : A.St U) (hz : A.IsOE U z) :
    nAct C U (C.sMul U D.1 z) = nAct C U D.1 * nAct C U z := by
  rw [nAct_mul_nAct hA, nAct_eq, lmul_assoc hA U _ (C.actual_bimodule _ D.2).2.2 hz.2.1 (id_ocomp_actual hA D.2)
    (id_ocomp_actual hA (NMor.id C U).2)]

/-- **A product with an actual state on the right is represented by the product of the matrices**, for an open-end
element cut by the member. -/
theorem nAct_sMul_right (hA : A.Laws) (U : List (Fin V.pieces)) (D : C.NMor [] U) (z : A.St U) (hz : A.IsOE U z)
    (hzc : ocut R C.comp z = z) : nAct C U (C.sMul U z D.1) = nAct C U z * nAct C U D.1 := by
  rw [nAct_mul_nAct hA, nAct_eq, lmul_assoc hA U _ hz.2.1 (C.actual_bimodule _ D.2).2.2 (id_ocomp_of_cut hz hzc)
    (id_ocomp_actual hA (NMor.id C U).2)]

/-- The left multiplication by an actual state on the identity is the value of the actual map `m ∘ (p ⊗ 1)`. -/
theorem lmul_id_eq_comp (U : List (Fin V.pieces)) (p : C.NMor [] U) :
    lmul C U p.1 (NMor.id C U).1 = ((NMor.wordMul C U).comp (p.tensor (NMor.id C U))).1 := rfl

/-- **The actual state with the conjugate-transposed operator is represented by the adjoint matrix** (the full
restricted tracial metric of Lemma 15.24), by `ω` on a word of read pieces; on a word with a piece not read at the
member both sides vanish. -/
theorem nAct_adj (hA : A.Laws) (U : List (Fin V.pieces)) (p q : C.NMor [] U)
    (X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) (hp : p.ω = VerShared.opCoords U X)
    (hq : q.ω = VerShared.opCoords U Xᴴ) : nAct C U q.1 = R.adj (nAct C U p.1) := by
  by_cases hU : C.LiveWord U
  · have key : (NMor.wordMul C U).comp (q.tensor (NMor.id C U)) =
        ((NMor.wordMul C U).comp (p.tensor (NMor.id C U))).adj := by
      refine NMor.ω_injective ?_
      rw [NMor.ω_adj, NMor.ω_comp, NMor.ω_comp, NMor.ω_tensor, NMor.ω_tensor, hp, hq, NMor.ω_id U hU,
        NMor.ω_wordMul_eq U hU]
      have h := VerificationData.leftMulMat_conjTranspose (parity := V.parity) U X
      ext y x
      have hyx := congrFun (congrFun h y) x
      simp only [VerificationData.leftMulMat, Matrix.of_apply, Matrix.conjTranspose_apply] at hyx
      simp only [Overlap.siteAdj, Matrix.map_apply, Matrix.transpose_apply, starRingEnd_apply]
      exact hyx
    rw [nAct_eq, nAct_eq, lmul_id_eq_comp, lmul_id_eq_comp, key]
    exact atUnit_oadj laws _
  · have h0 := wordMul_eq_zero_of_not_live (C := C) hA U hU
    have hz : ∀ x : A.St U, nAct C U x = 0 := by
      intro x
      rw [nAct_eq, lmul, h0, PhaseWire.ocomp_zero_left']
      ext p q
      simp [atUnit]
    rw [hz, hz]
    ext i j
    simp [RecordDatum.adj]

/-- **The column of an open-end element cut by the member**: the left multiplication by `x` sends it to the column of
`x D`. -/
theorem nAct_mul_col (U : List (Fin V.pieces)) (x D : A.St U) (hD : A.IsOE U D) (hDc : ocut R C.comp D = D) :
    nAct C U x * atUnit (R.regAlgebra laws) (ocast R A.nw_nil rfl D) =
      atUnit (R.regAlgebra laws) (ocast R A.nw_nil rfl (C.sMul U x D)) := by
  rw [nAct_eq, ← atUnit_ocomp',
    lmul_ocomp U x _ _ (C.actual_bimodule _ (NMor.id C U).2).2.1 (leftLinear_ocast _ _ hD.1),
    ocomp_ocast_src laws, id_ocomp_of_cut hD hDc, lmul_ocast, sMul_eq_lmul]

/-- The representation is right-linear on open-end elements. -/
theorem rightLinVec_nAct_mul (U : List (Fin V.pieces)) (x : A.St U) (hx : A.IsOE U x)
    (X : Matrix (R.Reg × WordIdx R.letterDim (A.nw U)) (R.Reg × Unit) L.K) (hX : R.RightLinVec laws X) :
    R.RightLinVec laws (nAct C U x * X) :=
  RightLin.mul (olin_lmul U hx.2.1 (C.actual_bimodule _ (NMor.id C U).2).2.2) hX

/-! ## The right action -/

/-- **The right action of an actual state keeps right-linear columns right-linear.** -/
theorem rightLinVec_nActR_mul (U : List (Fin V.pieces)) (D : C.NMor [] U)
    (X : Matrix (R.Reg × WordIdx R.letterDim (A.nw U)) (R.Reg × Unit) L.K) (hX : R.RightLinVec laws X) :
    R.RightLinVec laws (nActR C U D.1 * X) :=
  RightLin.mul (olin_rmul U (C.actual_bimodule _ D.2).2.2 (C.actual_bimodule _ (NMor.id C U).2).2.2) hX

/-- The composite of the right actions of two actual states is the right multiplication by the second on the right
multiplication by the first. -/
theorem nActR_mul_nActR (hA : A.Laws) (U : List (Fin V.pieces)) (p q : C.NMor [] U) :
    nActR C U q.1 * nActR C U p.1 = atUnit (R.regAlgebra laws) (rmul C U q.1 (rmul C U p.1 (NMor.id C U).1)) := by
  rw [nActR_eq, nActR_eq, ← atUnit_ocomp',
    rmul_ocomp U q.1 _ _ (C.actual_bimodule _ q.2).2.1 (leftLinear_rmul U p.1 _)
      (olin_rmul U (C.actual_bimodule _ p.2).2.2 (C.actual_bimodule _ (NMor.id C U).2).2.2),
    id_ocomp_rmul hA]

/-- **The right action of a product of two actual states is the product of the right actions in the reverse
order** (the associativity of the word product). -/
theorem nActR_wordProd (hA : A.Laws) (U : List (Fin V.pieces)) (p q : C.NMor [] U) :
    nActR C U (wordProd p q).1 = nActR C U q.1 * nActR C U p.1 := by
  have e : (wordProd p q).1 = C.sMul U p.1 q.1 := rfl
  rw [nActR_mul_nActR hA, nActR_eq, e, rmul_assoc hA U _ (C.actual_bimodule _ (NMor.id C U).2).2.2
    (C.actual_bimodule _ p.2).2.2 (id_ocomp_actual hA (NMor.id C U).2) (id_ocomp_actual hA q.2)]

/-- **The left action of an open-end element commutes with the right action of an actual state.** -/
theorem nAct_mul_nActR (hA : A.Laws) (U : List (Fin V.pieces)) (x : A.St U) (q : C.NMor [] U) (hx : A.IsOE U x) :
    nAct C U x * nActR C U q.1 = nActR C U q.1 * nAct C U x := by
  have hi := C.actual_bimodule _ (NMor.id C U).2
  rw [nAct_eq, nActR_eq, ← atUnit_ocomp', ← atUnit_ocomp',
    lmul_ocomp U x _ _ hi.2.1 (leftLinear_rmul U q.1 _), id_ocomp_rmul hA,
    rmul_ocomp U q.1 _ _ (C.actual_bimodule _ q.2).2.1 (leftLinear_lmul U x _) (olin_lmul U hx.2.1 hi.2.2),
    id_ocomp_lmul hA, lmul_rmul hA U _ hx.2.1 hi.2.2 hx.2.2 (id_ocomp_actual hA q.2)]

/-- The right multiplication by an actual state on the identity is the value of the actual map `m ∘ (1 ⊗ p)` on
`U = U ++ []`. -/
theorem rmul_id_eq_comp (U : List (Fin V.pieces)) (p : C.NMor [] U) :
    rmul C U p.1 (NMor.id C U).1 =
      (NMor.castSrc C (List.append_nil U).symm ((NMor.wordMul C U).comp ((NMor.id C U).tensor p))).1 := by
  apply eq_of_heq
  refine HEq.trans ?_ (NMor.heq_castSrc _ _).symm
  exact heq_ocomp (congrArg A.nw (List.append_nil U).symm) rfl rfl HEq.rfl
    ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)

/-- **The actual state with the conjugate-transposed operator acts on the right by the adjoint matrix** (the full
restricted tracial metric of Lemma 15.24), by `ω` on a word of read pieces; on a word with a piece not read at the
member both sides vanish. -/
theorem nActR_adj (hA : A.Laws) (U : List (Fin V.pieces)) (p q : C.NMor [] U)
    (X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) (hp : p.ω = VerShared.opCoords U X)
    (hq : q.ω = VerShared.opCoords U Xᴴ) : nActR C U q.1 = R.adj (nActR C U p.1) := by
  by_cases hU : C.LiveWord U
  · have key : NMor.castSrc C (List.append_nil U).symm ((NMor.wordMul C U).comp ((NMor.id C U).tensor q)) =
        (NMor.castSrc C (List.append_nil U).symm ((NMor.wordMul C U).comp ((NMor.id C U).tensor p))).adj := by
      refine NMor.ω_injective ?_
      rw [NMor.ω_adj, NMor.ω_castSrc, NMor.ω_castSrc, NMor.ω_comp, NMor.ω_comp, NMor.ω_tensor, NMor.ω_tensor, hp,
        hq, NMor.ω_id U hU, NMor.ω_wordMul_eq U hU]
      have h := VerificationData.rightMulMat_conjTranspose (parity := V.parity) U X
      ext y x
      have hyx := congrFun (congrFun h y) x
      simp only [VerificationData.rightMulMat, Matrix.of_apply, Matrix.conjTranspose_apply] at hyx
      simp only [Overlap.siteAdj, Matrix.map_apply, Matrix.transpose_apply, starRingEnd_apply,
        Matrix.submatrix_apply, _root_.id]
      rw [cast_site_append_nil_symm (S := pieceSites V.spin V.parity) U _ x,
        cast_site_append_nil_symm (S := pieceSites V.spin V.parity) U _ y]
      exact hyx
    rw [nActR_eq, nActR_eq, rmul_id_eq_comp, rmul_id_eq_comp, key]
    exact atUnit_oadj laws _
  · have h0 := wordMul_eq_zero_of_not_live (C := C) hA U hU
    have hz : ∀ x : A.St U, nActR C U x = 0 := by
      intro x
      rw [nActR_eq, rmul, h0, PhaseWire.ocomp_zero_left']
      exact atUnit_zero_omap
    rw [hz, hz]
    ext i j
    simp [RecordDatum.adj]

/-- **The right action respects linear combinations of actual states.** -/
theorem nActR_sum (U : List (Fin V.pieces)) {ι : Type} (s : Finset ι) (c : ι → L.K) (S : ι → C.NMor [] U)
    (D : C.NMor [] U) (hD : D.1 = ∑ i ∈ s, c i • (S i).1) :
    nActR C U D.1 = ∑ i ∈ s, c i • nActR C U (S i).1 := by
  show atUnit _ (rmul C U D.1 _) = ∑ i ∈ s, c i • atUnit _ (rmul C U (S i).1 _)
  rw [hD, rmul_sum_left, atUnit_sum_smul_omap]

/-- **The column of an actual state**: the right multiplication by an actual state `q` sends it to the column of
`D q`. -/
theorem nActR_mul_col (hA : A.Laws) (U : List (Fin V.pieces)) (q D : C.NMor [] U) :
    nActR C U q.1 * atUnit (R.regAlgebra laws) (ocast R A.nw_nil rfl D.1) =
      atUnit (R.regAlgebra laws) (ocast R A.nw_nil rfl (C.sMul U D.1 q.1)) := by
  have hD := C.actual_bimodule _ D.2
  rw [nActR_eq, ← atUnit_ocomp',
    rmul_ocomp U q.1 _ _ (C.actual_bimodule _ q.2).2.1 (leftLinear_ocast _ _ hD.1) (olin_ocast _ _ hD.2.2),
    ocomp_ocast_src laws, id_ocomp_actual hA D.2, rmul_ocast, sMul_eq_rmul]

/-! ## Faithfulness and the laws -/

/-- **The neutral representation is faithful on the corner elements of an idempotent actual state**: for `D D = D`
and `y = D y D`, the column of `D` is fixed by the corner projection of `D` and sent to the column of `y D = y` by
`y`. -/
theorem nAct_faith (hA : A.Laws) (U : List (Fin V.pieces)) (D : C.NMor [] U) (y : A.St U)
    (hDD : C.sMul U D.1 D.1 = D.1) (hy : C.CornerEl U D.1 y)
    (h : ∀ X, R.RightLinVec laws X → nAct C U D.1 * nActR C U D.1 * X = X → nAct C U y * X = 0) : y = 0 := by
  have hD : A.IsOE U D.1 := isOE_nmor hA D
  have hDc : ocut R C.comp D.1 = D.1 := C.actual_cut _ _ _ D.2
  have hDi : ocomp laws (NMor.id C U).1 D.1 = D.1 := id_ocomp_actual hA D.2
  have hyD : C.sMul U y D.1 = y := by
    calc C.sMul U y D.1 = C.sMul U (C.sMul U (C.sMul U D.1 y) D.1) D.1 :=
          congrArg (fun t => C.sMul U t D.1) hy.2.symm
      _ = C.sMul U (C.sMul U D.1 y) (C.sMul U D.1 D.1) :=
          sMul_assoc hA U (olin_lmul U hD.2.1 hy.1.2.1) hD.2.1 (id_ocomp_lmul hA U D.1 y) hDi
      _ = C.sMul U (C.sMul U D.1 y) D.1 := by rw [hDD]
      _ = y := hy.2
  have hrl : R.RightLinVec laws (atUnit (R.regAlgebra laws) (ocast R A.nw_nil rfl D.1)) :=
    olin_ocast A.nw_nil rfl hD.2.1
  have hfix : nAct C U D.1 * nActR C U D.1 * atUnit (R.regAlgebra laws) (ocast R A.nw_nil rfl D.1) =
      atUnit (R.regAlgebra laws) (ocast R A.nw_nil rfl D.1) := by
    rw [Matrix.mul_assoc, nActR_mul_col hA U D D, hDD, nAct_mul_col U D.1 D.1 hD hDc, hDD]
  have h0 := h _ hrl hfix
  rw [nAct_mul_col U y D.1 hD hDc, hyD] at h0
  have hl : R.LeftLinear (ocast R A.nw_nil rfl y) := leftLinear_ocast _ _ hy.1.1
  have h1 : ocast R A.nw_nil rfl y = 0 := by
    rw [R.eq_leftExtend_atUnit laws hl, h0]
    ext p q
    simp [leftExtend]
  have h2 := congrArg (ocast R A.nw_nil.symm rfl) h1
  rw [ocast_ocast, ocast_zero] at h2
  exact h2

/-- **The laws of the neutral representation** (Section 15): linear, right-linear on open-end elements,
multiplicative on products with actual states, adjoint on conjugate-transposed actual states, compatible with the cut
by the member; the right action right-linear, anti-multiplicative, commuting with the left action of the open-end
elements, adjoint on conjugate-transposed actual states and linear; and faithful on the corner elements of an
idempotent actual state, on every word. -/
theorem neutralRep_laws : NeutralLawsStmt (C := C) := by
  intro hA
  refine ⟨fun U x y => ?_, fun U c x => ?_, fun U x hx X hX => rightLinVec_nAct_mul U x hx X hX,
    fun U D z hz => nAct_sMul_left hA U D z hz, fun U D z hz hzc => nAct_sMul_right hA U D z hz hzc,
    fun U p q X hp hq => nAct_adj hA U p q X hp hq, fun U x => nAct_ocut U x,
    fun U D X hX => rightLinVec_nActR_mul U D X hX, fun U p q => nActR_wordProd hA U p q,
    fun U x q hx => nAct_mul_nActR hA U x q hx, fun U p q X hp hq => nActR_adj hA U p q X hp hq, ?_,
    fun U D y _ hDD hy h => nAct_faith hA U D y hDD hy h⟩
  · show nAct C U (x + y) = nAct C U x + nAct C U y
    rw [nAct_eq, nAct_eq, nAct_eq, lmul_add_left, atUnit_add_omap]
  · show nAct C U (c • x) = c • nAct C U x
    rw [nAct_eq, nAct_eq, lmul_smul_left, atUnit_smul_omap]
  · intro U ι s c S D _ hD
    exact nActR_sum U s c S D hD

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
