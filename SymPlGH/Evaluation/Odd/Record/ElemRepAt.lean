module

public import SymPlGH.Evaluation.Odd.Record.ElemCombStepAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerNodeAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# Representations of the elements of the words at a member

See Section 14.

The elements of a word are represented by matrices on the columns of a word of letters given by a word map: the
physical word `U.map V.base` (the action of the elements), or the neutral word `A.nw U` (the left multiplications in
the neutral algebra of the word: Lemma 15.24, the compressed neutral objects `C_I`, which make sense for a
reordered neutral list without forming a reordered physical word). The combs, their joins and their folds are stated
once for every representation.

* `PhaseComp.WordMap`, `PhaseComp.ElemRep`, `PhaseComp.ElemRep.Laws`: word maps, representations (a left and a right
  action on columns) and their laws at a member; `PhaseComp.ElemRep.cor`: **the corner projection on columns**, the
  left and the right action of an element (`X ↦ D X D` on the neutral word: Lemma 15.24, `C_I = D_I H_I D_I`).
* `PhaseComp.ElemRep.repL`, `PhaseComp.ElemRep.rep_wordProd`, `PhaseComp.ElemRep.repR_wordProd`,
  `PhaseComp.ElemRep.rep_corner_idem`, `PhaseComp.ElemRep.rep_corner_adj`, `PhaseComp.ElemRep.cor_corner_idem`,
  `PhaseComp.ElemRep.cor_corner_adj`, `PhaseComp.ElemRep.adj_rep_mul_self`, `PhaseComp.ElemRep.adj_repR_mul_self`: the
  left action is linear and multiplicative on the actual states and the right action anti-multiplicative, a corner
  projection is represented by self-adjoint idempotents, and a class-even place permutation acts unitarily on both
  sides on the vectors fixed by the unit state.
* `PhaseComp.ElemRep.corner_fixed_iff`: the corner is the common fixed space of the class three-cycles acting on both
  sides.
* `PhaseComp.WordMap.rightLinVec_chainOn`, `PhaseComp.WordMap.chainOn_ambVec`,
  `PhaseComp.WordMap.adj_chainOn_mul_chainOn`: the chain composites on a word map.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (vlinePair)

/-! ## Word maps and representations -/

variable (V : VerShared R laws)

/-- **A word map**: the word of letters on whose columns the elements of a word of pieces are represented (the
physical word `U.map V.base`, or the neutral word `A.nw U`), a map of monoids. -/
structure WordMap where
  w : List (Fin V.pieces) → List (Fin R.letters)
  w_append : ∀ U W, w (U ++ W) = w U ++ w W

/-- The physical word map. -/
def WordMap.phys : WordMap V := ⟨fun U => U.map V.base, fun _ _ => List.map_append⟩

variable {V}

/-- The neutral word map. -/
def WordMap.neut (A : PhaseAction V) : WordMap V := ⟨A.nw, A.nw_append⟩

/-- The chain composite on the word map. -/
abbrev WordMap.chainOn (ω : WordMap V) (U W : List (Fin V.pieces))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (ω.w U)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (ω.w W)) (R.Reg × Unit) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim (ω.w (U ++ W))) (R.Reg × Unit) L.K :=
  (R.chainComp X₁ X₂).submatrix
    (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) (ω.w_append U W)))) id

/-- **A scheme splitting the keys on columns of a join**, on the word map (`VerShared.SchemeSplitsC` with
`ω.chainOn`). -/
def WordMap.SchemeSplitsC (ω : WordMap V) (A B : List (Fin V.pieces))
    (Ks : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w (A ++ B)))))
    (Ks₁ : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w A))))
    (Ks₂ : List (ColKey R (R.Reg × WordIdx R.letterDim (ω.w B)))) (sch : List (List Term)) : Prop :=
  sch.length = Ks.length ∧
  ∀ (o : ℕ) (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (ω.w A)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (ω.w B)) (R.Reg × Unit) L.K),
    R.RightLinVec laws X₁ → R.RightLinVec laws X₂ → ∀ t t' : ℕ,
      linePairC R (ω.chainOn A B X₁' X₂') (Ks.getD o 0) (ω.chainOn A B X₁ X₂) t t' =
        ((sch.getD o []).map fun e => linePairC R X₁' (Ks₁.getD e.1 0) X₁ e.2.1 e.2.2.1 *
          linePairC R X₂' (Ks₂.getD e.2.2.2 0) X₂ t t').sum

/-- **A scheme splitting the vectors of a join**, on the word map. -/
def WordMap.VSchemeSplits (ω : WordMap V) (A B : List (Fin V.pieces))
    (vops : List (Matrix (R.Reg × WordIdx R.letterDim (ω.w (A ++ B))) (R.Reg × Unit) L.K))
    (vops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (ω.w A)) (R.Reg × Unit) L.K))
    (vops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (ω.w B)) (R.Reg × Unit) L.K))
    (vsch : List (List (VTerm L.K))) : Prop :=
  vsch.length = vops.length ∧
  ∀ (o : ℕ) (X₁ : Matrix (R.Reg × WordIdx R.letterDim (ω.w A)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (ω.w B)) (R.Reg × Unit) L.K) (t t' : ℕ),
    vlinePair R (ω.chainOn A B X₁ X₂) (vops.getD o 0) t t' =
      ((vsch.getD o []).map fun e => e.2 * vlinePair R X₁ (vops₁.getD e.1.1 0) e.1.2.1 e.1.2.2.1 *
        vlinePair R X₂ (vops₂.getD e.1.2.2.2 0) t t').sum

variable {A : PhaseAction V}

variable (A) in
/-- **A representation of the elements of the words** by matrices on the columns of a word map: the left action
`rep` and the right action `repR` (the identity on the physical word; the right multiplications on the neutral
word). -/
structure ElemRep where
  wm : WordMap V
  rep : ∀ U, A.St U → Matrix (R.Reg × WordIdx R.letterDim (wm.w U)) (R.Reg × WordIdx R.letterDim (wm.w U)) L.K
  repR : ∀ U, A.St U → Matrix (R.Reg × WordIdx R.letterDim (wm.w U)) (R.Reg × WordIdx R.letterDim (wm.w U)) L.K

variable {C : PhaseComp A}

/-- **The corner projection on columns** by an element `D`: its left and its right action (`X ↦ D X D` on the neutral
word: Lemma 15.24, the compressed neutral objects `C_I = D_I H_I D_I`; Lemma 15.24). -/
def ElemRep.cor (ρ : ElemRep A) (U : List (Fin V.pieces)) (D : A.St U) :
    Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) L.K :=
  ρ.rep U D * ρ.repR U D

/-- The family of the labels `labs` cut by the corner projection of an element `D`. -/
def ElemRep.labelFamily (ρ : ElemRep A) (U : List (Fin V.pieces)) (D : A.St U) (labs : List (List (ℕ × ℕ))) :
    Fin labs.length → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) (R.Reg × Unit) L.K :=
  fun j => ρ.cor U D * ambVec laws (ρ.wm.w U) (labs.get j)

open VerShared (opCoords classAverageOp blockAverageOp) in
/-- **The laws of a representation used by the combs** at the member, with the guard `G` of faithfulness: the
representing matrices keep right-linear columns right-linear; a product with an actual state on either side is
represented by the product of the matrices; actual states with conjugate fibre coordinates are represented by
adjoint matrices; the cut by the member is the left cut of the columns; the right action of the actual states keeps
right-linear columns right-linear, is anti-multiplicative, commutes with the left action of the open-end elements, is
adjoint for conjugate fibre coordinates and respects affine combinations; and on a word satisfying the guard the
representation is faithful on the corner elements of an idempotent actual state, tested on the columns fixed by its
corner projection. -/
structure ElemRep.Laws (ρ : ElemRep A) (C : PhaseComp A) (G : List (Fin V.pieces) → Prop) : Prop where
  rep_add : ∀ U (x y : A.St U), ρ.rep U (x + y) = ρ.rep U x + ρ.rep U y
  rep_smul : ∀ U (c : L.K) (x : A.St U), ρ.rep U (c • x) = c • ρ.rep U x
  rightLin : ∀ U (x : A.St U), A.IsOE U x → ∀ X, R.RightLinVec laws X → R.RightLinVec laws (ρ.rep U x * X)
  mul_left : ∀ U (D : C.NMor [] U) (z : A.St U), A.IsOE U z → ρ.rep U (C.sMul U D.1 z) = ρ.rep U D.1 * ρ.rep U z
  mul_right : ∀ U (D : C.NMor [] U) (z : A.St U), A.IsOE U z → ocut R C.comp z = z →
    ρ.rep U (C.sMul U z D.1) = ρ.rep U z * ρ.rep U D.1
  adj : ∀ U (p q : C.NMor [] U) (X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ),
    p.ω = opCoords U X → q.ω = opCoords U Xᴴ → ρ.rep U q.1 = R.adj (ρ.rep U p.1)
  cut : ∀ U (x : A.St U), ρ.rep U (ocut R C.comp x) = PhaseWire.colCut R C.comp (ρ.wm.w U) * ρ.rep U x
  rightLinR : ∀ U (D : C.NMor [] U) X, R.RightLinVec laws X → R.RightLinVec laws (ρ.repR U D.1 * X)
  mulR : ∀ U (p q : C.NMor [] U), ρ.repR U (wordProd p q).1 = ρ.repR U q.1 * ρ.repR U p.1
  comm : ∀ U (x : A.St U) (q : C.NMor [] U), A.IsOE U x → ρ.rep U x * ρ.repR U q.1 = ρ.repR U q.1 * ρ.rep U x
  adjR : ∀ U (p q : C.NMor [] U) (X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ),
    p.ω = opCoords U X → q.ω = opCoords U Xᴴ → ρ.repR U q.1 = R.adj (ρ.repR U p.1)
  repR_affine : ∀ U {ι : Type} (s : Finset ι) (c : ι → L.K) (S : ι → C.NMor [] U) (D : C.NMor [] U),
    ∑ i ∈ s, c i = 1 → D.1 = ∑ i ∈ s, c i • (S i).1 → ρ.repR U D.1 = ∑ i ∈ s, c i • ρ.repR U (S i).1
  faith : ∀ U (D : C.NMor [] U) (y : A.St U), G U → C.sMul U D.1 D.1 = D.1 → C.CornerEl U D.1 y →
    (∀ X, R.RightLinVec laws X → ρ.cor U D.1 * X = X → ρ.rep U y * X = 0) → y = 0

/-! ## The algebra of a representation -/

namespace ElemRep

open VerificationData (ClassEven classEven_inv classThreeCycles classThreeCycles_classEven cplx_finset_sum
  classEven_induction)
open VerShared (classAverageOp classAverageOp_conjTranspose classPerms mem_classPerms permOp permOp_mul permOp_one
  permOp_conjTranspose letters_of_classEven letters_inv opCoords classThreeCycles_mem_classPerms one_mem_classPerms
  opCoords_smul opCoords_finset_sum permOp_mul_classAverageOp classAverageOp_mul_permOp)

variable {ρ : ElemRep A} {G : List (Fin V.pieces) → Prop}

/-- **The representation of the elements of a word as a linear map.** -/
def repL (hρ : ρ.Laws C G) (U : List (Fin V.pieces)) :
    A.St U →ₗ[L.K] Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) L.K where
  toFun := ρ.rep U
  map_add' := hρ.rep_add U
  map_smul' := hρ.rep_smul U

/-- The list representation is the representation. -/
theorem repL_apply (hρ : ρ.Laws C G) (U : List (Fin V.pieces)) (x : A.St U) : repL hρ U x = ρ.rep U x := rfl

/-- **The product of two actual states is represented by the product of the matrices.** -/
theorem rep_wordProd (hA : A.Laws) (hρ : ρ.Laws C G) {U : List (Fin V.pieces)} (p q : C.NMor [] U) :
    ρ.rep U (wordProd p q).1 = ρ.rep U p.1 * ρ.rep U q.1 :=
  hρ.mul_left U p q.1 (isOE_nmor hA q)

/-- **The representation of an actual state keeps right-linear columns right-linear.** -/
theorem rightLinVec_rep_nmor (hA : A.Laws) (hρ : ρ.Laws C G) {U : List (Fin V.pieces)} (y : C.NMor [] U)
    {X : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) (R.Reg × Unit) L.K} (hX : R.RightLinVec laws X) :
    R.RightLinVec laws (ρ.rep U y.1 * X) :=
  hρ.rightLin U y.1 (isOE_nmor hA y) X hX

/-- **A corner projection is represented by a self-adjoint matrix** (the class average is self-adjoint). -/
theorem rep_corner_adj (hρ : ρ.Laws C G) {U : List (Fin V.pieces)} {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : C.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) : R.adj (ρ.rep U D.1) = ρ.rep U D.1 :=
  (hρ.adj U D D (V.classAverageOp U cls) hD (by rw [classAverageOp_conjTranspose U cls hcls]; exact hD)).symm

/-- **The right action of a product of two actual states is the product of the right actions in the reverse
order.** -/
theorem repR_wordProd (hρ : ρ.Laws C G) {U : List (Fin V.pieces)} (p q : C.NMor [] U) :
    ρ.repR U (wordProd p q).1 = ρ.repR U q.1 * ρ.repR U p.1 :=
  hρ.mulR U p q

/-- **The corner projection by an actual state keeps right-linear columns right-linear.** -/
theorem rightLinVec_cor_nmor (hA : A.Laws) (hρ : ρ.Laws C G) {U : List (Fin V.pieces)} (D : C.NMor [] U)
    {X : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) (R.Reg × Unit) L.K} (hX : R.RightLinVec laws X) :
    R.RightLinVec laws (ρ.cor U D.1 * X) := by
  rw [cor, Matrix.mul_assoc]
  exact hρ.rightLin U D.1 (isOE_nmor hA D) _ (hρ.rightLinR U D X hX)

/-- A state whose fibre operator fixes that of `q` on the left fixes every vector fixed by the corner projection of
`q`, on a word of read pieces. -/
theorem rep_mul_fix_cor (hA : A.Laws) (hρ : ρ.Laws C G) {U : List (Fin V.pieces)} (hU : C.LiveWord U)
    {p q : C.NMor [] U} {X Y : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hp : p.ω = opCoords U X)
    (hq : q.ω = opCoords U Y) (hXY : X * Y = Y) {κ : Type}
    {v : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) κ L.K} (hv : ρ.cor U q.1 * v = v) :
    ρ.rep U p.1 * v = v := by
  have e : wordProd p q = q := NMor.ω_injective (by rw [ω_wordProd hU hp hq, hXY, hq])
  calc ρ.rep U p.1 * v = ρ.rep U p.1 * (ρ.rep U q.1 * ρ.repR U q.1 * v) := by rw [← cor, hv]
    _ = ρ.rep U p.1 * ρ.rep U q.1 * ρ.repR U q.1 * v := by
      rw [Matrix.mul_assoc (ρ.rep U p.1 * ρ.rep U q.1), Matrix.mul_assoc (ρ.rep U p.1) (ρ.rep U q.1),
        Matrix.mul_assoc (ρ.rep U q.1)]
    _ = v := by rw [← rep_wordProd hA hρ, e, ← cor, hv]

/-- A state whose fibre operator fixes that of `q` on the right fixes, on the right, every vector fixed by the
corner projection of `q`, on a word of read pieces. -/
theorem repR_mul_fix_cor (hA : A.Laws) (hρ : ρ.Laws C G) {U : List (Fin V.pieces)} (hU : C.LiveWord U)
    {p q : C.NMor [] U} {X Y : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hp : p.ω = opCoords U X)
    (hq : q.ω = opCoords U Y) (hYX : Y * X = Y) {κ : Type}
    {v : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) κ L.K} (hv : ρ.cor U q.1 * v = v) :
    ρ.repR U p.1 * v = v := by
  have e : wordProd q p = q := NMor.ω_injective (by rw [ω_wordProd hU hq hp, hYX, hq])
  have hc : ρ.rep U q.1 * ρ.repR U p.1 = ρ.repR U p.1 * ρ.rep U q.1 := hρ.comm U q.1 p (isOE_nmor hA q)
  calc ρ.repR U p.1 * v = ρ.repR U p.1 * (ρ.rep U q.1 * ρ.repR U q.1 * v) := by rw [← cor, hv]
    _ = ρ.repR U p.1 * ρ.rep U q.1 * ρ.repR U q.1 * v := by
      rw [Matrix.mul_assoc (ρ.repR U p.1 * ρ.rep U q.1), Matrix.mul_assoc (ρ.repR U p.1) (ρ.rep U q.1),
        Matrix.mul_assoc (ρ.rep U q.1)]
    _ = ρ.rep U q.1 * (ρ.repR U p.1 * ρ.repR U q.1) * v := by
      rw [← hc, Matrix.mul_assoc (ρ.rep U q.1) (ρ.repR U p.1)]
    _ = v := by rw [← repR_wordProd hρ, e, ← cor, hv]

/-- **The corner projection by an idempotent actual state fixes exactly the vectors fixed by its left and its right
action.** -/
theorem cor_fixed_iff_both (hA : A.Laws) (hρ : ρ.Laws C G) {U : List (Fin V.pieces)} (D : C.NMor [] U)
    (hD : wordProd D D = D) {κ : Type} (Y : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) κ L.K) :
    ρ.cor U D.1 * Y = Y ↔ ρ.rep U D.1 * Y = Y ∧ ρ.repR U D.1 * Y = Y := by
  have hc : ρ.rep U D.1 * ρ.repR U D.1 = ρ.repR U D.1 * ρ.rep U D.1 := hρ.comm U D.1 D (isOE_nmor hA D)
  have hl : ρ.rep U D.1 * ρ.rep U D.1 = ρ.rep U D.1 := by rw [← rep_wordProd hA hρ, hD]
  have hr : ρ.repR U D.1 * ρ.repR U D.1 = ρ.repR U D.1 := by rw [← repR_wordProd hρ, hD]
  constructor
  · intro h
    constructor
    · calc ρ.rep U D.1 * Y = ρ.rep U D.1 * (ρ.rep U D.1 * ρ.repR U D.1 * Y) := by rw [← cor, h]
        _ = ρ.rep U D.1 * ρ.rep U D.1 * ρ.repR U D.1 * Y := by
          rw [Matrix.mul_assoc (ρ.rep U D.1 * ρ.rep U D.1), Matrix.mul_assoc (ρ.rep U D.1) (ρ.rep U D.1),
            Matrix.mul_assoc (ρ.rep U D.1) (ρ.repR U D.1)]
        _ = Y := by rw [hl, ← cor, h]
    · calc ρ.repR U D.1 * Y = ρ.repR U D.1 * (ρ.rep U D.1 * ρ.repR U D.1 * Y) := by rw [← cor, h]
        _ = ρ.repR U D.1 * ρ.rep U D.1 * ρ.repR U D.1 * Y := by
          rw [Matrix.mul_assoc (ρ.repR U D.1 * ρ.rep U D.1), Matrix.mul_assoc (ρ.repR U D.1) (ρ.rep U D.1),
            Matrix.mul_assoc (ρ.rep U D.1) (ρ.repR U D.1)]
        _ = ρ.rep U D.1 * (ρ.repR U D.1 * ρ.repR U D.1) * Y := by
          rw [← hc, Matrix.mul_assoc (ρ.rep U D.1) (ρ.repR U D.1) (ρ.repR U D.1)]
        _ = Y := by rw [hr, ← cor, h]
  · rintro ⟨h1, h2⟩
    rw [cor, Matrix.mul_assoc, h2, h1]

/-- **The corner projection by a state absorbed on both sides by `q` is absorbed by that of `q`**: if `p q = q` and
`q p = q`, then `cor p * cor q = cor q`. -/
theorem cor_mul_cor (hA : A.Laws) (hρ : ρ.Laws C G) {U : List (Fin V.pieces)} {p q : C.NMor [] U}
    (hl : wordProd p q = q) (hr : wordProd q p = q) : ρ.cor U p.1 * ρ.cor U q.1 = ρ.cor U q.1 := by
  have hc : ρ.rep U q.1 * ρ.repR U p.1 = ρ.repR U p.1 * ρ.rep U q.1 := hρ.comm U q.1 p (isOE_nmor hA q)
  calc ρ.cor U p.1 * ρ.cor U q.1 = ρ.rep U p.1 * (ρ.repR U p.1 * ρ.rep U q.1) * ρ.repR U q.1 := by
        simp only [cor, Matrix.mul_assoc]
    _ = ρ.rep U p.1 * ρ.rep U q.1 * (ρ.repR U p.1 * ρ.repR U q.1) := by
        rw [← hc]
        simp only [Matrix.mul_assoc]
    _ = ρ.rep U q.1 * ρ.repR U q.1 := by rw [← rep_wordProd hA hρ, ← repR_wordProd hρ, hl, hr]

/-- **The corner projection by `q` absorbs, on the right, that of a state absorbed on both sides by `q`.** -/
theorem cor_mul_cor_right (hA : A.Laws) (hρ : ρ.Laws C G) {U : List (Fin V.pieces)} {p q : C.NMor [] U}
    (hl : wordProd p q = q) (hr : wordProd q p = q) : ρ.cor U q.1 * ρ.cor U p.1 = ρ.cor U q.1 := by
  have hc : ρ.rep U p.1 * ρ.repR U q.1 = ρ.repR U q.1 * ρ.rep U p.1 := hρ.comm U p.1 q (isOE_nmor hA p)
  calc ρ.cor U q.1 * ρ.cor U p.1 = ρ.rep U q.1 * (ρ.repR U q.1 * ρ.rep U p.1) * ρ.repR U p.1 := by
        simp only [cor, Matrix.mul_assoc]
    _ = ρ.rep U q.1 * ρ.rep U p.1 * (ρ.repR U q.1 * ρ.repR U p.1) := by
        rw [← hc]
        simp only [Matrix.mul_assoc]
    _ = ρ.rep U q.1 * ρ.repR U q.1 := by rw [← rep_wordProd hA hρ, ← repR_wordProd hρ, hr, hl]

/-- **The corner projection fixes the left action of an open-end element followed by that of an idempotent actual
state, on a vector fixed by the corner projection.** -/
theorem cor_rep_mul_fixed (hA : A.Laws) (hρ : ρ.Laws C G) {U : List (Fin V.pieces)} (D : C.NMor [] U)
    (hD : wordProd D D = D) {x : A.St U} (hx : A.IsOE U x) {κ : Type}
    {v : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) κ L.K} (hv : ρ.cor U D.1 * v = v) :
    ρ.cor U D.1 * (ρ.rep U D.1 * (ρ.rep U x * v)) = ρ.rep U D.1 * (ρ.rep U x * v) := by
  have hvR := ((cor_fixed_iff_both hA hρ D hD v).mp hv).2
  have hcD : ρ.rep U D.1 * ρ.repR U D.1 = ρ.repR U D.1 * ρ.rep U D.1 := hρ.comm U D.1 D (isOE_nmor hA D)
  have hcx : ρ.rep U x * ρ.repR U D.1 = ρ.repR U D.1 * ρ.rep U x := hρ.comm U x D hx
  have hcD' : ∀ Z : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) κ L.K,
      ρ.repR U D.1 * (ρ.rep U D.1 * Z) = ρ.rep U D.1 * (ρ.repR U D.1 * Z) := fun Z => by
    rw [← Matrix.mul_assoc (ρ.repR U D.1) (ρ.rep U D.1) Z, ← hcD, Matrix.mul_assoc]
  have hcx' : ∀ Z : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) κ L.K,
      ρ.repR U D.1 * (ρ.rep U x * Z) = ρ.rep U x * (ρ.repR U D.1 * Z) := fun Z => by
    rw [← Matrix.mul_assoc (ρ.repR U D.1) (ρ.rep U x) Z, ← hcx, Matrix.mul_assoc]
  have hl' : ∀ Z : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) κ L.K,
      ρ.rep U D.1 * (ρ.rep U D.1 * Z) = ρ.rep U D.1 * Z := fun Z => by
    rw [← Matrix.mul_assoc, ← rep_wordProd hA hρ, hD]
  rw [cor, Matrix.mul_assoc (ρ.rep U D.1) (ρ.repR U D.1), hcD', hl', hcx', hvR]

/-- **A corner projection on columns is idempotent**, on a word of read pieces. -/
theorem cor_corner_idem (hA : A.Laws) (hρ : ρ.Laws C G) {U : List (Fin V.pieces)} (hU : C.LiveWord U) {Cl : Type}
    [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (D : C.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) :
    ρ.cor U D.1 * ρ.cor U D.1 = ρ.cor U D.1 :=
  cor_mul_cor hA hρ (wordProd_corner_self hU cls hcls D hD) (wordProd_corner_self hU cls hcls D hD)

/-- **A corner projection on columns is self-adjoint** (the class average is self-adjoint). -/
theorem cor_corner_adj (hA : A.Laws) (hρ : ρ.Laws C G) {U : List (Fin V.pieces)} {Cl : Type} [Fintype Cl]
    [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : C.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) : R.adj (ρ.cor U D.1) = ρ.cor U D.1 := by
  have hD' : D.ω = opCoords U (V.classAverageOp U cls)ᴴ := by
    rw [classAverageOp_conjTranspose U cls hcls]
    exact hD
  have hR : R.adj (ρ.repR U D.1) = ρ.repR U D.1 := (hρ.adjR U D D (V.classAverageOp U cls) hD hD').symm
  rw [cor, R.adj_mul, hR, rep_corner_adj hρ cls hcls D hD]
  exact (hρ.comm U D.1 D (isOE_nmor hA D)).symm

/-- **A class-even place permutation acts unitarily on the vectors fixed by the unit state**, on a word of read
pieces. -/
theorem adj_rep_mul_self (hA : A.Laws) (hρ : ρ.Laws C G) {U : List (Fin V.pieces)} (hU : C.LiveWord U) {Cl : Type}
    [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    {σ : Perm (Fin U.length)} (hσ : ClassEven cls σ) (S : C.NMor [] U) (hS : S.ω = opCoords U (V.permOp U σ))
    {κ : Type} {v : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) κ L.K}
    (h1 : ∀ S₁ : C.NMor [] U, S₁.ω = opCoords U 1 → ρ.rep U S₁.1 * v = v) :
    R.adj (ρ.rep U S.1) * (ρ.rep U S.1 * v) = v := by
  have hlet := letters_of_classEven U cls hcls hσ
  obtain ⟨q, -, hq⟩ := permState_exists U hU cls hcls σ⁻¹ (classEven_inv cls hσ)
  have hq' : q.ω = opCoords U (V.permOp U σ)ᴴ := by rw [hq, permOp_conjTranspose U σ hlet]
  have hadj : ρ.rep U q.1 = R.adj (ρ.rep U S.1) := hρ.adj U S q _ hS hq'
  have hlet' : ∀ i, U.get (σ⁻¹⁻¹ i) = U.get i := by simpa using letters_inv U σ hlet
  have hω : (wordProd q S).ω = opCoords U 1 := by
    rw [ω_wordProd hU hq hS, V.permOp_mul U σ σ⁻¹ hlet hlet', inv_mul_cancel, permOp_one]
  rw [← hadj, ← Matrix.mul_assoc, ← rep_wordProd hA hρ]
  exact h1 _ hω

/-- **A class-even place permutation acts unitarily on the right on the vectors fixed on the right by the unit
state**, on a word of read pieces. -/
theorem adj_repR_mul_self (hρ : ρ.Laws C G) {U : List (Fin V.pieces)} (hU : C.LiveWord U) {Cl : Type}
    [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    {σ : Perm (Fin U.length)} (hσ : ClassEven cls σ) (S : C.NMor [] U) (hS : S.ω = opCoords U (V.permOp U σ))
    {κ : Type} {v : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) κ L.K}
    (h1 : ∀ S₁ : C.NMor [] U, S₁.ω = opCoords U 1 → ρ.repR U S₁.1 * v = v) :
    R.adj (ρ.repR U S.1) * (ρ.repR U S.1 * v) = v := by
  have hlet := letters_of_classEven U cls hcls hσ
  obtain ⟨q, -, hq⟩ := permState_exists U hU cls hcls σ⁻¹ (classEven_inv cls hσ)
  have hq' : q.ω = opCoords U (V.permOp U σ)ᴴ := by rw [hq, permOp_conjTranspose U σ hlet]
  have hadj : ρ.repR U q.1 = R.adj (ρ.repR U S.1) := hρ.adjR U S q _ hS hq'
  have hlet' : ∀ i, U.get (σ⁻¹⁻¹ i) = U.get i := by simpa using letters_inv U σ hlet
  have hω : (wordProd S q).ω = opCoords U 1 := by
    rw [ω_wordProd hU hS hq, V.permOp_mul U σ⁻¹ σ hlet' hlet, mul_inv_cancel, permOp_one]
  rw [← hadj, ← Matrix.mul_assoc, ← repR_wordProd hρ]
  exact h1 _ hω

/-- **The states of the class group fix a matrix fixed by those of the class three-cycles**, for an action `Φ` of the
states that fixes the products of fixing states, on a word of read pieces. -/
theorem classGroup_fix (U : List (Fin V.pieces)) (hU : C.LiveWord U) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) {κ : Type}
    (Y : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) κ L.K)
    (Φ : C.NMor [] U → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) L.K)
    (hmul : ∀ p q : C.NMor [] U, Φ p * Y = Y → Φ q * Y = Y → Φ (wordProd p q) * Y = Y)
    (h1 : ∀ S : C.NMor [] U, S.ω = opCoords U 1 → Φ S * Y = Y)
    (hgen : ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] U, S.ω = opCoords U (V.permOp U g) → Φ S * Y = Y) :
    ∀ σ, ClassEven cls σ → ∀ S : C.NMor [] U, S.ω = opCoords U (V.permOp U σ) → Φ S * Y = Y := by
  intro σ hσ
  refine (classEven_induction cls (fun σ => (∀ i, U.get (σ⁻¹ i) = U.get i) ∧
    (∃ S : C.NMor [] U, S.ω = opCoords U (V.permOp U σ)) ∧
    ∀ S : C.NMor [] U, S.ω = opCoords U (V.permOp U σ) → Φ S * Y = Y) ?_ ?_ ?_ σ hσ).2.2
  · refine ⟨fun i => rfl, ?_, fun S hS => h1 S (by rw [hS, permOp_one])⟩
    obtain ⟨S, -, hS⟩ := permState_exists U hU cls hcls 1
      ((mem_classPerms U cls 1).mp (one_mem_classPerms U cls))
    exact ⟨S, hS⟩
  · intro g hg
    have hlet : ∀ i, g i ≠ i → U.get (g i) = U.get i := fun i hi => hcls _ _ (hg.2 i hi)
    refine ⟨fun x => ?_, ?_, hgen g hg⟩
    · exact letters_of_classEven U cls hcls (classThreeCycles_classEven cls hg) x
    · obtain ⟨S, -, hS⟩ := placedCycle U hU g hg.1 hlet
      exact ⟨S, hS⟩
  · rintro g h ⟨hlg, ⟨Sg, hSg⟩, hfg⟩ ⟨hlh, ⟨Sh, hSh⟩, hfh⟩
    have hω : (wordProd Sg Sh).ω = opCoords U (V.permOp U (g * h)) := by
      rw [ω_wordProd hU hSg hSh, V.permOp_mul U h g hlh hlg]
    refine ⟨fun i => by rw [_root_.mul_inv_rev, Perm.mul_apply, hlh, hlg], ⟨_, hω⟩, fun S hS => ?_⟩
    have hSeq : S = wordProd Sg Sh := NMor.ω_injective (hS.trans hω.symm)
    rw [hSeq]
    exact hmul Sg Sh (hfg Sg hSg) (hfh Sh hSh)

/-- **The corner projection is the average of the states of the class group**, an affine combination, on a word of
read pieces. -/
theorem corner_avg (U : List (Fin V.pieces)) (hU : C.LiveWord U) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : C.NMor [] U)
    (hD : D.ω = opCoords U (V.classAverageOp U cls)) :
    ∃ S : Perm (Fin U.length) → C.NMor [] U,
      (∀ σ ∈ V.classPerms U cls, (S σ).ω = opCoords U (V.permOp U σ)) ∧
      D.1 = ∑ σ ∈ V.classPerms U cls, ((V.classPerms U cls).card : L.K)⁻¹ • (S σ).1 ∧
      ∑ _σ ∈ V.classPerms U cls, ((V.classPerms U cls).card : L.K)⁻¹ = 1 := by
  classical
  have hex : ∀ σ, ∃ S : C.NMor [] U, σ ∈ V.classPerms U cls → S.ω = opCoords U (V.permOp U σ) := by
    intro σ
    by_cases hσ : σ ∈ V.classPerms U cls
    · obtain ⟨S, -, hS⟩ := permState_exists U hU cls hcls σ ((mem_classPerms U cls σ).mp hσ)
      exact ⟨S, fun _ => hS⟩
    · exact ⟨D, fun h => absurd h hσ⟩
  choose S hS using hex
  have hcard : ((V.classPerms U cls).card : L.K) ≠ 0 := by
    intro h0
    have := congrArg L.complexEmbedding h0
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at this
    exact Finset.card_ne_zero_of_mem (one_mem_classPerms U cls) this
  refine ⟨S, hS, ?_, by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]⟩
  have hmem : ((V.classPerms U cls).card : L.K)⁻¹ • ∑ σ ∈ V.classPerms U cls, (S σ).1 ∈ C.actual [] U :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => (S σ).2)
  have hDsum : D = ⟨((V.classPerms U cls).card : L.K)⁻¹ • ∑ σ ∈ V.classPerms U cls, (S σ).1, hmem⟩ := by
    apply NMor.ω_injective
    rw [hD]
    change opCoords U (V.classAverageOp U cls) = C.omega [] U (cplx (((V.classPerms U cls).card : L.K)⁻¹ •
      ∑ σ ∈ V.classPerms U cls, (S σ).1))
    rw [cplx_smul, cplx_finset_sum, map_smul, map_sum, classAverageOp, opCoords_smul, opCoords_finset_sum,
      map_inv₀, map_natCast]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    exact Finset.sum_congr rfl fun σ hσ => ((hS σ hσ).symm : _)
  calc D.1 = ((V.classPerms U cls).card : L.K)⁻¹ • ∑ σ ∈ V.classPerms U cls, (S σ).1 := congrArg Subtype.val hDsum
    _ = _ := Finset.smul_sum

/-- **The corner is the common fixed space of the class three-cycles acting on both sides** in the representation
(Lemma 15.24): on a word of read pieces, a matrix `Y` fixed by the corner projection on columns is
fixed by the left and the right action of every class three-cycle state; conversely, if `Y` is fixed by both actions
of the unit state and of every class three-cycle state, it is fixed by the corner projection. -/
theorem corner_fixed_iff (hA : A.Laws) (hρ : ρ.Laws C G) (U : List (Fin V.pieces)) (hU : C.LiveWord U) {Cl : Type}
    [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j)
    (D : C.NMor [] U) (hD : D.ω = opCoords U (V.classAverageOp U cls)) {κ : Type}
    (Y : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) κ L.K)
    (h1 : ∀ S : C.NMor [] U, S.ω = opCoords U 1 → ρ.rep U S.1 * Y = Y)
    (h1R : ∀ S : C.NMor [] U, S.ω = opCoords U 1 → ρ.repR U S.1 * Y = Y) :
    ρ.cor U D.1 * Y = Y ↔
      ∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] U, S.ω = opCoords U (V.permOp U g) →
        ρ.rep U S.1 * Y = Y ∧ ρ.repR U S.1 * Y = Y := by
  classical
  rw [cor_fixed_iff_both hA hρ D (wordProd_corner_self hU cls hcls D hD)]
  constructor
  · rintro ⟨hl, hr⟩ g hg S hS
    have hgD : wordProd S D = D := by
      apply NMor.ω_injective
      rw [ω_wordProd hU hS hD, permOp_mul_classAverageOp U cls hcls (classThreeCycles_mem_classPerms U cls hg), hD]
    have hDg : wordProd D S = D := by
      apply NMor.ω_injective
      rw [ω_wordProd hU hD hS, classAverageOp_mul_permOp U cls hcls (classThreeCycles_mem_classPerms U cls hg), hD]
    constructor
    · rw [← hl, ← Matrix.mul_assoc, ← rep_wordProd hA hρ, hgD]
    · rw [← hr, ← Matrix.mul_assoc, ← repR_wordProd hρ, hDg]
  · intro hgen
    obtain ⟨S, hS, hDS, hsum⟩ := corner_avg U hU cls hcls D hD
    have havg : ∀ Φ : C.NMor [] U →
        Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) L.K,
        (∀ σ ∈ V.classPerms U cls, Φ (S σ) * Y = Y) →
        (∑ σ ∈ V.classPerms U cls, ((V.classPerms U cls).card : L.K)⁻¹ • Φ (S σ)) * Y = Y := by
      intro Φ hΦ
      calc (∑ σ ∈ V.classPerms U cls, ((V.classPerms U cls).card : L.K)⁻¹ • Φ (S σ)) * Y =
            ∑ σ ∈ V.classPerms U cls, ((V.classPerms U cls).card : L.K)⁻¹ • (Φ (S σ) * Y) := by
            rw [Matrix.sum_mul]
            simp only [Matrix.smul_mul]
        _ = ∑ _σ ∈ V.classPerms U cls, ((V.classPerms U cls).card : L.K)⁻¹ • Y :=
            Finset.sum_congr rfl fun σ hσ => by rw [hΦ σ hσ]
        _ = Y := by rw [← Finset.sum_smul, hsum, one_smul]
    have hallL := classGroup_fix U hU cls hcls Y (fun S => ρ.rep U S.1)
      (fun p q hp hq => by rw [rep_wordProd hA hρ, Matrix.mul_assoc, hq, hp]) h1
      (fun g hg S hS => (hgen g hg S hS).1)
    have hallR := classGroup_fix U hU cls hcls Y (fun S => ρ.repR U S.1)
      (fun p q hp hq => by rw [repR_wordProd hρ, Matrix.mul_assoc, hp, hq]) h1R
      (fun g hg S hS => (hgen g hg S hS).2)
    constructor
    · have hact : ρ.rep U D.1 = ∑ σ ∈ V.classPerms U cls, ((V.classPerms U cls).card : L.K)⁻¹ • ρ.rep U (S σ).1 := by
        rw [hDS]
        change repL hρ U _ = _
        rw [map_sum]
        simp only [map_smul]
        rfl
      rw [hact]
      exact havg (fun S => ρ.rep U S.1) fun σ hσ =>
        hallL σ ((mem_classPerms U cls σ).mp hσ) (S σ) (hS σ hσ)
    · rw [hρ.repR_affine U (V.classPerms U cls) _ S D hsum hDS]
      exact havg (fun S => ρ.repR U S.1) fun σ hσ =>
        hallR σ ((mem_classPerms U cls σ).mp hσ) (S σ) (hS σ hσ)

end ElemRep

/-! ## Chain composites on a word map -/

namespace WordMap

variable (ω : WordMap V)

/-- **A chain composite of right-linear maps of the halves is right-linear.** -/
theorem rightLinVec_chainOn (U W : List (Fin V.pieces))
    {X₁ : Matrix (R.Reg × WordIdx R.letterDim (ω.w U)) (R.Reg × Unit) L.K}
    {X₂ : Matrix (R.Reg × WordIdx R.letterDim (ω.w W)) (R.Reg × Unit) L.K}
    (h₁ : R.RightLinVec laws X₁) (h₂ : R.RightLinVec laws X₂) : R.RightLinVec laws (ω.chainOn U W X₁ X₂) :=
  VerificationData.rightLinVec_cast (ω.w_append U W) (RightLinVec.rightLinVec_chainComp laws h₁ h₂)

/-- **The chain composite of the ambient vectors of the halves of a node** is the ambient vector of the concatenated
labels on the word of the node. -/
theorem chainOn_ambVec (U W : List (Fin V.pieces)) (ps₁ ps₂ : List (ℕ × ℕ)) (h : ps₁.length = (ω.w U).length) :
    ω.chainOn U W (ambVec laws (ω.w U) ps₁) (ambVec laws (ω.w W) ps₂) =
      ambVec laws (ω.w (U ++ W)) (ps₁ ++ ps₂) := by
  have key : ∀ {w w' : List (Fin R.letters)} (e : w = w') (ps : List (ℕ × ℕ)),
      (ambVec laws w' ps).submatrix
        (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) e))) id = ambVec laws w ps := by
    intro w w' e ps
    subst e
    ext p q
    rfl
  show (R.chainComp (ambVec laws (ω.w U) ps₁) (ambVec laws (ω.w W) ps₂)).submatrix
    (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) (ω.w_append U W)))) id = _
  rw [← ambVec_append laws _ ps₁ _ ps₂ h]
  exact key (ω.w_append U W) _

/-- **The pairing of two chain composites** on the word map. -/
theorem adj_chainOn_mul_chainOn (U W : List (Fin V.pieces))
    (X₁ Y₁ : Matrix (R.Reg × WordIdx R.letterDim (ω.w U)) (R.Reg × Unit) L.K)
    (X₂ Y₂ : Matrix (R.Reg × WordIdx R.letterDim (ω.w W)) (R.Reg × Unit) L.K) :
    R.adj (ω.chainOn U W X₁ X₂) * ω.chainOn U W Y₁ Y₂ =
      R.adj X₂ * R.lineInsert (W := WordIdx R.letterDim (ω.w W)) (R.adj X₁ * Y₁) * Y₂ := by
  rw [adj_submatrix_mul_submatrix, adj_chainComp_mul_chainComp]

end WordMap

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
