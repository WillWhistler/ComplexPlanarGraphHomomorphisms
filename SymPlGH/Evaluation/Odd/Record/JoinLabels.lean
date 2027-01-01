module

public import SymPlGH.Evaluation.Odd.Record.JoinRoot
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerTablesSplit
public import SymPlGH.Evaluation.Odd.Record.PhysicalPhaseMember

@[expose] public section

attribute [local simp] Function.swap

/-!
# Families of projected ambient vectors, vector tables, and the tables of the densities

Lemma 15.24 (independent columns of the product are kept with their original ambient labels, and the retained vectors
are projections of individual ambient columns, by `P P_V = P`; the inner product of `P e_i` and a column `v` of
another basis of the same range is `⟨e_i, v⟩`).

* `ambVec`: the ambient vector of a label, the chain composite of letter basis vectors `extend δ_(r, i)` along the
  word; `labelFamily U D labs`: the ambient vectors of a list of labels cut by the action of `D`.
* `vTab f vs`: the vector tables `(f_j^* v)(t, t')` of a family at a list of vectors.
* `sqVecProgram`: the square block `∑_s A_{j t s} conj(B_{j' t' s})` of two vector blocks; on vector tables it
  prints the blocks of `Y Z^*` (`sqVec_vBlk`).
* `blocksOf_cutTree`, `blocksOf_cutCap`, `blocksOf_blockComponent`: on a family of right-linear maps fixed by the
  corner projection the blocks of the cut densities and of the block components are those of `(Π u)(Π u)^*`,
  `(Π c^*)(Π c^*)^*` and `(z u)(Π c^*)^*` (Section 15), with `Π` the projection onto the selected pieces; the
  cap system enters only through the projected vector `Π c^*`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum RightLinVec JoinCore JoinProg
open scoped BigOperators Kronecker

/-! ## The square block of two vector blocks, as a program -/

namespace JoinProg

variable {d : ℕ} (P : Presentation d) (conj : P.K →+* P.K)

local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)
local notation "K3" => listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding))
local notation "K4" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding)))

/-- The dot products of a row with the rows of a list, the row retained. -/
def dotRows : Program (List (List P.K) × List P.K) (List P.K) (prodBitEncoding KLL KL) KL :=
  (mapFramedList (P.fieldListDotProductProgram.comp (swapProduct KL KL))).comp (attachRetainedToFramedList KL KL)

/-- Running `dotRows` on rows `B` and a vector `a` gives the dot products of `a` with the rows. -/
theorem dotRows_run (B : List (List P.K)) (a : List P.K) :
    (dotRows P).run (B, a) = B.map fun b => dotL P a b := by
  simp [dotRows, dotL, Function.comp_def]

/-- **The square block of two vector blocks**: at `(j, t, j', t')`, `∑_s A[j][t][s] · conj (B[j'][t'][s])`. -/
def sqVecProgram : Program (List (List (List P.K)) × List (List (List P.K))) (Blk P.K) (prodBitEncoding K3 K3) K4 :=
  let lvlJ' : Program (List (List (List P.K)) × List P.K) (List (List P.K)) (prodBitEncoding K3 KL) KLL :=
    (mapFramedList (dotRows P)).comp (attachRetainedToFramedList KLL KL)
  let lvlT : Program (List (List P.K) × List (List (List P.K))) (List (List (List P.K))) (prodBitEncoding KLL K3) K3 :=
    (mapFramedList (lvlJ'.comp (swapProduct KL K3))).comp (attachRetainedToFramedList KL K3)
  let lvlJ : Program (List (List (List P.K)) × List (List (List P.K))) (Blk P.K) (prodBitEncoding K3 K3) K4 :=
    (mapFramedList lvlT).comp (attachRetainedToFramedList KLL K3)
  lvlJ.comp ((projectFirst K3 K3).fanout ((mapFramedList (conjRows P conj)).comp (projectSecond K3 K3)))

/-- Running the square vector program gives the dot products of each vector of `A` with the conjugated vectors of `B`.
-/
theorem sqVecProgram_run (A B : List (List (List P.K))) :
    (sqVecProgram P conj).run (A, B) =
      A.map fun Aj => Aj.map fun a => (B.map fun Bj => Bj.map fun row => row.map conj).map fun Bj' =>
        Bj'.map fun b => dotL P a b := by
  simp [sqVecProgram, dotRows_run, conjRows_run, Function.comp_def]

/-- On lists built from functions, the square vector program gives the dot products of the vectors of `A` with the
conjugated vectors of `B`. -/
theorem sqVecProgram_ofFn {n c k : ℕ} (A B : Fin n → Fin c → Fin k → P.K) :
    (sqVecProgram P conj).run (List.ofFn fun j => List.ofFn fun t => List.ofFn (A j t),
        List.ofFn fun j => List.ofFn fun t => List.ofFn (B j t)) =
      List.ofFn fun j => List.ofFn fun t => List.ofFn fun j' => List.ofFn fun t' =>
        ∑ s, A j t s * conj (B j' t' s) := by
  rw [sqVecProgram_run]
  simp [List.map_ofFn, Function.comp_def, dotL_ofFn]

end JoinProg

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## Labels and ambient vectors -/

variable (laws) in
/-- **The basis vector of a letter** at the coordinate `(r, i)` of its value (`r` numbered by
`Fintype.equivFin`): the right-linear map with value `δ_(r, i)`. -/
def letterBasisVec (a : Fin R.letters) (p : ℕ × ℕ) : Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × Unit) L.K :=
  RightLinVec.extend laws (wordPassage (R.refPassage laws) [a])
    (fun q => if ((Fintype.equivFin R.Reg) q.1).val = p.1 ∧ q.2.1.val = p.2 then 1 else 0)

variable (laws) in
/-- **The ambient vector of a label** (Lemma 15.24; the retained vectors are projections of individual ambient
columns): the chain composite of the letter basis vectors along the word. -/
def ambVec : ∀ (w : List (Fin R.letters)), List (ℕ × ℕ) → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K
  | [], _ => 1
  | a :: w, p :: ps => R.chainComp (letterBasisVec laws a p) (ambVec w ps)
  | _ :: _, [] => 0

variable (R) in
/-- **The vector block of a family at a vector**: `(f_j^* v)(t, s)`, rows `j`, then `t`, then `s`. -/
def vBlk {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (v : Matrix m (R.Reg × Unit) L.K) : List (List (List L.K)) :=
  List.ofFn fun j => List.ofFn fun t => List.ofFn fun s =>
    (R.adj (f j) * v) ((Fintype.equivFin R.Reg).symm t, ()) ((Fintype.equivFin R.Reg).symm s, ())

/-- Vector tables: one vector block for each vector. -/
abbrev VTab (K : Type) := List (List (List (List K)))

variable (R) in
/-- **The vector tables of a family** at a list of vectors. -/
def vTab {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (vs : List (Matrix m (R.Reg × Unit) L.K)) : VTab L.K :=
  vs.map (vBlk R f)

/-- The encoding of lists of labels. -/
abbrev labelsBits : BitEncoding (List (List (ℕ × ℕ))) :=
  listBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))

/-- The encoding of vector tables. -/
abbrev vtabBits (L : ExactFieldPresentation) : BitEncoding (VTab L.K) :=
  listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (recPres L).bitEncoding)))

/-- **The square of two vector blocks is the block table of `Y Z^*`.** -/
theorem sqVec_vBlk (hlaws : R.Laws) {m : Type} [Fintype m] [DecidableEq m] {n : ℕ}
    (f : Fin n → Matrix m (R.Reg × Unit) L.K) (Y Z : Matrix m (R.Reg × Unit) L.K) :
    (sqVecProgram (recPres L) R.conj).run (vBlk R f Y, vBlk R f Z) = encBlk (blocksOf R f (Y * R.adj Z)) := by
  simp only [vBlk]
  rw [sqVecProgram_ofFn]
  unfold encBlk
  refine congrArg List.ofFn (funext fun j => congrArg List.ofFn (funext fun t =>
    congrArg List.ofFn (funext fun j' => congrArg List.ofFn (funext fun t' => ?_))))
  have e : R.adj (f j) * (Y * R.adj Z) * f j' = (R.adj (f j) * Y) * R.adj (R.adj (f j') * Z) := by
    rw [R.adj_mul, R.adj_adj hlaws, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [blocksOf]
  rw [e, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [← (Fintype.equivFin R.Reg).symm.sum_comp]
  rfl

namespace VerificationData

variable {V : VerificationData R laws}

variable (V) in
/-- **The family of a list of labels**: the ambient vectors of the labels cut by the action of a state. -/
def labelFamily (U : List (Fin V.pieces)) (D : V.NMor [] U) (labs : List (List (ℕ × ℕ))) :
    Fin labs.length → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K :=
  fun j => V.stateMat U D * ambVec laws (U.map V.base) (labs.get j)

/-! ## The vectors of the tree state and of the cap system -/

end VerificationData

namespace VerShared

variable {V : VerShared R laws}

/-- **The vector `u` of the tree state** of a shaped input, read on the physical word of a word of pieces over its
word. -/
def stateVec (x : ShapedInput R) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) :
    Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K :=
  atUnit (R.regAlgebra laws) (ocast R rfl hU.symm (termOf R laws x.tree x.treeLabels))

/-- **The vector `c^*` of the cap system** of a shaped input. -/
def costateVec (x : ShapedInput R) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) :
    Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K :=
  atUnit (R.regAlgebra laws) (oadj laws (ocast R hU.symm rfl (termOf R laws x.caps x.capLabels)))

end VerShared

namespace VerificationData
open VerShared (classAverageOp costateVec opCoords stateVec)

variable {V : VerificationData R laws}

/-- **The vectors of the tree state**: `Π u`, then `z_α u` for the block idempotents. -/
def stateVecs (x : ShapedInput R) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) {a' : ℕ}
    (blockIdem : Fin (a' + 1) → R.Reg → L.K) :
    List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) :=
  (atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U) * stateVec x U hU) ::
    List.ofFn fun α => PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) (blockIdem α) * stateVec x U hU

/-- **The vector of the cap system**: `Π c^*`, the cap system read on the selected pieces. -/
def costateVecs (x : ShapedInput R) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word) :
    List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) :=
  [atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U) * costateVec x U hU]

/-! ## The tables of the densities and of the block components on a family fixed by the corner -/

/-- The state matrix of the corner cut of `y` by `D` is the product of the state matrices of `D`, `y` and `D`. -/
theorem stateMat_cornerCut (hM : V.ActMul) {U : List (Fin V.pieces)} (D y : V.NMor [] U) :
    V.stateMat U (V.cornerCut D y) = V.stateMat U D * V.stateMat U y * V.stateMat U D := by
  unfold cornerCut
  rw [stateMat_wordProd hM, stateMat_wordProd hM]

/-- The action of an actual state is cut by the component on the left. -/
theorem lc_comp_stateMat {U : List (Fin V.pieces)} (D : V.NMor [] U) :
    PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) V.comp * V.stateMat U D = V.stateMat U D := by
  have h1 : act laws V.pass U D.1 = ocut R V.comp (act laws V.pass U D.1) := by
    conv_lhs => rw [← V.actual_cut [] U D.1 D.2]
    exact V.act_ocut V.comp_central U D.1
  simp only [stateMat]
  conv_rhs => rw [h1]
  rw [PhaseMember.atU_ocut]

/-- The left multiplications commute with the action of an actual state. -/
theorem lc_stateMat_comm {U : List (Fin V.pieces)} (D : V.NMor [] U) (z : R.Reg → L.K) :
    PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) z * V.stateMat U D = V.stateMat U D * PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) z :=
  (V.obimod_act U D.2).2.1 z

/-- The left multiplications commute with the projection onto the selected pieces. -/
theorem lc_pieceProj_comm (U : List (Fin V.pieces)) (z : R.Reg → L.K) :
    PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) z * atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U) =
      atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U) * PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) z :=
  (V.obimod_pieceProj U).2.1 z

/-- The projection onto a word of pieces, placed at the unit, is self-adjoint. -/
theorem adj_pieceProj_atUnit (U : List (Fin V.pieces)) :
    R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U)) =
      atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U) := by
  rw [← atUnit_oadj, V.oadj_pieceProj]

/-- The composition operator is self-adjoint. -/
theorem adj_lc_comp (W : Type) [DecidableEq W] : R.adj (PhaseMember.lc W V.comp) = PhaseMember.lc W V.comp := by
  rw [PhaseMember.adj_lc laws, (V.avail_central _ V.comp_avail).2.2]

section Corner

variable (hA : V.ActAdj) {U : List (Fin V.pieces)} {C : Type} [Fintype C] [DecidableEq C]
  (cls : Fin U.length → C) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : V.NMor [] U)
  (hD : D.ω = opCoords U (V.classAverageOp U cls)) {n : ℕ}
  (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
  (hf : ∀ j, R.RightLinVec laws (f j) ∧ V.stateMat U D * f j = f j)

include hA hcls hD hf in
/-- The adjoint of each family member is fixed by right multiplication with the state matrix of `D`. -/
theorem adj_fam_stateMat (j : Fin n) : R.adj (f j) * V.stateMat U D = R.adj (f j) := by
  conv_lhs => rw [← stateMat_corner_adj hA cls hcls D hD]
  rw [← R.adj_mul, (hf j).2]

include hf in
/-- Each family member is fixed by left multiplication with the composition operator. -/
theorem lc_comp_fam (j : Fin n) : PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) V.comp * f j = f j := by
  rw [← (hf j).2, ← Matrix.mul_assoc, lc_comp_stateMat]

include hf in
/-- The adjoint of each family member is fixed by right multiplication with the composition operator. -/
theorem adj_fam_lc_comp (j : Fin n) : R.adj (f j) * PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) V.comp = R.adj (f j) := by
  conv_lhs => rw [← adj_lc_comp (V := V)]
  rw [← R.adj_mul, lc_comp_fam D f hf]

include hA hcls hD hf in
/-- **The corner absorbs the cut by the corner projection on both sides.** -/
theorem blocksOf_sandwich (X : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base))
    (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K) :
    blocksOf R f (V.stateMat U D * X * V.stateMat U D) = blocksOf R f X := by
  funext j j' t t'
  simp only [blocksOf]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, adj_fam_stateMat hA cls hcls D hD f hf, Matrix.mul_assoc,
    (hf j').2]

include hf in
/-- **The blocks of a compressed density** `Π (e Y Y^*) Π` on a family fixed by the corner are those of
`(Π Y)(Π Y)^*`. -/
theorem blocksOf_density (Y : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) :
    blocksOf R f (atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U) *
        (PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) V.comp * (Y * R.adj Y) * atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U))) =
      blocksOf R f ((atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U) * Y) *
        R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U) * Y)) := by
  funext j j' t t'
  simp only [blocksOf]
  have key : R.adj (f j) * (atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U) *
        (PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) V.comp * (Y * R.adj Y) *
          atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U))) =
      R.adj (f j) * ((atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U) * Y) *
        R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U) * Y)) := by
    rw [R.adj_mul, adj_pieceProj_atUnit]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (R.adj (f j)) (atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp U))
      (PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) V.comp), ← lc_pieceProj_comm, ← Matrix.mul_assoc,
      adj_fam_lc_comp D f hf]
  rw [key]

end Corner

/-- The state matrix of the tree state of a realized input is the projection onto its piece word composed with the
state of the recipe. -/
theorem stateMat_treeState_eq {P : PhaseRecipe R laws} {E : TreeEncoding P} (Rl : P.Realizes V E) (x : ShapedInput R)
    (hx : Rl.inputs x) :
    V.stateMat (Rl.pieceWord x) (Rl.treeState x) =
      atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp (Rl.pieceWord x)) *
        (PhaseMember.lc (WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) V.comp *
          (stateVec x (Rl.pieceWord x) (Rl.pieceWord_base x) * R.adj (stateVec x (Rl.pieceWord x) (Rl.pieceWord_base x))) *
          atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp (Rl.pieceWord x))) := by
  simp only [stateMat]
  rw [Rl.act_treeState x hx]
  unfold VerificationData.stateDensity stateVec
  rw [PhaseMember.atU_ocomp, PhaseMember.atU_ocomp, PhaseMember.atU_ocut, PhaseMember.atU_ocomp, atUnit_oadj]

/-- The state matrix of the capped state of a realized input is the projection onto its piece word composed with the
capped state of the recipe. -/
theorem stateMat_capState_eq {P : PhaseRecipe R laws} {E : TreeEncoding P} (Rl : P.Realizes V E) (x : ShapedInput R)
    (hx : Rl.inputs x) :
    V.stateMat (Rl.pieceWord x) (Rl.capState x) =
      atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp (Rl.pieceWord x)) *
        (PhaseMember.lc (WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) V.comp *
          (costateVec x (Rl.pieceWord x) (Rl.pieceWord_base x) *
            R.adj (costateVec x (Rl.pieceWord x) (Rl.pieceWord_base x))) *
          atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp (Rl.pieceWord x))) := by
  simp only [stateMat]
  rw [Rl.act_capState x hx]
  unfold VerificationData.costateDensity costateVec
  rw [PhaseMember.atU_ocomp, PhaseMember.atU_ocomp, PhaseMember.atU_ocut, PhaseMember.atU_ocomp, atUnit_oadj,
    R.adj_adj laws]

section Tables

variable (hM : V.ActMul) (hA : V.ActAdj) {P : PhaseRecipe R laws} {E : TreeEncoding P} (Rl : P.Realizes V E)
  (x : ShapedInput R) (hin : Rl.inputs x) {C : Type} [Fintype C] [DecidableEq C]
  (cls : Fin (Rl.pieceWord x).length → C)
  (hcls : ∀ i j, cls i = cls j → (Rl.pieceWord x).get i = (Rl.pieceWord x).get j) (D : V.NMor [] (Rl.pieceWord x))
  (hD : D.ω = opCoords (Rl.pieceWord x) (V.classAverageOp (Rl.pieceWord x) cls)) {n : ℕ}
  (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) (R.Reg × Unit) L.K)
  (hf : ∀ j, R.RightLinVec laws (f j) ∧ V.stateMat (Rl.pieceWord x) D * f j = f j)

include hM hA hin hcls hD hf in
/-- **The blocks of the cut density of the tree state** (Lemma 15.24; `D u` is computed along the trees): at an input
of the realization, on a family fixed by the corner, those of `(Π u)(Π u)^*`. -/
theorem blocksOf_cutTree :
    blocksOf R f (atUnit (R.regAlgebra laws) (act laws V.pass (Rl.pieceWord x) (V.cornerCut D (Rl.treeState x)).1)) =
      blocksOf R f ((atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp (Rl.pieceWord x)) *
          stateVec x (Rl.pieceWord x) (Rl.pieceWord_base x)) *
        R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp (Rl.pieceWord x)) *
          stateVec x (Rl.pieceWord x) (Rl.pieceWord_base x))) := by
  change blocksOf R f (V.stateMat (Rl.pieceWord x) (V.cornerCut D (Rl.treeState x))) = _
  rw [stateMat_cornerCut hM, blocksOf_sandwich hA cls hcls D hD f hf, stateMat_treeState_eq Rl x hin,
    blocksOf_density D f hf]

include hM hA hin hcls hD hf in
/-- **The blocks of the cut density of the cap system**: at an input of the realization, on a family fixed by the
corner, those of `(Π c^*)(Π c^*)^*`. -/
theorem blocksOf_cutCap :
    blocksOf R f (atUnit (R.regAlgebra laws) (act laws V.pass (Rl.pieceWord x) (V.cornerCut D (Rl.capState x)).1)) =
      blocksOf R f ((atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp (Rl.pieceWord x)) *
          costateVec x (Rl.pieceWord x) (Rl.pieceWord_base x)) *
        R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp (Rl.pieceWord x)) *
          costateVec x (Rl.pieceWord x) (Rl.pieceWord_base x))) := by
  change blocksOf R f (V.stateMat (Rl.pieceWord x) (V.cornerCut D (Rl.capState x))) = _
  rw [stateMat_cornerCut hM, blocksOf_sandwich hA cls hcls D hD f hf, stateMat_capState_eq Rl x hin,
    blocksOf_density D f hf]

include hA hcls hD hf in
/-- **The blocks of a block component** `1_z 𝔇 u c Π 𝔇` (Lemma 15.24, read on the selected pieces): on a family
fixed by the corner, those of `(z u)(Π c^*)^*`. -/
theorem blocksOf_blockComponent (z : R.Reg → L.K) :
    blocksOf R f (atUnit (R.regAlgebra laws) (cornerBlockComponent x (Rl.pieceWord x) (Rl.pieceWord_base x) D z)) =
      blocksOf R f ((PhaseMember.lc (WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) z *
          stateVec x (Rl.pieceWord x) (Rl.pieceWord_base x)) *
        R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp (Rl.pieceWord x)) *
          costateVec x (Rl.pieceWord x) (Rl.pieceWord_base x))) := by
  have hcb : atUnit (R.regAlgebra laws) (cornerBlockComponent x (Rl.pieceWord x) (Rl.pieceWord_base x) D z) =
      PhaseMember.lc (WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) z *
        (V.stateMat (Rl.pieceWord x) D * ((stateVec x (Rl.pieceWord x) (Rl.pieceWord_base x) *
          R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp (Rl.pieceWord x)) *
            costateVec x (Rl.pieceWord x) (Rl.pieceWord_base x))) * V.stateMat (Rl.pieceWord x) D)) := by
    unfold cornerBlockComponent stateVec costateVec
    rw [PhaseMember.atU_ocut, PhaseMember.atU_ocomp, PhaseMember.atU_ocomp, PhaseMember.atU_ocomp,
      PhaseMember.atU_ocomp, R.adj_mul, atUnit_oadj, R.adj_adj laws, adj_pieceProj_atUnit]
  rw [hcb]
  funext j j' t t'
  simp only [blocksOf]
  have key : R.adj (f j) * (PhaseMember.lc (WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) z *
        (V.stateMat (Rl.pieceWord x) D * ((stateVec x (Rl.pieceWord x) (Rl.pieceWord_base x) *
          R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp (Rl.pieceWord x)) *
            costateVec x (Rl.pieceWord x) (Rl.pieceWord_base x))) * V.stateMat (Rl.pieceWord x) D))) * f j' =
      R.adj (f j) * ((PhaseMember.lc (WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) z *
          stateVec x (Rl.pieceWord x) (Rl.pieceWord_base x)) *
        R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader V.comp (Rl.pieceWord x)) *
          costateVec x (Rl.pieceWord x) (Rl.pieceWord_base x))) * f j' := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (R.adj (f j)) (PhaseMember.lc _ z) (V.stateMat (Rl.pieceWord x) D),
      lc_stateMat_comm D z, ← Matrix.mul_assoc, adj_fam_stateMat hA cls hcls D hD f hf, Matrix.mul_assoc _ _ (f j'),
      (hf j').2]
  rw [key]

end Tables


end VerificationData

end SymPlGH.Evaluation.Odd.Record
