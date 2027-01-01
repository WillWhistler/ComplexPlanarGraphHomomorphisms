module

public import SymPlGH.Evaluation.Odd.Record.PhaseTablesAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tables of the densities and of the block components at a member

Lemma 15.24 (the retained vectors are projections of individual ambient columns, by `P P_V = P`; the inner product of
`P e_i` and a column `v` of another basis of the same range is `⟨e_i, v⟩`).

At a member `C` of the phase calculation over an abstract action:

* `PhaseComp.Realizes.act_treeState`, `act_capState`: at an input of the realization the tree state and the cup state
  of the realization condition act as the compressed densities of the tree and of the cap system.
* `PhaseComp.stateMat_cornerCut`: with the product law the cut `D y D` acts as the product of the actions.
* `PhaseComp.lc_comp_stateMat`, `lc_stateMat_comm`, `lc_pieceProj_comm`, `oadj_pieceProj`: the action of an actual
  state is cut by the member on the left and commutes with the left multiplications; the projection onto the selected
  pieces at the member is a self-adjoint bimodule map.
* On a family `f` of right-linear maps fixed by the action of a corner state `D` acting self-adjointly:
  `blocksOf_sandwich` (the blocks of `𝔇 X 𝔇` are those of `X`), `blocksOf_density` (the blocks of a compressed
  density `Π (e Y Y^*) Π` are those of `(Π Y)(Π Y)^*`), and at an input of the realization `blocksOf_cutTree`,
  `blocksOf_cutCap`, `blocksOf_blockComponent`: the blocks of the cut densities of the tree state and of the cup state
  and of the block components are those of `(Π u)(Π u)^*`, `(Π c^*)(Π c^*)^*` and `(z u)(Π c^*)^*` (Lemma 15.24);
  the cap system enters only through the projected vector `Π c^*`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinCore
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerShared (stateVec costateVec)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

namespace Realizes

variable {P : PhaseRecipe R laws} {E : TreeEncoding P} (Rl : C.Realizes P E)

/-- **The tree state of the realization condition acts as the compressed density of the tree** at an
input of the realization. -/
theorem act_treeState (x : ShapedInput R) (hx : Rl.inputs x) :
    A.act (Rl.pieceWord x) (Rl.treeState x).1 =
      C.stateDensity (Rl.pieceWord x) (ocast R rfl (Rl.input_base hx).symm (termOf R laws x.tree x.treeLabels)) := by
  have h : (Rl.treeState x).1 = Classical.choose (Rl.tree_spans x hx) := by
    unfold treeState
    simp only [hx, ↓reduceDIte]
  rw [h]
  exact (Classical.choose_spec (Rl.tree_spans x hx)).2.1

/-- **The cup state of the realization condition acts as the compressed density of the cap system**
at an input of the realization. -/
theorem act_capState (x : ShapedInput R) (hx : Rl.inputs x) :
    A.act (Rl.pieceWord x) (Rl.capState x).1 =
      C.costateDensity (Rl.pieceWord x)
        (ocast R (Rl.input_base hx).symm rfl (termOf R laws x.caps x.capLabels)) := by
  have h : (Rl.capState x).1 = Classical.choose (Rl.cap_spans x hx) := by
    unfold capState
    simp only [hx, ↓reduceDIte]
  rw [h]
  exact (Classical.choose_spec (Rl.cap_spans x hx)).2.1

end Realizes

/-- **The cut by a state on both sides acts as the product of the actions** (the product law). -/
theorem stateMat_cornerCut (hAL : C.ActionLaws) {U : List (Fin V.pieces)} (D y : C.NMor [] U) :
    stateMat U (cornerCut D y) = stateMat U D * stateMat U y * stateMat U D := by
  simp only [stateMat, cornerCut]
  rw [hAL.act_wordProd, hAL.act_wordProd, PhaseMember.atU_ocomp, PhaseMember.atU_ocomp]

/-- **The action of an actual state is cut by the member on the left.** -/
theorem lc_comp_stateMat (hA : A.Laws) {U : List (Fin V.pieces)} (D : C.NMor [] U) :
    PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) C.comp * stateMat U D = stateMat U D := by
  have h1 : A.act U D.1 = ocut R C.comp (A.act U D.1) := by
    conv_lhs => rw [← C.actual_cut [] U D.1 D.2]
    exact hA.act_ocut U C.comp_central D.1
  simp only [stateMat]
  conv_rhs => rw [h1]
  rw [PhaseMember.atU_ocut]

/-- **The left multiplications commute with the action of an actual state.** -/
theorem lc_stateMat_comm (hA : A.Laws) {U : List (Fin V.pieces)} (D : C.NMor [] U) (z : R.Reg → L.K) :
    PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) z * stateMat U D =
      stateMat U D * PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) z :=
  (hA.obimod_act U D.1 (C.actual_bimodule D.1 D.2)).2.1 z

variable (C) in
/-- **The left multiplications commute with the projection onto the selected pieces** at the member. -/
theorem lc_pieceProj_comm (U : List (Fin V.pieces)) (z : R.Reg → L.K) :
    PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) z *
        atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) =
      atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) *
        PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) z :=
  (obimod_ocut C.comp_central (V.obimod_readerWord U)).2.1 z

variable (C) in
/-- **The projection onto the selected pieces at the member is self-adjoint** (Lemma 15.17: the readers are
self-adjoint projections, the member a self-adjoint central idempotent). -/
theorem oadj_pieceProj (U : List (Fin V.pieces)) :
    oadj laws (pieceProj laws V.reader C.comp U) = pieceProj laws V.reader C.comp U :=
  V.oadj_pieceProj_at C.comp_central C.comp_star U

variable (C) in
/-- The projection onto a word of pieces, placed at the unit, is self-adjoint. -/
theorem adj_pieceProj_atUnit (U : List (Fin V.pieces)) :
    R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U)) =
      atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) := by
  rw [← atUnit_oadj, oadj_pieceProj C U]

variable (C) in
/-- The composition operator of the member is self-adjoint. -/
theorem adj_lc_comp (W : Type) [DecidableEq W] : R.adj (PhaseMember.lc W C.comp) = PhaseMember.lc W C.comp := by
  rw [PhaseMember.adj_lc laws, C.comp_star]

section Corner

variable (hA : A.Laws) {U : List (Fin V.pieces)} (D : C.NMor [] U)
  (hadj : R.adj (stateMat U D) = stateMat U D) {n : ℕ}
  (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
  (hf : ∀ j, R.RightLinVec laws (f j) ∧ stateMat U D * f j = f j)

include hadj hf in
/-- The adjoint of each family member is fixed by right multiplication with the state matrix of `D`. -/
theorem adj_fam_stateMat (j : Fin n) : R.adj (f j) * stateMat U D = R.adj (f j) := by
  conv_lhs => rw [← hadj]
  rw [← R.adj_mul, (hf j).2]

include hA hf in
/-- Each family member is fixed by left multiplication with the composition operator. -/
theorem lc_comp_fam (j : Fin n) : PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) C.comp * f j = f j := by
  rw [← (hf j).2, ← Matrix.mul_assoc, lc_comp_stateMat hA]

include hA hf in
/-- The adjoint of each family member is fixed by right multiplication with the composition operator. -/
theorem adj_fam_lc_comp (j : Fin n) :
    R.adj (f j) * PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) C.comp = R.adj (f j) := by
  conv_lhs => rw [← adj_lc_comp C]
  rw [← R.adj_mul, lc_comp_fam hA D f hf]

include hadj hf in
/-- **The corner absorbs the cut by the corner projection on both sides.** -/
theorem blocksOf_sandwich (X : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base))
    (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K) :
    blocksOf R f (stateMat U D * X * stateMat U D) = blocksOf R f X := by
  funext j j' t t'
  simp only [blocksOf]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, adj_fam_stateMat D hadj f hf, Matrix.mul_assoc, (hf j').2]

include hA hf in
/-- **The blocks of a compressed density** `Π (e Y Y^*) Π` on a family fixed by the corner are those of
`(Π Y)(Π Y)^*`. -/
theorem blocksOf_density (Y : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K) :
    blocksOf R f (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) *
        (PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) C.comp * (Y * R.adj Y) *
          atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U))) =
      blocksOf R f ((atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) * Y) *
        R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) * Y)) := by
  funext j j' t t'
  simp only [blocksOf]
  have key : R.adj (f j) * (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) *
        (PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) C.comp * (Y * R.adj Y) *
          atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U))) =
      R.adj (f j) * ((atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) * Y) *
        R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U) * Y)) := by
    rw [R.adj_mul, adj_pieceProj_atUnit C]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (R.adj (f j)) (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp U))
      (PhaseMember.lc (WordIdx R.letterDim (U.map V.base)) C.comp), ← lc_pieceProj_comm C, ← Matrix.mul_assoc,
      adj_fam_lc_comp hA D f hf]
  rw [key]

end Corner

/-- The state matrix of the tree state of a realized input is the projection onto its piece word composed with the
state of the recipe. -/
theorem stateMat_treeState_eq {P : PhaseRecipe R laws} {E : TreeEncoding P} (Rl : C.Realizes P E)
    (x : ShapedInput R) (hx : Rl.inputs x) :
    stateMat (Rl.pieceWord x) (Rl.treeState x) =
      atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp (Rl.pieceWord x)) *
        (PhaseMember.lc (WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) C.comp *
          (stateVec x (Rl.pieceWord x) (Rl.input_base hx) *
            R.adj (stateVec x (Rl.pieceWord x) (Rl.input_base hx))) *
          atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp (Rl.pieceWord x))) := by
  simp only [stateMat]
  rw [Rl.act_treeState x hx]
  unfold PhaseComp.stateDensity VerShared.stateVec
  rw [PhaseMember.atU_ocomp, PhaseMember.atU_ocomp, PhaseMember.atU_ocut, PhaseMember.atU_ocomp, atUnit_oadj]

/-- The state matrix of the capped state of a realized input is the projection onto its piece word composed with the
capped state of the recipe. -/
theorem stateMat_capState_eq {P : PhaseRecipe R laws} {E : TreeEncoding P} (Rl : C.Realizes P E)
    (x : ShapedInput R) (hx : Rl.inputs x) :
    stateMat (Rl.pieceWord x) (Rl.capState x) =
      atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp (Rl.pieceWord x)) *
        (PhaseMember.lc (WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) C.comp *
          (costateVec x (Rl.pieceWord x) (Rl.input_base hx) *
            R.adj (costateVec x (Rl.pieceWord x) (Rl.input_base hx))) *
          atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp (Rl.pieceWord x))) := by
  simp only [stateMat]
  rw [Rl.act_capState x hx]
  unfold PhaseComp.costateDensity VerShared.costateVec
  rw [PhaseMember.atU_ocomp, PhaseMember.atU_ocomp, PhaseMember.atU_ocut, PhaseMember.atU_ocomp, atUnit_oadj,
    R.adj_adj laws]

section Tables

variable (hA : A.Laws) (hAL : C.ActionLaws) {P : PhaseRecipe R laws} {E : TreeEncoding P} (Rl : C.Realizes P E)
  (x : ShapedInput R) (hin : Rl.inputs x) (D : C.NMor [] (Rl.pieceWord x))
  (hadj : R.adj (stateMat (Rl.pieceWord x) D) = stateMat (Rl.pieceWord x) D) {n : ℕ}
  (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) (R.Reg × Unit) L.K)
  (hf : ∀ j, R.RightLinVec laws (f j) ∧ stateMat (Rl.pieceWord x) D * f j = f j)

include hA hAL hin hadj hf in
/-- **The blocks of the cut density of the tree state** (Lemma 15.24; `D u` is computed along the trees): at an input
of the realization, on a family fixed by the corner acting self-adjointly, those of `(Π u)(Π u)^*`. -/
theorem blocksOf_cutTree :
    blocksOf R f (atUnit (R.regAlgebra laws) (A.act (Rl.pieceWord x) (cornerCut D (Rl.treeState x)).1)) =
      blocksOf R f ((atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp (Rl.pieceWord x)) *
          stateVec x (Rl.pieceWord x) (Rl.input_base hin)) *
        R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp (Rl.pieceWord x)) *
          stateVec x (Rl.pieceWord x) (Rl.input_base hin))) := by
  change blocksOf R f (stateMat (Rl.pieceWord x) (cornerCut D (Rl.treeState x))) = _
  rw [stateMat_cornerCut hAL, blocksOf_sandwich D hadj f hf, stateMat_treeState_eq Rl x hin,
    blocksOf_density hA D f hf]

include hA hAL hin hadj hf in
/-- **The blocks of the cut density of the cap system**: at an input of the realization, on a family fixed by the
corner acting self-adjointly, those of `(Π c^*)(Π c^*)^*`. -/
theorem blocksOf_cutCap :
    blocksOf R f (atUnit (R.regAlgebra laws) (A.act (Rl.pieceWord x) (cornerCut D (Rl.capState x)).1)) =
      blocksOf R f ((atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp (Rl.pieceWord x)) *
          costateVec x (Rl.pieceWord x) (Rl.input_base hin)) *
        R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp (Rl.pieceWord x)) *
          costateVec x (Rl.pieceWord x) (Rl.input_base hin))) := by
  change blocksOf R f (stateMat (Rl.pieceWord x) (cornerCut D (Rl.capState x))) = _
  rw [stateMat_cornerCut hAL, blocksOf_sandwich D hadj f hf, stateMat_capState_eq Rl x hin,
    blocksOf_density hA D f hf]

include hA hadj hf in
/-- **The blocks of a block component** `1_z 𝔇 u c Π 𝔇` (Lemma 15.24, read on the selected pieces): on a family
fixed by the corner acting self-adjointly, those of `(z u)(Π c^*)^*`. -/
theorem blocksOf_blockComponent (z : R.Reg → L.K) :
    blocksOf R f (atUnit (R.regAlgebra laws) (C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hin) D z)) =
      blocksOf R f ((PhaseMember.lc (WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) z *
          stateVec x (Rl.pieceWord x) (Rl.input_base hin)) *
        R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp (Rl.pieceWord x)) *
          costateVec x (Rl.pieceWord x) (Rl.input_base hin))) := by
  have hcb : atUnit (R.regAlgebra laws) (C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hin) D z) =
      PhaseMember.lc (WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) z *
        (stateMat (Rl.pieceWord x) D * ((stateVec x (Rl.pieceWord x) (Rl.input_base hin) *
          R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp (Rl.pieceWord x)) *
            costateVec x (Rl.pieceWord x) (Rl.input_base hin))) * stateMat (Rl.pieceWord x) D)) := by
    unfold cornerBlockComponent VerShared.stateVec VerShared.costateVec
    rw [PhaseMember.atU_ocut, PhaseMember.atU_ocomp, PhaseMember.atU_ocomp, PhaseMember.atU_ocomp,
      PhaseMember.atU_ocomp, R.adj_mul, atUnit_oadj, R.adj_adj laws, adj_pieceProj_atUnit C]
  rw [hcb]
  funext j j' t t'
  simp only [blocksOf]
  have key : R.adj (f j) * (PhaseMember.lc (WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) z *
        (stateMat (Rl.pieceWord x) D * ((stateVec x (Rl.pieceWord x) (Rl.input_base hin) *
          R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp (Rl.pieceWord x)) *
            costateVec x (Rl.pieceWord x) (Rl.input_base hin))) * stateMat (Rl.pieceWord x) D))) * f j' =
      R.adj (f j) * ((PhaseMember.lc (WordIdx R.letterDim ((Rl.pieceWord x).map V.base)) z *
          stateVec x (Rl.pieceWord x) (Rl.input_base hin)) *
        R.adj (atUnit (R.regAlgebra laws) (pieceProj laws V.reader C.comp (Rl.pieceWord x)) *
          costateVec x (Rl.pieceWord x) (Rl.input_base hin))) * f j' := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (R.adj (f j)) (PhaseMember.lc _ z) (stateMat (Rl.pieceWord x) D),
      lc_stateMat_comm hA D z, ← Matrix.mul_assoc, adj_fam_stateMat D hadj f hf, Matrix.mul_assoc _ _ (f j'),
      (hf j').2]
  rw [key]

end Tables

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
