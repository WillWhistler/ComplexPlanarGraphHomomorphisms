module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapReadout
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerMember

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tables of a family of projected ambient vectors, read through a corner family

Lemma 15.24 (inner products and basis changes are computed by projecting a specified
ambient vector through either tree; for changing brackets in one space, the inner product
of `P e_i` and a column `v` of another basis of the same range is `⟨e_i, v⟩`, and the resulting cross
Gram is multiplied by the inverse target Gram; the coordinate of a projected ambient vector is `G^{-1}B^*e_i`).

Let `g` be a corner family of a self-adjoint `𝔇` and `a_j` right-linear vectors. The projected vectors `𝔇 a_j` are the
combinations `∑_i λ^j_i g_{σ i}` of the flagged members of `g` with the coordinates `λ^j = projCoord g a_j`
(`sum_selFam_eq_proj`), so the block table of the family `𝔇 a_j` at any operator `X` is
`∑_{i, i'} conj(λ^j_i) λ^{j'}_{i'} (g_{σ i}^* X g_{σ i'})` (`blocksOf_proj_eq`): it is read from the tables of `g`
and its vector tables at the `a_j`. The program `CapRead.tabReadoutProgram` computes this for every key of the tables
of `g` (`tabReadoutProgram_correct`); with the ambient vectors of a list of labels it gives the tables of the family of
the labels (`tabReadoutProgram_labelFamily`), the form of the tables of the cut members of Lemma 15.24.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

/-! ## The blocks of projected vectors -/

section Blocks

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {w : List (Fin R.letters)}

include laws in
/-- **The block table of a family of projected vectors**, read through a corner family: with the coordinates
`λ^j = projCoord g a_j`, `((𝔇 a_j)^* X (𝔇 a_{j'}))(t, t') = ∑_{i, i'} conj(λ^j_i) λ^{j'}_{i'} (g_{σ i}^* X g_{σ i'})(t, t')`. -/
theorem blocksOf_proj_eq (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (hD : R.adj 𝔇 = 𝔇) {k : ℕ} (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hg : IsCornerFamily laws 𝔇 g) (ambs : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K))
    (hamb : ∀ a ∈ ambs, R.RightLinVec laws a)
    (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) :
    blocksOf R (fun j : Fin ambs.length => 𝔇 * ambs.get j) X =
      fun j j' t t' => ∑ i, ∑ i', R.conj (projCoord g (ambs.get j) i) * projCoord g (ambs.get j') i' *
        blocksOf R g X ((sel₁ (blocksOf R g 1)).get i) ((sel₁ (blocksOf R g 1)).get i') t t' := by
  have hf : (fun j : Fin ambs.length => 𝔇 * ambs.get j) =
      fun j => ∑ i, projCoord g (ambs.get j) i • VerificationData.selFam g i :=
    funext fun j => (sum_selFam_eq_proj laws 𝔇 hD g hg _ (hamb _ (List.get_mem _ _))).symm
  rw [hf, blocksOf_comb]
  rfl

end Blocks

/-! ## The program -/

namespace CapRead

variable {d : ℕ} (P : Presentation d) (conj : P.K →+* P.K) (c : ℕ)

local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)
local notation "K3" => listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding))
local notation "K4" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding)))
local notation "K5" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding))))
local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding

local notation "XR" => readInBits P

/-- **The coordinates of every vector of the vector tables** over the flagged members: for the vector block `B`,
`Γ⁻¹ (∑_t B[σ_l][t][t])_l`. -/
def coefRP : Program (ReadIn P.K) (List (List P.K)) XR KLL :=
  let X1 := prodBitEncoding K3 XR
  let X2 := prodBitEncoding NB X1
  let X3 := prodBitEncoding NB X2
  let x1 : Program (List (List (List P.K)) × ReadIn P.K) (ReadIn P.K) X1 XR := projectSecond K3 XR
  let t3 : Program (ℕ × (ℕ × (List (List (List P.K)) × ReadIn P.K))) ℕ X3 NB := projectFirst NB X2
  let l3 : Program (ℕ × (ℕ × (List (List (List P.K)) × ReadIn P.K))) ℕ X3 NB :=
    (projectFirst NB X1).comp (projectSecond NB X2)
  let B3 : Program (ℕ × (ℕ × (List (List (List P.K)) × ReadIn P.K))) (List (List (List P.K))) X3 K3 :=
    (projectFirst K3 XR).comp ((projectSecond NB X1).comp (projectSecond NB X2))
  let e3 := (getAt KB 0).comp (t3.fanout ((getAt KL []).comp (t3.fanout ((getAt KLL []).comp (l3.fanout B3)))))
  let tr2 := P.fieldListSum.comp (mapOver (constant X2 NL (List.range c)) e3)
  let rhs1 := mapOver ((selRP P c).comp x1) tr2
  let sol1 := (solveSquare P).comp (((gamRP P c).comp x1).fanout rhs1)
  mapOver (vtProgram P) sol1

/-- Running `coefRP` computes the coefficient readout. -/
theorem coefRP_run (x : ReadIn P.K) :
    (coefRP P c).run x = x.2.map fun B => (solveSquare P).run ((gamRP P c).run x,
      ((selRP P c).run x).map fun l => ((List.range c).map fun t =>
        ((B[l]?.getD [])[t]?.getD [])[t]?.getD 0).sum) := by
  simp [coefRP, vtProgram]

/-- The input of the core of the readout: the coordinates, the flagged members and the tables. -/
abbrev TabIn (K : Type) := List (List K) × (List ℕ × Tab K)

/-- The encoding of the input of the core of the readout. -/
abbrev tabInBits : BitEncoding (TabIn P.K) := prodBitEncoding KLL (prodBitEncoding NL K5)

local notation "XT" => tabInBits P

/-- **The core of the table readout**: for every key block `Bk` and indices `j, t, j', t'`,
`∑_{i, i'} conj(C[j][i]) C[j'][i'] Bk[σ_i][t][σ_{i'}][t']`. -/
def tabCoreProgram : Program (TabIn P.K) (Tab P.K) XT K5 :=
  let Z1 := prodBitEncoding K4 XT
  let Z2 := prodBitEncoding NB Z1
  let Z3 := prodBitEncoding NB Z2
  let Z4 := prodBitEncoding NB Z3
  let Z5 := prodBitEncoding NB Z4
  let Z6 := prodBitEncoding NB Z5
  let Z7 := prodBitEncoding NB Z6
  -- the context (i', (i, (t', (j', (t, (j, (Bk, (C, (σ, T)))))))))
  let d7 : Program _ (List (List (List (List P.K))) × TabIn P.K) Z7 Z1 :=
    (projectSecond NB Z1).comp ((projectSecond NB Z2).comp ((projectSecond NB Z3).comp
      ((projectSecond NB Z4).comp ((projectSecond NB Z5).comp (projectSecond NB Z6)))))
  let i'7 : Program _ ℕ Z7 NB := projectFirst NB Z6
  let i7 : Program _ ℕ Z7 NB := (projectFirst NB Z5).comp (projectSecond NB Z6)
  let t'7 : Program _ ℕ Z7 NB := (projectFirst NB Z4).comp ((projectSecond NB Z5).comp (projectSecond NB Z6))
  let j'7 : Program _ ℕ Z7 NB := (projectFirst NB Z3).comp ((projectSecond NB Z4).comp
    ((projectSecond NB Z5).comp (projectSecond NB Z6)))
  let t7 : Program _ ℕ Z7 NB := (projectFirst NB Z2).comp ((projectSecond NB Z3).comp ((projectSecond NB Z4).comp
    ((projectSecond NB Z5).comp (projectSecond NB Z6))))
  let j7 : Program _ ℕ Z7 NB := (projectFirst NB Z1).comp ((projectSecond NB Z2).comp ((projectSecond NB Z3).comp
    ((projectSecond NB Z4).comp ((projectSecond NB Z5).comp (projectSecond NB Z6)))))
  let Bk7 : Program _ (Blk P.K) Z7 K4 := (projectFirst K4 XT).comp d7
  let C7 : Program _ (List (List P.K)) Z7 KLL := (projectFirst KLL (prodBitEncoding NL K5)).comp ((projectSecond K4 XT).comp d7)
  let s7 : Program _ (List ℕ) Z7 NL :=
    (projectFirst NL K5).comp ((projectSecond KLL (prodBitEncoding NL K5)).comp ((projectSecond K4 XT).comp d7))
  let si7 := (getAt NB 0).comp (i7.fanout s7)
  let si'7 := (getAt NB 0).comp (i'7.fanout s7)
  let cji := (getAt KB 0).comp (i7.fanout ((getAt KL []).comp (j7.fanout C7)))
  let cj'i' := (getAt KB 0).comp (i'7.fanout ((getAt KL []).comp (j'7.fanout C7)))
  let blk := (blkAtProgram P).comp ((si7.fanout (t7.fanout (si'7.fanout t'7))).fanout Bk7)
  let term := P.multiplicationProgram.comp
    ((P.multiplicationProgram.comp (((Phase.Solve.conjProgram P conj).comp cji).fanout cj'i')).fanout blk)
  let s6 : Program _ (List ℕ) Z6 NL :=
    (projectFirst NL K5).comp ((projectSecond KLL (prodBitEncoding NL K5)).comp ((projectSecond K4 XT).comp
      ((projectSecond NB Z1).comp ((projectSecond NB Z2).comp ((projectSecond NB Z3).comp
        ((projectSecond NB Z4).comp (projectSecond NB Z5)))))))
  let sum6 := P.fieldListSum.comp (mapOver ((rangeLen NB).comp s6) term)
  let s5 : Program _ (List ℕ) Z5 NL :=
    (projectFirst NL K5).comp ((projectSecond KLL (prodBitEncoding NL K5)).comp ((projectSecond K4 XT).comp
      ((projectSecond NB Z1).comp ((projectSecond NB Z2).comp ((projectSecond NB Z3).comp (projectSecond NB Z4))))))
  let entry5 := P.fieldListSum.comp (mapOver ((rangeLen NB).comp s5) sum6)
  let row4 := mapOver (constant Z4 NL (List.range c)) entry5
  let C3 : Program _ (List (List P.K)) Z3 KLL := (projectFirst KLL (prodBitEncoding NL K5)).comp
    ((projectSecond K4 XT).comp ((projectSecond NB Z1).comp (projectSecond NB Z2)))
  let lvl3 := mapOver ((rangeLen KL).comp C3) row4
  let lvl2 := mapOver (constant Z2 NL (List.range c)) lvl3
  let C1 : Program _ (List (List P.K)) Z1 KLL := (projectFirst KLL (prodBitEncoding NL K5)).comp (projectSecond K4 XT)
  let lvl1 := mapOver ((rangeLen KL).comp C1) lvl2
  let T0 : Program (TabIn P.K) (Tab P.K) XT K5 :=
    (projectSecond NL K5).comp (projectSecond KLL (prodBitEncoding NL K5))
  mapOver T0 lvl1

/-- Running `gamRP` computes the Gram readout. -/
theorem gamRP_run (T : Tab P.K) (gi : ℕ) (VT : VTab P.K) :
    (gamRP P c).run ((T, gi), VT) = (gtrSP P c).run (T, ([], gi)) := by
  simp only [gamRP, Program.comp_run, coreOfProgram_run]

/-- Running `tabCoreProgram` computes the core of the table readout. -/
theorem tabCoreProgram_run (C : List (List P.K)) (σ : List ℕ) (T : Tab P.K) :
    (tabCoreProgram P conj c).run (C, (σ, T)) =
      T.map fun Bk => (List.range C.length).map fun j => (List.range c).map fun t =>
        (List.range C.length).map fun j' => (List.range c).map fun t' =>
          ((List.range σ.length).map fun i => ((List.range σ.length).map fun i' =>
            conj ((C[j]?.getD [])[i]?.getD 0) * (C[j']?.getD [])[i']?.getD 0 *
              blkAt Bk (σ[i]?.getD 0) t (σ[i']?.getD 0) t').sum).sum := by
  simp [tabCoreProgram, Phase.Solve.conjProgram_run]

/-- **The table readout**: the coordinates of the vectors of the vector tables over the flagged members of the
family, then the core. -/
def tabReadoutProgram : Program (ReadIn P.K) (Tab P.K) XR K5 :=
  (tabCoreProgram P conj c).comp ((coefRP P c).fanout ((selRP P c).fanout
    ((projectFirst K5 NB).comp (projectFirst (prodBitEncoding K5 NB) K4))))

/-- Running `tabReadoutProgram` computes the table readout. -/
theorem tabReadoutProgram_run (x : ReadIn P.K) :
    (tabReadoutProgram P conj c).run x =
      (tabCoreProgram P conj c).run ((coefRP P c).run x, ((selRP P c).run x, x.1.1)) := by
  simp only [tabReadoutProgram, Program.comp_run, Program.fanout_run, projectFirst_run]

end CapRead

/-! ## Correctness -/

section Correct

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {w : List (Fin R.letters)}

include laws in
/-- **The coordinates of a right-linear vector over the flagged members**, from the tables and the vector tables. -/
theorem solve_rhs_eq_projCoord {k : ℕ} (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K))
    (gram : Fin ops.length) (hgram : ops.get gram = 1)
    (a : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    (solveSquare (recPres L)).run ((gtrSP (recPres L) (Fintype.card R.Reg)).run (semTab R g ops, ([], gram.val)),
      ((s1Program (recPres L) (Fintype.card R.Reg)).run (semTab R g ops, ([], gram.val))).map fun l =>
        ((List.range (Fintype.card R.Reg)).map fun t =>
          (((vBlk R g a)[l]?.getD [])[t]?.getD [])[t]?.getD 0).sum) = List.ofFn (projCoord g a) := by
  let Bs : Fin ops.length → Blocks L.K (Fintype.card R.Reg) k := fun o => blocksOf R g (ops.get o)
  have hcore : (semTab R g ops, (([] : List ℕ), gram.val)) =
      coreIn (recPres L) (Fintype.card R.Reg) Bs ([] : List (Fin ops.length)) gram := by
    rw [CapRead.semTab_eq_ofFn]
    rfl
  have hBg : Bs gram = blocksOf R g 1 := by simp only [Bs, hgram]
  have hsel : (s1Program (recPres L) (Fintype.card R.Reg)).run (semTab R g ops, ([], gram.val)) =
      (sel₁ (blocksOf R g 1)).map Fin.val := by
    rw [hcore, s1Program_run', hBg]
  have hgam : (gtrSP (recPres L) (Fintype.card R.Reg)).run (semTab R g ops, ([], gram.val)) =
      List.ofFn fun i => List.ofFn (gramMat R (VerificationData.selFam g) i) := by
    rw [hcore, gtrSP_run', hBg]
    refine congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun i' => ?_))
    rw [gtr_blocksOf_one]
    rfl
  have hrhs : ((sel₁ (blocksOf R g 1)).map Fin.val).map (fun l =>
      ((List.range (Fintype.card R.Reg)).map fun t => (((vBlk R g a)[l]?.getD [])[t]?.getD [])[t]?.getD 0).sum) =
      List.ofFn fun i => trForm R (VerificationData.selFam g i) a := by
    rw [List.map_map, map_eq_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    rw [Function.comp_apply, sum_range_eq, CapRead.trForm_eq_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hl : ((sel₁ (blocksOf R g 1)).get i).val < k := ((sel₁ (blocksOf R g 1)).get i).isLt
    change (((vBlk R g a)[((sel₁ (blocksOf R g 1)).get i).val]?.getD [])[t.val]?.getD [])[t.val]?.getD 0 = _
    rw [CapRead.vBlk_getD g a _ _ _ hl t.isLt t.isLt]
  have hunit : IsUnit (gramMat R (VerificationData.selFam g)).det :=
    isUnit_gramMat laws _ (VerificationData.linearIndependent_selFam g)
  rw [hgam, hsel, hrhs, solveSquare_ofFn (recPres L) (gramMat R (VerificationData.selFam g)) hunit]
  rfl

include laws in
/-- **The table readout** (Section 15): from the tables of a corner family `g` of a self-adjoint
`𝔇` at keys whose Gram key is the identity, and its vector tables at right-linear vectors `a_j`, the program returns the
tables of the family `𝔇 a_j` at the same keys. -/
theorem tabReadoutProgram_correct (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (hD : R.adj 𝔇 = 𝔇) {k : ℕ} (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hg : IsCornerFamily laws 𝔇 g) (ambs : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K))
    (hamb : ∀ a ∈ ambs, R.RightLinVec laws a)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K))
    (gram : Fin ops.length) (hgram : ops.get gram = 1) :
    (CapRead.tabReadoutProgram (recPres L) R.conj (Fintype.card R.Reg)).run
        ((semTab R g ops, gram.val), vTab R g ambs) =
      semTab R (fun j : Fin ambs.length => 𝔇 * ambs.get j) ops := by
  have hsel : (CapRead.selRP (recPres L) (Fintype.card R.Reg)).run ((semTab R g ops, gram.val), vTab R g ambs) =
      (sel₁ (blocksOf R g 1)).map Fin.val := by
    rw [CapRead.selRP_run]
    let Bs : Fin ops.length → Blocks L.K (Fintype.card R.Reg) k := fun o => blocksOf R g (ops.get o)
    have hcore : (semTab R g ops, (([] : List ℕ), gram.val)) =
        coreIn (recPres L) (Fintype.card R.Reg) Bs ([] : List (Fin ops.length)) gram := by
      rw [CapRead.semTab_eq_ofFn]
      rfl
    have hBg : Bs gram = blocksOf R g 1 := by simp only [Bs, hgram]
    rw [hcore, s1Program_run', hBg]
  have hcoef : (CapRead.coefRP (recPres L) (Fintype.card R.Reg)).run ((semTab R g ops, gram.val), vTab R g ambs) =
      List.ofFn fun j : Fin ambs.length => List.ofFn (projCoord g (ambs.get j)) := by
    rw [CapRead.coefRP_run, CapRead.selRP_run, CapRead.gamRP_run]
    change (ambs.map (vBlk R g)).map _ = _
    rw [List.map_map, map_eq_ofFn]
    refine congrArg List.ofFn (funext fun j => ?_)
    rw [Function.comp_apply]
    convert solve_rhs_eq_projCoord laws g ops gram hgram (ambs.get j) using 4
  rw [CapRead.tabReadoutProgram_run, hcoef, hsel, CapRead.tabCoreProgram_run]
  simp only [List.length_ofFn, List.length_map]
  rw [semTab, semTab, List.map_map]
  refine List.map_congr_left fun X _ => ?_
  simp only [Function.comp_apply]
  rw [blocksOf_proj_eq laws 𝔇 hD g hg ambs hamb X]
  rw [map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun j => ?_)
  rw [map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun t => ?_)
  rw [map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun j' => ?_)
  rw [map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun t' => ?_)
  rw [sum_range_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_range_eq]
  refine Finset.sum_congr rfl fun i' _ => ?_
  have hj : (List.ofFn fun j : Fin ambs.length => List.ofFn (projCoord g (ambs.get j)))[j.val]?.getD [] =
      List.ofFn (projCoord g (ambs.get j)) := CapRead.ofFn_getD _ _ _ j.isLt
  have hj' : (List.ofFn fun j : Fin ambs.length => List.ofFn (projCoord g (ambs.get j)))[j'.val]?.getD [] =
      List.ofFn (projCoord g (ambs.get j')) := CapRead.ofFn_getD _ _ _ j'.isLt
  have hσ : ∀ i : Fin (sel₁ (blocksOf R g 1)).length,
      ((sel₁ (blocksOf R g 1)).map Fin.val)[i.val]?.getD 0 = ((sel₁ (blocksOf R g 1)).get i).val := fun i => by
    simp
  rw [hj, hj', CapRead.ofFn_getD _ _ _ i.isLt, CapRead.ofFn_getD _ _ _ i'.isLt, hσ, hσ,
    blkAt_encBlk _ _ _ _ _ (Fin.isLt _) t.isLt (Fin.isLt _) t'.isLt]

include laws in
/-- **The table readout in the family of a list of labels** (the family of `CutMemberTables`, Lemma 15.24): from the
tables of a corner family of a self-adjoint `𝔇 = stateMat U D` and its vector tables at the ambient vectors of the
labels, the program returns the tables of the family of the labels at the same keys. -/
theorem tabReadoutProgram_labelFamily (V : VerificationData R laws) (U : List (Fin V.pieces)) (D : V.NMor [] U)
    (hD : R.adj (V.stateMat U D) = V.stateMat U D) {k : ℕ}
    (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hg : IsCornerFamily laws (V.stateMat U D) g) (labs : List (List (ℕ × ℕ)))
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K))
    (gram : Fin ops.length) (hgram : ops.get gram = 1) :
    (CapRead.tabReadoutProgram (recPres L) R.conj (Fintype.card R.Reg)).run
        ((semTab R g ops, gram.val), vTab R g (labs.map (ambVec laws (U.map V.base)))) =
      semTab R (V.labelFamily U D labs) ops := by
  rw [tabReadoutProgram_correct laws (V.stateMat U D) hD g hg _
    (fun a ha => by obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp ha; exact RecordDatum.rightLinVec_ambVec laws _ ℓ)
    ops gram hgram]
  rw [semTab, semTab]
  refine List.map_congr_left fun X _ => ?_
  unfold encBlk blocksOf
  rw [List.ofFn_congr (List.length_map _)]
  refine congrArg List.ofFn (funext fun j => ?_)
  simp [VerificationData.labelFamily]

end Correct

end SymPlGH.Evaluation.Odd.Record
