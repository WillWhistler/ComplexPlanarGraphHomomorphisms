module

public import SymPlGH.Evaluation.Odd.Record.OpFamily

/-!
# The flagged members of a family of operators and their coordinates, as a program

Lemma 15.24 (on a neutral list `C_I = D_I H_I D_I` is used with the full restricted tracial metric, keeping
independent columns of the product; an operator stored by matrix elements `F = B^*TB` has action matrix `G⁻¹F`).

From the block tables of a family `f` at a list of operators `X_o` (with the identity at a Gram key), the program
`OpJoin.opJoinProgram` computes, for the flagged members `h` of `f`:

* the trace matrices `F_o = (tr(h_l^* X_o h_i))_{l i}` (`opF`) and the action matrices `G⁻¹ F_o` column by column
  (`opM`);
* the Gram matrix `Q` of the operators restricted to the span of `h`,
  `Q_{o o'} = ∑_i ∑_l conj((F_o)_{l i}) (G⁻¹ F_{o'})_{l i}` (`opQ`), which is the Gram matrix of the stacked operators
  `opStack h X_o` when every `X_o` maps the span to itself (`trForm_opStack_eq`);
* its flagged columns `σ` and the coordinates `Q_σ⁻¹ (Q_{σ_k o})_k` of every operator over the flagged ones (`opK`).

`opJoinProgram_correct`: the flagged operators are the flagged columns of the Gram matrix of the stacked operators and
every operator agrees on the span of `f` with the combination of the flagged ones with the printed coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

namespace OpJoin

variable {d : ℕ} (P : Presentation d) (conj : P.K →+* P.K) (c : ℕ)

local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)
local notation "K3" => listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding))
local notation "K4" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding)))
local notation "K5" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding))))
local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "UL" => listBitEncoding unitBitEncoding

/-! ## The list functions -/

/-- **The trace matrices** of the keys on the flagged members `σ`: `F_o[l][i] = ∑_t T_o[σ_l][t][σ_i][t]`. -/
def opF (T : Tab P.K) (σ : List ℕ) : List (List (List P.K)) :=
  (List.range T.length).map fun o => σ.map fun l => σ.map fun i => gtrValue c (T[o]?.getD []) l i

/-- **The action matrices** `G⁻¹ F_o`, column by column: `M_o[i] = G⁻¹ (F_o[·][i])`. -/
def opM (Fs : List (List (List P.K))) (Γ : List (List P.K)) : List (List (List P.K)) :=
  Fs.map fun F => (List.range F.length).map fun i => (solveSquare P).run (Γ, F.map fun row => row[i]?.getD 0)

/-- **The Gram matrix of the operators on the span**: `Q[o][o'] = ∑_i ∑_l conj(F_o[l][i]) M_{o'}[i][l]`. -/
def opQ (Fs Ms : List (List (List P.K))) : List (List P.K) :=
  (List.range Fs.length).map fun o => (List.range Ms.length).map fun o' =>
    ((List.range (Fs[o]?.getD []).length).map fun i =>
      dotL P ((Fs[o]?.getD []).map fun row => conj (row[i]?.getD 0)) ((Ms[o']?.getD [])[i]?.getD [])).sum

/-- **The coordinates of every operator over the flagged ones**: `Q_σ⁻¹ (Q[σ_k][o])_k`. -/
def opK (Q : List (List P.K)) (σ : List ℕ) : List (List P.K) :=
  (List.range Q.length).map fun o =>
    (solveSquare P).run (σ.map fun k => σ.map fun k' => (Q[k]?.getD [])[k']?.getD 0,
      σ.map fun k => (Q[k]?.getD [])[o]?.getD 0)

/-! ## The programs -/

/-- The input: the tables of a family at a list of operators and the index of the Gram key. -/
abbrev OpIn (K : Type) := Tab K × ℕ

/-- The encoding of the input. -/
abbrev opInBits : BitEncoding (OpIn P.K) := prodBitEncoding K5 NB

local notation "XO" => opInBits P

/-- The input of the join core with the tables and the Gram key (no tests). -/
def coreP : Program (OpIn P.K) (CoreIn P.K) XO (coreInBits P) :=
  (projectFirst K5 NB).fanout ((constant XO NL []).fanout (projectSecond K5 NB))

/-- Running `coreP` pairs the table with the empty list and the generator index. -/
theorem coreP_run (T : Tab P.K) (gi : ℕ) : (coreP P).run (T, gi) = (T, ([], gi)) := by
  simp [coreP]

/-- **The trace matrices** (`opF`) of the keys on the flagged members. -/
def fP : Program (OpIn P.K) (List (List (List P.K))) XO K3 :=
  let E1 := prodBitEncoding NB XO
  let E2 := prodBitEncoding NB E1
  let E3 := prodBitEncoding NB E2
  let E4 := prodBitEncoding NB E3
  -- context (t, (i, (l, (o, x))))
  let x4 : Program (ℕ × (ℕ × (ℕ × (ℕ × OpIn P.K)))) (OpIn P.K) E4 XO :=
    (projectSecond NB XO).comp ((projectSecond NB E1).comp ((projectSecond NB E2).comp (projectSecond NB E3)))
  let o4 : Program (ℕ × (ℕ × (ℕ × (ℕ × OpIn P.K)))) ℕ E4 NB :=
    (projectFirst NB XO).comp ((projectSecond NB E1).comp ((projectSecond NB E2).comp (projectSecond NB E3)))
  let l4 : Program (ℕ × (ℕ × (ℕ × (ℕ × OpIn P.K)))) ℕ E4 NB :=
    (projectFirst NB E1).comp ((projectSecond NB E2).comp (projectSecond NB E3))
  let i4 : Program (ℕ × (ℕ × (ℕ × (ℕ × OpIn P.K)))) ℕ E4 NB := (projectFirst NB E2).comp (projectSecond NB E3)
  let t4 : Program (ℕ × (ℕ × (ℕ × (ℕ × OpIn P.K)))) ℕ E4 NB := projectFirst NB E3
  let blk4 := (getAt K4 []).comp (o4.fanout ((projectFirst K5 NB).comp x4))
  let tEntry := (blkAtProgram P).comp ((l4.fanout (t4.fanout (i4.fanout t4))).fanout blk4)
  let entry3 := P.fieldListSum.comp (mapOver (constant E3 NL (List.range c)) tEntry)
  let x2 : Program (ℕ × (ℕ × OpIn P.K)) (OpIn P.K) E2 XO := (projectSecond NB XO).comp (projectSecond NB E1)
  let row2 := mapOver ((s1Program P c).comp ((coreP P).comp x2)) entry3
  let x1 : Program (ℕ × OpIn P.K) (OpIn P.K) E1 XO := projectSecond NB XO
  let mat1 := mapOver ((s1Program P c).comp ((coreP P).comp x1)) row2
  mapOver ((rangeLen K4).comp (projectFirst K5 NB)) mat1

/-- Running `fP` computes the flagged operator coordinates `opF`. -/
theorem fP_run (T : Tab P.K) (gi : ℕ) :
    (fP P c).run (T, gi) = opF P c T ((s1Program P c).run (T, ([], gi))) := by
  simp [fP, opF, coreP_run, gtrValue]

/-- **The action matrices** (`opM`) from the trace matrices and the Gram matrix of the flagged members. -/
def mP : Program (List (List (List P.K)) × List (List P.K)) (List (List (List P.K))) (prodBitEncoding K3 KLL) K3 :=
  let Y := prodBitEncoding K3 KLL
  let Y1 := prodBitEncoding KLL Y
  let Y2 := prodBitEncoding NB Y1
  -- context (i, (F, y))
  let F2 : Program (ℕ × (List (List P.K) × (List (List (List P.K)) × List (List P.K)))) (List (List P.K)) Y2 KLL :=
    (projectFirst KLL Y).comp (projectSecond NB Y1)
  let Γ2 : Program (ℕ × (List (List P.K) × (List (List (List P.K)) × List (List P.K)))) (List (List P.K)) Y2 KLL :=
    (projectSecond K3 KLL).comp ((projectSecond KLL Y).comp (projectSecond NB Y1))
  let col2 : Program _ (List P.K) Y2 KL :=
    mapOver F2 ((getAt KB 0).comp (((projectFirst NB Y1).comp (projectSecond KL Y2)).fanout (projectFirst KL Y2)))
  let sol2 := (solveSquare P).comp (Γ2.fanout col2)
  let F1 : Program (List (List P.K) × (List (List (List P.K)) × List (List P.K))) (List (List P.K)) Y1 KLL :=
    projectFirst KLL Y
  let mat1 := mapOver ((rangeLen KL).comp F1) sol2
  mapOver (projectFirst K3 KLL) mat1

/-- Running `mP` computes the member matrix `opM`. -/
theorem mProgram_run (Fs : List (List (List P.K))) (Γ : List (List P.K)) :
    (mP P).run (Fs, Γ) = opM P Fs Γ := by
  simp [mP, opM]

/-- **The Gram matrix of the operators on the span** (`opQ`) from the trace and the action matrices. -/
def qP : Program (List (List (List P.K)) × List (List (List P.K))) (List (List P.K)) (prodBitEncoding K3 K3) KLL :=
  let Y := prodBitEncoding K3 K3
  let Y1 := prodBitEncoding NB Y
  let Y2 := prodBitEncoding NB Y1
  let Y3 := prodBitEncoding NB Y2
  -- context (i, (o', (o, y)))
  let y3 : Program (ℕ × (ℕ × (ℕ × (List (List (List P.K)) × List (List (List P.K)))))) _ Y3 Y :=
    (projectSecond NB Y).comp ((projectSecond NB Y1).comp (projectSecond NB Y2))
  let o3 : Program (ℕ × (ℕ × (ℕ × (List (List (List P.K)) × List (List (List P.K)))))) ℕ Y3 NB :=
    (projectFirst NB Y).comp ((projectSecond NB Y1).comp (projectSecond NB Y2))
  let o'3 : Program (ℕ × (ℕ × (ℕ × (List (List (List P.K)) × List (List (List P.K)))))) ℕ Y3 NB :=
    (projectFirst NB Y1).comp (projectSecond NB Y2)
  let i3 : Program (ℕ × (ℕ × (ℕ × (List (List (List P.K)) × List (List (List P.K)))))) ℕ Y3 NB := projectFirst NB Y2
  let Fo3 := (getAt KLL []).comp (o3.fanout ((projectFirst K3 K3).comp y3))
  let Mo'3 := (getAt KLL []).comp (o'3.fanout ((projectSecond K3 K3).comp y3))
  let col3 : Program _ (List P.K) Y3 KL :=
    mapOver Fo3 ((Phase.Solve.conjProgram P conj).comp ((getAt KB 0).comp
      (((projectFirst NB Y2).comp (projectSecond KL Y3)).fanout (projectFirst KL Y3))))
  let mrow3 := (getAt KL []).comp (i3.fanout Mo'3)
  let term3 := P.fieldListDotProductProgram.comp (col3.fanout mrow3)
  let y2 : Program (ℕ × (ℕ × (List (List (List P.K)) × List (List (List P.K))))) _ Y2 Y :=
    (projectSecond NB Y).comp (projectSecond NB Y1)
  let o2 : Program (ℕ × (ℕ × (List (List (List P.K)) × List (List (List P.K))))) ℕ Y2 NB :=
    (projectFirst NB Y).comp (projectSecond NB Y1)
  let Fo2 := (getAt KLL []).comp (o2.fanout ((projectFirst K3 K3).comp y2))
  let entry2 := P.fieldListSum.comp (mapOver ((rangeLen KL).comp Fo2) term3)
  let y1 : Program (ℕ × (List (List (List P.K)) × List (List (List P.K)))) _ Y1 Y := projectSecond NB Y
  let row1 := mapOver ((rangeLen KLL).comp ((projectSecond K3 K3).comp y1)) entry2
  mapOver ((rangeLen KLL).comp (projectFirst K3 K3)) row1

/-- Running `qP` computes the Gram matrix `opQ`. -/
theorem qProgram_run (Fs Ms : List (List (List P.K))) :
    (qP P conj).run (Fs, Ms) = opQ P conj Fs Ms := by
  simp [qP, opQ, dotL, Phase.Solve.conjProgram_run]

/-- **The coordinates** (`opK`) of every operator over the flagged ones, from the Gram matrix and its flags. -/
def kP : Program (List (List P.K) × List ℕ) (List (List P.K)) (prodBitEncoding KLL NL) KLL :=
  let Y := prodBitEncoding KLL NL
  let Y1 := prodBitEncoding NB Y
  let Y2 := prodBitEncoding NB Y1
  let Y3 := prodBitEncoding NB Y2
  -- the restricted Gram, context (k', (k, (o, y)))
  let y3 : Program (ℕ × (ℕ × (ℕ × (List (List P.K) × List ℕ)))) _ Y3 Y :=
    (projectSecond NB Y).comp ((projectSecond NB Y1).comp (projectSecond NB Y2))
  let k3 : Program (ℕ × (ℕ × (ℕ × (List (List P.K) × List ℕ)))) ℕ Y3 NB := (projectFirst NB Y1).comp (projectSecond NB Y2)
  let k'3 : Program (ℕ × (ℕ × (ℕ × (List (List P.K) × List ℕ)))) ℕ Y3 NB := projectFirst NB Y2
  let qkk' := (getAt KB 0).comp (k'3.fanout ((getAt KL []).comp (k3.fanout ((projectFirst KLL NL).comp y3))))
  let y2 : Program (ℕ × (ℕ × (List (List P.K) × List ℕ))) _ Y2 Y := (projectSecond NB Y).comp (projectSecond NB Y1)
  let o2 : Program (ℕ × (ℕ × (List (List P.K) × List ℕ))) ℕ Y2 NB := (projectFirst NB Y).comp (projectSecond NB Y1)
  let k2 : Program (ℕ × (ℕ × (List (List P.K) × List ℕ))) ℕ Y2 NB := projectFirst NB Y1
  let rowG2 := mapOver ((projectSecond KLL NL).comp y2) qkk'
  let rhs2 := (getAt KB 0).comp (o2.fanout ((getAt KL []).comp (k2.fanout ((projectFirst KLL NL).comp y2))))
  let y1 : Program (ℕ × (List (List P.K) × List ℕ)) _ Y1 Y := projectSecond NB Y
  let gram1 := mapOver ((projectSecond KLL NL).comp y1) rowG2
  let rhs1 := mapOver ((projectSecond KLL NL).comp y1) rhs2
  let sol1 := (solveSquare P).comp (gram1.fanout rhs1)
  mapOver ((rangeLen KL).comp (projectFirst KLL NL)) sol1

/-- Running `kP` computes the kernel coordinates `opK`. -/
theorem kP_run (Q : List (List P.K)) (σ : List ℕ) : (kP P).run (Q, σ) = opK P Q σ := by
  simp [kP, opK]

/-- **The operator join**: the flagged operators and the coordinates of every operator over them. -/
def opJoinProgram : Program (OpIn P.K) (List ℕ × List (List P.K)) XO (prodBitEncoding NL KLL) :=
  let Fs := fP P c
  let Ms := (mP P).comp (Fs.fanout ((gtrSP P c).comp (coreP P)))
  let Q := (qP P conj).comp (Fs.fanout Ms)
  let σC := (flagIdx P).comp (Q.fanout (marksOf.comp Q))
  σC.fanout ((kP P).comp (Q.fanout σC))

/-- Running the operator join program computes the flagged members of the family and their
coordinates. -/
theorem opJoinProgram_run (T : Tab P.K) (gi : ℕ) :
    (opJoinProgram P conj c).run (T, gi) =
      let Fs := opF P c T ((s1Program P c).run (T, ([], gi)))
      let Q := opQ P conj Fs (opM P Fs ((gtrSP P c).run (T, ([], gi))))
      let σC := (flagIdx P).run (Q, Q.map fun _ => ())
      (σC, opK P Q σC) := by
  simp only [opJoinProgram, Program.comp_run, Program.fanout_run, fP_run, mProgram_run, qProgram_run, kP_run, coreP_run,
    marksOf_run]

end OpJoin

/-! ## Correctness -/

section Correct

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {w : List (Fin R.letters)}

local notation "c₀" => Fintype.card R.Reg

/-- The flagged operator coordinates read off a semantic table are the trace forms of the operators
against the selected family. -/
theorem opF_semTab {k : ℕ} (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)) :
    OpJoin.opF (recPres L) c₀ (semTab R f ops) ((sel₁ (blocksOf R f 1)).map Fin.val) =
      List.ofFn fun o : Fin ops.length => List.ofFn fun l => List.ofFn fun i =>
        trForm R (VerificationData.selFam f l) (ops.get o * VerificationData.selFam f i) := by
  rw [OpJoin.opF, CapRead.semTab_eq_ofFn, List.length_ofFn, map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun o => ?_)
  rw [CapRead.ofFn_getD _ _ _ o.isLt, List.map_map, map_eq_ofFn]
  refine congrArg List.ofFn (funext fun l => ?_)
  dsimp only [Function.comp_apply]
  rw [List.map_map, map_eq_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  dsimp only [Function.comp_apply]
  exact (gtrValue_encBlk (recPres L) c₀ _ _ _).trans (gtr_blocksOf _ _ _ _)

include laws in
/-- The member coordinates are the inverse Gram matrix applied to the coordinate vectors. -/
theorem opM_eq {N n : ℕ} (h : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hli : LinearIndependent L.K h) (a : Fin N → Fin n → Fin n → L.K) :
    OpJoin.opM (recPres L) (List.ofFn fun o => List.ofFn fun l => List.ofFn fun i => a o l i)
        (List.ofFn fun i => List.ofFn (gramMat R h i)) =
      List.ofFn fun o => List.ofFn fun i => List.ofFn ((gramMat R h)⁻¹ *ᵥ fun l => a o l i) := by
  have hunit : IsUnit (gramMat R h).det := isUnit_gramMat laws h hli
  rw [OpJoin.opM, List.map_ofFn]
  refine congrArg List.ofFn (funext fun o => ?_)
  rw [Function.comp_apply, List.length_ofFn, map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [List.map_ofFn]
  have hcol : ((fun row : List L.K => row[i.val]?.getD 0) ∘ fun l => List.ofFn fun i => a o l i) =
      fun l => a o l i := funext fun l => by
    rw [Function.comp_apply, CapRead.ofFn_getD _ _ _ i.isLt]
  rw [hcol]
  exact solveSquare_ofFn (recPres L) (gramMat R h) hunit _

include laws in
/-- The Gram coordinates are the Gram matrix of the stacked operators. -/
theorem opQ_eq {N n : ℕ} (h : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hli : LinearIndependent L.K h)
    (X : Fin N → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (hB : ∀ o i, X o * h i ∈ Submodule.span L.K (Set.range h)) :
    OpJoin.opQ (recPres L) R.conj
        (List.ofFn fun o => List.ofFn fun l => List.ofFn fun i => trForm R (h l) (X o * h i))
        (List.ofFn fun o => List.ofFn fun i =>
          List.ofFn ((gramMat R h)⁻¹ *ᵥ fun l => trForm R (h l) (X o * h i))) =
      List.ofFn fun o => List.ofFn fun o' => gramMat R (fun o => opStack R h (X o)) o o' := by
  rw [OpJoin.opQ, List.length_ofFn, List.length_ofFn, map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun o => ?_)
  rw [map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun o' => ?_)
  rw [CapRead.ofFn_getD _ _ _ o.isLt, CapRead.ofFn_getD _ _ _ o'.isLt, List.length_ofFn, sum_range_eq]
  simp only [Fin.eta]
  rw [show gramMat R (fun o => opStack R h (X o)) o o' = trForm R (opStack R h (X o)) (opStack R h (X o')) from rfl,
    trForm_opStack_eq laws h hli (X o) (X o') (hB o')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CapRead.ofFn_getD _ _ _ i.isLt, List.map_ofFn]
  have hcol : ((fun row : List L.K => R.conj (row[i.val]?.getD 0)) ∘ fun l => List.ofFn fun i =>
      trForm R (h l) (X o * h i)) = fun l => R.conj (trForm R (h l) (X o * h i)) := funext fun l => by
    rw [Function.comp_apply, CapRead.ofFn_getD _ _ _ i.isLt]
  rw [hcol, dotL_ofFn]

/-- The flag indices of a Gram matrix are the selected indices of the blocks of the family. -/
theorem flagIdx_gram {N : ℕ} {m : Type} [Fintype m] [DecidableEq m] (Y : Fin N → Matrix m (R.Reg × Unit) L.K) :
    (flagIdx (recPres L)).run (List.ofFn fun o => List.ofFn fun o' => gramMat R Y o o',
      (List.ofFn fun o => List.ofFn fun o' => gramMat R Y o o').map fun _ => ()) =
        (sel₁ (blocksOf R Y 1)).map Fin.val := by
  have hm : (List.ofFn fun o => List.ofFn fun o' => gramMat R Y o o').map (fun _ => ()) = List.replicate N () := by
    simp [List.map_ofFn, Function.comp_def, List.ofFn_const]
  rw [hm]
  have := flagIdx_ofFn (recPres L) (gramMat R Y)
  rw [this, sel₁, gtr_blocksOf_one]
  rfl

include laws in
/-- The kernel coordinates are the inverse Gram matrix of the selected family applied to the trace
forms. -/
theorem opK_eq {N : ℕ} {m : Type} [Fintype m] [DecidableEq m] (Y : Fin N → Matrix m (R.Reg × Unit) L.K) :
    OpJoin.opK (recPres L) (List.ofFn fun o => List.ofFn fun o' => gramMat R Y o o')
        ((sel₁ (blocksOf R Y 1)).map Fin.val) =
      List.ofFn fun o => List.ofFn ((gramMat R (VerificationData.selFam Y))⁻¹ *ᵥ
        fun k => trForm R (VerificationData.selFam Y k) (Y o)) := by
  have hunit : IsUnit (gramMat R (VerificationData.selFam Y)).det :=
    isUnit_gramMat laws _ (VerificationData.linearIndependent_selFam Y)
  rw [OpJoin.opK, List.length_ofFn, map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun o => ?_)
  have hσ : ∀ s : Fin (sel₁ (blocksOf R Y 1)).length,
      ((sel₁ (blocksOf R Y 1)).map Fin.val)[s.val]?.getD 0 = ((sel₁ (blocksOf R Y 1)).get s).val := fun s => by
    simp
  have hG : ((sel₁ (blocksOf R Y 1)).map Fin.val).map (fun k =>
      ((sel₁ (blocksOf R Y 1)).map Fin.val).map fun k' =>
        ((List.ofFn fun o => List.ofFn fun o' => gramMat R Y o o')[k]?.getD [])[k']?.getD 0) =
      List.ofFn fun s => List.ofFn (gramMat R (VerificationData.selFam Y) s) := by
    rw [List.map_map, map_eq_ofFn]
    refine congrArg List.ofFn (funext fun s => ?_)
    rw [Function.comp_apply, List.map_map, map_eq_ofFn]
    refine congrArg List.ofFn (funext fun s' => ?_)
    rw [Function.comp_apply, CapRead.ofFn_getD _ _ _ (Fin.isLt _), CapRead.ofFn_getD _ _ _ (Fin.isLt _)]
    simp only [Fin.eta]
    rfl
  have hr : ((sel₁ (blocksOf R Y 1)).map Fin.val).map (fun k =>
      ((List.ofFn fun o => List.ofFn fun o' => gramMat R Y o o')[k]?.getD [])[o.val]?.getD 0) =
      List.ofFn fun s => trForm R (VerificationData.selFam Y s) (Y o) := by
    rw [List.map_map, map_eq_ofFn]
    refine congrArg List.ofFn (funext fun s => ?_)
    rw [Function.comp_apply, CapRead.ofFn_getD _ _ _ (Fin.isLt _), CapRead.ofFn_getD _ _ _ o.isLt]
    simp only [Fin.eta]
    rfl
  rw [hG, hr]
  convert solveSquare_ofFn (recPres L) (gramMat R (VerificationData.selFam Y)) hunit
    (fun s => trForm R (VerificationData.selFam Y s) (Y o)) using 2

include laws in
/-- **The operator join** (Lemma 15.24, the restricted tracial metric; Lemma 15.24, the action matrix $G^{-1}F$): from
the block tables of a family `f` at operators `X_o` that map the span of `f` to itself, with the identity at the Gram
key, the program prints the flagged columns of the Gram matrix of the stacked operators `opStack h X_o` (`h` the
flagged members of `f`) and the coordinates of every stacked operator over the flagged ones. -/
theorem opJoinProgram_correct {k : ℕ} (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K))
    (gram : Fin ops.length) (hgram : ops.get gram = 1)
    (hB : ∀ o, ∀ X ∈ Submodule.span L.K (Set.range f), ops.get o * X ∈ Submodule.span L.K (Set.range f)) :
    (OpJoin.opJoinProgram (recPres L) R.conj c₀).run (semTab R f ops, gram.val) =
      ((sel₁ (blocksOf R (fun o => opStack R (VerificationData.selFam f) (ops.get o)) 1)).map Fin.val,
        List.ofFn fun o => List.ofFn
          ((gramMat R (VerificationData.selFam fun o => opStack R (VerificationData.selFam f) (ops.get o)))⁻¹ *ᵥ
            fun k => trForm R (VerificationData.selFam (fun o => opStack R (VerificationData.selFam f) (ops.get o)) k)
              (opStack R (VerificationData.selFam f) (ops.get o)))) := by
  let Bs : Fin ops.length → Blocks L.K c₀ k := fun o => blocksOf R f (ops.get o)
  have hcore : (semTab R f ops, (([] : List ℕ), gram.val)) =
      coreIn (recPres L) c₀ Bs ([] : List (Fin ops.length)) gram := by
    rw [CapRead.semTab_eq_ofFn]
    rfl
  have hBg : Bs gram = blocksOf R f 1 := by simp only [Bs, hgram]
  have hsel : (s1Program (recPres L) c₀).run (semTab R f ops, ([], gram.val)) = (sel₁ (blocksOf R f 1)).map Fin.val := by
    rw [hcore, s1Program_run', hBg]
  have hgam : (gtrSP (recPres L) c₀).run (semTab R f ops, ([], gram.val)) =
      List.ofFn fun i => List.ofFn (gramMat R (VerificationData.selFam f) i) := by
    rw [hcore, gtrSP_run', hBg]
    refine congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun i' => ?_))
    rw [gtr_blocksOf_one]
    rfl
  have hli := VerificationData.linearIndependent_selFam f
  have hspan := VerificationData.span_selFam (laws := laws) f
  have hB' : ∀ o i, ops.get o * VerificationData.selFam f i ∈
      Submodule.span L.K (Set.range (VerificationData.selFam f)) := by
    intro o i
    rw [hspan]
    exact hB o _ (Submodule.subset_span ⟨_, rfl⟩)
  rw [OpJoin.opJoinProgram_run]
  dsimp only
  rw [hsel, opF_semTab, hgam, opM_eq laws _ hli, opQ_eq laws _ hli (fun o => ops.get o) hB', flagIdx_gram,
    opK_eq laws]

end Correct

end SymPlGH.Evaluation.Odd.Record
