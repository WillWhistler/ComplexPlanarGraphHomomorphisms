module

public import SymPlGH.Evaluation.Odd.Record.JoinLabels
public import SymPlGH.Evaluation.Odd.Record.JoinStepCorrect
public import SymPlGH.Complexity.Structured.FramedListDropPrefix

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vector table of a vector in a family of projected ambient vectors, read through a second family

Lemma 15.24 (the two trees may work in different bases of the same space: one computes inner products and
changes of basis by projecting a given ambient vector through either tree, using that a projected ambient
vector has the same inner product with a vector of the range as the unprojected one; thus $P e_i$ paired with
a column $v$ of another basis of that range gives $\langle e_i,v\rangle$, the cross Gram gets multiplied by
the inverse of the target Gram, and a projected ambient vector has coordinate $G^{-1}B^*e_i$).

Let `g` be a corner family of a self-adjoint `𝔇` and `v` a right-linear vector. The members of `g` at the flagged
columns of its trace Gram (`VerificationData.selFam`) are linearly independent and span `g`, so their trace Gram `Γ`
is invertible and `λ = Γ⁻¹ (tr(g_{σ i}^* v))_i` gives `∑ λ_i g_{σ i} = 𝔇 v` (`sum_selFam_eq_proj`). Hence for every
vector `a` the vector block of the projected vector `𝔇 a` at `v` is read from the vector blocks of `g` at `a`:
`((𝔇 a)^* v)(t, s) = ∑ λ_i conj((g_{σ i}^* a)(s, t))` (`adj_proj_mul`, `vBlk_proj_eq`).

The program `CapRead.readoutProgram` computes this from the tables of `g` with the index of its Gram key and its
vector tables at `v` followed by a list of vectors `a_j` (`readoutProgram_correct`): the result is the vector table of
the family `𝔇 a_j` at `v`. With `𝔇 = stateMat U D` and the ambient vectors of a list of labels, this is the vector
table of the family of the labels at `v` (`readoutProgram_labelFamily`), the form of the cap system table of
Lemma 15.24 with `v = Π c^*` and `g` a corner family computed along the cap tree.

* `projCoord`, `sum_selFam_eq_proj`, `adj_proj_mul`, `vBlk_proj_eq`.
* `CapRead.readoutProgram`, `readoutProgram_correct`, `readoutProgram_labelFamily`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

/-! ## The projection of a vector through a corner family -/

section Proj

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

include laws in
/-- **The trace Gram of a linearly independent family is invertible.** -/
theorem isUnit_gramMat {m : Type} [Fintype m] {k : ℕ} (h : Fin k → Matrix m (R.Reg × Unit) L.K)
    (hli : LinearIndependent L.K h) : IsUnit (gramMat R h).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  have h0 : ∀ x, gramMat R h *ᵥ x = 0 → x = 0 := by
    intro x hx
    have hz : ∑ l, x l • h l = 0 := by
      refine trForm_self_eq_zero laws _ ?_
      rw [trForm_sum_left]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun hx i
      simp only [Matrix.mulVec, dotProduct, gramMat, Matrix.of_apply, Pi.zero_apply] at this
      rw [trForm_sum_right, show ∑ l, x l * trForm R (h i) (h l) = 0 by
        rw [← this]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _, mul_zero]
    exact funext (Fintype.linearIndependent_iff.mp hli x hz)
  intro x y hxy
  exact sub_eq_zero.mp (h0 (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))

variable {w : List (Fin R.letters)}

/-- **The coordinates of the projection of a vector over the flagged members of a family**:
`λ = Γ⁻¹ (tr(g_{σ i}^* v))_i`, `Γ` the trace Gram of the flagged members. -/
def projCoord {k : ℕ} (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (v : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    Fin (sel₁ (blocksOf R g 1)).length → L.K :=
  (gramMat R (VerificationData.selFam g))⁻¹ *ᵥ fun i => trForm R (VerificationData.selFam g i) v

include laws in
/-- **The projection of a right-linear vector by the corner projection of a family is the combination of the
flagged members with the coordinates `projCoord`** (Lemma 15.24: the coordinate of a projected ambient vector is
$G^{-1}B^*e_i$). -/
theorem sum_selFam_eq_proj (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (hD : R.adj 𝔇 = 𝔇) {k : ℕ} (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hg : IsCornerFamily laws 𝔇 g) (v : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hv : R.RightLinVec laws v) :
    ∑ i, projCoord g v i • VerificationData.selFam g i = 𝔇 * v := by
  have hunit : IsUnit (gramMat R (VerificationData.selFam g)).det :=
    isUnit_gramMat laws _ (VerificationData.linearIndependent_selFam g)
  refine eq_proj_of_gram laws 𝔇 hD (VerificationData.selFam g) (fun i => (hg.1 _).2) v ?_ (projCoord g v) ?_
  · rw [VerificationData.span_selFam (laws := laws) g]
    exact hg.2 v hv
  · have h : gramMat R (VerificationData.selFam g) *ᵥ projCoord g v =
        fun i => trForm R (VerificationData.selFam g i) v := by
      unfold projCoord
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    intro i
    exact congrFun h i

include laws in
/-- **The pairing of a projected vector with a right-linear vector, through a corner family**:
`(𝔇 a)^* v = ∑ λ_i (g_{σ i}^* a)^*`. -/
theorem adj_proj_mul (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (hD : R.adj 𝔇 = 𝔇) {k : ℕ} (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hg : IsCornerFamily laws 𝔇 g) (v : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hv : R.RightLinVec laws v) (a : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    R.adj (𝔇 * a) * v = ∑ i, projCoord g v i • R.adj (R.adj (VerificationData.selFam g i) * a) := by
  rw [R.adj_mul, hD, Matrix.mul_assoc, ← sum_selFam_eq_proj laws 𝔇 hD g hg v hv, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, R.adj_mul, R.adj_adj laws]

include laws in
/-- **The vector block of a family of projected vectors at a right-linear vector**, read from the vector blocks of a
corner family at the vectors. -/
theorem vBlk_proj_eq (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (hD : R.adj 𝔇 = 𝔇) {k : ℕ} (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hg : IsCornerFamily laws 𝔇 g) (v : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hv : R.RightLinVec laws v) (ambs : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)) :
    vBlk R (fun j : Fin ambs.length => 𝔇 * ambs.get j) v =
      List.ofFn fun j : Fin ambs.length => List.ofFn fun t : Fin (Fintype.card R.Reg) =>
        List.ofFn fun s : Fin (Fintype.card R.Reg) => ∑ i, projCoord g v i *
          R.conj ((R.adj (VerificationData.selFam g i) * ambs.get j)
            ((Fintype.equivFin R.Reg).symm s, ()) ((Fintype.equivFin R.Reg).symm t, ())) := by
  unfold vBlk
  refine congrArg List.ofFn (funext fun j => congrArg List.ofFn (funext fun t =>
    congrArg List.ofFn (funext fun s => ?_)))
  dsimp only
  rw [adj_proj_mul laws 𝔇 hD g hg v hv, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  rfl

end Proj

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

/-- The input of the readout: the tables of a family with the index of its Gram key, and its vector tables. -/
abbrev ReadIn (K : Type) := (Tab K × ℕ) × VTab K

/-- The encoding of the input of the readout. -/
abbrev readInBits : BitEncoding (ReadIn P.K) := prodBitEncoding (prodBitEncoding K5 NB) K4

local notation "XR" => readInBits P

/-- The input of the join core with the tables and the Gram key (no tests). -/
def coreOfProgram : Program (ReadIn P.K) (CoreIn P.K) XR (coreInBits P) :=
  let tg := projectFirst (prodBitEncoding K5 NB) K4
  ((projectFirst K5 NB).comp tg).fanout ((constant XR NL []).fanout ((projectSecond K5 NB).comp tg))

/-- The core program returns the table with empty selection. -/
theorem coreOfProgram_run (T : Tab P.K) (gi : ℕ) (VT : VTab P.K) : (coreOfProgram P).run ((T, gi), VT) = (T, ([], gi)) := by
  simp [coreOfProgram]

/-- The vector tables. -/
def vtProgram : Program (ReadIn P.K) (VTab P.K) XR K4 := projectSecond (prodBitEncoding K5 NB) K4

/-- **The flagged members.** -/
def selRP : Program (ReadIn P.K) (List ℕ) XR NL := (s1Program P c).comp (coreOfProgram P)

/-- **The trace Gram on the flagged members.** -/
def gamRP : Program (ReadIn P.K) (List (List P.K)) XR KLL := (gtrSP P c).comp (coreOfProgram P)

/-- **The traces of the vector blocks of the first vector** at the flagged members. -/
def rhsRP : Program (ReadIn P.K) (List P.K) XR KL :=
  let X1 := prodBitEncoding NB XR
  let X2 := prodBitEncoding NB X1
  let t2 : Program (ℕ × (ℕ × ReadIn P.K)) ℕ X2 NB := projectFirst NB X1
  let l2 : Program (ℕ × (ℕ × ReadIn P.K)) ℕ X2 NB := (projectFirst NB XR).comp (projectSecond NB X1)
  let vt2 : Program (ℕ × (ℕ × ReadIn P.K)) (VTab P.K) X2 K4 :=
    (vtProgram P).comp ((projectSecond NB XR).comp (projectSecond NB X1))
  let entry : Program (ℕ × (ℕ × ReadIn P.K)) P.K X2 KB :=
    (blkAtProgram P).comp (((constant X2 NB 0).fanout (l2.fanout (t2.fanout t2))).fanout vt2)
  mapOver (selRP P c) (P.fieldListSum.comp (mapOver (constant X1 NL (List.range c)) entry))

/-- **The coordinates** `Γ⁻¹ b` of the projection of the first vector over the flagged members. -/
def lamRP : Program (ReadIn P.K) (List P.K) XR KL := (solveSquare P).comp ((gamRP P c).fanout (rhsRP P c))

/-- **The readout**: for every further vector `a` with vector block `B` and every pair of line indices `(t, s)`,
`∑_i λ_i conj(B[σ_i][s][t])`. -/
def readoutProgram : Program (ReadIn P.K) (VTab P.K) XR K4 :=
  let X1 := prodBitEncoding K3 XR
  let X2 := prodBitEncoding NB X1
  let X3 := prodBitEncoding NB X2
  let X4 := prodBitEncoding NB X3
  let i4 : Program (ℕ × (ℕ × (ℕ × (List (List (List P.K)) × ReadIn P.K)))) ℕ X4 NB := projectFirst NB X3
  let s4 : Program (ℕ × (ℕ × (ℕ × (List (List (List P.K)) × ReadIn P.K)))) ℕ X4 NB :=
    (projectFirst NB X2).comp (projectSecond NB X3)
  let t4 : Program (ℕ × (ℕ × (ℕ × (List (List (List P.K)) × ReadIn P.K)))) ℕ X4 NB :=
    (projectFirst NB X1).comp ((projectSecond NB X2).comp (projectSecond NB X3))
  let B4 : Program (ℕ × (ℕ × (ℕ × (List (List (List P.K)) × ReadIn P.K)))) (List (List (List P.K))) X4 K3 :=
    (projectFirst K3 XR).comp ((projectSecond NB X1).comp ((projectSecond NB X2).comp (projectSecond NB X3)))
  let x4 : Program (ℕ × (ℕ × (ℕ × (List (List (List P.K)) × ReadIn P.K)))) (ReadIn P.K) X4 XR :=
    (projectSecond K3 XR).comp ((projectSecond NB X1).comp ((projectSecond NB X2).comp (projectSecond NB X3)))
  let lam4 := (getAt KB 0).comp (i4.fanout ((lamRP P c).comp x4))
  let sig4 := (getAt NB 0).comp (i4.fanout ((selRP P c).comp x4))
  let e4 := (getAt KB 0).comp (t4.fanout ((getAt KL []).comp (s4.fanout ((getAt KLL []).comp (sig4.fanout B4)))))
  let term := P.multiplicationProgram.comp (lam4.fanout ((Phase.Solve.conjProgram P conj).comp e4))
  let x3 : Program (ℕ × (ℕ × (List (List (List P.K)) × ReadIn P.K))) (ReadIn P.K) X3 XR :=
    (projectSecond K3 XR).comp ((projectSecond NB X1).comp (projectSecond NB X2))
  let entry3 := P.fieldListSum.comp (mapOver ((rangeLen NB).comp ((selRP P c).comp x3)) term)
  let row2 := mapOver (constant X2 NL (List.range c)) entry3
  let blk1 := mapOver (constant X1 NL (List.range c)) row2
  (singletonFramedList K3).comp (mapOver ((dropFirstFramedList K3).comp (vtProgram P)) blk1)

/-- The selection program of the readout runs the first-step program on the table and the index. -/
theorem selRP_run (T : Tab P.K) (gi : ℕ) (VT : VTab P.K) :
    (selRP P c).run ((T, gi), VT) = (s1Program P c).run (T, ([], gi)) := by
  simp only [selRP, Program.comp_run, coreOfProgram_run]

/-- The right-hand-side program of the readout sums the diagonal entries of the vector blocks along
    the selected rows. -/
theorem rhsRP_run (T : Tab P.K) (gi : ℕ) (VT : VTab P.K) :
    (rhsRP P c).run ((T, gi), VT) =
      ((s1Program P c).run (T, ([], gi))).map fun l => ((List.range c).map fun t => blkAt VT 0 l t t).sum := by
  simp [rhsRP, selRP_run, vtProgram]

/-- The coefficient program of the readout solves the square system. -/
theorem lamRP_run (T : Tab P.K) (gi : ℕ) (VT : VTab P.K) :
    (lamRP P c).run ((T, gi), VT) =
      (solveSquare P).run ((gtrSP P c).run (T, ([], gi)), (rhsRP P c).run ((T, gi), VT)) := by
  simp only [lamRP, gamRP, Program.comp_run, Program.fanout_run, coreOfProgram_run]

/-- The readout program computes the vector table. -/
theorem readoutProgram_run (x : ReadIn P.K) :
    (readoutProgram P conj c).run x =
      [(x.2.drop 1).map fun B => (List.range c).map fun t => (List.range c).map fun s =>
        ((List.range ((selRP P c).run x).length).map fun i =>
          ((lamRP P c).run x)[i]?.getD 0 *
            conj ((((B[((selRP P c).run x)[i]?.getD 0]?.getD [])[s]?.getD [])[t]?.getD 0))).sum] := by
  simp [readoutProgram, vtProgram, Phase.Solve.conjProgram_run]

end CapRead

/-! ## Correctness -/

section Correct

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {w : List (Fin R.letters)}

/-- The semantic table is the list of the vectors. -/
theorem CapRead.semTab_eq_ofFn {m : Type} [Fintype m] [DecidableEq m] {k : ℕ} (g : Fin k → Matrix m (R.Reg × Unit) L.K)
    (ops : List (Matrix m m L.K)) :
    semTab R g ops = List.ofFn fun o : Fin ops.length => encBlk (blocksOf R g (ops.get o)) := by
  rw [semTab, map_eq_ofFn]

/-- Reading the list of a function at `i < n` gives its value. -/
theorem CapRead.ofFn_getD {α : Type} {n : ℕ} (f : Fin n → α) (d : α) (i : ℕ) (h : i < n) :
    (List.ofFn f)[i]?.getD d = f ⟨i, h⟩ := by
  rw [List.getElem?_eq_getElem (by simpa using h), Option.getD_some, List.getElem_ofFn]

/-- The entry `(l, t, s)` of the vector blocks is the entry `(t, s)` of `(g l)ᴴ a`. -/
theorem CapRead.vBlk_getD {m : Type} [Fintype m] {k : ℕ} (g : Fin k → Matrix m (R.Reg × Unit) L.K)
    (a : Matrix m (R.Reg × Unit) L.K) (l t s : ℕ) (hl : l < k) (ht : t < Fintype.card R.Reg)
    (hs : s < Fintype.card R.Reg) :
    (((vBlk R g a)[l]?.getD [])[t]?.getD [])[s]?.getD 0 =
      (R.adj (g ⟨l, hl⟩) * a) ((Fintype.equivFin R.Reg).symm ⟨t, ht⟩, ()) ((Fintype.equivFin R.Reg).symm ⟨s, hs⟩, ()) := by
  unfold vBlk
  rw [CapRead.ofFn_getD _ _ _ hl, CapRead.ofFn_getD _ _ _ ht, CapRead.ofFn_getD _ _ _ hs]

/-- The trace form as a sum over the regular indices. -/
theorem CapRead.trForm_eq_sum {m : Type} [Fintype m] (X Y : Matrix m (R.Reg × Unit) L.K) :
    trForm R X Y = ∑ t : Fin (Fintype.card R.Reg),
      (R.adj X * Y) ((Fintype.equivFin R.Reg).symm t, ()) ((Fintype.equivFin R.Reg).symm t, ()) := by
  simp only [trForm, Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  exact (Fintype.sum_equiv (Fintype.equivFin R.Reg).symm _ _ fun _ => rfl).symm

/-- Reading the values of a list of `Fin n` at `i` gives the value of its `i`-th entry. -/
theorem CapRead.map_val_getD {n : ℕ} (l : List (Fin n)) (i : Fin (l.map Fin.val).length) :
    (l.map Fin.val)[i.val]?.getD 0 = (l.get (Fin.cast (List.length_map _) i)).val := by
  rw [List.getElem?_eq_getElem i.isLt, Option.getD_some, List.getElem_map]
  rfl

include laws in
/-- **The readout of the vector table of a family of projected vectors at a right-linear vector**
(Section 15): from the tables of a corner family `g` of a self-adjoint `𝔇` at keys whose Gram key is
the identity, and its vector tables at `v` followed by the vectors `a_j`, the program returns the vector table of the
family `𝔇 a_j` at `v`. -/
theorem readoutProgram_correct (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (hD : R.adj 𝔇 = 𝔇) {k : ℕ} (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hg : IsCornerFamily laws 𝔇 g) (v : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hv : R.RightLinVec laws v) (ambs : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K))
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K))
    (gram : Fin ops.length) (hgram : ops.get gram = 1) :
    (CapRead.readoutProgram (recPres L) R.conj (Fintype.card R.Reg)).run
        ((semTab R g ops, gram.val), vTab R g (v :: ambs)) =
      vTab R (fun j : Fin ambs.length => 𝔇 * ambs.get j) [v] := by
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
      ((List.range (Fintype.card R.Reg)).map fun t' => blkAt (vTab R g (v :: ambs)) 0 l t' t').sum) =
      List.ofFn fun i => trForm R (VerificationData.selFam g i) v := by
    rw [List.map_map, map_eq_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    rw [Function.comp_apply, sum_range_eq, CapRead.trForm_eq_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hl : ((sel₁ (blocksOf R g 1)).get i).val < k := ((sel₁ (blocksOf R g 1)).get i).isLt
    change (((vBlk R g v)[((sel₁ (blocksOf R g 1)).get i).val]?.getD [])[t.val]?.getD [])[t.val]?.getD 0 = _
    rw [CapRead.vBlk_getD g v _ _ _ hl t.isLt t.isLt]
  have hunit : IsUnit (gramMat R (VerificationData.selFam g)).det :=
    isUnit_gramMat laws _ (VerificationData.linearIndependent_selFam g)
  have hlam' : (solveSquare (recPres L)).run ((gtrSP (recPres L) (Fintype.card R.Reg)).run (semTab R g ops, ([], gram.val)),
      ((s1Program (recPres L) (Fintype.card R.Reg)).run (semTab R g ops, ([], gram.val))).map fun l =>
        ((List.range (Fintype.card R.Reg)).map fun t' => blkAt (vTab R g (v :: ambs)) 0 l t' t').sum) =
      List.ofFn (projCoord g v) := by
    rw [hgam, hsel, hrhs, solveSquare_ofFn (recPres L) (gramMat R (VerificationData.selFam g)) hunit]
    rfl
  rw [CapRead.readoutProgram_run, CapRead.lamRP_run, CapRead.rhsRP_run, hlam', CapRead.selRP_run, hsel]
  have hdrop : (vTab R g (v :: ambs)).drop 1 = ambs.map (vBlk R g) := rfl
  rw [hdrop, List.map_map, map_eq_ofFn]
  rw [show vTab R (fun j : Fin ambs.length => 𝔇 * ambs.get j) [v] =
    [vBlk R (fun j : Fin ambs.length => 𝔇 * ambs.get j) v] from rfl, vBlk_proj_eq laws 𝔇 hD g hg v hv ambs]
  refine congrArg (fun l => [l]) (congrArg List.ofFn (funext fun j => ?_))
  rw [Function.comp_apply, map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun t => ?_)
  rw [map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun s => ?_)
  rw [sum_range_eq]
  refine (Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => ?_)
  rw [CapRead.ofFn_getD _ _ _ (by simpa using i.isLt), CapRead.map_val_getD]
  have hl : ((sel₁ (blocksOf R g 1)).get (Fin.cast (List.length_map _) i)).val < k :=
    ((sel₁ (blocksOf R g 1)).get (Fin.cast (List.length_map _) i)).isLt
  rw [CapRead.vBlk_getD g _ _ _ _ hl s.isLt t.isLt]
  rfl

end Correct

end SymPlGH.Evaluation.Odd.Record
