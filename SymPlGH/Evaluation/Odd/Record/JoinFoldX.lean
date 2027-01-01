module

public import SymPlGH.Evaluation.Odd.Record.FoldAssembly
public import SymPlGH.Evaluation.Odd.Record.JoinFold
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Evaluation.Odd.Phase.PhaseSolveProgram

/-!
# The fold of a tree of intervals with vector tables, labels and an extension, as a program

Lemma 15.24 (at a join, tensor the two child matrices, contract the common indices and sandwich with the stored
inclusions of the child bases on both sides; the coordinate of a projected ambient vector is `G^{-1} B^* e_i`),
Theorem 15.20 (a table formed from saved tables is a sum of polynomially many products of bounded length at binary
nodes).

The values of a node are its tables, its vector tables, the labels of its family (`NodeVal`) and an extra component
`e` of a type chosen by the caller (`FoldExt`). At a join with static schemes `sch` (`vsch` for the vectors), test
keys and Gram key, and children `(v₁, e₁)`, `(v₂, e₂)`:

* the schemes of the node are `sch ++ schP (e₁, e₂)` (the extra keys of the node, after its static keys, indexing the
  full key lists of the children), and its test keys `tests ++ testsProgram (e₁, e₂)`;
* the values are `joinVal` of these schemes (`joinTables`, `nodeVTab`, `nodeLabels`);
* `postP (((e₁, e₂), sch.length), tables at the extra keys)` gives derived tables, appended to the tables of the node,
  and the extra component `e` of the node (`joinValX`).

A tree of such joins (`JVTreeX`) is evaluated bottom up (`JVTreeX.eval`); the fold over its postorder entries with a
stack (`joinStepX`) pushes the value of its root (`stateAfterX_entries`), and the capped fold returns it when the values
of all subtrees are bounded (`treeFoldX_run`). The programs of the vector tables and the labels of a join are
`nodeVTabProgram` and `nodeLabelsProgram` (`nodeVTabProgram_run`, `nodeLabelsProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.JoinProg

open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped BigOperators

variable {d : ℕ} (P : Presentation d)

local notation "KB" => P.bitEncoding
local notation "KL" => listBitEncoding P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)
local notation "K3" => listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding))
local notation "K4" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding)))
local notation "K5" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding))))
local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "TB" => prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding
  (prodBitEncoding natBitEncoding natBitEncoding))
local notation "TL" => listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding
  (prodBitEncoding natBitEncoding natBitEncoding)))
local notation "VB" => prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding
  (prodBitEncoding natBitEncoding natBitEncoding))) P.bitEncoding
local notation "VL" => listBitEncoding (prodBitEncoding (prodBitEncoding natBitEncoding
  (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))) P.bitEncoding)

/-! ## The vector tables of a join -/

/-- **The vector entry of a candidate pair** `(a, b)` for the terms of one vector. -/
def candVValAB {K : Type} [CommRing K] (VT₁ VT₂ : VTab K) (terms : List (VTerm K)) (a b t t' : ℕ) : K :=
  (terms.map fun e => e.2 * vAt VT₁ e.1.1 a e.1.2.1 e.1.2.2.1 * vAt VT₂ e.1.2.2.2 b t t').sum

/-- The context of a vector entry: `t'`, `t`, the candidate pair, the terms and the two vector tables. -/
abbrev VCtx (K : Type) := ℕ × (ℕ × ((ℕ × ℕ) × (List (VTerm K) × (VTab K × VTab K))))

/-- The encoding of the context of a vector entry. -/
abbrev vctxBits : BitEncoding (VCtx P.K) :=
  prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding VL
    (prodBitEncoding K4 K4))))

/-- One term of a vector entry. -/
def vtermProgram : Program (VTerm P.K × VCtx P.K) P.K (prodBitEncoding VB (vctxBits P)) KB :=
  let C := vctxBits P
  let e := projectFirst VB C
  let x := projectSecond VB C
  let t' := (projectFirst NB _).comp x
  let t := (projectFirst NB _).comp ((projectSecond NB _).comp x)
  let r2 := (projectSecond NB _).comp ((projectSecond NB _).comp x)
  let ab := (projectFirst (prodBitEncoding NB NB) _).comp r2
  let tabs := (projectSecond VL (prodBitEncoding K4 K4)).comp ((projectSecond (prodBitEncoding NB NB) _).comp r2)
  let tm := (projectFirst TB KB).comp e
  let κ := (projectSecond TB KB).comp e
  let o₁ := (projectFirst NB _).comp tm
  let s := (projectFirst NB _).comp ((projectSecond NB _).comp tm)
  let s' := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp tm))
  let o₂ := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp tm))
  let VT₁ := (projectFirst K4 K4).comp tabs
  let VT₂ := (projectSecond K4 K4).comp tabs
  let a := (projectFirst NB NB).comp ab
  let b := (projectSecond NB NB).comp ab
  let v₁ := (blkAtProgram P).comp ((o₁.fanout (a.fanout (s.fanout s'))).fanout VT₁)
  let v₂ := (blkAtProgram P).comp ((o₂.fanout (b.fanout (t.fanout t'))).fanout VT₂)
  P.multiplicationProgram.comp ((P.multiplicationProgram.comp (κ.fanout v₁)).fanout v₂)

/-- **A vector entry**: the sum of the terms. -/
def vEntry : Program (VCtx P.K) P.K (vctxBits P) KB :=
  let terms : Program (VCtx P.K) (List (VTerm P.K)) (vctxBits P) VL :=
    (projectFirst VL _).comp ((projectSecond (prodBitEncoding NB NB) _).comp
      ((projectSecond NB _).comp (projectSecond NB _)))
  P.fieldListSum.comp (mapOver terms (vtermProgram P))

/-- Running the vector entry program gives the vector candidate value of the two tables at the given indices. -/
theorem vEntry_run (t' t : ℕ) (ab : ℕ × ℕ) (terms : List (VTerm P.K)) (VT₁ VT₂ : VTab P.K) :
    (vEntry P).run (t', t, ab, terms, VT₁, VT₂) = candVValAB VT₁ VT₂ terms ab.1 ab.2 t t' := by
  simp only [vEntry, Program.comp_run, mapOver_run, Presentation.fieldListSum_run, candVValAB]
  rfl

/-- The context of the block of one member at one vector: the row of coefficients and the terms, `n₂`, the two
vector tables and the flagged candidates. -/
abbrev BlkCtx (K : Type) := (List K × List (VTerm K)) × ((ℕ × (VTab K × VTab K)) × List ℕ)

/-- The encoding of the context of a block. -/
abbrev blkCtxBits : BitEncoding (BlkCtx P.K) :=
  prodBitEncoding (prodBitEncoding KL VL) (prodBitEncoding (prodBitEncoding NB (prodBitEncoding K4 K4)) NL)

/-- The pairs of a row of coefficients with the flagged candidates. -/
def rowPairs {K : Type} (row : List K) (sel1 : List ℕ) : List (K × ℕ) := row.zip sel1

/-- Pairing each entry of `l₁` with the entry of `l₂` at the same index is the zip of the lists when `l₂` is at least
as long. -/
theorem mapIdx_getD_eq_zip_of_le {α β : Type} (d : β) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length ≤ l₂.length →
      l₁.mapIdx (fun i f => (f, l₂[i]?.getD d)) = l₁.zip l₂
  | [], _, _ => rfl
  | a :: l₁, [], h => absurd h (by simp)
  | a :: l₁, b :: l₂, h => by
    simp only [List.mapIdx_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      List.zip_cons_cons]
    rw [mapIdx_getD_eq_zip_of_le d l₁ l₂ (by simpa using h)]

/-- Zipping a list cut to the length of `l₂` with `l₂` is the zip of the full lists. -/
theorem zip_take_length {α β : Type} : ∀ (l₁ : List α) (l₂ : List β), (l₁.take l₂.length).zip l₂ = l₁.zip l₂
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l₁, b :: l₂ => by
    simp only [List.length_cons, List.take_succ_cons, List.zip_cons_cons]
    rw [zip_take_length l₁ l₂]

/-- The pairs of a row cut to the length of `sel1` with the entries of `sel1` are `rowPairs row sel1`. -/
theorem rowPairs_eq {K : Type} (row : List K) (sel1 : List ℕ) :
    (row.take sel1.length).mapIdx (fun i f => (f, sel1[i]?.getD 0)) = rowPairs row sel1 := by
  rw [mapIdx_getD_eq_zip_of_le 0 _ _ (by simp), rowPairs, zip_take_length]

/-- **The block of one member at one vector**: for `t, t' < c`, `∑_{(coef, α)} conj(coef) · candVVal(α, t, t')`. -/
def vblkProgram (conj : P.K →+* P.K) (c : ℕ) : Program (BlkCtx P.K) (List (List P.K)) (blkCtxBits P) KLL :=
  let X0 := blkCtxBits P
  let X1 := prodBitEncoding NB X0
  let X2 := prodBitEncoding NB X1
  let x2 : Program _ (BlkCtx P.K) X2 X0 := (projectSecond NB X0).comp (projectSecond NB X1)
  let t2 : Program _ ℕ X2 NB := (projectFirst NB X0).comp (projectSecond NB X1)
  let t'2 : Program _ ℕ X2 NB := projectFirst NB X1
  let row : Program _ (List P.K) X2 KL := (projectFirst KL VL).comp ((projectFirst _ _).comp x2)
  let terms : Program _ (List (VTerm P.K)) X2 VL := (projectSecond KL VL).comp ((projectFirst _ _).comp x2)
  let inner := (projectFirst _ NL).comp ((projectSecond _ _).comp x2)
  let n₂ : Program _ ℕ X2 NB := (projectFirst NB _).comp inner
  let tabs := (projectSecond NB (prodBitEncoding K4 K4)).comp inner
  let sel1 : Program _ (List ℕ) X2 NL := (projectSecond _ NL).comp ((projectSecond _ _).comp x2)
  let pairs : Program _ (List (P.K × ℕ)) X2 (listBitEncoding (prodBitEncoding KB NB)) :=
    (zipFramedListsWithDefault KB NB 0).comp
      (((takeFramedList KB).comp (((lengthFramedList NB).comp sel1).fanout row)).fanout sel1)
  let X3 := prodBitEncoding (prodBitEncoding KB NB) X2
  let p3 := projectFirst (prodBitEncoding KB NB) X2
  let x3 := projectSecond (prodBitEncoding KB NB) X2
  let coef3 : Program _ P.K X3 KB := (projectFirst KB NB).comp p3
  let α3 : Program _ ℕ X3 NB := (projectSecond KB NB).comp p3
  let ab3 : Program _ (ℕ × ℕ) X3 (prodBitEncoding NB NB) := naturalDivMod.comp (α3.fanout (n₂.comp x3))
  let ctx3 : Program _ (VCtx P.K) X3 (vctxBits P) :=
    (t'2.comp x3).fanout ((t2.comp x3).fanout (ab3.fanout ((terms.comp x3).fanout (tabs.comp x3))))
  let term3 : Program _ P.K X3 KB :=
    P.multiplicationProgram.comp (((Phase.Solve.conjProgram P conj).comp coef3).fanout ((vEntry P).comp ctx3))
  let entry : Program _ P.K X2 KB := P.fieldListSum.comp (mapOver pairs term3)
  mapOver (constant X0 NL (List.range c)) (mapOver (constant X1 NL (List.range c)) entry)

/-- Running the vector block program gives the `c × c` block of vector candidate values selected by the row. -/
theorem vblkProgram_run (conj : P.K →+* P.K) (c : ℕ) (row : List P.K) (terms : List (VTerm P.K)) (n₂ : ℕ)
    (VT₁ VT₂ : VTab P.K) (sel1 : List ℕ) :
    (vblkProgram P conj c).run ((row, terms), ((n₂, (VT₁, VT₂)), sel1)) =
      (List.range c).map fun t => (List.range c).map fun t' =>
        ((row.zip sel1).map fun p => conj p.1 * candVVal n₂ VT₁ VT₂ terms p.2 t t').sum := by
  simp only [vblkProgram, mapOver_run, Program.comp_run, Program.fanout_run, constant_run, projectFirst_run,
    projectSecond_run, Presentation.fieldListSum_run, Presentation.multiplicationProgram_run,
    takeFramedList_run, lengthFramedList_run, naturalDivMod_run, Phase.Solve.conjProgram_run, vEntry_run]
  refine List.map_congr_left fun t _ => List.map_congr_left fun t' _ => ?_
  rw [zipFramedListsWithDefault_run, rowPairs_eq]
  rfl

/-- The input of the vector tables of a join: `n₂`, the two vector tables, the vector schemes, the flagged
candidates and the rows of coefficients of the members. -/
abbrev NVIn (K : Type) := (ℕ × (VTab K × VTab K)) × (List (List (VTerm K)) × (List ℕ × List (List K)))

/-- The encoding of the input of the vector tables of a join. -/
abbrev nvInBits : BitEncoding (NVIn P.K) :=
  prodBitEncoding (prodBitEncoding NB (prodBitEncoding K4 K4)) (prodBitEncoding (listBitEncoding VL)
    (prodBitEncoding NL KLL))

/-- **The vector tables of a join** (`nodeVTab`). -/
def nodeVTabProgram (conj : P.K →+* P.K) (c : ℕ) : Program (NVIn P.K) (VTab P.K) (nvInBits P) K4 :=
  let X0 := nvInBits P
  let X1 := prodBitEncoding VL X0
  let X2 := prodBitEncoding KL X1
  let x1 : Program _ (NVIn P.K) X1 X0 := projectSecond VL X0
  let vsch : Program _ (List (List (VTerm P.K))) X0 (listBitEncoding VL) :=
    (projectFirst (listBitEncoding VL) (prodBitEncoding NL KLL)).comp
      (projectSecond (prodBitEncoding NB (prodBitEncoding K4 K4)) (prodBitEncoding (listBitEncoding VL)
        (prodBitEncoding NL KLL)))
  let rows : Program _ (List (List P.K)) X1 KLL :=
    (projectSecond NL KLL).comp ((projectSecond _ _).comp ((projectSecond _ _).comp x1))
  let ctx : Program _ (BlkCtx P.K) X2 (blkCtxBits P) :=
    ((projectFirst KL X1).fanout ((projectFirst VL X0).comp (projectSecond KL X1))).fanout
      (((projectFirst _ _).comp (x1.comp (projectSecond KL X1))).fanout
        ((projectFirst NL KLL).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
          (x1.comp (projectSecond KL X1))))))
  mapOver vsch (mapOver rows ((vblkProgram P conj c).comp ctx))

/-- Running the node vector table program gives the vector table of the node. -/
theorem nodeVTabProgram_run (conj : P.K →+* P.K) (c n₂ : ℕ) (VT₁ VT₂ : VTab P.K) (vsch : List (List (VTerm P.K)))
    (sel1 : List ℕ) (rows : List (List P.K)) :
    (nodeVTabProgram P conj c).run ((n₂, (VT₁, VT₂)), (vsch, (sel1, rows))) =
      nodeVTab conj c n₂ VT₁ VT₂ vsch sel1 rows := by
  simp only [nodeVTabProgram, mapOver_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, vblkProgram_run, nodeVTab]

/-! ## The labels of a join -/

/-- The input of the labels of a join: `n₂`, the labels of the two children and the selected candidates. -/
abbrev NLIn := ℕ × (List (List (ℕ × ℕ)) × (List (List (ℕ × ℕ)) × List ℕ))

/-- The encoding of the input of the labels of a join. -/
abbrev nlInBits : BitEncoding NLIn := prodBitEncoding NB (prodBitEncoding labelsBits (prodBitEncoding labelsBits NL))

/-- **The labels of a join** (`nodeLabels`). -/
def nodeLabelsProgram : Program NLIn (List (List (ℕ × ℕ))) nlInBits labelsBits :=
  let LB := listBitEncoding (prodBitEncoding NB NB)
  let X1 := prodBitEncoding NB nlInBits
  let x1 : Program _ NLIn X1 nlInBits := projectSecond NB nlInBits
  let α : Program _ ℕ X1 NB := projectFirst NB nlInBits
  let n₂ : Program _ ℕ X1 NB := (projectFirst NB _).comp x1
  let ℓ₁ : Program _ (List (List (ℕ × ℕ))) X1 labelsBits := (projectFirst labelsBits _).comp ((projectSecond NB _).comp x1)
  let ℓ₂ : Program _ (List (List (ℕ × ℕ))) X1 labelsBits :=
    (projectFirst labelsBits NL).comp ((projectSecond labelsBits _).comp ((projectSecond NB _).comp x1))
  let qr : Program _ (ℕ × ℕ) X1 (prodBitEncoding NB NB) := naturalDivMod.comp (α.fanout n₂)
  let l₁ : Program _ (List (ℕ × ℕ)) X1 LB := (getAt LB []).comp (((projectFirst NB NB).comp qr).fanout ℓ₁)
  let l₂ : Program _ (List (ℕ × ℕ)) X1 LB := (getAt LB []).comp (((projectSecond NB NB).comp qr).fanout ℓ₂)
  let sel2 : Program NLIn (List ℕ) nlInBits NL :=
    (projectSecond labelsBits NL).comp ((projectSecond labelsBits _).comp (projectSecond NB _))
  mapOver sel2 ((appendFramedList (prodBitEncoding NB NB)).comp (l₁.fanout l₂))

/-- Running the node labels program gives the labels of the node. -/
theorem nodeLabelsProgram_run (n₂ : ℕ) (ℓ₁ ℓ₂ : List (List (ℕ × ℕ))) (sel2 : List ℕ) :
    nodeLabelsProgram.run (n₂, (ℓ₁, (ℓ₂, sel2))) = nodeLabels n₂ ℓ₁ ℓ₂ sel2 := by
  simp only [nodeLabelsProgram, mapOver_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, naturalDivMod_run, appendFramedList_run, selectFramedListGetD_run, nodeLabels,
    List.getD_eq_getElem?_getD]

/-! ## The values of a join -/

/-- The encoding of the values of a node. -/
abbrev nodeValBits : BitEncoding (NodeVal P.K) := prodBitEncoding K5 (prodBitEncoding K4 labelsBits)

/-- The static data of a join: its schemes, vector schemes, test keys and Gram key. -/
abbrev JoinData (K : Type) := List (List Term) × (List (List (VTerm K)) × (List ℕ × ℕ))

/-- The encoding of the static data of a join. -/
abbrev joinDataBits : BitEncoding (JoinData P.K) :=
  prodBitEncoding (listBitEncoding TL) (prodBitEncoding (listBitEncoding VL) (prodBitEncoding NL NB))

/-- **The values of a join as a program** (`joinVal`). -/
def joinValProgram (conj : P.K →+* P.K) (c : ℕ) :
    Program (JoinData P.K × (NodeVal P.K × NodeVal P.K)) (NodeVal P.K)
      (prodBitEncoding (joinDataBits P) (prodBitEncoding (nodeValBits P) (nodeValBits P))) (nodeValBits P) :=
  let J := joinDataBits P
  let N := nodeValBits P
  let X := prodBitEncoding J (prodBitEncoding N N)
  let jd : Program _ (JoinData P.K) X J := projectFirst J _
  let sch := (projectFirst (listBitEncoding TL) _).comp jd
  let vsch := (projectFirst (listBitEncoding VL) _).comp ((projectSecond (listBitEncoding TL) _).comp jd)
  let tg := (projectSecond (listBitEncoding VL) _).comp ((projectSecond (listBitEncoding TL) _).comp jd)
  let x₁ : Program _ (NodeVal P.K) X N := (projectFirst N N).comp (projectSecond J _)
  let x₂ : Program _ (NodeVal P.K) X N := (projectSecond N N).comp (projectSecond J _)
  let T₁ := (projectFirst K5 _).comp x₁
  let T₂ := (projectFirst K5 _).comp x₂
  let VT₁ := (projectFirst K4 labelsBits).comp ((projectSecond K5 _).comp x₁)
  let VT₂ := (projectFirst K4 labelsBits).comp ((projectSecond K5 _).comp x₂)
  let ℓ₁ := (projectSecond K4 labelsBits).comp ((projectSecond K5 _).comp x₁)
  let ℓ₂ := (projectSecond K4 labelsBits).comp ((projectSecond K5 _).comp x₂)
  let ci : Program _ (CoreIn P.K) X (coreInBits P) :=
    ((candProgram P c).comp (sch.fanout (T₁.fanout T₂))).fanout tg
  let n₂ : Program _ ℕ X NB := (lengthFramedList K3).comp ((getAt K4 []).comp ((constant X NB 0).fanout T₂))
  let tabs := (coreProgram P conj c).comp ci
  let vtab := (nodeVTabProgram P conj c).comp ((n₂.fanout (VT₁.fanout VT₂)).fanout
    (vsch.fanout (((s1Program P c).comp ci).fanout ((c2Program P conj c).comp ci))))
  let labs := nodeLabelsProgram.comp (n₂.fanout (ℓ₁.fanout (ℓ₂.fanout ((s2Program P conj c).comp ci))))
  tabs.fanout (vtab.fanout labs)

/-- Running the join value program on the join data and the values of the two children gives their join value. -/
theorem joinValProgram_run (conj : P.K →+* P.K) (c : ℕ) (sch : List (List Term)) (vsch : List (List (VTerm P.K)))
    (tests : List ℕ) (gram : ℕ) (x₁ x₂ : NodeVal P.K) :
    (joinValProgram P conj c).run ((sch, (vsch, (tests, gram))), (x₁, x₂)) =
      joinVal P conj c sch vsch tests gram x₁ x₂ := by
  simp only [joinValProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, lengthFramedList_run, selectFramedListGetD_run, nodeVTabProgram_run, nodeLabelsProgram_run,
    joinVal, memCount, joinTables]

/-! ## The extension slot -/

/-- **An extension of the fold**: an extra component `E` of the values of the nodes (and a value `dflt` of it, carried
by the entries of the joins in the postorder list); at a
join the schemes of its extra keys and further test keys from the extra components of its two children (`schP`,
`testsProgram`), and from the extra
components of the children, the number of static keys of the node and the tables of the node at its extra keys, the
derived tables appended to the tables of the node and its extra component (`postP`). -/
structure FoldExt where
  E : Type
  bits : BitEncoding E
  dflt : E
  schP : Program (E × E) (List (List Term)) (prodBitEncoding bits bits) (listBitEncoding TL)
  testsProgram : Program (E × E) (List ℕ) (prodBitEncoding bits bits) NL
  postP : Program (((E × E) × ℕ) × Tab P.K) (Tab P.K × E)
    (prodBitEncoding (prodBitEncoding (prodBitEncoding bits bits) NB) K5) (prodBitEncoding K5 bits)

variable {P}

/-- The values of a join at its static and extra schemes. -/
def joinValXv (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) (sch : List (List Term))
    (vsch : List (List (VTerm P.K))) (tests : List ℕ) (gram : ℕ) (x₁ x₂ : NodeVal P.K × X.E) : NodeVal P.K :=
  joinVal P conj c (sch ++ X.schP.run (x₁.2, x₂.2)) vsch (tests ++ X.testsProgram.run (x₁.2, x₂.2)) gram x₁.1 x₂.1

/-- The derived tables and the extra component of a join. -/
def joinValXp (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) (sch : List (List Term))
    (vsch : List (List (VTerm P.K))) (tests : List ℕ) (gram : ℕ) (x₁ x₂ : NodeVal P.K × X.E) : Tab P.K × X.E :=
  X.postP.run (((x₁.2, x₂.2), sch.length), (joinValXv conj c X sch vsch tests gram x₁ x₂).1.drop sch.length)

/-- **The values of a join with an extension**: the static schemes followed by the extra ones, the values of the join,
then the derived tables appended and the extra component. -/
def joinValX (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) (sch : List (List Term)) (vsch : List (List (VTerm P.K)))
    (tests : List ℕ) (gram : ℕ) (x₁ x₂ : NodeVal P.K × X.E) : NodeVal P.K × X.E :=
  (((joinValXv conj c X sch vsch tests gram x₁ x₂).1 ++ (joinValXp conj c X sch vsch tests gram x₁ x₂).1,
      (joinValXv conj c X sch vsch tests gram x₁ x₂).2.1, (joinValXv conj c X sch vsch tests gram x₁ x₂).2.2),
    (joinValXp conj c X sch vsch tests gram x₁ x₂).2)

/-- **A tree of intervals with the values and extra components of its leaves** and the static data of its joins. -/
inductive JVTreeX (K E : Type) where
  | leaf (x : NodeVal K) (e : E) : JVTreeX K E
  | node (sch : List (List Term)) (vsch : List (List (VTerm K))) (tests : List ℕ) (gram : ℕ)
      (l r : JVTreeX K E) : JVTreeX K E

namespace JVTreeX

variable {K E : Type}

/-- The postorder entries: a leaf flag with the value of a leaf, and the static data of a join. -/
def entries (x₀ : NodeVal K × E) : JVTreeX K E → List ((Bool × (NodeVal K × E)) × JoinData K)
  | leaf x e => [((true, (x, e)), ([], ([], ([], 0))))]
  | node sch vsch tests gram l r => entries x₀ l ++ entries x₀ r ++ [((false, x₀), (sch, (vsch, (tests, gram))))]

/-- The number of nodes. -/
def size : JVTreeX K E → ℕ
  | leaf _ _ => 1
  | node _ _ _ _ l r => l.size + r.size + 1

end JVTreeX

/-- **The value of the root of a tree.** -/
def JVTreeX.eval (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) : JVTreeX P.K X.E → NodeVal P.K × X.E
  | .leaf x e => (x, e)
  | .node sch vsch tests gram l r => joinValX conj c X sch vsch tests gram (JVTreeX.eval conj c X l)
      (JVTreeX.eval conj c X r)

/-- The evaluation of a node of an extended tree is the extended join of the evaluations of its children. -/
theorem JVTreeX.eval_node (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) (sch : List (List Term))
    (vsch : List (List (VTerm P.K))) (tests : List ℕ) (gram : ℕ) (l r : JVTreeX P.K X.E) :
    (JVTreeX.node sch vsch tests gram l r).eval conj c X =
      joinValX conj c X sch vsch tests gram (l.eval conj c X) (r.eval conj c X) := rfl

/-- The values of all subtrees. -/
def JVTreeX.evals (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) : JVTreeX P.K X.E → List (NodeVal P.K × X.E)
  | .leaf x e => [(x, e)]
  | .node sch vsch tests gram l r => JVTreeX.evals conj c X l ++ JVTreeX.evals conj c X r ++
      [joinValX conj c X sch vsch tests gram (l.eval conj c X) (r.eval conj c X)]

/-! ## The fold as a program -/

variable (P)

/-- The encoding of a value with its extra component. -/
abbrev valXBits (X : FoldExt P) : BitEncoding (NodeVal P.K × X.E) := prodBitEncoding (nodeValBits P) X.bits

/-- The encoding of an entry. -/
abbrev entryXBits (X : FoldExt P) : BitEncoding ((Bool × (NodeVal P.K × X.E)) × JoinData P.K) :=
  prodBitEncoding (prodBitEncoding boolBitEncoding (valXBits P X)) (joinDataBits P)

/-- The encoding of the stack. -/
abbrev stackXBits (X : FoldExt P) : BitEncoding (List (NodeVal P.K × X.E)) := listBitEncoding (valXBits P X)

variable {P}

/-- The value carried by the entries of the joins in the postorder list. -/
def valX₀ (X : FoldExt P) : NodeVal P.K × X.E := (([], [], []), X.dflt)

/-- **The values of a join with an extension as a program** (`joinValX`). -/
def joinValXProgram (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) :
    Program (JoinData P.K × ((NodeVal P.K × X.E) × (NodeVal P.K × X.E))) (NodeVal P.K × X.E)
      (prodBitEncoding (joinDataBits P) (prodBitEncoding (valXBits P X) (valXBits P X))) (valXBits P X) :=
  let J := joinDataBits P
  let V := valXBits P X
  let N := nodeValBits P
  let I := prodBitEncoding J (prodBitEncoding V V)
  let jd : Program _ (JoinData P.K) I J := projectFirst J _
  let sch := (projectFirst (listBitEncoding TL) _).comp jd
  let rest := (projectSecond (listBitEncoding TL) _).comp jd
  let xe₁ : Program _ (NodeVal P.K × X.E) I V := (projectFirst V V).comp (projectSecond J _)
  let xe₂ : Program _ (NodeVal P.K × X.E) I V := (projectSecond V V).comp (projectSecond J _)
  let ee : Program _ (X.E × X.E) I (prodBitEncoding X.bits X.bits) :=
    ((projectSecond N X.bits).comp xe₁).fanout ((projectSecond N X.bits).comp xe₂)
  let sch' := (appendFramedList TL).comp (sch.fanout (X.schP.comp ee))
  let vsch := (projectFirst (listBitEncoding VL) _).comp rest
  let tg := (projectSecond (listBitEncoding VL) (prodBitEncoding NL NB)).comp rest
  let tests' := (appendFramedList NB).comp (((projectFirst NL NB).comp tg).fanout (X.testsProgram.comp ee))
  let rest' := vsch.fanout (tests'.fanout ((projectSecond NL NB).comp tg))
  let v : Program _ (NodeVal P.K) I N := (joinValProgram P conj c).comp ((sch'.fanout rest').fanout
    (((projectFirst N X.bits).comp xe₁).fanout ((projectFirst N X.bits).comp xe₂)))
  let tabs := (projectFirst K5 _).comp v
  let pe := X.postP.comp ((ee.fanout ((lengthFramedList TL).comp sch)).fanout
    ((dropVariableFramedList K4).comp (((lengthFramedList TL).comp sch).fanout tabs)))
  ((((appendFramedList K4).comp (tabs.fanout ((projectFirst K5 X.bits).comp pe))).fanout
    ((projectSecond K5 _).comp v)).fanout ((projectSecond K5 X.bits).comp pe))

/-- Running the extended join program on join data and two child values gives their extended join value. -/
theorem joinValXProgram_run (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) (jd : JoinData P.K)
    (x₁ x₂ : NodeVal P.K × X.E) :
    (joinValXProgram conj c X).run (jd, (x₁, x₂)) = joinValX conj c X jd.1 jd.2.1 jd.2.2.1 jd.2.2.2 x₁ x₂ := by
  obtain ⟨sch, vsch, tests, gram⟩ := jd
  simp only [joinValXProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    appendFramedList_run, lengthFramedList_run, dropVariableFramedList_run, joinValProgram_run, joinValX,
    joinValXv, joinValXp]

/-- **One step of the fold**: a leaf pushes its value, a join replaces the two top values `x₂ :: x₁ :: _` by the value
of the join. -/
def joinStepX (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) :
    Program (List (NodeVal P.K × X.E) × ((Bool × (NodeVal P.K × X.E)) × JoinData P.K))
      (List (NodeVal P.K × X.E)) (prodBitEncoding (stackXBits P X) (entryXBits P X)) (stackXBits P X) :=
  let S := stackXBits P X
  let E := entryXBits P X
  let V := valXBits P X
  let st : Program _ _ (prodBitEncoding S E) S := projectFirst S E
  let e : Program _ _ (prodBitEncoding S E) E := projectSecond S E
  let flag := (projectFirst boolBitEncoding V).comp ((projectFirst _ _).comp e)
  let val := (projectSecond boolBitEncoding V).comp ((projectFirst _ _).comp e)
  let jd := (projectSecond _ (joinDataBits P)).comp e
  let x₂ := (getAt V (valX₀ X)).comp ((constant _ NB 0).fanout st)
  let x₁ := (getAt V (valX₀ X)).comp ((constant _ NB 1).fanout st)
  let pushLeaf := (consFramedList V).comp (val.fanout st)
  let pushNode := (consFramedList V).comp (((joinValXProgram conj c X).comp (jd.fanout (x₁.fanout x₂))).fanout
    ((dropPrefixFramedList V 2).comp st))
  (selectByBool S).comp (flag.fanout (pushLeaf.fanout pushNode))

/-- The extended fold step at a leaf pushes the leaf value on the stack. -/
theorem joinStepX_leaf (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) (st : List (NodeVal P.K × X.E))
    (x : NodeVal P.K × X.E) (jd : JoinData P.K) :
    (joinStepX conj c X).run (st, ((true, x), jd)) = x :: st := by
  simp [joinStepX]

/-- The extended fold step at a node pops the two top values and pushes their extended join. -/
theorem joinStepX_node (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) (st : List (NodeVal P.K × X.E))
    (x₁ x₂ x₀ : NodeVal P.K × X.E) (jd : JoinData P.K) :
    (joinStepX conj c X).run (x₂ :: x₁ :: st, ((false, x₀), jd)) =
      joinValX conj c X jd.1 jd.2.1 jd.2.2.1 jd.2.2.2 x₁ x₂ :: st := by
  simp [joinStepX, joinValXProgram_run]

/-- The list of evaluations of an extended tree has one entry per node. -/
theorem JVTreeX.length_evals (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) :
    ∀ t : JVTreeX P.K X.E, (t.evals conj c X).length = t.size
  | .leaf _ _ => rfl
  | .node _ _ _ _ l r => by
    simp [JVTreeX.evals, JVTreeX.size, JVTreeX.length_evals conj c X l, JVTreeX.length_evals conj c X r]
    omega

/-- **The fold over the entries of a tree pushes the value of its root.** -/
theorem stateAfterX_entries (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) :
    ∀ (t : JVTreeX P.K X.E) (st : List (NodeVal P.K × X.E)),
      stateAfter (joinStepX conj c X).run st (t.entries (valX₀ X)) = t.eval conj c X :: st
  | .leaf x e, st => by
    simp [stateAfter, JVTreeX.entries, JVTreeX.eval, joinStepX_leaf]
  | .node sch vsch tests gram l r, st => by
    have hl := stateAfterX_entries conj c X l st
    have hr := stateAfterX_entries conj c X r (l.eval conj c X :: st)
    simp only [stateAfter] at hl hr ⊢
    simp only [JVTreeX.entries, List.foldl_append, hl, hr, List.foldl_cons, List.foldl_nil, joinStepX_node]
    rfl

/-- The evaluation of an extended tree is among the evaluations of its nodes. -/
theorem JVTreeX.eval_mem_evals (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) :
    ∀ t : JVTreeX P.K X.E, t.eval conj c X ∈ t.evals conj c X
  | .leaf _ _ => by simp [JVTreeX.eval, JVTreeX.evals]
  | .node _ _ _ _ _ _ => by simp [JVTreeX.eval, JVTreeX.evals]

/-- **Every intermediate state is the start with some subtree values on top.** -/
theorem stateAfterX_prefix (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) :
    ∀ (t : JVTreeX P.K X.E) (st : List (NodeVal P.K × X.E)) (consumed : List ((Bool × (NodeVal P.K × X.E)) ×
      JoinData P.K)), consumed <+: t.entries (valX₀ X) →
      ∃ sub : List (NodeVal P.K × X.E), stateAfter (joinStepX conj c X).run st consumed = sub ++ st ∧
        sub.Subperm (t.evals conj c X)
  | .leaf x e, st, consumed, h => by
    rcases List.prefix_cons_iff.mp h with rfl | ⟨u, rfl, hu⟩
    · exact ⟨[], rfl, List.nil_subperm⟩
    · have hu' : u = [] := List.eq_nil_of_prefix_nil hu
      subst hu'
      exact ⟨[(x, e)], by simp [stateAfter, joinStepX_leaf], List.Subperm.refl _⟩
  | .node sch vsch tests gram l r, st, consumed, h => by
    simp only [JVTreeX.entries] at h
    rcases List.prefix_concat_iff.mp h with hfull | hpre
    · refine ⟨[JVTreeX.eval conj c X (.node sch vsch tests gram l r)], ?_, ?_⟩
      · rw [hfull]
        exact stateAfterX_entries conj c X (.node sch vsch tests gram l r) st
      · exact List.Sublist.subperm (by simp [JVTreeX.evals, JVTreeX.eval])
    · rcases prefix_append_cases hpre with hl | ⟨u, rfl, hu⟩
      · obtain ⟨sub, hs, hp⟩ := stateAfterX_prefix conj c X l st consumed hl
        exact ⟨sub, hs, hp.trans (List.Sublist.subperm (by simp [JVTreeX.evals]))⟩
      · obtain ⟨sub, hs, hp⟩ := stateAfterX_prefix conj c X r (l.eval conj c X :: st) u hu
        refine ⟨sub ++ [l.eval conj c X], ?_, ?_⟩
        · have hst : stateAfter (joinStepX conj c X).run st (l.entries (valX₀ X) ++ u) =
              stateAfter (joinStepX conj c X).run (stateAfter (joinStepX conj c X).run st
                (l.entries (valX₀ X))) u := by
            simp [stateAfter, List.foldl_append]
          rw [hst, stateAfterX_entries, hs]
          simp
        · have h1 : (sub ++ [l.eval conj c X]).Subperm (r.evals conj c X ++ l.evals conj c X) :=
            hp.append (List.singleton_subperm_iff.mpr (JVTreeX.eval_mem_evals conj c X l))
          refine h1.trans ?_
          refine (List.perm_append_comm.subperm).trans (List.Sublist.subperm ?_)
          simp [JVTreeX.evals]

/-- **The states of the fold are bounded**: when the values of every subtree have encoded size at most `B`, every
intermediate state from the empty stack has size at most `2 (N (B + 1) + 1)` for a tree with `N` nodes. -/
theorem stateAfterX_size_le (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) (t : JVTreeX P.K X.E) (B : ℕ)
    (hB : ∀ x ∈ t.evals conj c X, (valXBits P X).size x ≤ B)
    (consumed : List ((Bool × (NodeVal P.K × X.E)) × JoinData P.K)) (h : consumed <+: t.entries (valX₀ X)) :
    (stackXBits P X).size (stateAfter (joinStepX conj c X).run [] consumed) ≤ 2 * (t.size * (B + 1) + 1) := by
  obtain ⟨sub, hs, hp⟩ := stateAfterX_prefix conj c X t [] consumed h
  rw [hs, List.append_nil]
  refine (listBitEncoding_size_le _ sub B fun x hx => hB x (hp.subset hx)).trans ?_
  have hlen : sub.length ≤ t.size := (JVTreeX.length_evals conj c X t) ▸ hp.length_le
  have : sub.length * (B + 1) ≤ t.size * (B + 1) := Nat.mul_le_mul_right _ hlen
  omega

/-- **The capped fold returns the value of the root** (Section 15): with the cap `2 (N (B + 1) + 1)` and the values of
every subtree of size at most `B`. -/
theorem treeFoldX_run (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) (t : JVTreeX P.K X.E) (B : ℕ)
    (hB : ∀ x ∈ t.evals conj c X, (valXBits P X).size x ≤ B) :
    (cappedThreadFold (stackXBits P X) (entryXBits P X) (joinStepX conj c X) []).run
        ((2 * (t.size * (B + 1) + 1), []), t.entries (valX₀ X)) =
      (2 * (t.size * (B + 1) + 1), [t.eval conj c X]) := by
  rw [cappedThreadFold_run_of_prefixBound _ _ _ _ _ _ _ fun consumed remaining h =>
    stateAfterX_size_le conj c X t B hB consumed ⟨remaining, h.symm⟩]
  have := stateAfterX_entries conj c X t []
  simp only [stateAfter] at this
  simp only [foldWords, this]

/-! ## The trivial extension -/

variable (P) in
/-- **The trivial extension**: no extra component, no extra keys, no derived tables. -/
abbrev FoldExt.trivial : FoldExt P where
  E := Unit
  bits := unitBitEncoding
  dflt := ()
  schP := constant _ _ []
  testsProgram := constant _ _ []
  postP := constant _ _ ([], ())

/-- A tree of joins read with the trivial extension. -/
def JVTree.toX : JVTree P.K → JVTreeX P.K (FoldExt.trivial P).E
  | .leaf x => .leaf x ()
  | .node sch vsch tests gram l r => .node sch vsch tests gram (JVTree.toX l) (JVTree.toX r)

end SymPlGH.Evaluation.Odd.Record.JoinProg
