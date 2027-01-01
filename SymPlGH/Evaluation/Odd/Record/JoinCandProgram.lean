module

public import SymPlGH.Evaluation.Odd.Record.JoinListMatrix
public import SymPlGH.Evaluation.Odd.Record.JoinCore
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# The candidate tables of a join, as a program

See Section 15.

A block table `B : Blocks K c n` is stored as the nested list `[j][t][j'][t']` (`encBlk`); the tables of a node
are the list of the block tables of its keys (`Tab`). The candidates of a join of two nodes with `n₁` and `n₂`
members are the pairs `(a, b)` in left-major order. A *scheme* gives for every key of the join the terms
`(o₁, s, s', o₂)`; the candidate block of the key at `((a, b), t), ((a', b'), t')` is
`∑ T₁[o₁]_{(a, s), (a', s')} · T₂[o₂]_{(b, t), (b', t')}` (`candValue`).

* `mapOver`: a list built over an index list with the input retained.
* `candProgram`: the candidate tables of all keys (`candProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.JoinProg

open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped BigOperators

/-! ## Encodings -/

/-- A block table as the nested list `[j][t][j'][t']`. -/
abbrev Blk (K : Type) := List (List (List (List K)))

/-- The tables of a node: one block table for each key. -/
abbrev Tab (K : Type) := List (Blk K)

/-- A term `(o₁, s, s', o₂)` of a scheme. -/
abbrev Term := ℕ × ℕ × ℕ × ℕ

/-- **The nested list of a block table.** -/
def encBlk {K : Type} {c n : ℕ} (B : JoinCore.Blocks K c n) : Blk K :=
  List.ofFn fun j => List.ofFn fun t => List.ofFn fun j' => List.ofFn fun t' => B j j' t t'

/-- The entry of a nested block list (zero off the list). -/
def blkAt {K : Type} [Zero K] (B : Blk K) (j t j' t' : ℕ) : K :=
  (((B[j]?.getD [])[t]?.getD [])[j']?.getD [])[t']?.getD 0

/-- Reading the encoded blocks at in-range indices `(j, t, j', t')` gives the corresponding entry of the blocks. -/
theorem blkAt_encBlk {K : Type} [Zero K] {c n : ℕ} (B : JoinCore.Blocks K c n) (j t j' t' : ℕ)
    (hj : j < n) (ht : t < c) (hj' : j' < n) (ht' : t' < c) :
    blkAt (encBlk B) j t j' t' = B ⟨j, hj⟩ ⟨j', hj'⟩ ⟨t, ht⟩ ⟨t', ht'⟩ := by
  simp [blkAt, encBlk, hj, ht, hj', ht']

/-- **The candidate value** of the terms at `((a, b), t), ((a', b'), t')`. -/
def candValue {K : Type} [CommRing K] (T₁ T₂ : Tab K) (terms : List Term) (a b t a' b' t' : ℕ) : K :=
  (terms.map fun e => blkAt (T₁[e.1]?.getD []) a e.2.1 a' e.2.2.1 * blkAt (T₂[e.2.2.2]?.getD []) b t b' t').sum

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

/-! ## Building lists over index lists -/

/-- **A list built over an index list**, the input retained. -/
def mapOver {X I Y : Type} {EX : BitEncoding X} {EI : BitEncoding I} {EY : BitEncoding Y}
    (idx : Program X (List I) EX (listBitEncoding EI)) (f : Program (I × X) Y (prodBitEncoding EI EX) EY) :
    Program X (List Y) EX (listBitEncoding EY) :=
  (mapFramedList f).comp ((attachRetainedToFramedList EI EX).comp (idx.fanout (Program.identity EX)))

/-- Running `mapOver idx f` applies `f`, paired with the input, to every index computed by `idx`. -/
@[simp] theorem mapOver_run {X I Y : Type} {EX : BitEncoding X} {EI : BitEncoding I} {EY : BitEncoding Y}
    (idx : Program X (List I) EX (listBitEncoding EI)) (f : Program (I × X) Y (prodBitEncoding EI EX) EY) (x : X) :
    (mapOver idx f).run x = (idx.run x).map fun i => f.run (i, x) := by
  simp [mapOver, Function.comp_def]

/-- The range `0, …, n − 1` of the length of a list. -/
def rangeLen {α : Type} (E : BitEncoding α) : Program (List α) (List ℕ) (listBitEncoding E) NL :=
  (framedPrefixRange E).comp ((lengthFramedList E).fanout (Program.identity _))

/-- Running `rangeLen` on a list gives the indices `0, …, |l| - 1`. -/
@[simp] theorem rangeLen_run {α : Type} (E : BitEncoding α) (l : List α) :
    (rangeLen E).run l = List.range l.length := by
  simp [rangeLen]

/-- The entry of a list at an index, with a default. -/
abbrev getAt {α : Type} (E : BitEncoding α) (default : α) := selectFramedListGetD E default

/-- **The entry of a nested block list.** -/
def blkAtProgram : Program ((ℕ × ℕ × ℕ × ℕ) × Blk P.K) P.K (prodBitEncoding (prodBitEncoding NB
    (prodBitEncoding NB (prodBitEncoding NB NB))) K4) KB :=
  let IB := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))
  let X := prodBitEncoding IB K4
  let idx := projectFirst IB K4
  let j := (projectFirst NB _).comp idx
  let t := (projectFirst NB _).comp ((projectSecond NB _).comp idx)
  let j' := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp idx))
  let t' := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp idx))
  let l1 : Program _ _ X K3 := (getAt K3 []).comp (j.fanout (projectSecond IB K4))
  let l2 : Program _ _ X KLL := (getAt KLL []).comp (t.fanout l1)
  let l3 : Program _ _ X KL := (getAt KL []).comp (j'.fanout l2)
  (getAt KB 0).comp (t'.fanout l3)

/-- Running the block reader gives the entry `blkAt B j t j' t'`. -/
@[simp] theorem blkAtProgram_run (j t j' t' : ℕ) (B : Blk P.K) :
    (blkAtProgram P).run ((j, t, j', t'), B) = blkAt B j t j' t' := rfl

/-! ## The candidate tables -/

/-- The context of a candidate entry: the indices `(a, b), t, (a', b'), t'` and the terms with the two tables. -/
abbrev CandCtx (K : Type) :=
  ℕ × ((ℕ × ℕ) × (ℕ × ((ℕ × ℕ) × (List Term × (Tab K × Tab K)))))

/-- The encoding of the context of a candidate entry. -/
abbrev candCtxBits : BitEncoding (CandCtx P.K) :=
  prodBitEncoding NB (prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding NB
    (prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding TL (prodBitEncoding K5 K5)))))

/-- One term of a candidate entry. -/
def termProgram : Program (Term × CandCtx P.K) P.K (prodBitEncoding TB (candCtxBits P)) KB :=
  let C := candCtxBits P
  let e := projectFirst TB C
  let x := projectSecond TB C
  let t' := (projectFirst NB _).comp x
  let ab' := (projectFirst (prodBitEncoding NB NB) _).comp ((projectSecond NB _).comp x)
  let t := (projectFirst NB _).comp ((projectSecond _ _).comp ((projectSecond NB _).comp x))
  let rest := (projectSecond NB _).comp ((projectSecond _ _).comp ((projectSecond NB _).comp x))
  let ab := (projectFirst (prodBitEncoding NB NB) _).comp rest
  let tabs := (projectSecond TL (prodBitEncoding K5 K5)).comp ((projectSecond (prodBitEncoding NB NB) _).comp rest)
  let o₁ := (projectFirst NB _).comp e
  let s := (projectFirst NB _).comp ((projectSecond NB _).comp e)
  let s' := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp e))
  let o₂ := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp e))
  let T₁ := (getAt K4 []).comp (o₁.fanout ((projectFirst K5 K5).comp tabs))
  let T₂ := (getAt K4 []).comp (o₂.fanout ((projectSecond K5 K5).comp tabs))
  let a := (projectFirst NB NB).comp ab
  let b := (projectSecond NB NB).comp ab
  let a' := (projectFirst NB NB).comp ab'
  let b' := (projectSecond NB NB).comp ab'
  let v₁ := (blkAtProgram P).comp ((a.fanout (s.fanout (a'.fanout s'))).fanout T₁)
  let v₂ := (blkAtProgram P).comp ((b.fanout (t.fanout (b'.fanout t'))).fanout T₂)
  P.multiplicationProgram.comp (v₁.fanout v₂)

/-- Running the program of a term in the candidate context gives the product of the two block entries the term selects
from the two tables. -/
theorem termProgram_run (e : Term) (x : CandCtx P.K) :
    (termProgram P).run (e, x) =
      blkAt (x.2.2.2.2.2.1[e.1]?.getD []) x.2.2.2.1.1 e.2.1 x.2.1.1 e.2.2.1 *
        blkAt (x.2.2.2.2.2.2[e.2.2.2]?.getD []) x.2.2.2.1.2 x.2.2.1 x.2.1.2 x.1 := rfl

/-- **A candidate entry**: the sum of the terms. -/
def candEntry : Program (CandCtx P.K) P.K (candCtxBits P) KB :=
  let C := candCtxBits P
  let terms : Program (CandCtx P.K) (List Term) C TL :=
    (projectFirst TL _).comp ((projectSecond (prodBitEncoding NB NB) _).comp
      ((projectSecond NB _).comp ((projectSecond (prodBitEncoding NB NB) _).comp (projectSecond NB _))))
  P.fieldListSum.comp (mapOver terms (termProgram P))

/-- Running the candidate entry program gives the candidate value of the two tables for the given terms and indices.
-/
theorem candEntry_run (t' : ℕ) (ab' : ℕ × ℕ) (t : ℕ) (ab : ℕ × ℕ) (terms : List Term) (T₁ T₂ : Tab P.K) :
    (candEntry P).run (t', ab', t, ab, terms, T₁, T₂) =
      candValue T₁ T₂ terms ab.1 ab.2 t ab'.1 ab'.2 t' := by
  simp only [candEntry, Program.comp_run, mapOver_run, Presentation.fieldListSum_run, termProgram_run,
    candValue]
  rfl

/-- The pairs `(a, b)` of the candidates, in left-major order. -/
def pairsProgram {X : Type} {EX : BitEncoding X} (n₁ n₂ : Program X (List ℕ) EX NL) :
    Program X (List (ℕ × ℕ)) EX (listBitEncoding (prodBitEncoding NB NB)) :=
  (cartesianFramedList NB NB).comp (n₁.fanout n₂)

/-- Running `pairsProgram n₁ n₂` gives all pairs of an output of `n₁` with an output of `n₂`, in lexicographic order.
-/
@[simp] theorem pairsProgram_run {X : Type} {EX : BitEncoding X} (n₁ n₂ : Program X (List ℕ) EX NL) (x : X) :
    (pairsProgram n₁ n₂).run x = (n₁.run x).flatMap fun a => (n₂.run x).map fun b => (a, b) := by
  simp [pairsProgram]

/-- **The candidate block table of the terms of one key**: the nested list over `(a, b), t, (a', b'), t'`, the
pairs from the numbers of members of the first key of each child, the indices `t` below `c`. -/
def candBlkProgram (c : ℕ) : Program (List Term × (Tab P.K × Tab P.K)) (Blk P.K)
    (prodBitEncoding TL (prodBitEncoding K5 K5)) K4 :=
  let X0 := prodBitEncoding TL (prodBitEncoding K5 K5)
  let mem₁ : Program (List Term × (Tab P.K × Tab P.K)) (List ℕ) X0 NL :=
    (rangeLen K3).comp ((getAt K4 []).comp ((constant X0 NB 0).fanout
      ((projectFirst K5 K5).comp (projectSecond TL _))))
  let mem₂ : Program (List Term × (Tab P.K × Tab P.K)) (List ℕ) X0 NL :=
    (rangeLen K3).comp ((getAt K4 []).comp ((constant X0 NB 0).fanout
      ((projectSecond K5 K5).comp (projectSecond TL _))))
  let X1 := prodBitEncoding (prodBitEncoding NB NB) X0
  let X2 := prodBitEncoding NB X1
  let X3 := prodBitEncoding (prodBitEncoding NB NB) X2
  let lvl4 : Program _ (List P.K) X3 KL := mapOver (constant X3 NL (List.range c)) (candEntry P)
  let lvl3 : Program _ (List (List P.K)) X2 KLL :=
    mapOver (pairsProgram (mem₁.comp ((projectSecond (prodBitEncoding NB NB) X0).comp (projectSecond NB X1)))
      (mem₂.comp ((projectSecond (prodBitEncoding NB NB) X0).comp (projectSecond NB X1)))) lvl4
  let lvl2 : Program _ (List (List (List P.K))) X1 K3 := mapOver (constant X1 NL (List.range c)) lvl3
  mapOver (pairsProgram mem₁ mem₂) lvl2

/-- The members of a child: the length of the block table of its first key. -/
def memCount {K : Type} (T : Tab K) : ℕ := (T[0]?.getD []).length

/-- Running the candidate block program gives, for every pair of members of the two tables, the `c × c` block of
candidate values of the terms. -/
theorem candBlkProgram_run (c : ℕ) (terms : List Term) (T₁ T₂ : Tab P.K) :
    (candBlkProgram P c).run (terms, T₁, T₂) =
      ((List.range (memCount T₁)).flatMap fun a => (List.range (memCount T₂)).map fun b => (a, b)).map
        fun ab => (List.range c).map fun t =>
          ((List.range (memCount T₁)).flatMap fun a => (List.range (memCount T₂)).map fun b => (a, b)).map
            fun ab' => (List.range c).map fun t' => candValue T₁ T₂ terms ab.1 ab.2 t ab'.1 ab'.2 t' := by
  simp [candBlkProgram, candEntry_run, memCount]

/-- **The candidate tables of all keys**, from the scheme (one list of terms for each key) and the two tables. -/
def candProgram (c : ℕ) : Program (List (List Term) × (Tab P.K × Tab P.K)) (Tab P.K)
    (prodBitEncoding (listBitEncoding TL) (prodBitEncoding K5 K5)) K5 :=
  (mapFramedList (candBlkProgram P c)).comp (attachRetainedToFramedList TL (prodBitEncoding K5 K5))

/-- Running the candidate program applies the candidate block program to every term list of the schedule. -/
theorem candProgram_run (c : ℕ) (sch : List (List Term)) (T₁ T₂ : Tab P.K) :
    (candProgram P c).run (sch, T₁, T₂) = sch.map fun terms => (candBlkProgram P c).run (terms, T₁, T₂) := by
  simp [candProgram, Function.comp_def]

end SymPlGH.Evaluation.Odd.Record.JoinProg
