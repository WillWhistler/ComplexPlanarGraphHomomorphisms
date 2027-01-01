module

public import SymPlGH.Decision.Compile.Bal.CornerShape
public import SymPlGH.Decision.Compile.Bal.RowsUnit
public import SymPlGH.Decision.Compile.Bal.RowsSpec
public import SymPlGH.Decision.Bounded.ShapeNorm

/-!
# The skeleton of a bounded shape and the data a branch lists on it

See Theorem 45.2. The bounds are those of Theorem 43.9 and Lemma 43.8, with
Section 43.

A bounded shape of a branch is assembled in two steps. The *skeleton* `s₀` with matrices `A₀` lists the
sharp data of the pair criterion read in the bimodule realization of the corner (Lemma 43.6 and Theorem 43.9):
first the slots `hs` declared by the branch (`DSlot`: sizes, literal entries, matrix), then the swaps,
passages, maps `b`, blocks of the decompositions, symmetric generators, the generators `Gs` of the whole
category and the actions of the reference. The branch then appends its further slots `tl` and its further
identities (`Shape.extend`), computed from the skeleton: the identities name slots of the skeleton, so they
are fixed after it.

`SkelFacts` lists what a branch may use about the skeleton:

* the letters, the reference and the two symmetric letters of the realization; the declared slots first,
  the other slots without literal entries;
* the letter table: the generators of the whole category are the codes of `Gs` in order, their slots hold
  the bimodule readings of `Gs`, and the action slots hold the flat actions of the reference with the sizes
  of their letters;
* the checks of the symmetry are well posed (`SymShapeOK`);
* every number and list length of the skeleton outside its literal entries is at most `bnd` of the integers
  `(n, p, k, dG, cnt)` (`bound`), so that the size of identities naming its slots is bounded before they
  are written;
* the queries of the block tests of every row layout whose words have at most `dG` letters are listed;
* the encoding blocks (`encBlocks`) at literal basis columns read fixed maps of the realized category: every
  block has one map whose bimodule reading its tokens evaluate to at every extension with these basis columns
  (so the slots an extension appends after a block may hold that reading).

`CornerRd lX lY M`: the flat matrix `M` is the bimodule reading of a map of the realized category between
words with the flat letter codes `lX`, `lY`. `RepSem`: the linear tests hold at every such reading between
the words of the tested spaces. `SkelSupply`: the data a branch lists at a realized corner — declared
slots and generators within the integers `prm`, and at every skeleton further slots and identities within
`prm` that make the completed shape valid, with its literal entries at every environment of `Env`, its
further identities, and the linear tests at the bimodule readings.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Bounded
open SymPlGH.Decision.Run SymPlGH.Algorithm.Language

universe u v

/-- The integer parameters of Theorem 43.9 for a pair setup: number of self-dual generators `n`,
bimodule dimension `p`, reference dimension `k`, the bound `dG` on the leaves of the words of the
generators and on the sizes of the declared slots, the number `cnt` of declared slots and generators,
literal size `litN`, size `extraN` of the appended slots and further identities. -/
abbrev PairInts := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The integers `(n, p, k, dG, cnt)` that bound the skeleton. -/
abbrev SkelInts := ℕ × ℕ × ℕ × ℕ × ℕ

/-- The integers bounding the skeleton. -/
def PairInts.skel (x : PairInts) : SkelInts := (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1)

/-- **A declared slot**: rows, columns, literal entries and matrix. -/
abbrev DSlot := ℕ × ℕ × Option (List (List NumC)) × FM

/-- The entry of a declared slot in the matrix list of a shape. -/
def DSlot.entry (h : DSlot) : ℕ × ℕ × Option (List (List NumC)) := (h.1, h.2.1, h.2.2.1)

/-- The declared slot is within the integers: sizes at most `dG`, matrix in its box, literal entries
of size at most `litN`. -/
def DSlot.Within (dG litN : ℕ) (h : DSlot) : Prop :=
  h.1 ≤ dG ∧ h.2.1 ≤ dG ∧ Boxed h.1 h.2.1 h.2.2.2 ∧
    ∀ l, h.2.2.1 = some l → tyNorm (.list (.list Prog.numT)) l ≤ litN

namespace Shape

/-- **The shape `s` with the slots `tl` appended and the further identities `extra`.** -/
def extend (s : Shape) (tl : List DSlot) (extra : List (List MTok × List MTok)) : Shape :=
  (s.1, s.2.1, s.2.2.1 ++ tl.map DSlot.entry, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
    s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.1, extra, s.2.2.2.2.2.2.2.2.2.2.2.1,
    s.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2)

/-- The matrices of `s` followed by those of the appended slots `tl`. -/
def extendA (s : Shape) (A : ℕ → FM) (tl : List DSlot) : ℕ → FM := fun k =>
  if k < s.mats.length then A k else (tl.getD (k - s.mats.length) (0, 0, none, 0)).2.2.2

end Shape

section Corner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0)

/-- **A flat matrix read from a map of the realized category** between words with the flat letter
codes `lX` and `lY` (code `0` an empty leaf). -/
def CornerRd (lX lY : List ℕ) (M : FM) : Prop :=
  ∃ (X Y : Word (Bool ⊕ κ)) (f : real (gl R D) X ⟶ real (gl R D) Y),
    gcodes (bimE G R D z) X = lX ∧ gcodes (bimE G R D z) Y = lY ∧ bimRead G hz f = M

/-- **A token list reads a map of the realized category**: at the matrices `A` of `s` it evaluates, with
the sizes of the words, to the bimodule reading of a map between words with codes `lX` and `lY`. -/
def TokRd (s : Shape) (A : ℕ → FM) (T : List MTok) (lX lY : List ℕ) : Prop :=
  ∃ M, RowsTok.Ev (s.mat A) s.rows s.cols T (s.csz lY, s.csz lX, M) ∧ CornerRd G R D hz lX lY M

/-- The flat actions of the reference on the letter codes in the bimodule realization. -/
abbrev bimBal : BalData := balData (bimA G R D z) (bimDims G R D z) (bim_hcard G hz)

/-- **The facts about the skeleton of a bounded shape** that a branch may use (Theorem 45.2, Theorem 43.9 and
Lemma 43.8). -/
structure SkelFacts (prm : PairInts) (bnd : SkelInts → ℕ) (hs : List DSlot)
    (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)) (s₀ : Shape)
    (A₀ : ℕ → FM) : Prop where
  dims : s₀.dims = bimDims G R D z
  kdim : s₀.kdim = F.k
  nsym : s₀.nsym = 2
  extra : s₀.extra = []
  /-- The declared slots come first, with their matrices. -/
  head : ∀ n (hn : n < hs.length), s₀.mats.getD n (0, 0, none) = hs[n].entry ∧ A₀ n = hs[n].2.2.2
  /-- No other slot of the skeleton has literal entries. -/
  lits : ∀ k, hs.length ≤ k → s₀.litOf k = none
  /-- The generators of the whole category are the codes of `Gs`, in order. -/
  cat : s₀.catGens.map (fun c => (c.1, c.2.1)) =
    Gs.map fun g => (gcodes (bimE G R D z) g.1, gcodes (bimE G R D z) g.2.1)
  /-- Their slots hold the bimodule readings of `Gs`, with the sizes of their words. -/
  catRead : ∀ j (hj : j < Gs.length), (s₀.catGens.getD j ([], [], 0)).2.2 < s₀.mats.length ∧
    s₀.rows (s₀.catGens.getD j ([], [], 0)).2.2 = s₀.csz (gcodes (bimE G R D z) Gs[j].2.1) ∧
    s₀.cols (s₀.catGens.getD j ([], [], 0)).2.2 = s₀.csz (gcodes (bimE G R D z) Gs[j].1) ∧
    s₀.mat A₀ (s₀.catGens.getD j ([], [], 0)).2.2 = bimRead G hz Gs[j].2.2
  /-- The action slots hold the flat actions of the basis of the reference, with the sizes of their
  letters. -/
  actL : ∀ c ≤ s₀.dims.length, ∀ i < F.k, s₀.actLIdx c i < s₀.mats.length ∧
    s₀.mat A₀ (s₀.actLIdx c i) = (bimBal G R D hz).fL [c] i
  actR : ∀ c ≤ s₀.dims.length, ∀ i < F.k, s₀.actRIdx c i < s₀.mats.length ∧
    s₀.mat A₀ (s₀.actRIdx c i) = (bimBal G R D hz).fR [c] i
  actSz : ∀ c ≤ s₀.dims.length, RowsEnc.ActSz s₀ c
  sym : s₀.SymShapeOK
  /-- **The index bound**: every number and list length outside the literal entries. -/
  bound : tyMax Prog.shapeT (Shape.strip s₀) ≤ bnd prm.skel
  /-- The queries of the block tests of every layout whose words have at most `dG` letters. -/
  queries : ∀ lay : RowsLayout, (∀ y ∈ lay.2.1, y.2.2.length ≤ prm.2.2.2.1) →
    lay.2.2.1.length ≤ prm.2.2.2.1 → ∀ t ∈ testsAtFn s₀ lay [], queriesPresent s₀ t.1 = true
  /-- **The encoding blocks read fixed maps of the realized category**: when some extension has literal basis
  columns `bas`, every block of the encoding of the general word of codes `cs` has one map between words with
  the codes of the general word and of the block, whose bimodule reading its tokens evaluate to, with the sizes
  of these codes, at every extension with these basis columns. -/
  enc : ∀ (tl₀ : List DSlot) (extra₀ : List (List MTok × List MTok)) (bas : List ℕ), 0 < F.k →
    RowsEnc.BasisOK (s := s₀.extend tl₀ extra₀) (A := s₀.extendA A₀ tl₀) bas → ∀ cs : List ℕ,
      ∀ q ∈ encBlocks s₀ bas cs, ∃ (X Y : Word (Bool ⊕ κ)) (f : real (gl R D) X ⟶ real (gl R D) Y),
        gcodes (bimE G R D z) X = s₀.gl' (s₀.canonG cs) ∧ gcodes (bimE G R D z) Y = blkNl s₀ q.1 q.2.1 ∧
        ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)),
          RowsEnc.BasisOK (s := s₀.extend tl extra) (A := s₀.extendA A₀ tl) bas →
            RowsTok.Ev ((s₀.extend tl extra).mat (s₀.extendA A₀ tl)) (s₀.extend tl extra).rows
              (s₀.extend tl extra).cols q.2.2
              (s₀.csz (blkNl s₀ q.1 q.2.1), s₀.csz (s₀.gl' (s₀.canonG cs)), bimRead G hz f)

/-- **The linear tests at the bimodule readings**: for every test, the decoded value of every flat
matrix read from a map of the realized category between the words of the tested space agrees at the
paired entries. -/
def RepSem (s : Shape) (A : ℕ → FM) (ts : List TestSpec) : Prop :=
  ∀ t ∈ ts, ∀ M : FM, CornerRd G R D hz (s.rl (s.odec t.1.1.1) ++ s.sl (s.canonS t.1.1.2))
      (s.rl (s.odec t.1.2.1) ++ s.sl (s.canonS t.1.2.2)) M →
    ∀ q ∈ t.2.2.2, s.decodeF A t M q.1.1 q.1.2 = s.decodeF A t M q.2.1 q.2.2

/-- **The completed skeleton has a model**: matrices in their boxes, the action checks and the checks
of the symmetry, a model in which data read from the shape pass the listed checks, and every listed
term of every tested space reads a map of the realized category. -/
def SkelModel (s : Shape) (A : ℕ → FM) : Prop :=
  (∀ k, Boxed (s.rows k) (s.cols k) (A k)) ∧ s.ActionChecks A ∧ s.SymChecks A ∧
    ∃ (Mo : Model s A) (Da : Mo.WData), Da.Matches ∧ Mo.ListedChecksAt Da ∧
      ∀ (i j : Option s.Rem) (U V : Word s.Sym), ∀ h ∈ Mo.hterms i j U V,
        CornerRd G R D hz (s.rl i ++ s.sl U) (s.rl j ++ s.sl V) (Mo.r.read h)

/-- **The data a branch lists at a realized corner** (Theorem 45.2 with Lemma 43.2 and Section 43):
declared slots and generators of the whole category within the integers `prm`, and, at every skeleton
carrying them, appended slots and further identities within `prm` such that the completed shape is
valid, has its literal entries at every environment of `Env`, satisfies its further identities, and
passes the linear tests at the bimodule readings. -/
def SkelSupply (prm : PairInts) (bnd : SkelInts → ℕ) (valid : Shape → Bool)
    (tests : Shape → List TestSpec) (Env : List ℝ → Prop) : Prop :=
  ∃ (hs : List DSlot) (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)),
    (∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ prm.2.2.2.1) ∧
    hs.length + Gs.length ≤ prm.2.2.2.2.1 ∧ (∀ h ∈ hs, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1) ∧
    ∀ (s₀ : Shape) (A₀ : ℕ → FM), SkelFacts G R D hz prm bnd hs Gs s₀ A₀ →
      ∃ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) ∧
        tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ prm.2.2.2.2.2.2 ∧
        valid (s₀.extend tl extra).fillUniv = true ∧
        (∀ L, Env L → (s₀.extend tl extra).fillUniv.Lits L (s₀.extendA A₀ tl)) ∧
        (s₀.extend tl extra).fillUniv.Extra (s₀.extendA A₀ tl) ∧
        RepSem G R D hz (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) (tests (s₀.extend tl extra).fillUniv)

/-- **The linear tests in a model whose listed terms read maps of the realized category** follow from
the linear tests at the bimodule readings. -/
theorem replicaAt_of_repSem {s : Shape} {A : ℕ → FM} {ts : List TestSpec} (Mo : Model s A)
    (hT : ∀ (i j : Option s.Rem) (U V : Word s.Sym), ∀ h ∈ Mo.hterms i j U V,
      CornerRd G R D hz (s.rl i ++ s.sl U) (s.rl j ++ s.sl V) (Mo.r.read h))
    (hR : RepSem G R D hz s A ts) : Mo.ReplicaAt ts := by
  intro t ht h hh q hq
  exact hR t ht _ (hT _ _ _ _ h hh) q hq

end Corner

/-! ### The components of an extension -/

namespace Shape

variable (s : Shape) (tl : List DSlot) (extra : List (List MTok × List MTok))

/-- Extending a shape keeps its letter dimensions. -/
@[simp] theorem dims_extend : (s.extend tl extra).dims = s.dims := rfl
/-- Extending a shape keeps the number of symmetric letters. -/
@[simp] theorem nsym_extend : (s.extend tl extra).nsym = s.nsym := rfl
/-- Extending a shape keeps its reference dimension. -/
@[simp] theorem kdim_extend : (s.extend tl extra).kdim = s.kdim := rfl
/-- Extending a shape appends the entries of the tail slots to its matrices. -/
@[simp] theorem mats_extend : (s.extend tl extra).mats = s.mats ++ tl.map DSlot.entry := rfl
/-- Extending a shape keeps the swaps. -/
@[simp] theorem swaps_extend : (s.extend tl extra).swaps = s.swaps := rfl
/-- Extending a shape keeps the passages. -/
@[simp] theorem remPass_extend : (s.extend tl extra).remPass = s.remPass := rfl
/-- Extending a shape keeps the listed maps `b`. -/
@[simp] theorem bmaps_extend : (s.extend tl extra).bmaps = s.bmaps := rfl
/-- Extending a shape keeps the encoding blocks. -/
@[simp] theorem eblocks_extend : (s.extend tl extra).eblocks = s.eblocks := rfl
/-- Extending a shape keeps the symmetric generators. -/
@[simp] theorem symGens_extend : (s.extend tl extra).symGens = s.symGens := rfl
/-- Extending a shape keeps the category generators. -/
@[simp] theorem catGens_extend : (s.extend tl extra).catGens = s.catGens := rfl
/-- Extending a shape keeps the queries. -/
@[simp] theorem queries_extend : (s.extend tl extra).queries = s.queries := rfl
/-- The extra identities of an extended shape are the given ones. -/
@[simp] theorem extra_extend : (s.extend tl extra).extra = extra := rfl
/-- Extending a shape keeps its left action slots. -/
@[simp] theorem actL_extend : (s.extend tl extra).actL = s.actL := rfl
/-- Extending a shape keeps its right action slots. -/
@[simp] theorem actR_extend : (s.extend tl extra).actR = s.actR := rfl

/-- Extending a shape keeps the row counts of its own slots. -/
theorem rows_extend_lt {k : ℕ} (hk : k < s.mats.length) : (s.extend tl extra).rows k = s.rows k := by
  simp only [rows, mats_extend, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Extending a shape keeps the column counts of its own slots. -/
theorem cols_extend_lt {k : ℕ} (hk : k < s.mats.length) : (s.extend tl extra).cols k = s.cols k := by
  simp only [cols, mats_extend, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Extending a shape keeps the literal flags of its own slots. -/
theorem litOf_extend_lt {k : ℕ} (hk : k < s.mats.length) : (s.extend tl extra).litOf k = s.litOf k := by
  simp only [litOf, mats_extend, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- The extended matrix assignment agrees with `A` on the shape's own slots. -/
theorem extendA_lt (A : ℕ → FM) {k : ℕ} (hk : k < s.mats.length) : s.extendA A tl k = A k := by
  simp [extendA, hk]

/-- **The matrices of an extension agree with those of the shape at its slots.** -/
theorem mat_extend_lt (A : ℕ → FM) {k : ℕ} (hk : k < s.mats.length) :
    (s.extend tl extra).mat (s.extendA A tl) k = s.mat A k := by
  rw [mat, mat, rows_extend_lt s tl extra hk, cols_extend_lt s tl extra hk, extendA_lt s tl A hk]

/-- The appended slot number `j` is the slot `|s.mats| + j` of the extension. -/
theorem mats_extend_tail {j : ℕ} (hj : j < tl.length) :
    (s.extend tl extra).mats.getD (s.mats.length + j) (0, 0, none) = tl[j].entry := by
  rw [mats_extend, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

/-- The extended matrix assignment at position `|mats| + j` is the matrix of the `j`-th tail slot. -/
theorem extendA_tail (A : ℕ → FM) {j : ℕ} (hj : j < tl.length) :
    s.extendA A tl (s.mats.length + j) = tl[j].2.2.2 := by
  simp only [extendA, show ¬ s.mats.length + j < s.mats.length by omega, ite_false,
    Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

end Shape

end SymPlGH.Decision.Compile.Bal
