module

public import SymPlGH.Paper.Section14RecordInterface
public import SymPlGH.Even.Direct.RecordCommonAssembly
public import SymPlGH.Even.Direct.RecordTextVariables

/-!
# The table of the closed diagram (Lemmas 14.34 and 14.37): definitions and statements

The expansion `D⁺` of the closed diagram `D` of Lemma 14.23 is a plane diagram made of local tensors from a list
fixed with `W`, bends and crossings. It is written over the program of the strings of the closed record as a
compressed plane expression (`CExpr`): an occurrence `occ k` is a local tensor, a leaf of the renumbering tree; a
reader `read a` stands at the start of a run, on its first letter; a table coupon is a crossing of a colour wire with a
string; a cup and a cap are the bends of a string. Its expansion over the datum of the labels is a closed plane
expression over the local tensors.

`PlusData` collects what is fixed with `W`: the field of the entries with its complex embedding, the datum of the
labels with its laws, the expansion of the letters, crossings and bends, the code of the lists, and the decoders of
the labels at the positions: at a leaf, a list read as the bijection of the numbers of the family; at the start of a
run, one number.

The **positions** of the table (`PlusData.width`) are one for each run and one for each leaf and each number of the
family. The **table** `PlusData.F` at a tuple of numbers is the record of the expansion at the labels that the
tuple names, summed over the labels that it does not name (`blockRecord` of a `marginal`), zero where the numbers at a
leaf are no list.

`Lemma14_20With` is Lemma 14.34 for a given expansion of records, in the setting of Lemma 14.23; `Lemma14_20And23With`
adds Lemma 14.37 for the same table: a polynomial-time program that returns zero or the exponents of `F(z)` over a
fixed finite set of scalars.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation SymPlGH.UnitEquation SymPlGH.Core SymPlGH.Bridge
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

/-- **The data of the expansion fixed with `W`**: the field `L` of the entries with its complex embedding, the datum
of the labels with its laws, the expansion of the letters, crossings and bends into it, the group of its lists with
their code among `labels` labels, the record of a closed expression at the labels of its nodes and readers with its
sum, the number of the numbers of the family, and the decoders of a label at a leaf (a bijection of the numbers) and
at the start of a run on a letter (one number), injective where defined. -/
structure PlusData where
  L : ExactFieldPresentation
  numberField : NumberField L.K
  ι : L.K →+* ℂ
  R : RecordDatum L
  laws : R.Laws
  X : CompressedExpansion R.signature
  lists : Type
  [listsFintype : Fintype lists]
  [listsDecEq : DecidableEq lists]
  labels : ℕ
  code : lists ↪ Fin labels
  readers : Fin R.letters → ℕ
  readers_le : ∀ a, readers a ≤ labels
  recOf : (E : SymPlGH.Evaluation.Odd.Record.Expr R.signature [] []) →
    SymPlGH.Evaluation.Odd.Record.Expr.Labels lists readers E → L.K
  recOf_sum : ∀ E, ∑ ℓ, recOf E ℓ = SymPlGH.Evaluation.Odd.Record.Expr.value R.letterDim R.signatureMat E () ()
  numbers : ℕ
  numbers_pos : 0 < numbers
  decodeLeaf : Fin labels → Option (Fin numbers → Fin numbers)
  decodeLeaf_bijective : ∀ a t, decodeLeaf a = some t → Function.Bijective t
  decodeLeaf_injective : ∀ a a' t, decodeLeaf a = some t → decodeLeaf a' = some t → a = a'
  decodeStart : Fin R.letters → Fin labels → Option (Fin numbers)
  decodeStart_injective : ∀ l a a' t, decodeStart l a = some t → decodeStart l a' = some t → a = a'

attribute [instance] PlusData.numberField PlusData.listsFintype PlusData.listsDecEq

namespace PlusData

variable (P : PlusData)

/-- The kind of the variable `j` of an expansion: `none` for a leaf, `some a` for the start of a run on the letter
`a`. -/
def kindAt (c : CExpr P.R.signature) (j : ℕ) : Option (Fin P.R.letters) := (CExpr.varKinds c).getD j none

/-- **The positions of a variable**: one for each number of the family at a leaf, one at the start of a run. -/
def width (c : CExpr P.R.signature) (j : ℕ) : ℕ := if (P.kindAt c j).isSome then 1 else P.numbers

/-- The decoder of the labels of the variable `j` into the numbers at its positions. -/
def decode (c : CExpr P.R.signature) (j : ℕ) : Fin P.labels → Option (Fin (P.width c j) → Fin P.numbers) :=
  fun a => if h : (P.kindAt c j).isSome then
      (P.decodeStart ((P.kindAt c j).get h) a).map fun t _ => t
    else (P.decodeLeaf a).map fun t i => t (Fin.cast (by simp [width, h]) i)

/-- **The leaves of an expansion**: its local tensors. -/
def leaves (c : CExpr P.R.signature) : ℕ := ((CExpr.varKinds c).filter Option.isNone).length

/-- **The runs of an expansion**: the starts of its runs. -/
def runs (c : CExpr P.R.signature) : ℕ := ((CExpr.varKinds c).filter Option.isSome).length

/-- **The table `F` of an expansion** with a closed expansion `E` over the datum and the coordinates `ps` of its
variables: at a tuple of numbers at the positions, the record of `E` at the labels named by the tuple, summed over the
labels that the tuple does not name (the edges and the coupons of list `1`); zero where the numbers at a position
name no label. -/
def F (ws : WordProgram) (c : CExpr P.R.signature) {E : SymPlGH.Evaluation.Odd.Record.Expr P.R.signature [] []}
    {ps : List ℕ} (h : CExpr.expandVars P.X ws c = some (⟨[], [], E⟩, ps)) :
    (Fin (∑ j : Fin ps.length, P.width c j) → Fin P.numbers) → ℂ :=
  fun t => P.ι (blockRecord (fun j : Fin ps.length => P.width c j) (fun j => P.decode c j)
    (marginal (CExpr.selectOf P.X ws h) (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord P.code (P.recOf E))) t)

/-- **The longest output of a coupon of the datum.** -/
def maxOut : ℕ := (List.finRange P.R.signature.coupons).foldr (fun k m => max (P.R.signature.output k).length m) 0

theorem le_maxOut (k : Fin P.R.signature.coupons) : (P.R.signature.output k).length ≤ P.maxOut := by
  unfold maxOut
  have : ∀ (l : List (Fin P.R.signature.coupons)), k ∈ l →
      (P.R.signature.output k).length ≤ l.foldr (fun k m => max (P.R.signature.output k).length m) 0 := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons a l ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hl with rfl | hl
        · exact le_max_left _ _
        · exact le_trans (ih hl) (le_max_right _ _)
  exact this _ (List.mem_finRange k)

end PlusData

/-- **The local tensors and crossings of the expansion in the datum** (the paragraph 'The expansion of the closed
diagram'). The letters of the kit are strings of letters of the datum (`wl`, the genuine dual for a dual letter), and a
program of the kit is read as a program of the datum (`flat`, with the address `flatAddr` of every node); `letters`
lists the letters of the datum, and `colour s` is the colour wire of the side `s`. The catalogue names: the coupon of a
fixed tensor of the kit between two words (a box of the entrance or the map of its base-vector form, a base vector, a
map `R` or `R*`); a listed readout of a side, from the colour wire of the side to its wire; the
inclusion of a displacement wire into the matrices of the colour wire of a side, and its adjoint; the equality tensors
of the colour of a side with one, two and three legs; the map `β` of a single displacement wire past a single wire; the
side of a displacement wire; and the one label of the crossings: the colour wire of a side, a current letter, passes a
string from its right, `Y A → A Y`, by the passage of its colour (the other crossings are this one with bends). Every
coupon has the words it is named by; the transport of a string of old letters past a current `(M, false)` of a bank
(`trans_some`, to the current `trW Y M`), the crossings of words of old letters (`oldNames`, the names of the wire types)
and the cups and caps of words of the datum have their expansions. -/
structure PlusCatalogue (P : PlusData) where
  wl : Letter → Word
  wl_dual : ∀ a : Letter, wl (a.1, !a.2) = SymPlGH.NativeOwner.WordNode.dualWord (wl a)
  flat : WordProgram → WordProgram
  flatAddr : WordProgram → ℕ → ℕ
  flat_word : ∀ ws i, i < ws.length → (flat ws).word (flatAddr ws i) = (ws.word i).flatMap wl
  flatAddr_lt : ∀ ws i, i < ws.length → flatAddr ws i < (flat ws).length
  letters : List Letter
  letters_dual : ∀ a ∈ letters, (a.1, !a.2) ∈ letters
  wl_listed : ∀ (a : Letter), ∀ b ∈ wl a, b ∈ letters
  colour : Bool → Letter
  fixed : ℕ → Word → Word → Option (Fin P.R.signature.coupons)
  fixed_words : ∀ t u v k, fixed t u v = some k →
    P.R.signature.input k = (u.flatMap wl).map P.X.letterOf ∧ P.R.signature.output k = (v.flatMap wl).map P.X.letterOf
  readout : Bool → ℕ → Option (Fin P.R.signature.coupons)
  readoutWire : Bool → ℕ → Letter
  readout_words : ∀ s j k, readout s j = some k → P.R.signature.input k = [P.X.letterOf (colour s)] ∧
    P.R.signature.output k = (wl (readoutWire s j)).map P.X.letterOf
  past : Word → ℕ → Bool → Word → Word → Option (Fin P.R.signature.coupons)
  past_words : ∀ X w inv u v k, past X w inv u v = some k →
    P.R.signature.input k = (u.flatMap wl).map P.X.letterOf ∧ P.R.signature.output k = (v.flatMap wl).map P.X.letterOf
  inclusion : Bool → Letter → Option (Fin P.R.signature.coupons)
  inclusion_words : ∀ s w k, inclusion s w = some k →
    P.R.signature.input k = (wl w).map P.X.letterOf ∧
      P.R.signature.output k = [P.X.letterOf ((colour s).1, !(colour s).2), P.X.letterOf (colour s)]
  inclusionAdj : Bool → Letter → Option (Fin P.R.signature.coupons)
  inclusionAdj_words : ∀ s w k, inclusionAdj s w = some k →
    P.R.signature.input k = [P.X.letterOf ((colour s).1, !(colour s).2), P.X.letterOf (colour s)] ∧
      P.R.signature.output k = (wl w).map P.X.letterOf
  eqOne : Bool → Option (Fin P.R.signature.coupons)
  eqOne_words : ∀ s k, eqOne s = some k →
    P.R.signature.input k = [] ∧ P.R.signature.output k = [P.X.letterOf (colour s)]
  eqTwo : Bool → Option (Fin P.R.signature.coupons)
  eqTwo_words : ∀ s k, eqTwo s = some k →
    P.R.signature.input k = [P.X.letterOf ((colour s).1, !(colour s).2), P.X.letterOf (colour s)] ∧
      P.R.signature.output k = []
  eqDup : Bool → Option (Fin P.R.signature.coupons)
  eqDup_words : ∀ s k, eqDup s = some k →
    P.R.signature.input k = [P.X.letterOf (colour s)] ∧
      P.R.signature.output k = [P.X.letterOf (colour s), P.X.letterOf (colour s)]
  side : Letter → Bool
  trLabel : ℕ
  oldNames : List ℕ
  crossLabel : ℕ
  cross_some : ∀ (s : Bool) (Y : Word), (∀ a ∈ Y, a.1 ∈ oldNames) →
    (P.X.table crossLabel (Y ++ [colour s]) (colour s :: Y)).isSome
  colour_mem : ∀ s, colour s ∈ letters ∧ ((colour s).1, !(colour s).2) ∈ letters
  bank : ℕ → Prop
  bank_dec : DecidablePred bank
  trW : Word → ℕ → ℕ
  transLabel : ℕ
  trans_some : ∀ (Y : Word) (M : ℕ), (∀ a ∈ Y, a.1 ∈ oldNames) → bank M →
    (P.X.table transLabel (Y ++ [(M, false)]) ((trW Y M, false) :: Y)).isSome
  cup_some : ∀ Y : Word, (∀ a ∈ Y, a ∈ letters) → (P.X.cup Y).isSome
  cap_some : ∀ Y : Word, (∀ a ∈ Y, a ∈ letters) → (P.X.cap Y).isSome

/-! ## What the expansion asks of the run of Lemma 14.23 -/

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)

/-- **The records of a run are well typed**: every node of the expressions of every record of the run has its items
at the source and the target, with the words of its value (Step 1 (c); `Record.WellTyped`, given by its definition in
`Section14RecordPlusLegs`, as a predicate `wellTyped`). -/
def RunWellTypedWith (wellTyped : RecordKit → Record → Prop) (K : RecordKit) (run : Input D → RecordRun) : Prop :=
  ∀ x, ∀ r ∈ (run x).records, wellTyped K r

/-- **The outcome of a run is computed in polynomial time**: a program printing the closed record with the node of its
content, or nothing. -/
def RunOutcomeProgram (run : Input D → RecordRun) (recordBits : BitEncoding Record) : Prop :=
  ∃ program : Program (Input D) (Option (Record × ℕ)) (InputBits D)
      (optionBitEncoding (prodBitEncoding recordBits natBitEncoding)),
    ∀ x, program.run x = (run x).outcome

end Run

/-- **Lemma 14.34 (Table) at the table of the data of an expansion** (`PlusData.F`),
for an expansion `plus` of records, in the setting of Lemma 14.23 (an even datum of finite
raw type, the kit of the wire system at `W`, the run of the moves, which ends without a closed record only when the
value is `0`): for every instance with a closed record `r` the
expansion of `r`, a compressed expression over a program of the strings of the datum, closes; the number of positions
(one for each run and one for each leaf and each number of the family) is bounded by a polynomial in `|G|`; and with
the scalar `c₊ ≠ 0` of the fixed scalars taken out of the diagram, `Z(D) = c₊ ∑_z F(z)`. -/
def Lemma14_20With (plus : ∀ P : PlusData, PlusCatalogue P → RecordKit → Record → WordProgram × CExpr P.R.signature) : Prop :=
  ∀ {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period),
    FramedCyclicPresentation.IsEvenDatum D period → C.HasFiniteRawType → D.ConjugationRoots →
    ∃ (K : RecordKit) (m : ℕ) (run : Input D → RecordRun) (Q : PlusData) (Cat : PlusCatalogue Q) (a b : ℕ),
      (∀ x, (run x).outcome = none → value D x = 0) ∧
      (∀ x r root, (run x).outcome = some (r, root) →
        r.IsClosed root ∧ value D x = (n : ℂ) ^ r.q * r.closedValue K root) ∧
      ∀ x r root, (run x).outcome = some (r, root) →
        ∃ (E : SymPlGH.Evaluation.Odd.Record.Expr Q.R.signature [] []) (ps : List ℕ)
          (h : CExpr.expandVars Q.X (plus Q Cat K r).1 (plus Q Cat K r).2 = some (⟨[], [], E⟩, ps)),
          (∑ j : Fin ps.length, Q.width (plus Q Cat K r).2 j) =
            Q.runs (plus Q Cat K r).2 + Q.leaves (plus Q Cat K r).2 * Q.numbers ∧
          Q.runs (plus Q Cat K r).2 + Q.leaves (plus Q Cat K r).2 * Q.numbers ≤ a * (gsize D x + 1) ^ b ∧
          r.cplus K m ≠ 0 ∧ r.closedValue K root = r.cplus K m * ∑ z, Q.F (plus Q Cat K r).1 (plus Q Cat K r).2 h z

/-- **Lemmas 14.34 (Table) and 14.37 (Entries) at the table of the data of an expansion** (`PlusData.F`), for an
expansion `plus` of records: the statement of
`Lemma14_20With`, and for the same table a polynomial-time program that, for every instance and every tuple `z` of
numbers at the positions, returns zero (`none`) or the exponents of `F(z)` over a fixed finite set of scalars (a
ledger of a finitely generated group embedded in the units of a finite set of primes of `L`). -/
def Lemma14_20And23With (plus : ∀ P : PlusData, PlusCatalogue P → RecordKit → Record → WordProgram × CExpr P.R.signature) : Prop :=
  ∀ {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period),
    FramedCyclicPresentation.IsEvenDatum D period → C.HasFiniteRawType → D.ConjugationRoots →
    ∃ (K : RecordKit) (m : ℕ) (run : Input D → RecordRun) (Q : PlusData) (Cat : PlusCatalogue Q) (a b : ℕ),
      (∀ x, (run x).outcome = none → value D x = 0) ∧
      (∀ x r root, (run x).outcome = some (r, root) →
        r.IsClosed root ∧ value D x = (n : ℂ) ^ r.q * r.closedValue K root) ∧
      ∃ (Γ : Type) (_ : CommGroup Γ) (_ : Fintype (CommGroup.torsion Γ)) (k : ℕ)
        (units : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers Q.L.K)))
        (emb : ScalarLedger Γ k →* units.unit Q.L.K),
        units.Finite ∧ Function.Injective emb ∧
        ∃ entry : Program (RecordEntryQuery (Input D) Q.numbers) (Option (ScalarLedger Γ k))
            (recordEntryQueryBits (InputBits D)) (optionBitEncoding (scalarLedgerBits Γ k)),
          ∀ x r root, (run x).outcome = some (r, root) →
            ∃ (E : SymPlGH.Evaluation.Odd.Record.Expr Q.R.signature [] []) (ps : List ℕ)
              (h : CExpr.expandVars Q.X (plus Q Cat K r).1 (plus Q Cat K r).2 = some (⟨[], [], E⟩, ps)),
              (∑ j : Fin ps.length, Q.width (plus Q Cat K r).2 j) =
            Q.runs (plus Q Cat K r).2 + Q.leaves (plus Q Cat K r).2 * Q.numbers ∧
              Q.runs (plus Q Cat K r).2 + Q.leaves (plus Q Cat K r).2 * Q.numbers ≤ a * (gsize D x + 1) ^ b ∧
              r.cplus K m ≠ 0 ∧ r.closedValue K root = r.cplus K m * ∑ z, Q.F (plus Q Cat K r).1 (plus Q Cat K r).2 h z ∧
              ∀ z, Q.ι (probeCoordinateValue ((units.unit Q.L.K).subtype.comp emb) (entry.run (x, List.ofFn z))) =
                Q.F (plus Q Cat K r).1 (plus Q Cat K r).2 h z

end SymPlGH.Paper.Section14Record
