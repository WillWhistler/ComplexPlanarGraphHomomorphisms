module

public import SymPlGH.Paper.Section14PlusDiscFold
public import SymPlGH.Paper.Section14PlusDiscDirections
public import SymPlGH.Paper.Section14PlusFoldLayout
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Encoding.FiniteType
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# The computed Rule 1 table, the direction query and the program of the discs of the fold (Lemma 14.36)

In the proof of Lemma 14.36 the value of every disc `Δ` of the list at a tuple `z` is, up to a nonzero scalar, one of
finitely many multilinear maps (`DiscShapes`: the local tensor `Λ_𝐥` of Rule 1 at its local labels `𝐥`, and the maps
of Rules 2 and 3) applied to the values of the discs inside it, which are earlier entries of the list; and every value
is a multiple of one of finitely many directions `dir k` (Lemma 14.56).

* `rule1Good`, `rule1OptionCodes`, `exists_rule1OptionsP`: **the computed Rule 1 table**: at every shape, the choices
  `𝐥` and the tuples `k` of directions with `Λ_𝐥(dir k₁, …, dir kₘ) ≠ 0`, printed by a program of the shape;
  `rule1GoodV_iff_table`: on the values, `Rule1GoodV` is the table at the tuples attained;
* `dirCode`, `dirCodes`, `exists_dirQueryP`, `dirQueryP_read`: **the direction query**: at an entry `t` of the list
  and a tuple `z`, the code of the direction of the value of the entry, computed from the entries inside it by the
  table of the directions of the shapes, read by a program on the tuple (the field `read` of `FoldHyps`);
  `exists_layoutQueryP`: the query of the labels of the layout, the maps of the first part at the even labels and the
  directions at the odd ones;
* `entryPieces`, `discBlocks`, `exists_discBlocksP`, `discBlocks_eq`: **the part of the discs of the list of the
  fold** printed from the environment: the blocks of `plusDiscBlocks`, the pieces of a disc of Rule 1 read off the
  table; `entryPieces_rule1_union`, `entryPieces_refs`: the set `R` of a disc of Rule 1 is the union of its pieces.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run getDP getDP_run consP consP_run appP appP_run
  singleProgram singleProgram_run)
open SymPlGH.Complexity.TM2ThreadedListFold (IntermediateStateSizeBound)

attribute [local instance] Classical.propDecidable

/-! ## The shapes of the discs and the codes of the directions -/

section Shapes

variable (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (r : ℕ)

/-- **The shapes of the discs**: finitely many shapes, at every shape and every choice `v` (the local labels of Rule 1)
a number of discs inside and a multilinear map of their values. -/
structure DiscShapes where
  count : ℕ
  holes : Fin count → Fin r → ℕ
  map : (s : Fin count) → (v : Fin r) → MultilinearMap (RingHom.id K) (fun _ : Fin (holes s v) => V) V

variable {K V r}

/-- The largest number of discs inside a disc of a shape. -/
def DiscShapes.maxHoles (Sh : DiscShapes K V r) : ℕ :=
  (Finset.univ : Finset (Fin Sh.count × Fin r)).sup fun p => Sh.holes p.1 p.2

variable (K) in
/-- **The code of the direction of a value** among the directions `dir`: a code of its direction `lineDir`, when
there is one, and `0` otherwise. It depends on the direction of the value only. -/
def dirCode [NeZero r] (dir : Fin r → V) (w : V) : Fin r :=
  if h : ∃ k, dir k = lineDir K w then h.choose else 0

variable [NeZero r] {dir : Fin r → V}

/-- The code of a value is read off its direction. -/
theorem dirCode_eq_of_lineDir_eq {w w' : V} (h : lineDir K w = lineDir K w') :
    dirCode K dir w = dirCode K dir w' := by
  unfold dirCode
  simp only [h]

/-- **A code of a direction among the directions is a code of the value.** -/
theorem dir_dirCode {w : V} (hw : lineDir K w ∈ Set.range dir) : dir (dirCode K dir w) = lineDir K w := by
  have h : ∃ k, dir k = lineDir K w := hw
  simp only [dirCode, h, dite_true]
  exact h.choose_spec

/-- **Nonzero multiples have the code of the value.** -/
theorem dirCode_smul {a : K} (ha : a ≠ 0) (w : V) : dirCode K dir (a • w) = dirCode K dir w :=
  dirCode_eq_of_lineDir_eq ((lineDir_eq_iff _ _).mpr (projectiveRay_smul_nonzero K a ha w))

/-- **Every value is a nonzero multiple of the direction of its code**, when its direction is one of the
directions. -/
theorem eq_smul_dir_dirCode {w : V} (hw : lineDir K w ∈ Set.range dir) :
    ∃ c : K, c ≠ 0 ∧ w = c • dir (dirCode K dir w) := by
  rw [dir_dirCode hw]
  by_cases h0 : w = 0
  · exact ⟨1, one_ne_zero, by rw [h0, lineDir_zero, smul_zero]⟩
  · exact lineDir_spec h0

end Shapes

/-! ## The computed Rule 1 table -/

section Rule1Table

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {r : ℕ}
  (Sh : DiscShapes K V r) (dir : Fin r → V)

/-- The options of Rule 1 at a shape: a choice of the local labels and a direction code for every disc inside. -/
abbrev Rule1Option (s : Fin Sh.count) := Σ v : Fin r, (Fin (Sh.holes s v) → Fin r)

/-- **The table of Rule 1**: the map of the choice does not vanish at the directions of the option. -/
def rule1Good (s : Fin Sh.count) (o : Rule1Option Sh s) : Prop :=
  Sh.map s o.1 (fun j => dir (o.2 j)) ≠ 0

/-- **The good options of Rule 1 at a shape**, as the choice and the list of the direction codes. -/
def rule1OptionCodes (s : Fin Sh.count) : List (ℕ × List ℕ) :=
  (((Finset.univ : Finset (Rule1Option Sh s)).toList.filter fun o => decide (rule1Good Sh dir s o)).map
    fun o => ((o.1 : ℕ), List.ofFn fun j => ((o.2 j : Fin r) : ℕ)))

/-- **The computed Rule 1 table is a program of the shape.** -/
theorem exists_rule1OptionsP :
    ∃ P : Program (Fin Sh.count) (List (ℕ × List ℕ)) (finBitEncoding Sh.count)
        (listBitEncoding (prodBitEncoding NB (listBitEncoding NB))),
      ∀ s, P.run s = rule1OptionCodes Sh dir s :=
  ⟨ofFiniteDomain _ _ (rule1OptionCodes Sh dir), fun _ => rfl⟩

/-- **The options printed by the table** are the choices `v` and direction codes `k` with `Λ_v(dir k) ≠ 0`. -/
theorem mem_rule1OptionCodes (s : Fin Sh.count) (v : ℕ) (ks : List ℕ) :
    (v, ks) ∈ rule1OptionCodes Sh dir s ↔
      ∃ o : Rule1Option Sh s, rule1Good Sh dir s o ∧ v = o.1 ∧ ks = List.ofFn fun j => ((o.2 j : Fin r) : ℕ) := by
  simp only [rule1OptionCodes, List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
    decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨fun ⟨o, ho, e1, e2⟩ => ⟨o, ho, e1.symm, e2.symm⟩, fun ⟨o, ho, e1, e2⟩ => ⟨o, ho, e1.symm, e2.symm⟩⟩

variable {n d : ℕ} {dom : (Fin n → Fin d) → Prop}

/-- **`Rule1GoodV` is the table at the attained tuples** (Lemma 14.50, in the proof of Lemma 14.36): when every
nonzero value of a disc inside has the direction of its code, the local labels `l` and the codes `k` are good exactly
when they are attained at a tuple of `Inv` with nonzero values and the map `Λ_l` does not vanish at the directions of
`k`. -/
theorem rule1GoodV_iff_table {Lab J N : Type} [Fintype J] {Mj : J → Type} [∀ j, AddCommGroup (Mj j)]
    [∀ j, Module K (Mj j)] [AddCommGroup N] [Module K N]
    (F : Lab → MultilinearMap (RingHom.id K) Mj N) (loc : (Fin n → Fin d) → Lab)
    (v : Lab → (Fin n → Fin d) → ∀ j, Mj j) (dl : Lab → J → (Fin n → Fin d) → Fin r) (dirv : ∀ j, Fin r → Mj j)
    (hdl : ∀ l j z, dom z → v l z j ≠ 0 → lineDir K (v l z j) = dirv j (dl l j z)) (l : Lab) (k : J → Fin r) :
    Rule1GoodV (dom := dom) F loc v dl l k ↔
      (∃ z', dom z' ∧ loc z' = l ∧ ∀ j, (dom z' ∧ v l z' j ≠ 0) ∧ dl l j z' = k j) ∧
        F l (fun j => dirv j (k j)) ≠ 0 := by
  constructor
  · rintro ⟨z', hz', hl', hk', hF⟩
    refine ⟨⟨z', hz', hl', hk'⟩, ?_⟩
    choose c hc hcv using fun j => lineDir_spec (K := K) (hk' j).1.2
    have e : ∀ j, v l z' j = c j • dirv j (k j) := fun j => by
      rw [← (hk' j).2, ← hdl l j z' hz' (hk' j).1.2]
      exact hcv j
    exact (multilinear_smul_ne_zero_iff (F l) (v l z') (fun j => dirv j (k j)) c hc e).mp hF
  · rintro ⟨⟨z', hz', hl', hk'⟩, hF⟩
    refine ⟨z', hz', hl', hk', ?_⟩
    choose c hc hcv using fun j => lineDir_spec (K := K) (hk' j).1.2
    have e : ∀ j, v l z' j = c j • dirv j (k j) := fun j => by
      rw [← (hk' j).2, ← hdl l j z' hz' (hk' j).1.2]
      exact hcv j
    exact (multilinear_smul_ne_zero_iff (F l) (v l z') (fun j => dirv j (k j)) c hc e).mpr hF

end Rule1Table

/-! ## Lists of bounded length, and two folds -/

section Bounded

open SymPlGH.Complexity.TM2ThreadedListFold (IntermediateStateSizeBound stateAfter foldWords)

/-- **Lists of length at most `H`**, a finite type over a finite type. -/
def BoundedList (α : Type) (H : ℕ) : Type := {l : List α // l.length ≤ H}

instance (α : Type) [DecidableEq α] (H : ℕ) : DecidableEq (BoundedList α H) :=
  inferInstanceAs (DecidableEq {l : List α // l.length ≤ H})

theorem boundedList_finite (α : Type) [Finite α] (H : ℕ) : Finite (BoundedList α H) := by
  refine Finite.of_injective (fun l : BoundedList α H =>
    ((⟨l.1.length, Nat.lt_succ_of_le l.2⟩ : Fin (H + 1)), fun j : Fin H => l.1[(j : ℕ)]?)) ?_
  intro a b h
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  apply Subtype.ext
  apply List.ext_getElem?
  intro j
  by_cases hj : j < H
  · exact congrFun h.2 ⟨j, hj⟩
  · rw [List.getElem?_eq_none (by have := a.2; omega), List.getElem?_eq_none (by have := b.2; omega)]

noncomputable instance (α : Type) [Fintype α] [DecidableEq α] (H : ℕ) : Fintype (BoundedList α H) := by
  haveI := boundedList_finite α H
  exact Fintype.ofFinite _

variable {α : Type} (H : ℕ)

/-- **The code of a list**: the list when its length is at most `H`. -/
def boundedCode (l : List α) : Option (BoundedList α H) := if h : l.length ≤ H then some ⟨l, h⟩ else none

/-- One entry appended to the code of a list. -/
def boundedStep (p : Option (BoundedList α H) × α) : Option (BoundedList α H) :=
  match p.1 with
  | none => none
  | some l => boundedCode H (l.1 ++ [p.2])

theorem boundedStep_code (pre : List α) (a : α) : boundedStep H (boundedCode H pre, a) = boundedCode H (pre ++ [a]) := by
  unfold boundedCode
  by_cases h : pre.length ≤ H
  · simp only [h, dite_true, boundedStep, boundedCode]
  · have h' : ¬ (pre ++ [a]).length ≤ H := by rw [List.length_append]; omega
    simp only [h, dite_false, boundedStep, h']

theorem foldl_boundedStep (l pre : List α) :
    l.foldl (fun s a => boundedStep H (s, a)) (boundedCode H pre) = boundedCode H (pre ++ l) := by
  induction l generalizing pre with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, boundedStep_code, ih, List.append_assoc, List.singleton_append]

variable [Fintype α] [DecidableEq α] (eA : BitEncoding α)

/-- The bits of the codes of the lists of bounded length. -/
abbrev boundedBits : BitEncoding (Option (BoundedList α H)) := finiteTypeBitEncoding (Option (BoundedList α H))

theorem boundedStep_bound :
    IntermediateStateSizeBound (boundedBits H) eA (ofFiniteDomain (prodBitEncoding (boundedBits H) eA) (boundedBits H)
      (boundedStep H)).run (monomialMajorant (∑ b : Option (BoundedList α H), (boundedBits H).size b) 0) := by
  intro initial entries consumed remaining _
  simp only [monomialMajorant, pow_zero, mul_one, Polynomial.eval_C]
  exact finiteTypeBitEncoding_size_le_uniform _ _

/-- **The code of a list is computed by a program**, a fold of finite state over the list. -/
def boundedCodeP : Program (List α) (Option (BoundedList α H)) (listBitEncoding eA) (boundedBits H) :=
  (threadedListFold (boundedBits H) eA (ofFiniteDomain (prodBitEncoding (boundedBits H) eA) (boundedBits H)
      (boundedStep H)) _ 0 (boundedStep_bound H eA)).comp
    ((constant _ (boundedBits H) (boundedCode H [])).fanout (Program.identity _))

theorem boundedCodeP_run (l : List α) : (boundedCodeP H eA).run l = boundedCode H l := by
  simp only [boundedCodeP, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    threadedListFold_run, foldWords, ofFiniteDomain_run]
  rw [foldl_boundedStep, List.nil_append]

end Bounded

section AppendFold

open SymPlGH.Complexity.TM2ThreadedListFold (IntermediateStateSizeBound stateAfter)

variable {A En : Type} (eA : BitEncoding A) (eEn : BitEncoding En)

theorem listEncodingTokenCount_append_single (l : List A) (a : A) :
    listEncodingTokenCount eA (l ++ [a]) = listEncodingTokenCount eA l + eA.size a + 1 := by
  induction l with
  | nil => simp [listEncodingTokenCount]; omega
  | cons b l ih => simp only [List.cons_append, listEncodingTokenCount, ih]; omega

theorem length_lt_listEncodingTokenCount (l : List A) : l.length < listEncodingTokenCount eA l := by
  induction l with
  | nil => simp [listEncodingTokenCount]
  | cons b l ih => simp only [List.length_cons, listEncodingTokenCount]; omega

/-- **A fold appending one bounded entry per step has polynomially bounded states.** -/
theorem appendOne_sizeBound (f : List A × En → A) (M : ℕ) (hM : ∀ a, eA.size a ≤ M) :
    IntermediateStateSizeBound (listBitEncoding eA) eEn (fun p => p.1 ++ [f p]) (monomialMajorant (M + 1) 1) := by
  intro initial entries consumed remaining he
  have key : ∀ (c : List En) (s : List A), listEncodingTokenCount eA (stateAfter (fun p => p.1 ++ [f p]) s c) ≤
      listEncodingTokenCount eA s + c.length * (M + 1) := by
    intro c
    induction c with
    | nil => intro s; simp [stateAfter]
    | cons x c ih =>
        intro s
        have := ih (s ++ [f (s, x)])
        simp only [stateAfter, List.foldl_cons] at this ⊢
        rw [listEncodingTokenCount_append_single] at this
        have hx := hM (f (s, x))
        simp only [List.length_cons]
        nlinarith
  have hk := key consumed initial
  have hlen : consumed.length ≤ entries.length := by rw [he, List.length_append]; omega
  have hc := length_lt_listEncodingTokenCount eEn entries
  simp only [monomialMajorant_eval, pow_one, TM2ThreadedListFold.inputEncoding, prodBitEncoding_size,
    listBitEncoding_size]
  nlinarith

end AppendFold

/-! ## The entries of the list of discs -/

section Entries

/-- **An entry of the list of discs**: its shape, the index of the first set `{choice = v}` of its choices, the
positions of the discs inside it for every choice, and the pieces of its set `R` when it is not a disc of Rule 1. -/
abbrev FoldDiscEntry (c : ℕ) := Fin c × (ℕ × (List (List ℕ) × Option (List FramePiece)))

/-- Bits of an entry of the list of discs. -/
abbrev foldDiscEntryBits (c : ℕ) : BitEncoding (FoldDiscEntry c) :=
  prodBitEncoding (finBitEncoding c) (prodBitEncoding NB (prodBitEncoding (listBitEncoding (listBitEncoding NB))
    (optionBitEncoding frameDefBits)))

/-- The positions of the discs inside an entry at a choice. -/
def FoldDiscEntry.row {c : ℕ} (ent : FoldDiscEntry c) (v : ℕ) : List ℕ := ent.2.2.1.getD v []

end Entries

/-! ## The direction query -/

section Directions

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {r : ℕ} [NeZero r]
  (Sh : DiscShapes K V r) (dir : Fin r → V)
  {E : Type} {eE : BitEncoding E} {d : ℕ}
  (entsP : Program E (List (FoldDiscEntry Sh.count)) eE (listBitEncoding (foldDiscEntryBits Sh.count)))
  (chooseP : Program ((E × ℕ) × List (Fin d)) (Fin r)
    (prodBitEncoding (prodBitEncoding eE NB) (listBitEncoding (finBitEncoding d))) (finBitEncoding r))

/-- One step of a query of codes: the code of the entry `t`, read by the table `out` of its shape at its choice off
the codes of the discs of its row, appended to the codes of the earlier entries. -/
def codeStep (out : Fin Sh.count → Fin r → List (Fin r) → Fin r) (e : E) (zs : List (Fin d)) (st : List (Fin r))
    (te : ℕ × FoldDiscEntry Sh.count) : List (Fin r) :=
  st ++ [out te.2.1 (chooseP.run ((e, te.1), zs)) ((te.2.row (chooseP.run ((e, te.1), zs))).map fun p => st.getD p 0)]

/-- **The codes of all the entries** at a tuple, from the innermost outwards, by the table `out`. -/
def codeList (out : Fin Sh.count → Fin r → List (Fin r) → Fin r) (e : E) (zs : List (Fin d)) : List (Fin r) :=
  ((entsP.run e).mapIdx fun t ent => (t, ent)).foldl (codeStep Sh chooseP out e zs) []

/-- **The direction of a disc from the directions of the discs inside it**: the code of the direction of the map of
its shape at its choice `v` at the directions of the codes `cs` of the discs inside it. -/
def dirOut (s : Fin Sh.count) (v : Fin r) (cs : List (Fin r)) : Fin r :=
  if h : cs.length = Sh.holes s v then dirCode K dir (Sh.map s v fun j => dir (cs.get (Fin.cast h.symm j))) else 0

/-- **The codes of the directions of all the entries** at a tuple, from the innermost outwards. -/
def dirCodes (e : E) (zs : List (Fin d)) : List (Fin r) := codeList Sh entsP chooseP (dirOut Sh dir) e zs

omit [NeZero r] in
/-- The codes of the directions do not exceed the largest number of discs inside. -/
theorem DiscShapes.holes_le_maxHoles (s : Fin Sh.count) (v : Fin r) : Sh.holes s v ≤ Sh.maxHoles :=
  Finset.le_sup (f := fun p : Fin Sh.count × Fin r => Sh.holes p.1 p.2) (Finset.mem_univ (s, v))

/-- **A table of codes on the lists of bounded length.** -/
def discCodeTable (out : Fin Sh.count → Fin r → List (Fin r) → Fin r) (H : ℕ)
    (p : (Fin Sh.count × Fin r) × Option (BoundedList (Fin r) H)) : Fin r :=
  match p.2 with
  | none => 0
  | some l => out p.1.1 p.1.2 l.1

/-- The table at the code of a list is the table at the list, when the table vanishes at the longer lists. -/
theorem discCodeTable_code (out : Fin Sh.count → Fin r → List (Fin r) → Fin r) (H : ℕ)
    (hout : ∀ s v cs, H < cs.length → out s v cs = 0) (s : Fin Sh.count) (v : Fin r) (cs : List (Fin r)) :
    discCodeTable Sh out H ((s, v), boundedCode H cs) = out s v cs := by
  unfold boundedCode
  split_ifs with h
  · rfl
  · exact (hout s v cs (by omega)).symm

/-- The directions of the shapes vanish at the lists longer than the largest number of discs inside. -/
theorem dirOut_long (s : Fin Sh.count) (v : Fin r) (cs : List (Fin r)) (h : Sh.maxHoles < cs.length) :
    dirOut Sh dir s v cs = 0 := by
  have : cs.length ≠ Sh.holes s v := fun e => by have := Sh.holes_le_maxHoles s v; omega
  simp only [dirOut, this, dite_false]

/-- **A query of codes by a table is a program** of the environment, the entry and the tuple, for a table that
vanishes at the lists longer than a bound `H`. -/
theorem exists_codeQueryP (out : Fin Sh.count → Fin r → List (Fin r) → Fin r) (H : ℕ)
    (hout : ∀ s v cs, H < cs.length → out s v cs = 0) :
    ∃ P : Program ((E × ℕ) × List (Fin d)) (Fin r)
        (prodBitEncoding (prodBitEncoding eE NB) (listBitEncoding (finBitEncoding d))) (finBitEncoding r),
      ∀ e t zs, P.run ((e, t), zs) = (codeList Sh entsP chooseP out e zs).getD t 0 := by
  let FB := finBitEncoding r
  let SB := listBitEncoding FB
  let EB := foldDiscEntryBits Sh.count
  let ZB := listBitEncoding (finBitEncoding d)
  let RB := prodBitEncoding eE ZB
  let NEB := prodBitEncoding (prodBitEncoding NB EB) RB
  let IB := prodBitEncoding SB NEB
  let stP : Program (List (Fin r) × ((ℕ × FoldDiscEntry Sh.count) × (E × List (Fin d)))) (List (Fin r)) IB SB :=
    projectFirst _ _
  let teP : Program (List (Fin r) × ((ℕ × FoldDiscEntry Sh.count) × (E × List (Fin d))))
      ((ℕ × FoldDiscEntry Sh.count) × (E × List (Fin d))) IB NEB := projectSecond _ _
  let tP := (projectFirst NB EB).comp ((projectFirst _ RB).comp teP)
  let entP := (projectSecond NB EB).comp ((projectFirst _ RB).comp teP)
  let eP := (projectFirst eE ZB).comp ((projectSecond (prodBitEncoding NB EB) _).comp teP)
  let zsP := (projectSecond eE ZB).comp ((projectSecond (prodBitEncoding NB EB) _).comp teP)
  let vP := chooseP.comp ((eP.fanout tP).fanout zsP)
  let rowP := getDP ((ofFiniteDomain FB NB fun v : Fin r => (v : ℕ)).comp vP)
    ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp entP))) []
  let csP := (gatherFramedList FB 0).comp (stP.fanout rowP)
  let outP := (ofFiniteDomain (prodBitEncoding (prodBitEncoding (finBitEncoding Sh.count) FB)
      (boundedBits H)) FB (discCodeTable Sh out H)).comp
    ((((projectFirst _ _).comp entP).fanout vP).fanout ((boundedCodeP H FB).comp csP))
  let client := appP stP (singleProgram outP)
  have hclient : ∀ st te, client.run (st, te) = st ++ [out te.1.2.1 (chooseP.run ((te.2.1, te.1.1), te.2.2))
      (((te.1.2).row (chooseP.run ((te.2.1, te.1.1), te.2.2))).map fun p => st.getD p 0)] := by
    intro st te
    simp only [client, outP, csP, rowP, vP, zsP, eP, entP, tP, teP, stP, appP_run, singleProgram_run,
      Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, ofFiniteDomain_run, getDP_run,
      gatherFramedList_run, boundedCodeP_run]
    rw [← discCodeTable_code Sh out H hout]
    congr 4
  have hb : IntermediateStateSizeBound SB NEB client.run
      (monomialMajorant ((Finset.univ : Finset (Fin r)).sup FB.size + 1) 1) := by
    have e : client.run = fun p => p.1 ++ [outP.run p] := funext fun p => by
      simp only [client, appP_run, singleProgram_run, stP, projectFirst_run]
    rw [e]
    exact appendOne_sizeBound FB NEB (fun p => outP.run p) _ fun a => Finset.le_sup (Finset.mem_univ a)
  let foldP := threadedListFold SB NEB client _ 1 hb
  let inQ : Program ((E × ℕ) × List (Fin d)) E (prodBitEncoding (prodBitEncoding eE NB) ZB) eE :=
    (projectFirst _ _).comp (projectFirst _ _)
  let zsQ : Program ((E × ℕ) × List (Fin d)) (List (Fin d)) (prodBitEncoding (prodBitEncoding eE NB) ZB) ZB :=
    projectSecond _ _
  let tQ : Program ((E × ℕ) × List (Fin d)) ℕ (prodBitEncoding (prodBitEncoding eE NB) ZB) NB :=
    (projectSecond _ _).comp (projectFirst _ _)
  let listQ := (attachRetainedToFramedList (prodBitEncoding NB EB) RB).comp
    (((enumerateFramedList EB).comp (entsP.comp inQ)).fanout (inQ.fanout zsQ))
  refine ⟨getDP tQ (foldP.comp ((constant _ SB []).fanout listQ)) 0, fun e t zs => ?_⟩
  simp only [getDP_run, Program.comp_run, Program.fanout_run, constant_run, foldP, listQ, inQ, zsQ, tQ,
    threadedListFold_run, TM2ThreadedListFold.foldWords, attachRetainedToFramedList_run, enumerateFramedList_run,
    projectFirst_run, projectSecond_run, List.foldl_map, hclient, codeList]
  rfl

/-- **The direction query is a program** of the environment, the entry and the tuple. -/
theorem exists_dirQueryP :
    ∃ P : Program ((E × ℕ) × List (Fin d)) (Fin r)
        (prodBitEncoding (prodBitEncoding eE NB) (listBitEncoding (finBitEncoding d))) (finBitEncoding r),
      ∀ e t zs, P.run ((e, t), zs) = (dirCodes Sh dir entsP chooseP e zs).getD t 0 :=
  exists_codeQueryP Sh entsP chooseP (dirOut Sh dir) Sh.maxHoles (dirOut_long Sh dir)

variable {n : ℕ}

/-- **The query of codes reads the codes** (the field `read` of `FoldHyps`): when the code of every entry at a tuple
of `Inv` is the table of its shape at its choice at the codes of the earlier entries of its row, the codes computed
at the tuple are the codes. -/
theorem codeList_getD (out : Fin Sh.count → Fin r → List (Fin r) → Fin r) (e : E) (dom : (Fin n → Fin d) → Prop)
    (code : ℕ → (Fin n → Fin d) → Fin r)
    (hstep : ∀ t (ht : t < (entsP.run e).length) z, dom z →
      (∀ p ∈ (entsP.run e)[t].row (chooseP.run ((e, t), List.ofFn z)), p < t) ∧
        code t z = out (entsP.run e)[t].1 (chooseP.run ((e, t), List.ofFn z))
          (((entsP.run e)[t].row (chooseP.run ((e, t), List.ofFn z))).map fun p => code p z))
    {t : ℕ} (ht : t < (entsP.run e).length) {z : Fin n → Fin d} (hz : dom z) :
    (codeList Sh entsP chooseP out e (List.ofFn z)).getD t 0 = code t z := by
  set ents := entsP.run e with hents
  set Lm := ents.mapIdx fun t ent => (t, ent) with hLm
  have hLlen : Lm.length = ents.length := by rw [hLm, List.length_mapIdx]
  have hstep' : ∀ m (hm : m < ents.length),
      codeStep Sh chooseP out e (List.ofFn z) (List.ofFn fun t : Fin m => code t z) (m, ents[m]) =
        List.ofFn fun t : Fin (m + 1) => code t z := by
    intro m hm
    rw [List.ofFn_succ_last, codeStep]
    congr 2
    obtain ⟨hlt, hc⟩ := hstep m hm z hz
    rw [Fin.val_last, hc]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have := hlt p hp
    rw [List.getD_eq_getElem _ _ (by simpa using this), List.getElem_ofFn]
  have key : ∀ m (hm : m ≤ ents.length),
      (Lm.take m).foldl (codeStep Sh chooseP out e (List.ofFn z)) [] = List.ofFn fun t : Fin m => code t z := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        have hm' : m < ents.length := hm
        have hg : Lm[m]? = some (m, ents[m]) := by
          rw [hLm, List.getElem?_mapIdx, List.getElem?_eq_getElem hm']
          rfl
        rw [List.take_add_one, hg, Option.toList_some, List.foldl_append, ih (le_of_lt hm'), List.foldl_cons,
          List.foldl_nil, hstep' m hm']
  have hall := key ents.length le_rfl
  rw [← hLlen, List.take_length] at hall
  unfold codeList
  rw [← hents, ← hLm, hall, List.getD_eq_getElem _ _ (by rw [List.length_ofFn, hLlen]; exact ht),
    List.getElem_ofFn]

/-- **The direction of a value is the table of its shape** at the directions of the values inside it, when the value
is a nonzero multiple of the map of its shape at those values and their directions are among the directions. -/
theorem dirCode_eq_dirOut (s : Fin Sh.count) (v : Fin r) (w : V) (ws : List V) (hlen : ws.length = Sh.holes s v)
    (hr : ∀ x ∈ ws, lineDir K x ∈ Set.range dir) (c : K) (hc : c ≠ 0)
    (hw : w = c • Sh.map s v (fun j => ws.get (Fin.cast hlen.symm j))) :
    dirCode K dir w = dirOut Sh dir s v (ws.map (dirCode K dir)) := by
  have hl : (ws.map (dirCode K dir)).length = Sh.holes s v := by rw [List.length_map]; exact hlen
  rw [dirOut, dite_eq_left_of_eq_true (eq_true hl)]
  choose cj hcj hcv using fun j : Fin (Sh.holes s v) =>
    eq_smul_dir_dirCode (dir := dir) (hr _ (List.get_mem ws (Fin.cast hlen.symm j)))
  have e1 : (fun j : Fin (Sh.holes s v) => ws.get (Fin.cast hlen.symm j)) =
      fun j => cj j • dir (dirCode K dir (ws.get (Fin.cast hlen.symm j))) := funext hcv
  have e2 : (fun j : Fin (Sh.holes s v) => dir ((ws.map (dirCode K dir)).get (Fin.cast hl.symm j))) =
      fun j => dir (dirCode K dir (ws.get (Fin.cast hlen.symm j))) := by
    funext j
    simp only [List.get_eq_getElem, Fin.val_cast, List.getElem_map]
  rw [e2, hw, e1, MultilinearMap.map_smul_univ, smul_smul, dirCode_smul]
  exact mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun j _ => hcj j)

/-- **The direction query reads the directions of the values** (the field `read` of `FoldHyps`, at the directions):
let the value of every entry at a tuple of `Inv` be a nonzero multiple of the map of its shape at its choice at the
values of the earlier entries of its row, and let the direction of every value be one of the directions `dir`. Then
the codes computed at the tuple are the codes of the directions of the values. -/
theorem dirCodes_getD (e : E) (dom : (Fin n → Fin d) → Prop) (val : ℕ → (Fin n → Fin d) → V)
    (hval : ∀ t (ht : t < (entsP.run e).length) z, dom z →
      ((entsP.run e)[t].row (chooseP.run ((e, t), List.ofFn z))).length =
          Sh.holes (entsP.run e)[t].1 (chooseP.run ((e, t), List.ofFn z)) ∧
        (∀ p ∈ (entsP.run e)[t].row (chooseP.run ((e, t), List.ofFn z)), p < t) ∧
        ∃ c : K, c ≠ 0 ∧ val t z = c • Sh.map (entsP.run e)[t].1 (chooseP.run ((e, t), List.ofFn z))
          (fun j => val (((entsP.run e)[t].row (chooseP.run ((e, t), List.ofFn z))).getD j 0) z))
    (hrange : ∀ t < (entsP.run e).length, ∀ z, dom z → lineDir K (val t z) ∈ Set.range dir)
    {t : ℕ} (ht : t < (entsP.run e).length) {z : Fin n → Fin d} (hz : dom z) :
    (dirCodes Sh dir entsP chooseP e (List.ofFn z)).getD t 0 = dirCode K dir (val t z) := by
  refine codeList_getD Sh entsP chooseP (dirOut Sh dir) e dom (fun p z => dirCode K dir (val p z))
    (fun m hm z hz => ?_) ht hz
  obtain ⟨hlen, hlt, c, hc, hv⟩ := hval m hm z hz
  refine ⟨hlt, ?_⟩
  set row := (entsP.run e)[m].row (chooseP.run ((e, m), List.ofFn z))
  have hlen' : (row.map fun p => val p z).length = Sh.holes (entsP.run e)[m].1 (chooseP.run ((e, m), List.ofFn z)) := by
    rw [List.length_map]; exact hlen
  rw [show (row.map fun p => dirCode K dir (val p z)) = (row.map fun p => val p z).map (dirCode K dir) by
    simp [List.map_map, Function.comp_def]]
  refine dirCode_eq_dirOut Sh dir _ _ _ _ hlen' (fun x hx => ?_) c hc ?_
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact hrange p (lt_trans (hlt p hp) hm) z hz
  · rw [hv]
    congr 2
    funext j
    have hj : (j : ℕ) < row.length := by rw [hlen]; exact j.isLt
    simp only [List.get_eq_getElem, Fin.val_cast, List.getElem_map, List.getD_eq_getElem _ _ hj]

end Directions

/-! ## Codes of a line and a top label -/

section PairCode

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {r : ℕ} (Sh : DiscShapes K V r)
  {r₀ : ℕ} [NeZero r₀] (dir : Fin r₀ → V) {g : ℕ}

/-- **The line of a disc from the lines of the discs inside it**: the code of the direction of the map of its shape at
its choice at the directions of the line codes `ls`. -/
def lineOut (s : Fin Sh.count) (v : Fin r) (ls : List (Fin r₀)) : Fin r₀ :=
  if h : ls.length = Sh.holes s v then dirCode K dir (Sh.map s v fun j => dir (ls.get (Fin.cast h.symm j))) else 0

/-- **The code of a value and a top label**: the pair of the code of its line and the top label. -/
def discPairCode (w : V) (top : Fin g) : Fin (r₀ * g) := finProdFinEquiv (dirCode K dir w, top)

/-- The line part of a pair code. -/
def discPairLine (c : Fin (r₀ * g)) : Fin r₀ := (finProdFinEquiv.symm c).1

/-- **The table of the pair codes**: the line from the lines of the discs inside, and the top label of the shape at
the choice. -/
def discPairOut (topOf : Fin Sh.count → Fin r → Fin g) (s : Fin Sh.count) (v : Fin r) (cs : List (Fin (r₀ * g))) :
    Fin (r₀ * g) :=
  finProdFinEquiv (lineOut Sh dir s v (cs.map discPairLine), topOf s v)

theorem discPairLine_code (w : V) (top : Fin g) : discPairLine (discPairCode (K := K) dir w top) = dirCode K dir w := by
  simp [discPairLine, discPairCode]

/-- **The line of a value is the table of its shape** at the lines of the values inside it. -/
theorem dirCode_eq_lineOut (s : Fin Sh.count) (v : Fin r) (w : V) (ws : List V) (hlen : ws.length = Sh.holes s v)
    (hr : ∀ x ∈ ws, lineDir K x ∈ Set.range dir) (c : K) (hc : c ≠ 0)
    (hw : w = c • Sh.map s v (fun j => ws.get (Fin.cast hlen.symm j))) :
    dirCode K dir w = lineOut Sh dir s v (ws.map (dirCode K dir)) := by
  have hl : (ws.map (dirCode K dir)).length = Sh.holes s v := by rw [List.length_map]; exact hlen
  rw [lineOut, dite_eq_left_of_eq_true (eq_true hl)]
  choose cj hcj hcv using fun j : Fin (Sh.holes s v) =>
    eq_smul_dir_dirCode (dir := dir) (hr _ (List.get_mem ws (Fin.cast hlen.symm j)))
  have e1 : (fun j : Fin (Sh.holes s v) => ws.get (Fin.cast hlen.symm j)) =
      fun j => cj j • dir (dirCode K dir (ws.get (Fin.cast hlen.symm j))) := funext hcv
  have e2 : (fun j : Fin (Sh.holes s v) => dir ((ws.map (dirCode K dir)).get (Fin.cast hl.symm j))) =
      fun j => dir (dirCode K dir (ws.get (Fin.cast hlen.symm j))) := by
    funext j
    simp only [List.get_eq_getElem, Fin.val_cast, List.getElem_map]
  rw [e2, hw, e1, MultilinearMap.map_smul_univ, smul_smul, dirCode_smul]
  exact mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun j _ => hcj j)

/-- **The pair code of a value is the table of its shape** at the pair codes of the values inside it, when the value
is a nonzero multiple of the map of its shape at its choice at those values, their lines are among the directions and
its top label is that of the shape at the choice. -/
theorem discPairCode_eq_out (topOf : Fin Sh.count → Fin r → Fin g) (s : Fin Sh.count) (v : Fin r) (w : V)
    (top : Fin g) (ws : List V) (cs : List (Fin (r₀ * g))) (hcs : cs.map discPairLine = ws.map (dirCode K dir))
    (hlen : ws.length = Sh.holes s v) (hr : ∀ x ∈ ws, lineDir K x ∈ Set.range dir) (c : K) (hc : c ≠ 0)
    (hw : w = c • Sh.map s v (fun j => ws.get (Fin.cast hlen.symm j))) (htop : top = topOf s v) :
    discPairCode (K := K) dir w top = discPairOut Sh dir topOf s v cs := by
  rw [discPairCode, discPairOut, hcs, ← dirCode_eq_lineOut Sh dir s v w ws hlen hr c hc hw, htop]

/-- The table of the pair codes vanishes at the lists longer than the largest number of discs inside. -/
theorem pairOut_long (topOf : Fin Sh.count → Fin r → Fin g) (s : Fin Sh.count) (v : Fin r)
    (cs : List (Fin (r₀ * g))) (h : Sh.maxHoles < cs.length) :
    discPairOut Sh dir topOf s v cs = finProdFinEquiv (0, topOf s v) := by
  have : (cs.map discPairLine).length ≠ Sh.holes s v := fun e => by
    rw [List.length_map] at e; have := Sh.holes_le_maxHoles s v; omega
  simp only [discPairOut, lineOut, this, dite_false]

/-- **A value is a nonzero multiple of the direction of the line of its pair code** (the hypothesis `hcode` of
`discBlocks_denotesAt_code` at the directions `fun k => dir (discPairLine k)`), when its line is among the directions. -/
theorem discPairCode_smul_dir {w : V} (hw : lineDir K w ∈ Set.range dir) (top : Fin g) :
    ∃ c : K, c ≠ 0 ∧ w = c • dir (discPairLine (discPairCode (K := K) dir w top)) := by
  rw [discPairLine_code]
  exact eq_smul_dir_dirCode hw

/-- **The table of the pair codes for the query**: the table of the pair codes at the lists of at most the largest
number of discs inside, `0` at the longer ones. -/
def discPairOutB [NeZero (r₀ * g)] (topOf : Fin Sh.count → Fin r → Fin g) (s : Fin Sh.count) (v : Fin r)
    (cs : List (Fin (r₀ * g))) : Fin (r₀ * g) :=
  if cs.length ≤ Sh.maxHoles then discPairOut Sh dir topOf s v cs else 0

theorem discPairOutB_long [NeZero (r₀ * g)] (topOf : Fin Sh.count → Fin r → Fin g) (s : Fin Sh.count) (v : Fin r)
    (cs : List (Fin (r₀ * g))) (h : Sh.maxHoles < cs.length) : discPairOutB Sh dir topOf s v cs = 0 := by
  simp only [discPairOutB, show ¬ cs.length ≤ Sh.maxHoles by omega, ite_false]

theorem discPairOutB_eq [NeZero (r₀ * g)] (topOf : Fin Sh.count → Fin r → Fin g) (s : Fin Sh.count) (v : Fin r)
    (cs : List (Fin (r₀ * g))) (h : cs.length = Sh.holes s v) :
    discPairOutB Sh dir topOf s v cs = discPairOut Sh dir topOf s v cs := by
  simp only [discPairOutB, show cs.length ≤ Sh.maxHoles from h ▸ Sh.holes_le_maxHoles s v, ite_true]

/-- The top part of a pair code. -/
def discPairTop (c : Fin (r₀ * g)) : Fin g := (finProdFinEquiv.symm c).2

theorem discPairTop_code (w : V) (top : Fin g) : discPairTop (discPairCode (K := K) dir w top) = top := by
  simp [discPairTop, discPairCode]

/-- **The table of the pair codes with the top from the inner tops**: the line from the lines of the discs inside, and
the top label from the shape, the choice and the top labels of the discs inside. -/
def discPairOutT (topOf : Fin Sh.count → Fin r → List (Fin g) → Fin g) (s : Fin Sh.count) (v : Fin r)
    (cs : List (Fin (r₀ * g))) : Fin (r₀ * g) :=
  finProdFinEquiv (lineOut Sh dir s v (cs.map discPairLine), topOf s v (cs.map discPairTop))

/-- **The pair code of a value is the table of its shape at the pair codes of the values inside it**, the top label
being that of the shape at the choice and the top labels inside. -/
theorem discPairCode_eq_outT (topOf : Fin Sh.count → Fin r → List (Fin g) → Fin g) (s : Fin Sh.count) (v : Fin r)
    (w : V) (top : Fin g) (ws : List V) (cs : List (Fin (r₀ * g))) (hcs : cs.map discPairLine = ws.map (dirCode K dir))
    (hlen : ws.length = Sh.holes s v) (hr : ∀ x ∈ ws, lineDir K x ∈ Set.range dir) (c : K) (hc : c ≠ 0)
    (hw : w = c • Sh.map s v (fun j => ws.get (Fin.cast hlen.symm j)))
    (htop : top = topOf s v (cs.map discPairTop)) :
    discPairCode (K := K) dir w top = discPairOutT Sh dir topOf s v cs := by
  rw [discPairCode, discPairOutT, hcs, ← dirCode_eq_lineOut Sh dir s v w ws hlen hr c hc hw, htop]

/-- **The table of the pair codes with inner tops, for the query**: `0` at the lists longer than the largest number
of discs inside. -/
def discPairOutTB [NeZero (r₀ * g)] (topOf : Fin Sh.count → Fin r → List (Fin g) → Fin g) (s : Fin Sh.count)
    (v : Fin r) (cs : List (Fin (r₀ * g))) : Fin (r₀ * g) :=
  if cs.length ≤ Sh.maxHoles then discPairOutT Sh dir topOf s v cs else 0

theorem discPairOutTB_long [NeZero (r₀ * g)] (topOf : Fin Sh.count → Fin r → List (Fin g) → Fin g)
    (s : Fin Sh.count) (v : Fin r) (cs : List (Fin (r₀ * g))) (h : Sh.maxHoles < cs.length) :
    discPairOutTB Sh dir topOf s v cs = 0 := by
  simp only [discPairOutTB, show ¬ cs.length ≤ Sh.maxHoles by omega, ite_false]

theorem discPairOutTB_eq [NeZero (r₀ * g)] (topOf : Fin Sh.count → Fin r → List (Fin g) → Fin g)
    (s : Fin Sh.count) (v : Fin r) (cs : List (Fin (r₀ * g))) (h : cs.length = Sh.holes s v) :
    discPairOutTB Sh dir topOf s v cs = discPairOutT Sh dir topOf s v cs := by
  simp only [discPairOutTB, show cs.length ≤ Sh.maxHoles from h ▸ Sh.holes_le_maxHoles s v, ite_true]

end PairCode

/-! ## The query of the labels of the layout -/

section Query

variable {E : Type} {eE : BitEncoding E} {d r : ℕ}

/-- **The query of the labels of the layout** (the field `read` of `FoldHyps`): the query of the maps of the first
part at the even labels `2 ℓ` and the direction query at the odd labels `2 t + 1`. -/
theorem exists_layoutQueryP
    (labQ dirQ : Program ((E × ℕ) × List (Fin d)) (Fin r)
      (prodBitEncoding (prodBitEncoding eE NB) (listBitEncoding (finBitEncoding d))) (finBitEncoding r)) :
    ∃ P : Program ((E × ℕ) × List (Fin d)) (Fin r)
        (prodBitEncoding (prodBitEncoding eE NB) (listBitEncoding (finBitEncoding d))) (finBitEncoding r),
      ∀ e ℓ zs, P.run ((e, ℓ), zs) =
        if ℓ % 2 = 0 then labQ.run ((e, ℓ / 2), zs) else dirQ.run ((e, ℓ / 2), zs) := by
  let ellP := (projectSecond eE NB).comp (projectFirst (prodBitEncoding eE NB) (listBitEncoding (finBitEncoding d)))
  let halfP := (((projectFirst eE NB).comp (projectFirst (prodBitEncoding eE NB)
    (listBitEncoding (finBitEncoding d)))).fanout (divTwo.comp ellP)).fanout
      (projectSecond (prodBitEncoding eE NB) (listBitEncoding (finBitEncoding d)))
  refine ⟨(selectByBool (finBitEncoding r)).comp ((parity.comp ellP).fanout
    ((dirQ.comp halfP).fanout (labQ.comp halfP))), fun e ℓ zs => ?_⟩
  simp only [halfP, ellP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, divTwo_run,
    parity_run, selectByBool_run]
  rcases Nat.mod_two_eq_zero_or_one ℓ with h | h <;> simp [h]

/-- **The query reads the labels of the layout** on the domain, from the query of the maps and the direction
query. -/
theorem layoutQuery_read {arity : E → ℕ} (dom : (x : E) → (Fin (arity x) → Fin d) → Prop)
    (labMap dirMap : (x : E) → ℕ → (Fin (arity x) → Fin d) → Fin r)
    (labQ dirQ P : Program ((E × ℕ) × List (Fin d)) (Fin r)
      (prodBitEncoding (prodBitEncoding eE NB) (listBitEncoding (finBitEncoding d))) (finBitEncoding r))
    (hP : ∀ e ℓ zs, P.run ((e, ℓ), zs) =
        if ℓ % 2 = 0 then labQ.run ((e, ℓ / 2), zs) else dirQ.run ((e, ℓ / 2), zs))
    (hlab : ∀ x i a, dom x a → labQ.run ((x, i), List.ofFn a) = labMap x i a)
    (hdir : ∀ x i a, dom x a → dirQ.run ((x, i), List.ofFn a) = dirMap x i a) :
    ∀ x ℓ a, dom x a → P.run ((x, ℓ), List.ofFn a) = PlusFoldLayout.layoutLab r labMap dirMap x ℓ a := by
  intro x ℓ a ha
  rw [hP, PlusFoldLayout.layoutLab]
  split_ifs
  · exact hlab x _ a ha
  · exact hdir x _ a ha

end Query

/-! ## Multiplication by a fixed number -/

section MulConst

open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run)

variable {I : Type} {eI : BitEncoding I}

/-- **Multiplication by a fixed number**, by repeated addition. -/
def mulConstP : ℕ → Program I ℕ eI NB → Program I ℕ eI NB
  | 0, _ => constant _ NB 0
  | c + 1, x => addP (mulConstP c x) x

@[simp] theorem mulConstP_run (c : ℕ) (x : Program I ℕ eI NB) (i : I) : (mulConstP c x).run i = x.run i * c := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [mulConstP, addP_run, ih, Nat.mul_succ]

end MulConst

/-! ## The part of the discs of the list of the fold -/

section Blocks

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {r : ℕ} [NeZero r]
  (Sh : DiscShapes K V r) (dir : Fin r → V)

/-- The index of the direction class `k` of the entry `p`, for a code `k` given as a number. -/
def plusDirIdxN (B p k : ℕ) : ℕ := B + p * (r + 1) + 1 + k

/-- **The pieces of the set `R` of an entry**: the given pieces, or for a disc of Rule 1 one piece for every good
option `(v, k)` of the table at its shape: the set `{choice = v}` and the direction classes `kⱼ` of the discs of its
row. -/
def entryPieces (B : ℕ) (ent : FoldDiscEntry Sh.count) : List FramePiece :=
  match ent.2.2.2 with
  | some pcs => pcs
  | none => (rule1OptionCodes Sh dir ent.1).map fun o =>
      ([], (ent.2.1 + o.1) :: (ent.row o.1).mapIdx fun i p => plusDirIdxN (r := r) B p (o.2.getD i 0))

/-- **The part of the discs of the list** at the base `B`: the blocks of the entries, each the set `R` with its pieces
and the direction classes, the fibres of the direction label `2 t + 1` of the entry `t`. -/
def discBlocks (ents : List (FoldDiscEntry Sh.count)) (B : ℕ) : FoldDefs r :=
  plusDiscBlocks B ents.length (fun t => (ents[t]?.map (entryPieces Sh dir B)).getD []) fun t => 2 * t + 1

variable {E : Type} {eE : BitEncoding E}
  (entsP : Program E (List (FoldDiscEntry Sh.count)) eE (listBitEncoding (foldDiscEntryBits Sh.count)))

/-- The block of the entry `t`: its set `R` and its direction classes. -/
def discEntryBlock (B t : ℕ) (ent : FoldDiscEntry Sh.count) : FoldDefs r :=
  (entryPieces Sh dir B ent, none) :: List.ofFn fun k : Fin r => ([], some (plusDiscIdx (r := r) B t, 2 * t + 1, k))

omit [NeZero r] in
/-- The part of the discs with one more entry. -/
theorem plusDiscBlocks_succ (B N : ℕ) (pieces : ℕ → List FramePiece) (dl : ℕ → ℕ) :
    plusDiscBlocks (r := r) B (N + 1) pieces dl = plusDiscBlocks (r := r) B N pieces dl ++
      ((pieces N, none) :: List.ofFn fun k : Fin r => ([], some (plusDiscIdx (r := r) B N, dl N, k))) := by
  have e : (N + 1) * (r + 1) = N * (r + 1) + (r + 1) := Nat.succ_mul _ _
  unfold plusDiscBlocks
  rw [List.ofFn_congr e, List.ofFn_add, List.ofFn_succ]
  congr 1
  have h0 : (N * (r + 1) + 0) / (r + 1) = N := by
    rw [Nat.add_zero, Nat.mul_div_cancel _ (Nat.succ_pos r)]
  congr 1
  · simp only [Fin.cast, Fin.natAdd, Fin.val_zero]
    rw [plusBlockDef]
    have hm : (N * (r + 1) + 0) % (r + 1) = 0 := by rw [Nat.add_zero, Nat.mul_mod_left]
    simp only [h0, hm]
    rfl
  · refine List.ofFn_inj.mpr (funext fun k => ?_)
    simp only [Fin.cast, Fin.natAdd, Fin.val_succ]
    have h1 : (N * (r + 1) + (k + 1)) / (r + 1) = N := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos r), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have h2 : (N * (r + 1) + (k + 1)) % (r + 1) = k + 1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [h1, h2]
    rfl

omit [NeZero r] in
/-- **The part of the discs is the concatenation of the blocks of the entries.** -/
theorem discBlocks_eq_flatten (ents : List (FoldDiscEntry Sh.count)) (B : ℕ) :
    discBlocks Sh dir ents B = ((ents.mapIdx fun t ent => (t, ent)).map fun te => discEntryBlock Sh dir B te.1 te.2).flatten := by
  have hm : (ents.mapIdx fun t ent => (t, ent)).map (fun te => discEntryBlock Sh dir B te.1 te.2) =
      (List.range ents.length).map fun t => ((ents[t]?.map (entryPieces Sh dir B)).getD [], none) ::
        List.ofFn fun k : Fin r => ([], some (plusDiscIdx (r := r) B t, 2 * t + 1, k)) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_range, discEntryBlock]
    rw [List.length_map, List.length_mapIdx] at h1
    rw [List.getElem?_eq_getElem h1, Option.map_some, Option.getD_some]
  rw [hm, discBlocks]
  generalize ents.length = N
  induction N with
  | zero => simp [plusDiscBlocks]
  | succ N ih => rw [plusDiscBlocks_succ, ih, List.range_succ, List.map_append, List.flatten_append]; simp

omit [NeZero r] in
/-- **The part of the discs is printed from the environment** (the program `discP` of `PlusDiscFoldPrograms`). -/
theorem exists_discBlocksP :
    ∃ P : Program (E × ℕ) (FoldDefs r) (prodBitEncoding eE NB) (foldDefsBits r),
      ∀ e B, P.run (e, B) = discBlocks Sh dir (entsP.run e) B := by
  let EB := foldDiscEntryBits Sh.count
  let IB := prodBitEncoding NB (prodBitEncoding NB EB)
  -- the base, the position and the entry
  let BP : Program (ℕ × (ℕ × FoldDiscEntry Sh.count)) ℕ IB NB := projectFirst _ _
  let tP : Program (ℕ × (ℕ × FoldDiscEntry Sh.count)) ℕ IB NB := (projectFirst _ _).comp (projectSecond _ _)
  let entP : Program (ℕ × (ℕ × FoldDiscEntry Sh.count)) (FoldDiscEntry Sh.count) IB EB :=
    (projectSecond _ _).comp (projectSecond _ _)
  -- the direction classes
  let refP : Program ((ℕ × ℕ) × Fin r) (FoldDef r) (prodBitEncoding (prodBitEncoding NB NB) (finBitEncoding r))
      (foldDefBits r) :=
    (constant _ frameDefBits []).fanout ((optionSome (fibreRefBits r)).comp
      (((projectFirst NB NB).comp (projectFirst _ _)).fanout
        (((projectSecond NB NB).comp (projectFirst _ _)).fanout (projectSecond _ _))))
  let fibP : Program (ℕ × (ℕ × FoldDiscEntry Sh.count)) (FoldDefs r) IB (foldDefsBits r) :=
    (retainedWordRow refP).comp
      ((addP BP (mulConstP (r + 1) tP) |>.fanout (twoMulAddOne.comp tP)).fanout
        (constant _ (listBitEncoding (finBitEncoding r)) (List.finRange r)))
  -- the pieces of a disc of Rule 1
  let dirIdxP : Program (ℕ × (ℕ × ℕ)) ℕ (prodBitEncoding NB (prodBitEncoding NB NB)) NB :=
    addP (addP (addP (projectFirst _ _) (mulConstP (r + 1) ((projectFirst _ _).comp (projectSecond _ _))))
      (constant _ NB 1)) ((projectSecond _ _).comp (projectSecond _ _))
  let optEntP : Program ((ℕ × FoldDiscEntry Sh.count) × (ℕ × List ℕ)) (FoldDiscEntry Sh.count)
      (prodBitEncoding (prodBitEncoding NB EB) (prodBitEncoding NB (listBitEncoding NB))) EB :=
    (projectSecond _ _).comp (projectFirst _ _)
  let optVP : Program ((ℕ × FoldDiscEntry Sh.count) × (ℕ × List ℕ)) ℕ
      (prodBitEncoding (prodBitEncoding NB EB) (prodBitEncoding NB (listBitEncoding NB))) NB :=
    (projectFirst _ _).comp (projectSecond _ _)
  let rowP := getDP optVP ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp optEntP))) []
  let pieceP : Program ((ℕ × FoldDiscEntry Sh.count) × (ℕ × List ℕ)) FramePiece
      (prodBitEncoding (prodBitEncoding NB EB) (prodBitEncoding NB (listBitEncoding NB))) framePieceBits :=
    (constant _ (listBitEncoding NB) []).fanout (consP (addP ((projectFirst _ _).comp ((projectSecond _ _).comp
      optEntP)) optVP) ((retainedWordRow dirIdxP).comp (((projectFirst _ _).comp (projectFirst _ _)).fanout
        ((zipFramedListsWithDefault NB NB 0).comp (rowP.fanout ((projectSecond _ _).comp (projectSecond _ _)))))))
  obtain ⟨optsP, hopts⟩ := exists_rule1OptionsP Sh dir
  let rule1P : Program (ℕ × (ℕ × FoldDiscEntry Sh.count)) (List FramePiece) IB frameDefBits :=
    (retainedWordRow pieceP).comp ((BP.fanout entP).fanout (optsP.comp ((projectFirst _ _).comp entP)))
  let givenP : Program (ℕ × (ℕ × FoldDiscEntry Sh.count)) (Option (List FramePiece)) IB (optionBitEncoding frameDefBits) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp entP))
  let piecesP : Program (ℕ × (ℕ × FoldDiscEntry Sh.count)) (List FramePiece) IB frameDefBits :=
    (selectByBool frameDefBits).comp (((optionIsSome frameDefBits).comp givenP).fanout
      (((optionGetD frameDefBits []).comp givenP).fanout rule1P))
  let blockP : Program (ℕ × (ℕ × FoldDiscEntry Sh.count)) (FoldDefs r) IB (foldDefsBits r) :=
    consP (piecesP.fanout (constant _ (optionBitEncoding (fibreRefBits r)) none)) fibP
  refine ⟨(flattenFramedList (foldDefBits r)).comp ((retainedWordRow blockP).comp ((projectSecond _ _).fanout
    ((enumerateFramedList EB).comp (entsP.comp (projectFirst _ _))))), fun e B => ?_⟩
  rw [discBlocks_eq_flatten]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, retainedWordRow_run,
    enumerateFramedList_run, flattenFramedList_run]
  congr 1
  refine List.map_congr_left fun te _ => ?_
  obtain ⟨t, ent⟩ := te
  simp only [blockP, piecesP, fibP, refP, givenP, rule1P, pieceP, rowP, optVP, optEntP, dirIdxP, BP, tP, entP,
    consP_run, addP_run, getDP_run, mulConstP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, retainedWordRow_run, constant_run, optionSome_run, optionIsSome_run, optionGetD_run,
    selectByBool_run, twoMulAddOne_run, zipFramedListsWithDefault_run, hopts, discEntryBlock]
  congr 2
  · unfold entryPieces
    rcases ent with ⟨s0, lb, rows, _ | pcs⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, ite_false, FoldDiscEntry.row]
      refine List.map_congr_left fun o _ => ?_
      congr 2
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp [plusDirIdxN, List.getD_eq_getElem?_getD]
    · simp
  · rw [List.ofFn_eq_map]
    rfl

variable {n d : ℕ} {dom : (Fin n → Fin d) → Prop} {rel : ℕ → (Fin n → Fin d) → Prop}

/-- **The pieces of an entry name earlier members only**: the sets of the choices before the part of the discs and
the direction classes of earlier entries. -/
theorem entryPieces_refs (B t : ℕ) (ent : FoldDiscEntry Sh.count) (hloc : ent.2.2.2 = none → ∀ v < r, ent.2.1 + v < B)
    (hrow : ∀ v p, p ∈ ent.row v → p < t)
    (hgiven : ∀ pcs, ent.2.2.2 = some pcs → ∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r) B t) :
    ∀ pc ∈ entryPieces Sh dir B ent, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r) B t := by
  intro pc hpc
  unfold entryPieces at hpc
  rcases hg : ent.2.2.2 with _ | pcs
  · rw [hg] at hpc
    simp only [rule1OptionCodes, List.map_map, List.mem_map, List.mem_filter, Finset.mem_toList,
      Finset.mem_univ, true_and, Function.comp_apply] at hpc
    obtain ⟨o, -, rfl⟩ := hpc
    refine ⟨rfl, fun j hj => ?_⟩
    simp only [List.mem_cons] at hj
    have hB : B ≤ plusDiscIdx (r := r) B t := by unfold plusDiscIdx; omega
    rcases hj with rfl | hj
    · exact lt_of_lt_of_le (hloc hg _ o.1.isLt) hB
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hj
      rw [List.getElem_mapIdx]
      rw [List.length_mapIdx] at hi
      have hp := hrow _ _ (List.getElem_mem hi)
      have hk : (List.ofFn fun j => ((o.2 j : Fin r) : ℕ)).getD i 0 < r := by
        rw [List.getD_eq_getElem?_getD]
        rcases h : (List.ofFn fun j => ((o.2 j : Fin r) : ℕ))[i]? with _ | k
        · simpa using Nat.pos_of_ne_zero (NeZero.ne r)
        · obtain ⟨hi', e⟩ := List.getElem?_eq_some_iff.mp h
          rw [Option.getD_some, ← e, List.getElem_ofFn]
          exact Fin.isLt _
      have hm := Nat.mul_le_mul_right (r + 1) (Nat.succ_le_of_lt hp)
      rw [Nat.succ_mul] at hm
      unfold plusDirIdxN plusDiscIdx
      omega
  · rw [hg] at hpc
    exact hgiven pcs hg pc hpc

/-- **The set `R` of a disc of Rule 1 is the union of its pieces** (Lemma 14.50, in the proof of Lemma 14.36): let
the value of the entry `t` at a tuple of `Inv` be a nonzero multiple of the map of its shape at its choice at the values
of the discs of its row, with rows of the lengths of the shape; let the direction of every value be one of the
directions `dir`; let the member `ent.2.1 + v` be `{choice = v}` on `Inv`, the member `plusDirIdxN B p k` the
direction class `k` of the entry `p` (the nonzero values with the code `k`), and the member `plusDiscIdx B t` the
set `R` of the entry (the nonzero values). Then the set `R` is the union of the pieces of the entry. -/
theorem entryPieces_rule1_union (B t : ℕ) (ent : FoldDiscEntry Sh.count) (hnone : ent.2.2.2 = none)
    (choice : (Fin n → Fin d) → Fin r) (val : ℕ → (Fin n → Fin d) → V)
    (hlen : ∀ v : Fin r, (ent.row v).length = Sh.holes ent.1 v)
    (hval : ∀ z, dom z → ∃ c : K, c ≠ 0 ∧
      val t z = c • Sh.map ent.1 (choice z) (fun j => val ((ent.row (choice z)).getD j 0) z))
    (hrange : ∀ (v : Fin r), ∀ p ∈ ent.row v, ∀ z, dom z → lineDir K (val p z) ∈ Set.range dir)
    (hloc : ∀ (v : Fin r) z, rel (ent.2.1 + v) z ↔ dom z ∧ choice z = v)
    (hdirI : ∀ (v : Fin r), ∀ p ∈ ent.row v, ∀ (k : Fin r) z,
      rel (plusDirIdxN (r := r) B p k) z ↔ (dom z ∧ val p z ≠ 0) ∧ dirCode K dir (val p z) = k)
    (hR : ∀ z, rel (plusDiscIdx (r := r) B t) z ↔ dom z ∧ val t z ≠ 0) (z : Fin n → Fin d) :
    rel (plusDiscIdx (r := r) B t) z ↔ dom z ∧ ∃ pc ∈ entryPieces Sh dir B ent, ∀ j ∈ pc.2, rel j z := by
  have hgm : ∀ (v : Fin r) (j : Fin (Sh.holes ent.1 v)), (ent.row v).getD j 0 ∈ ent.row v := fun v j => by
    have hj : (j : ℕ) < (ent.row v).length := by rw [hlen]; exact j.isLt
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have hks : ∀ (o : Rule1Option Sh ent.1) (j : Fin (Sh.holes ent.1 o.1)),
      (List.ofFn fun j => ((o.2 j : Fin r) : ℕ)).getD j 0 = o.2 j := fun o j => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp
  have hmem : ∀ (o : Rule1Option Sh ent.1) (j : ℕ), j ∈ (ent.row o.1).mapIdx
        (fun i p => plusDirIdxN (r := r) B p ((List.ofFn fun j => ((o.2 j : Fin r) : ℕ)).getD i 0)) ↔
      ∃ i : Fin (Sh.holes ent.1 o.1), j = plusDirIdxN (r := r) B ((ent.row o.1).getD i 0) (o.2 i) := by
    intro o j
    rw [List.mem_iff_getElem]
    simp only [List.length_mapIdx, List.getElem_mapIdx]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, by rw [← hlen]; exact hi⟩, ?_⟩
      rw [List.getD_eq_getElem _ _ hi, hks o ⟨i, _⟩]
    · rintro ⟨i, rfl⟩
      have hi : (i : ℕ) < (ent.row o.1).length := by rw [hlen]; exact i.isLt
      exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi, hks o i]⟩
  rw [hR]
  unfold entryPieces
  rw [hnone]
  simp only [rule1OptionCodes, List.map_map, List.mem_map, List.mem_filter, Finset.mem_toList,
    Finset.mem_univ, true_and, Function.comp_apply, decide_eq_true_eq]
  refine and_congr_right fun hz => ?_
  obtain ⟨c, hc, hv⟩ := hval z hz
  constructor
  · intro hne
    set v0 := choice z
    have hne' : Sh.map ent.1 v0 (fun j => val ((ent.row v0).getD j 0) z) ≠ 0 := by
      intro h0; apply hne; rw [hv, h0, smul_zero]
    have nz : ∀ j : Fin (Sh.holes ent.1 v0), val ((ent.row v0).getD j 0) z ≠ 0 := fun j h0 =>
      hne' (MultilinearMap.map_coord_zero _ j h0)
    let o : Rule1Option Sh ent.1 := ⟨v0, fun j : Fin (Sh.holes ent.1 v0) => dirCode K dir (val ((ent.row v0).getD j 0) z)⟩
    choose cj hcj hcv using fun j : Fin (Sh.holes ent.1 v0) =>
      eq_smul_dir_dirCode (dir := dir) (hrange v0 _ (hgm v0 j) z hz)
    have hgood : rule1Good Sh dir ent.1 o :=
      (multilinear_smul_ne_zero_iff _ _ _ cj hcj hcv).mp hne'
    refine ⟨_, ⟨o, hgood, rfl⟩, fun j hj => ?_⟩
    simp only [List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact (hloc v0 z).mpr ⟨hz, rfl⟩
    · obtain ⟨i, rfl⟩ := (hmem o j).mp hj
      exact (hdirI v0 _ (hgm v0 i) _ z).mpr ⟨⟨hz, nz i⟩, rfl⟩
  · rintro ⟨_, ⟨o, hgood, rfl⟩, h⟩
    have hch : choice z = o.1 := ((hloc o.1 z).mp (h _ List.mem_cons_self)).2
    have hk : ∀ i : Fin (Sh.holes ent.1 o.1), (dom z ∧ val ((ent.row o.1).getD i 0) z ≠ 0) ∧
        dirCode K dir (val ((ent.row o.1).getD i 0) z) = o.2 i := fun i =>
      (hdirI o.1 _ (hgm o.1 i) _ z).mp (h _ (List.mem_cons_of_mem _ ((hmem o _).mpr ⟨i, rfl⟩)))
    choose cj hcj hcv using fun i : Fin (Sh.holes ent.1 o.1) =>
      eq_smul_dir_dirCode (dir := dir) (hrange o.1 _ (hgm o.1 i) z hz)
    have e : ∀ i : Fin (Sh.holes ent.1 o.1), val ((ent.row o.1).getD i 0) z = cj i • dir (o.2 i) := fun i => by
      rw [← (hk i).2]; exact hcv i
    have h1 := (multilinear_smul_ne_zero_iff (Sh.map ent.1 o.1) _ _ cj hcj e).mpr hgood
    rw [hv]
    revert h1
    generalize hcz : choice z = w at hch
    subst hch
    intro h1
    exact smul_ne_zero hc h1

omit [NeZero r] in
/-- **The set `R` of a disc of Rule 1 is the union of its pieces, at any code of the values inside** (Lemma 14.50):
as `entryPieces_rule1_union`, with the direction classes the fibres of a code `code` of the values, every nonzero value
being a nonzero multiple of the direction `dir` of its code. -/
theorem entryPieces_rule1_union_code (B t : ℕ) (ent : FoldDiscEntry Sh.count) (hnone : ent.2.2.2 = none)
    (choice : (Fin n → Fin d) → Fin r) (val : ℕ → (Fin n → Fin d) → V)
    (hlen : ∀ v : Fin r, (ent.row v).length = Sh.holes ent.1 v)
    (hval : ∀ z, dom z → ∃ c : K, c ≠ 0 ∧
      val t z = c • Sh.map ent.1 (choice z) (fun j => val ((ent.row (choice z)).getD j 0) z))
    (code : ℕ → (Fin n → Fin d) → Fin r)
    (hcode : ∀ (v : Fin r), ∀ p ∈ ent.row v, ∀ z, dom z → val p z ≠ 0 → ∃ c : K, c ≠ 0 ∧ val p z = c • dir (code p z))
    (hloc : ∀ (v : Fin r) z, rel (ent.2.1 + v) z ↔ dom z ∧ choice z = v)
    (hdirI : ∀ (v : Fin r), ∀ p ∈ ent.row v, ∀ (k : Fin r) z,
      rel (plusDirIdxN (r := r) B p k) z ↔ (dom z ∧ val p z ≠ 0) ∧ code p z = k)
    (hR : ∀ z, rel (plusDiscIdx (r := r) B t) z ↔ dom z ∧ val t z ≠ 0) (z : Fin n → Fin d) :
    rel (plusDiscIdx (r := r) B t) z ↔ dom z ∧ ∃ pc ∈ entryPieces Sh dir B ent, ∀ j ∈ pc.2, rel j z := by
  have hgm : ∀ (v : Fin r) (j : Fin (Sh.holes ent.1 v)), (ent.row v).getD j 0 ∈ ent.row v := fun v j => by
    have hj : (j : ℕ) < (ent.row v).length := by rw [hlen]; exact j.isLt
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have hks : ∀ (o : Rule1Option Sh ent.1) (j : Fin (Sh.holes ent.1 o.1)),
      (List.ofFn fun j => ((o.2 j : Fin r) : ℕ)).getD j 0 = o.2 j := fun o j => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp
  have hmem : ∀ (o : Rule1Option Sh ent.1) (j : ℕ), j ∈ (ent.row o.1).mapIdx
        (fun i p => plusDirIdxN (r := r) B p ((List.ofFn fun j => ((o.2 j : Fin r) : ℕ)).getD i 0)) ↔
      ∃ i : Fin (Sh.holes ent.1 o.1), j = plusDirIdxN (r := r) B ((ent.row o.1).getD i 0) (o.2 i) := by
    intro o j
    rw [List.mem_iff_getElem]
    simp only [List.length_mapIdx, List.getElem_mapIdx]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, by rw [← hlen]; exact hi⟩, ?_⟩
      rw [List.getD_eq_getElem _ _ hi, hks o ⟨i, _⟩]
    · rintro ⟨i, rfl⟩
      have hi : (i : ℕ) < (ent.row o.1).length := by rw [hlen]; exact i.isLt
      exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi, hks o i]⟩
  rw [hR]
  unfold entryPieces
  rw [hnone]
  simp only [rule1OptionCodes, List.map_map, List.mem_map, List.mem_filter, Finset.mem_toList,
    Finset.mem_univ, true_and, Function.comp_apply, decide_eq_true_eq]
  refine and_congr_right fun hz => ?_
  obtain ⟨c, hc, hv⟩ := hval z hz
  constructor
  · intro hne
    set v0 := choice z
    have hne' : Sh.map ent.1 v0 (fun j => val ((ent.row v0).getD j 0) z) ≠ 0 := by
      intro h0; apply hne; rw [hv, h0, smul_zero]
    have nz : ∀ j : Fin (Sh.holes ent.1 v0), val ((ent.row v0).getD j 0) z ≠ 0 := fun j h0 =>
      hne' (MultilinearMap.map_coord_zero _ j h0)
    let o : Rule1Option Sh ent.1 := ⟨v0, fun j : Fin (Sh.holes ent.1 v0) => code ((ent.row v0).getD j 0) z⟩
    choose cj hcj hcv using fun j : Fin (Sh.holes ent.1 v0) => hcode v0 _ (hgm v0 j) z hz (nz j)
    have hgood : rule1Good Sh dir ent.1 o :=
      (multilinear_smul_ne_zero_iff _ _ _ cj hcj hcv).mp hne'
    refine ⟨_, ⟨o, hgood, rfl⟩, fun j hj => ?_⟩
    simp only [List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact (hloc v0 z).mpr ⟨hz, rfl⟩
    · obtain ⟨i, rfl⟩ := (hmem o j).mp hj
      exact (hdirI v0 _ (hgm v0 i) _ z).mpr ⟨⟨hz, nz i⟩, rfl⟩
  · rintro ⟨_, ⟨o, hgood, rfl⟩, h⟩
    have hch : choice z = o.1 := ((hloc o.1 z).mp (h _ List.mem_cons_self)).2
    have hk : ∀ i : Fin (Sh.holes ent.1 o.1), (dom z ∧ val ((ent.row o.1).getD i 0) z ≠ 0) ∧
        code ((ent.row o.1).getD i 0) z = o.2 i := fun i =>
      (hdirI o.1 _ (hgm o.1 i) _ z).mp (h _ (List.mem_cons_of_mem _ ((hmem o _).mpr ⟨i, rfl⟩)))
    choose cj hcj hcv using fun i : Fin (Sh.holes ent.1 o.1) => hcode o.1 _ (hgm o.1 i) z hz (hk i).1.2
    have e : ∀ i : Fin (Sh.holes ent.1 o.1), val ((ent.row o.1).getD i 0) z = cj i • dir (o.2 i) := fun i => by
      rw [← (hk i).2]; exact hcv i
    have h1 := (multilinear_smul_ne_zero_iff (Sh.map ent.1 o.1) _ _ cj hcj e).mpr hgood
    rw [hv]
    revert h1
    generalize hcz : choice z = w at hch
    subst hch
    intro h1
    exact smul_ne_zero hc h1

variable {lab : ℕ → (Fin n → Fin d) → Fin r}

/-- **The part of the discs printed from the entries denotes the sets of the discs** (the field `denDisc`, in the
proof of Lemma 14.36): let the member `plusDiscIdx B t` be the set `R` of the entry `t` (the nonzero values) and the
member `plusDirIdx B t k` its direction class `k`, the label `2 t + 1` the code of the direction on `R`; let the pieces
of the entries name earlier members; at a disc of Rule 1 let the value be a nonzero multiple of the map of its shape at
its choice at the values of its row, the members `ent.2.1 + v` the sets `{choice = v}`, and the directions of the
values of its rows among `dir`; at the other discs let the set `R` be the union of the given pieces. Then the part of
the discs denotes the family at `B`. -/
theorem discBlocks_denotesAt (ents : List (FoldDiscEntry Sh.count)) (B : ℕ) (choice : ℕ → (Fin n → Fin d) → Fin r)
    (val : ℕ → (Fin n → Fin d) → V)
    (hrow : ∀ t (ht : t < ents.length) (v : ℕ), ∀ p ∈ ents[t].row v, p < t)
    (hloc : ∀ t (ht : t < ents.length), ents[t].2.2.2 = none → ∀ v < r, ents[t].2.1 + v < B)
    (hlen : ∀ t (ht : t < ents.length), ents[t].2.2.2 = none → ∀ v : Fin r, (ents[t].row v).length = Sh.holes ents[t].1 v)
    (hval : ∀ t (ht : t < ents.length), ents[t].2.2.2 = none → ∀ z, dom z → ∃ c : K, c ≠ 0 ∧
      val t z = c • Sh.map ents[t].1 (choice t z) (fun j => val ((ents[t].row (choice t z)).getD j 0) z))
    (hrange : ∀ t < ents.length, ∀ z, dom z → lineDir K (val t z) ∈ Set.range dir)
    (hchoice : ∀ t (ht : t < ents.length), ents[t].2.2.2 = none → ∀ (v : Fin r) z,
      rel (ents[t].2.1 + v) z ↔ dom z ∧ choice t z = v)
    (hgiven : ∀ t (ht : t < ents.length) pcs, ents[t].2.2.2 = some pcs →
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r) B t) ∧
        ∀ z, (dom z ∧ val t z ≠ 0) ↔ dom z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, rel j z)
    (hlab : ∀ t < ents.length, ∀ z, dom z → val t z ≠ 0 → lab (2 * t + 1) z = dirCode K dir (val t z))
    (hR : ∀ t < ents.length, ∀ z, rel (plusDiscIdx (r := r) B t) z ↔ dom z ∧ val t z ≠ 0)
    (hD : ∀ t < ents.length, ∀ (k : Fin r) z,
      rel (plusDirIdx B t k) z ↔ (dom z ∧ val t z ≠ 0) ∧ dirCode K dir (val t z) = k) :
    DenotesAt dom lab B (discBlocks Sh dir ents B) rel := by
  have hget : ∀ t (ht : t < ents.length), (ents[t]?.map (entryPieces Sh dir B)).getD [] = entryPieces Sh dir B ents[t] :=
    fun t ht => by rw [List.getElem?_eq_getElem ht]; rfl
  refine plusDiscBlocks_denotesAt B ents.length _ _ (fun t ht pc hpc => ?_) (fun t ht z => ?_) (fun t ht k z => ?_)
  · rw [hget t ht] at hpc
    exact entryPieces_refs Sh dir B t ents[t] (hloc t ht)
      (fun v p hp => hrow t ht v p hp) (fun pcs h => (hgiven t ht pcs h).1) pc hpc
  · rw [hget t ht]
    rcases h : ents[t].2.2.2 with _ | pcs
    · refine entryPieces_rule1_union Sh dir B t ents[t] h (choice t) val (hlen t ht h) (hval t ht h)
        (fun v p hp z hz => hrange p (lt_trans (hrow t ht v p hp) ht) z hz) (hchoice t ht h)
        (fun v p hp k z => hD p (lt_trans (hrow t ht v p hp) ht) k z) (hR t ht) z
    · rw [hR t ht, (hgiven t ht pcs h).2 z]
      unfold entryPieces
      rw [h]
  · rw [hD t ht k z, hR t ht z]
    constructor
    · rintro ⟨⟨hz, hv⟩, hk⟩
      exact ⟨⟨hz, hv⟩, by rw [hlab t ht z hz hv, hk]⟩
    · rintro ⟨⟨hz, hv⟩, hk⟩
      exact ⟨⟨hz, hv⟩, by rw [← hlab t ht z hz hv, hk]⟩

/-- **The part of the discs printed from the entries denotes the sets of the discs, at any code of the values** (the
field `denDisc`): as `discBlocks_denotesAt`, with the direction classes the fibres of a code `code` of the values,
every nonzero value being a nonzero multiple of the direction `dir` of its code. -/
theorem discBlocks_denotesAt_code (ents : List (FoldDiscEntry Sh.count)) (B : ℕ) (choice : ℕ → (Fin n → Fin d) → Fin r)
    (val : ℕ → (Fin n → Fin d) → V)
    (hrow : ∀ t (ht : t < ents.length) (v : ℕ), ∀ p ∈ ents[t].row v, p < t)
    (hloc : ∀ t (ht : t < ents.length), ents[t].2.2.2 = none → ∀ v < r, ents[t].2.1 + v < B)
    (hlen : ∀ t (ht : t < ents.length), ents[t].2.2.2 = none → ∀ v : Fin r, (ents[t].row v).length = Sh.holes ents[t].1 v)
    (hval : ∀ t (ht : t < ents.length), ents[t].2.2.2 = none → ∀ z, dom z → ∃ c : K, c ≠ 0 ∧
      val t z = c • Sh.map ents[t].1 (choice t z) (fun j => val ((ents[t].row (choice t z)).getD j 0) z))
    (code : ℕ → (Fin n → Fin d) → Fin r)
    (hcode : ∀ t < ents.length, ∀ z, dom z → val t z ≠ 0 → ∃ c : K, c ≠ 0 ∧ val t z = c • dir (code t z))
    (hchoice : ∀ t (ht : t < ents.length), ents[t].2.2.2 = none → ∀ (v : Fin r) z,
      rel (ents[t].2.1 + v) z ↔ dom z ∧ choice t z = v)
    (hgiven : ∀ t (ht : t < ents.length) pcs, ents[t].2.2.2 = some pcs →
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r) B t) ∧
        ∀ z, (dom z ∧ val t z ≠ 0) ↔ dom z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, rel j z)
    (hlab : ∀ t < ents.length, ∀ z, dom z → val t z ≠ 0 → lab (2 * t + 1) z = code t z)
    (hR : ∀ t < ents.length, ∀ z, rel (plusDiscIdx (r := r) B t) z ↔ dom z ∧ val t z ≠ 0)
    (hD : ∀ t < ents.length, ∀ (k : Fin r) z,
      rel (plusDirIdx B t k) z ↔ (dom z ∧ val t z ≠ 0) ∧ code t z = k) :
    DenotesAt dom lab B (discBlocks Sh dir ents B) rel := by
  have hget : ∀ t (ht : t < ents.length), (ents[t]?.map (entryPieces Sh dir B)).getD [] = entryPieces Sh dir B ents[t] :=
    fun t ht => by rw [List.getElem?_eq_getElem ht]; rfl
  refine plusDiscBlocks_denotesAt B ents.length _ _ (fun t ht pc hpc => ?_) (fun t ht z => ?_) (fun t ht k z => ?_)
  · rw [hget t ht] at hpc
    exact entryPieces_refs Sh dir B t ents[t] (hloc t ht)
      (fun v p hp => hrow t ht v p hp) (fun pcs h => (hgiven t ht pcs h).1) pc hpc
  · rw [hget t ht]
    rcases h : ents[t].2.2.2 with _ | pcs
    · refine entryPieces_rule1_union_code Sh dir B t ents[t] h (choice t) val (hlen t ht h) (hval t ht h) code
        (fun v p hp z hz => hcode p (lt_trans (hrow t ht v p hp) ht) z hz) (hchoice t ht h)
        (fun v p hp k z => hD p (lt_trans (hrow t ht v p hp) ht) k z) (hR t ht) z
    · rw [hR t ht, (hgiven t ht pcs h).2 z]
      unfold entryPieces
      rw [h]
  · rw [hD t ht k z, hR t ht z]
    constructor
    · rintro ⟨⟨hz, hv⟩, hk⟩
      exact ⟨⟨hz, hv⟩, by rw [hlab t ht z hz hv, hk]⟩
    · rintro ⟨⟨hz, hv⟩, hk⟩
      exact ⟨⟨hz, hv⟩, by rw [← hlab t ht z hz hv, hk]⟩

end Blocks

end SymPlGH.Paper.Section14Record
