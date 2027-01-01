module

public import SymPlGH.Evaluation.Summation.FrameDefs
public import SymPlGH.Evaluation.Summation.ClassUnion
public import SymPlGH.Problem.CaiChen.CaiChenQuotientFibreProgram
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# Frames of relations defined by unions of intersections and by fibres of labels

See Lemmas 12.4, 12.5 and 12.9: from the witness of `S` one computes representatives of the image and witnesses for
every fibre, and frames of an intersection of witnessed preserved relations and of a preserved union of polynomially
many of them. They are used bottom-up as in Lemma 14.36: the support of a node is a union, over its local data and the
directions of its children, of intersections of their fibres, and the direction fibres of a node are the fibres of the
label of its row on its support.

A fold over a domain and base relations is a list of definitions. A definition is a list of pieces, as in `FrameDefs`
(its relation is the union of its pieces, a piece holding at the tuples of the domain lying in its base relations and
in its earlier definitions), or, when its second component is present, the fibre `{z | R_j z ∧ lab_ℓ z = v}` of a label
`lab_ℓ` on an earlier definition `R_j` (`FoldRel`). When the domain and the base relations come with frames, every union
is preserved and every label is a congruence of its definition, read on complete tuples by a query program, one capped
fold prints frames of all definitions (`frameFoldProgram`, `frameFoldProgram_for`): a union by `frameDefFrame`, a
fibre by the quotient program of Section 12 (`quotientFibreProgram`) followed by the compressing union program.

`SupportFoldProgram` is a support in this form at every context; `SupportFoldProgram.witnessProgram` prints a witness
of the support in the convention of Section 12 (`SupportFoldProgram.isSupportWitness`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record
open SymPlGH.Problem.CaiChen (physicalTypeSearchSourceEncoding quotientFibreProgram quotientFibreProgram_exact)
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter stateAfter_nil stateAfter_append_singleton
  foldWords_eq_stateAfter)

/-! ## Definitions by unions and by fibres -/

/-- A fibre reference: an earlier definition, a label and a value of the label. -/
abbrev FibreRef (r : ℕ) := ℕ × ℕ × Fin r

/-- A definition of a fold: the union of its pieces, or the fibre of a label on an earlier definition when the second
component is present. -/
abbrev FoldDef (r : ℕ) := List FramePiece × Option (FibreRef r)

/-- The definitions of a fold, in order. -/
abbrev FoldDefs (r : ℕ) := List (FoldDef r)

section Relations

variable {n d r : ℕ} (dom : (Fin n → Fin d) → Prop) (base : ℕ → (Fin n → Fin d) → Prop)
  (lab : ℕ → (Fin n → Fin d) → Fin r)

/-- **The relation of a fibre** after the relations `acc` of the earlier definitions. -/
def FibreRel (acc : List ((Fin n → Fin d) → Prop)) (ref : FibreRef r) (z : Fin n → Fin d) : Prop :=
  (acc.getD ref.1 fun _ => False) z ∧ lab ref.2.1 z = ref.2.2

/-- **The relation of a definition** of a fold after the relations `acc`: the union of its pieces, or its fibre. -/
def FoldDefRel (acc : List ((Fin n → Fin d) → Prop)) (df : FoldDef r) : (Fin n → Fin d) → Prop :=
  match df.2 with
  | none => DefRel dom base acc df.1
  | some ref => FibreRel lab acc ref

/-- A definition without a fibre reference has the relation `DefRel dom base acc pcs`. -/
theorem foldDefRel_none (acc : List ((Fin n → Fin d) → Prop)) (pcs : List FramePiece) :
    FoldDefRel dom base lab acc (pcs, none) = DefRel dom base acc pcs := rfl

/-- A definition with a fibre reference has the fibre relation of that reference. -/
theorem foldDefRel_some (acc : List ((Fin n → Fin d) → Prop)) (pcs : List FramePiece) (ref : FibreRef r) :
    FoldDefRel dom base lab acc (pcs, some ref) = FibreRel lab acc ref := rfl

/-- The relations of the definitions `defs` after the relations `acc`, in order. -/
def foldRels (acc : List ((Fin n → Fin d) → Prop)) (defs : FoldDefs r) : List ((Fin n → Fin d) → Prop) :=
  defs.foldl (fun acc df => acc ++ [FoldDefRel dom base lab acc df]) acc

/-- **The relation of the definition `i`** of a fold (empty when there is no such definition). -/
def FoldRel (defs : FoldDefs r) (i : ℕ) : (Fin n → Fin d) → Prop :=
  (foldRels dom base lab [] defs).getD i fun _ => False

/-- Folding a concatenation of definitions folds the parts in order. -/
theorem foldRels_append (acc : List ((Fin n → Fin d) → Prop)) (l₁ l₂ : FoldDefs r) :
    foldRels dom base lab acc (l₁ ++ l₂) = foldRels dom base lab (foldRels dom base lab acc l₁) l₂ := by
  simp only [foldRels, List.foldl_append]

/-- One fold definition appends its relation `FoldDefRel dom base lab acc df` to the accumulated
    relations. -/
theorem foldRels_singleton (acc : List ((Fin n → Fin d) → Prop)) (df : FoldDef r) :
    foldRels dom base lab acc [df] = acc ++ [FoldDefRel dom base lab acc df] := rfl

/-- The folded relations extend the accumulated relations. -/
theorem exists_foldRels_eq (acc : List ((Fin n → Fin d) → Prop)) (defs : FoldDefs r) :
    ∃ rest, foldRels dom base lab acc defs = acc ++ rest ∧ rest.length = defs.length := by
  induction defs generalizing acc with
  | nil => exact ⟨[], by simp [foldRels], rfl⟩
  | cons df defs ih =>
      obtain ⟨rest, hrest, hlen⟩ := ih (acc ++ [FoldDefRel dom base lab acc df])
      refine ⟨FoldDefRel dom base lab acc df :: rest, ?_, by simp [hlen]⟩
      change foldRels dom base lab (acc ++ [FoldDefRel dom base lab acc df]) defs = _
      rw [hrest, List.append_assoc]
      rfl

/-- Each definition adds one relation. -/
theorem length_foldRels (acc : List ((Fin n → Fin d) → Prop)) (defs : FoldDefs r) :
    (foldRels dom base lab acc defs).length = acc.length + defs.length := by
  obtain ⟨rest, hrest, hlen⟩ := exists_foldRels_eq dom base lab acc defs
  rw [hrest, List.length_append, hlen]

/-- Folding keeps the earlier relations. -/
theorem getD_foldRels_of_lt (acc : List ((Fin n → Fin d) → Prop)) (defs : FoldDefs r) {j : ℕ}
    (hj : j < acc.length) (F : (Fin n → Fin d) → Prop) :
    (foldRels dom base lab acc defs).getD j F = acc.getD j F := by
  obtain ⟨rest, hrest, -⟩ := exists_foldRels_eq dom base lab acc defs
  rw [hrest, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

/-- The number of folded relations of a prefix of the definitions. -/
theorem length_foldRels_take (defs : FoldDefs r) {k : ℕ} (hk : k ≤ defs.length) :
    (foldRels dom base lab [] (defs.take k)).length = k := by
  rw [length_foldRels, List.length_take, List.length_nil, Nat.zero_add]
  omega

/-- The relations of the first `k` definitions are those of the fold. -/
theorem getD_foldRels_take (defs : FoldDefs r) {k j : ℕ} (hk : k ≤ defs.length) (hj : j < k) :
    (foldRels dom base lab [] (defs.take k)).getD j (fun _ => False) = FoldRel dom base lab defs j := by
  unfold FoldRel
  conv_rhs => rw [← List.take_append_drop k defs, foldRels_append]
  have hlen : j < (foldRels dom base lab [] (defs.take k)).length := by
    rw [length_foldRels_take dom base lab defs hk]
    exact hj
  rw [getD_foldRels_of_lt dom base lab _ _ hlen]

/-- **The relation of the definition `k`** of a fold, over the relations of the earlier ones. -/
theorem foldRel_eq (defs : FoldDefs r) {k : ℕ} (hk : k < defs.length) :
    FoldRel dom base lab defs k = FoldDefRel dom base lab (foldRels dom base lab [] (defs.take k)) defs[k] := by
  unfold FoldRel
  have split : defs = defs.take k ++ ([defs[k]] ++ defs.drop (k + 1)) := by
    rw [← List.append_assoc, ← List.take_succ_eq_append_getElem hk, List.take_append_drop]
  have hlen := length_foldRels_take dom base lab defs (Nat.le_of_lt hk)
  conv_lhs => rw [split, foldRels_append, foldRels_append, foldRels_singleton]
  rw [getD_foldRels_of_lt dom base lab _ _ (by rw [List.length_append, hlen, List.length_singleton]; omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
  rfl

/-- **The relation of a fibre definition**: the fibre of its label on its earlier definition. -/
theorem foldRel_fibre (defs : FoldDefs r) {k : ℕ} (hk : k < defs.length) {ref : FibreRef r}
    (href : defs[k].2 = some ref) (hj : ref.1 < k) :
    FoldRel dom base lab defs k = fun z => FoldRel dom base lab defs ref.1 z ∧ lab ref.2.1 z = ref.2.2 := by
  rw [foldRel_eq dom base lab defs hk]
  generalize defs[k] = df at href ⊢
  obtain ⟨pcs, oref⟩ := df
  simp only at href
  subst href
  rw [foldDefRel_some]
  funext z
  simp only [FibreRel]
  rw [getD_foldRels_take dom base lab defs (Nat.le_of_lt hk) hj]

end Relations

/-! ## The program -/

section Program

variable {C : Type} (bits : BitEncoding C) {d r : ℕ}

local notation "FB" => recordFrameCodeBits d
local notation "FsB" => listBitEncoding (recordFrameCodeBits d)
local notation "ML" => listBitEncoding unitBitEncoding
local notation "RB" => listBitEncoding (listBitEncoding (finBitEncoding d))
local notation "WB" => listBitEncoding (finBitEncoding d)

/-- Bits of a fibre reference. -/
abbrev fibreRefBits (r : ℕ) : BitEncoding (FibreRef r) :=
  prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding (finBitEncoding r))

/-- Bits of a definition of a fold. -/
abbrev foldDefBits (r : ℕ) : BitEncoding (FoldDef r) :=
  prodBitEncoding frameDefBits (optionBitEncoding (fibreRefBits r))

/-- Bits of the definitions of a fold. -/
abbrev foldDefsBits (r : ℕ) : BitEncoding (FoldDefs r) := listBitEncoding (foldDefBits r)

/-- Bits of a definition together with the context. -/
abbrev foldEntryBits (r : ℕ) : BitEncoding (FoldDef r × C) := prodBitEncoding (foldDefBits r) bits

variable (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d)
  (query : Program ((C × ℕ) × List (Fin d)) (Fin r)
    (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding d))) (finBitEncoding r))

/-- **The frame of a fibre** at a state: the fibre of the label `ℓ` at the value `v` of the frame of the definition `j`
(the quotient program of Section 12), compressed by the union program. -/
def foldFibreFrame (c : C) (st : FrameState d) (ref : FibreRef r) : RecordFrameCode d :=
  (recordUnionFrameProgram d fallback op).run (st.1.1.1,
    [(st.1.1.1, (quotientFibreProgram (prodBitEncoding bits natBitEncoding) query fallback op).run
      (((c, ref.2.1), st.2[ref.1]?.getD ([], [])), ref.2.2))])

/-- **The frame of a definition** at a state: the union of the frames of its pieces, or the frame of its fibre. -/
def foldDefFrame (c : C) (st : FrameState d) (df : FoldDef r) : RecordFrameCode d :=
  match df.2 with
  | none => frameDefFrame fallback op st df.1
  | some ref => foldFibreFrame bits fallback op query c st ref

/-- **One definition of a fold**: the frames of the definitions so far, followed by the frame of the next one. -/
def frameFoldStepProgram [NeZero r] : Program (FrameState d × (FoldDef r × C)) (FrameState d)
    (prodBitEncoding (frameStateBits d) (foldEntryBits bits r)) (frameStateBits d) := by
  let EB := foldEntryBits bits r
  let st := projectFirst (frameStateBits d) EB
  let entry := projectSecond (frameStateBits d) EB
  let df := (projectFirst (foldDefBits r) bits).comp entry
  let c := (projectSecond (foldDefBits r) bits).comp entry
  let ctx := (projectFirst (frameCtxBits d) FsB).comp st
  let frames := (projectSecond (frameCtxBits d) FsB).comp st
  let markers := (projectFirst ML RB).comp ((projectFirst FB FsB).comp ctx)
  let pcs := (projectFirst frameDefBits (optionBitEncoding (fibreRefBits r))).comp df
  let oref := (projectSecond frameDefBits (optionBitEncoding (fibreRefBits r))).comp df
  let pieces := (retainedWordRow (framePieceProgram fallback op)).comp (st.fanout pcs)
  let union := (recordUnionFrameProgram d fallback op).comp (markers.fanout pieces)
  let ref := (optionGetD (fibreRefBits r) ((0, 0, 0) : FibreRef r)).comp oref
  let j := (projectFirst natBitEncoding (prodBitEncoding natBitEncoding (finBitEncoding r))).comp ref
  let lv := (projectSecond natBitEncoding (prodBitEncoding natBitEncoding (finBitEncoding r))).comp ref
  let l := (projectFirst natBitEncoding (finBitEncoding r)).comp lv
  let v := (projectSecond natBitEncoding (finBitEncoding r)).comp lv
  let frameJ := (selectFramedListGetD FB (([], []) : RecordFrameCode d)).comp (j.fanout frames)
  let rows := (quotientFibreProgram (prodBitEncoding bits natBitEncoding) query fallback op).comp
    (((c.fanout l).fanout frameJ).fanout v)
  let fibre := (recordUnionFrameProgram d fallback op).comp
    (markers.fanout ((singletonFramedList FB).comp (markers.fanout rows)))
  let isFibre := (optionIsSome (fibreRefBits r)).comp oref
  let frame := (selectByBool FB).comp (isFibre.fanout (fibre.fanout union))
  exact ctx.fanout ((appendFramedList FB).comp (frames.fanout ((singletonFramedList FB).comp frame)))

/-- The frame fold step program performs one fold step. -/
theorem frameFoldStepProgram_run [NeZero r] (st : FrameState d) (df : FoldDef r) (c : C) :
    (frameFoldStepProgram bits fallback op query).run (st, (df, c)) =
      (st.1, st.2 ++ [foldDefFrame bits fallback op query c st df]) := by
  obtain ⟨pcs, oref⟩ := df
  cases oref with
  | none =>
      simp only [frameFoldStepProgram, foldDefFrame, frameDefFrame, Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, retainedWordRow_run, framePieceProgram_run, appendFramedList_run,
        singletonFramedList_run, selectByBool_run, optionIsSome_run, Option.isSome_none, Bool.false_eq_true,
        ite_false]
  | some ref =>
      simp only [frameFoldStepProgram, foldDefFrame, foldFibreFrame, Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, appendFramedList_run, singletonFramedList_run, selectByBool_run,
        optionIsSome_run, Option.isSome_some, ite_true, optionGetD_run, Option.getD_some, selectFramedListGetD_run]

/-- The coefficient of the cubic cap of the fold. -/
def frameFoldCoeff (d : ℕ) : ℕ := 8 + 2 * (7 + 2 * (d + 1) * (2 * finBitEncodingUniformBound d + 5))

/-- The input of a fold: the fixed frames, the context and the definitions. -/
abbrev frameFoldInputBits (r : ℕ) : BitEncoding ((FrameCtx d × C) × FoldDefs r) :=
  prodBitEncoding (prodBitEncoding (frameCtxBits d) bits) (foldDefsBits r)

/-- **The frames of all definitions** of a fold from the frames of its domain and base relations and the context: one
fold over the definitions, each with the context, capped by a cubic budget of its input. -/
def frameFoldProgram [NeZero r] : Program ((FrameCtx d × C) × FoldDefs r) (List (RecordFrameCode d))
    (frameFoldInputBits bits r) FsB := by
  let I := frameFoldInputBits (d := d) bits r
  let head := projectFirst (prodBitEncoding (frameCtxBits d) bits) (foldDefsBits r)
  let ctx := (projectFirst (frameCtxBits d) bits).comp head
  let c := (projectSecond (frameCtxBits d) bits).comp head
  let defs := projectSecond (prodBitEncoding (frameCtxBits d) bits) (foldDefsBits r)
  let entries := (attachRetainedToFramedList (foldDefBits r) bits).comp (defs.fanout c)
  let initial : Program ((FrameCtx d × C) × FoldDefs r) (FrameState d) I (frameStateBits d) :=
    ctx.fanout (constant I FsB [])
  let cap := physicalMonomialBudget I (frameFoldCoeff d) 3
  let fold := cappedThreadFold (frameStateBits d) (foldEntryBits bits r) (frameFoldStepProgram bits fallback op query)
    (((([], []), []), []) : FrameState d)
  exact (projectSecond (frameCtxBits d) FsB).comp ((projectSecond unaryNatBitEncoding (frameStateBits d)).comp
    (fold.comp ((cap.fanout initial).fanout entries)))

/-- The frame fold program computes the frames of the fold definitions. -/
theorem frameFoldProgram_run [NeZero r] (ctx : FrameCtx d) (c : C) (defs : FoldDefs r)
    (fits : ∀ consumed remaining, defs.map (fun df => (df, c)) = consumed ++ remaining →
      (frameStateBits d).size (stateAfter (frameFoldStepProgram bits fallback op query).run (ctx, []) consumed) ≤
        (physicalMonomialBudget (frameFoldInputBits (d := d) bits r) (frameFoldCoeff d) 3).run ((ctx, c), defs)) :
    (frameFoldProgram bits fallback op query).run ((ctx, c), defs) =
      (stateAfter (frameFoldStepProgram bits fallback op query).run (ctx, []) (defs.map fun df => (df, c))).2 := by
  have h := cappedThreadFold_run_of_prefixBound (frameStateBits d) (foldEntryBits bits r)
    (frameFoldStepProgram bits fallback op query) (((([], []), []), []) : FrameState d) (ctx, []) _
    (defs.map fun df => (df, c)) fits
  change ((cappedThreadFold (frameStateBits d) (foldEntryBits bits r) (frameFoldStepProgram bits fallback op query)
    (((([], []), []), []) : FrameState d)).run
      (((physicalMonomialBudget (frameFoldInputBits (d := d) bits r) (frameFoldCoeff d) 3).run ((ctx, c), defs),
        (ctx, [])), (attachRetainedToFramedList (foldDefBits r) bits).run (defs, c))).2.2 = _
  rw [attachRetainedToFramedList_run, h, foldWords_eq_stateAfter]

end Program

/-! ## Correctness -/

section Correct

variable {C : Type} {bits : BitEncoding C} {d n r : ℕ} (fallback : Fin d)
  {op : Fin d → Fin d → Fin d → Fin d}
  {dom : (Fin n → Fin d) → Prop} {base : ℕ → (Fin n → Fin d) → Prop} {lab : ℕ → (Fin n → Fin d) → Fin r}
  {query : Program ((C × ℕ) × List (Fin d)) (Fin r)
    (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding d))) (finBitEncoding r)}
  {c : C} {domCode : RecordFrameCode d} {baseCodes : List (RecordFrameCode d)} {defs : FoldDefs r}

variable (op dom base lab query c domCode baseCodes defs) in
/-- **The hypotheses of a fold** (for Lemma 12.9): frames of the domain and of the base relations, all preserved; the
pieces name base relations that are given and earlier definitions; every union is preserved; every fibre is taken of
an earlier definition, its label is a congruence of that definition and the query reads it on its complete tuples. -/
structure FoldHyps : Prop where
  domFor : RecordFrameFor dom domCode
  domClosed : PreservesRelation op dom
  baseFor : ∀ b (h : b < baseCodes.length), RecordFrameFor (base b) baseCodes[b]
  baseClosed : ∀ b < baseCodes.length, PreservesRelation op (base b)
  refs : ∀ df ∈ defs, ∀ pc ∈ df.1, ∀ b ∈ pc.1, b < baseCodes.length
  earlier : ∀ i (h : i < defs.length), ∀ pc ∈ defs[i].1, ∀ j ∈ pc.2, j < i
  fibreEarlier : ∀ i (h : i < defs.length), ∀ ref ∈ defs[i].2, ref.1 < i
  closed : ∀ i (h : i < defs.length), defs[i].2 = none → PreservesRelation op (FoldRel dom base lab defs i)
  congruent : ∀ i (h : i < defs.length), ∀ ref ∈ defs[i].2,
    LabelCongruence op (FoldRel dom base lab defs ref.1) (lab ref.2.1)
  read : ∀ i (h : i < defs.length), ∀ ref ∈ defs[i].2, ∀ a, FoldRel dom base lab defs ref.1 a →
    query.run ((c, ref.2.1), List.ofFn a) = lab ref.2.1 a

/-- **Every definition of a fold is preserved**: the unions by hypothesis, a fibre as the fibre of a label congruence
of a preserved definition. -/
theorem FoldHyps.closed_all (malTsev : IsMalTsev op) (H : FoldHyps op dom base lab query c domCode baseCodes defs) :
    ∀ i < defs.length, PreservesRelation op (FoldRel dom base lab defs i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      intro hi
      rcases hdf : defs[i].2 with _ | ref
      · exact H.closed i hi hdf
      · have hmem : ref ∈ defs[i].2 := by rw [hdf]; rfl
        have hj := H.fibreEarlier i hi ref hmem
        rw [foldRel_fibre dom base lab defs hi hdf hj]
        exact preserves_fibre malTsev (ih ref.1 hj (lt_trans hj hi)) (H.congruent i hi ref hmem) ref.2.2

/-- **The frame of a union definition** at a state holding certified frames of the earlier definitions. -/
theorem foldUnionFrame_for (malTsev : IsMalTsev op) (H : FoldHyps op dom base lab query c domCode baseCodes defs)
    {k : ℕ} (hk : k < defs.length) (hnone : defs[k].2 = none) (st : FrameState d)
    (hctx : st.1 = (domCode, baseCodes)) (hlen : st.2.length = k)
    (hframes : ∀ j (hj : j < st.2.length), RecordFrameFor (FoldRel dom base lab defs j) st.2[j]) :
    RecordFrameFor (FoldRel dom base lab defs k) (frameDefFrame fallback op st defs[k].1) ∧
      (frameDefFrame fallback op st defs[k].1).2.length ≤ 1 + n * d := by
  have accRel : ∀ j < k, (foldRels dom base lab [] (defs.take k)).getD j (fun _ => False) =
      FoldRel dom base lab defs j :=
    fun j hj => getD_foldRels_take dom base lab defs (Nat.le_of_lt hk) hj
  have hmk : st.1.1.1.length = n := by rw [hctx]; exact H.domFor.markers
  have closedAll := H.closed_all malTsev
  have keyFor : ∀ pc ∈ defs[k].1, ∀ key ∈ framePieceKeys pc,
      RecordFrameFor (frameKeyRel dom base (foldRels dom base lab [] (defs.take k)) key) (frameKeyCode st key) ∧
        PreservesRelation op (frameKeyRel dom base (foldRels dom base lab [] (defs.take k)) key) := by
    intro pc hpc key hkey
    simp only [framePieceKeys, List.mem_cons, List.mem_append, List.mem_map] at hkey
    rcases hkey with rfl | ⟨b, hb, rfl⟩ | ⟨j, hj, rfl⟩
    · simp only [frameKeyRel, frameKeyCode, hctx]
      exact ⟨H.domFor, H.domClosed⟩
    · have hb' := H.refs _ (List.getElem_mem hk) pc hpc b hb
      simp only [frameKeyRel, frameKeyCode, hctx, List.getElem?_eq_getElem hb', Option.getD_some]
      exact ⟨H.baseFor b hb', H.baseClosed b hb'⟩
    · have hj' : j < k := H.earlier k hk pc hpc j hj
      have hjs : j < st.2.length := by rw [hlen]; exact hj'
      simp only [frameKeyRel, frameKeyCode, List.getElem?_eq_getElem hjs, Option.getD_some, accRel j hj']
      exact ⟨hframes j hjs, closedAll j (lt_trans hj' hk)⟩
  have pieceFor : ∀ pc ∈ defs[k].1,
      RecordFrameFor (FramePieceRel dom base (foldRels dom base lab [] (defs.take k)) pc)
        ((recordIntersectFramesProgram fallback op).run (st.1.1.1, framePieceCodes st pc)) := by
    intro pc hpc
    have h := recordIntersectFramesProgram_for fallback op malTsev st.1.1.1 hmk (framePieceKeys pc)
      (frameKeyCode st) (frameKeyRel dom base (foldRels dom base lab [] (defs.take k)))
      (fun key hkey => (keyFor pc hpc key hkey).2) (fun key hkey => (keyFor pc hpc key hkey).1)
    simp only [map_frameKeyCode] at h
    have same : (fun x => ∀ key ∈ framePieceKeys pc,
        frameKeyRel dom base (foldRels dom base lab [] (defs.take k)) key x) =
        FramePieceRel dom base (foldRels dom base lab [] (defs.take k)) pc :=
      funext fun x => propext (forall_frameKeyRel dom base _ pc x)
    have h1 := h.1
    rw [same] at h1
    exact h1
  have pieceClosed : ∀ pc ∈ defs[k].1,
      PreservesRelation op (FramePieceRel dom base (foldRels dom base lab [] (defs.take k)) pc) := by
    intro pc hpc
    have same : FramePieceRel dom base (foldRels dom base lab [] (defs.take k)) pc =
        fun x => ∀ key ∈ framePieceKeys pc, frameKeyRel dom base (foldRels dom base lab [] (defs.take k)) key x :=
      funext fun x => propext (forall_frameKeyRel dom base _ pc x).symm
    rw [same]
    intro x y z hx hy hz key hkey
    exact (keyFor pc hpc key hkey).2 _ _ _ (hx key hkey) (hy key hkey) (hz key hkey)
  have unionRel : FoldRel dom base lab defs k = DefRel dom base (foldRels dom base lab [] (defs.take k)) defs[k].1 := by
    rw [foldRel_eq dom base lab defs hk]
    generalize defs[k] = df at hnone ⊢
    obtain ⟨pcs, oref⟩ := df
    simp only at hnone ⊢
    subst hnone
    rfl
  have unionClosed : PreservesRelation op (DefRel dom base (foldRels dom base lab [] (defs.take k)) defs[k].1) := by
    rw [← unionRel]
    exact H.closed k hk hnone
  refine ⟨unionRel ▸ recordUnionFrameProgram_for fallback op malTsev
      (FramePieceRel dom base (foldRels dom base lab [] (defs.take k)))
      (fun pc => (recordIntersectFramesProgram fallback op).run (st.1.1.1, framePieceCodes st pc)) defs[k].1
      pieceFor pieceClosed unionClosed st.1.1.1 hmk, ?_⟩
  have h := recordUnionFrameProgram_rowCount_le fallback op st.1.1.1
    (defs[k].1.map fun pc => (recordIntersectFramesProgram fallback op).run (st.1.1.1, framePieceCodes st pc))
  rw [hmk] at h
  exact h

/-- **The frame of a fibre definition** at a state holding certified frames of the earlier definitions: the quotient
program of Section 12 at the frame of its earlier definition, compressed by the union program. -/
theorem foldFibreFrame_for (malTsev : IsMalTsev op) (H : FoldHyps op dom base lab query c domCode baseCodes defs)
    {k : ℕ} (hk : k < defs.length) {ref : FibreRef r} (href : defs[k].2 = some ref) (st : FrameState d)
    (hctx : st.1 = (domCode, baseCodes)) (hlen : st.2.length = k)
    (hframes : ∀ j (hj : j < st.2.length), RecordFrameFor (FoldRel dom base lab defs j) st.2[j]) :
    RecordFrameFor (FoldRel dom base lab defs k) (foldFibreFrame bits fallback op query c st ref) ∧
      (foldFibreFrame bits fallback op query c st ref).2.length ≤ 1 + n * d := by
  have hmem : ref ∈ defs[k].2 := by rw [href]; rfl
  have hj : ref.1 < k := H.fibreEarlier k hk ref hmem
  have hjs : ref.1 < st.2.length := by rw [hlen]; exact hj
  have hmk : st.1.1.1.length = n := by rw [hctx]; exact H.domFor.markers
  have closedAll := H.closed_all malTsev
  have frameJ := hframes ref.1 hjs
  have q := quotientFibreProgram_exact (prodBitEncoding bits natBitEncoding) query fallback op (c, ref.2.1)
    st.2[ref.1].1 st.2[ref.1].2 ref.2.2 (FoldRel dom base lab defs ref.1) (lab ref.2.1) frameJ.markers frameJ.frame
    frameJ.rowLength (fun a ha => H.read k hk ref hmem a ha) (closedAll ref.1 (lt_trans hj hk)) malTsev
    (H.congruent k hk ref hmem)
  have fibreEq := foldRel_fibre dom base lab defs hk href hj
  have getJ : st.2[ref.1]?.getD ([], []) = (st.2[ref.1].1, st.2[ref.1].2) := by
    rw [List.getElem?_eq_getElem hjs]
    rfl
  generalize hrows : (quotientFibreProgram (prodBitEncoding bits natBitEncoding) query fallback op).run
    (((c, ref.2.1), (st.2[ref.1].1, st.2[ref.1].2)), ref.2.2) = rows at q
  obtain ⟨rowLength, frame⟩ := q
  have pieceFor : RecordFrameFor (FoldRel dom base lab defs k) (st.1.1.1, rows) := by
    refine ⟨hmk, rowLength, ?_⟩
    rw [fibreEq]
    exact frame
  have e : foldFibreFrame bits fallback op query c st ref =
      (recordUnionFrameProgram d fallback op).run (st.1.1.1, [()].map fun _ => (st.1.1.1, rows)) := by
    unfold foldFibreFrame
    rw [getJ, hrows]
    rfl
  have union := recordUnionFrameProgram_for fallback op malTsev (fun (_ : Unit) => FoldRel dom base lab defs k)
    (fun _ => (st.1.1.1, rows)) [()] (fun _ _ => pieceFor) (fun _ _ => closedAll k hk)
    (by
      have same : (fun a => ∃ key ∈ [()], (fun (_ : Unit) => FoldRel dom base lab defs k) key a) =
          FoldRel dom base lab defs k := funext fun a => propext (by simp)
      rw [same]
      exact closedAll k hk)
    st.1.1.1 hmk
  have same : (fun a => ∃ key ∈ [()], (fun (_ : Unit) => FoldRel dom base lab defs k) key a) =
      FoldRel dom base lab defs k := funext fun a => propext (by simp)
  rw [same] at union
  refine ⟨e ▸ union, ?_⟩
  have h := recordUnionFrameProgram_rowCount_le fallback op st.1.1.1 ([()].map fun _ => (st.1.1.1, rows))
  rw [hmk] at h
  rw [e]
  exact h

/-- **The invariant of the fold**: after the first `k` definitions the state holds the fixed frames and a frame of
each of the first `k` defined relations, with at most `1 + n d` rows. -/
theorem stateAfter_foldStep [NeZero r] (malTsev : IsMalTsev op)
    (H : FoldHyps op dom base lab query c domCode baseCodes defs) :
    ∀ k ≤ defs.length,
      (stateAfter (frameFoldStepProgram bits fallback op query).run ((domCode, baseCodes), [])
          ((defs.map fun df => (df, c)).take k)).1 = (domCode, baseCodes) ∧
        (stateAfter (frameFoldStepProgram bits fallback op query).run ((domCode, baseCodes), [])
          ((defs.map fun df => (df, c)).take k)).2.length = k ∧
        ∀ j (hj : j < (stateAfter (frameFoldStepProgram bits fallback op query).run ((domCode, baseCodes), [])
            ((defs.map fun df => (df, c)).take k)).2.length),
          RecordFrameFor (FoldRel dom base lab defs j)
              (stateAfter (frameFoldStepProgram bits fallback op query).run ((domCode, baseCodes), [])
                ((defs.map fun df => (df, c)).take k)).2[j] ∧
            (stateAfter (frameFoldStepProgram bits fallback op query).run ((domCode, baseCodes), [])
              ((defs.map fun df => (df, c)).take k)).2[j].2.length ≤ 1 + n * d := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨rfl, rfl, fun j hj => absurd hj ?_⟩
      simp [stateAfter]
  | succ k ih =>
      intro hk
      have hk' : k < defs.length := hk
      have hkm : k < (defs.map fun df => (df, c)).length := by rw [List.length_map]; exact hk'
      have hstep : stateAfter (frameFoldStepProgram bits fallback op query).run ((domCode, baseCodes), [])
          ((defs.map fun df => (df, c)).take (k + 1)) =
          ((stateAfter (frameFoldStepProgram bits fallback op query).run ((domCode, baseCodes), [])
              ((defs.map fun df => (df, c)).take k)).1,
            (stateAfter (frameFoldStepProgram bits fallback op query).run ((domCode, baseCodes), [])
              ((defs.map fun df => (df, c)).take k)).2 ++
              [foldDefFrame bits fallback op query c
                (stateAfter (frameFoldStepProgram bits fallback op query).run ((domCode, baseCodes), [])
                  ((defs.map fun df => (df, c)).take k)) defs[k]]) := by
        rw [List.take_succ_eq_append_getElem hkm, stateAfter_append_singleton, List.getElem_map,
          frameFoldStepProgram_run]
      obtain ⟨hctx, hlen, hframes⟩ := ih (Nat.le_of_lt hk')
      rw [hstep]
      dsimp only
      generalize stateAfter (frameFoldStepProgram bits fallback op query).run ((domCode, baseCodes), [])
        ((defs.map fun df => (df, c)).take k) = st at hctx hlen hframes ⊢
      have certified : ∀ j (hj : j < st.2.length), RecordFrameFor (FoldRel dom base lab defs j) st.2[j] :=
        fun j hj => (hframes j hj).1
      have next : RecordFrameFor (FoldRel dom base lab defs k) (foldDefFrame bits fallback op query c st defs[k]) ∧
          (foldDefFrame bits fallback op query c st defs[k]).2.length ≤ 1 + n * d := by
        rcases hdf : defs[k].2 with _ | ref
        · have e : foldDefFrame bits fallback op query c st defs[k] = frameDefFrame fallback op st defs[k].1 := by
            unfold foldDefFrame
            rw [hdf]
          rw [e]
          exact foldUnionFrame_for fallback malTsev H hk' hdf st hctx hlen certified
        · have e : foldDefFrame bits fallback op query c st defs[k] =
              foldFibreFrame bits fallback op query c st ref := by
            unfold foldDefFrame
            rw [hdf]
          rw [e]
          exact foldFibreFrame_for fallback malTsev H hk' hdf st hctx hlen certified
      refine ⟨hctx, by simp [hlen], fun j hj => ?_⟩
      rcases Nat.lt_or_ge j st.2.length with hjs | hjs
      · rw [List.getElem_append_left hjs]
        exact hframes j hjs
      · have hjk : j = st.2.length := by
          simp only [List.length_append, List.length_singleton] at hj
          omega
        subst hjk
        have e : (st.2 ++ [foldDefFrame bits fallback op query c st defs[k]])[st.2.length]'hj =
            foldDefFrame bits fallback op query c st defs[k] := by
          simp
        rw [e, hlen]
        exact next

/-- The size of the state of the fold at a prefix of the definitions is below the cubic cap. -/
theorem stateAfter_foldStep_size [NeZero r] (malTsev : IsMalTsev op)
    (H : FoldHyps op dom base lab query c domCode baseCodes defs) :
    ∀ consumed remaining, defs.map (fun df => (df, c)) = consumed ++ remaining →
      (frameStateBits d).size (stateAfter (frameFoldStepProgram bits fallback op query).run ((domCode, baseCodes), [])
          consumed) ≤
        (physicalMonomialBudget (frameFoldInputBits (d := d) bits r) (frameFoldCoeff d) 3).run
          (((domCode, baseCodes), c), defs) := by
  intro consumed remaining split
  rw [physicalMonomialBudget_run]
  have htake : consumed = (defs.map fun df => (df, c)).take consumed.length := by
    rw [split, List.take_append_of_le_length le_rfl, List.take_length]
  have hk : consumed.length ≤ defs.length := by
    have := congrArg List.length split
    rw [List.length_map, List.length_append] at this
    omega
  obtain ⟨hctx, hlen, hframes⟩ := stateAfter_foldStep fallback malTsev H consumed.length hk
  rw [← htake] at hctx hlen hframes
  generalize stateAfter (frameFoldStepProgram bits fallback op query).run ((domCode, baseCodes), []) consumed = st
    at hctx hlen hframes ⊢
  -- the sizes of the input and of the state
  have hdom : (recordFrameCodeBits d).size domCode =
      2 * (listBitEncoding unitBitEncoding).size domCode.1 + 1 +
        (listBitEncoding (listBitEncoding (finBitEncoding d))).size domCode.2 :=
    prodBitEncoding_size _ _ _
  have hctxS : (frameCtxBits d).size (domCode, baseCodes) =
      2 * (recordFrameCodeBits d).size domCode + 1 + (listBitEncoding (recordFrameCodeBits d)).size baseCodes :=
    prodBitEncoding_size _ _ _
  have hhead : (prodBitEncoding (frameCtxBits d) bits).size ((domCode, baseCodes), c) =
      2 * (frameCtxBits d).size (domCode, baseCodes) + 1 + bits.size c :=
    prodBitEncoding_size _ _ _
  have hin : (frameFoldInputBits (d := d) bits r).size (((domCode, baseCodes), c), defs) =
      2 * (prodBitEncoding (frameCtxBits d) bits).size ((domCode, baseCodes), c) + 1 + (foldDefsBits r).size defs :=
    prodBitEncoding_size _ _ _
  have hst : (frameStateBits d).size st =
      2 * (frameCtxBits d).size st.1 + 1 + (listBitEncoding (recordFrameCodeBits d)).size st.2 :=
    prodBitEncoding_size _ _ _
  rw [hctx] at hst
  have hn : n ≤ (listBitEncoding unitBitEncoding).size domCode.1 := by
    rw [← H.domFor.markers]
    exact length_le_listBitEncodingSize unitBitEncoding domCode.1
  have hkS : consumed.length ≤ (foldDefsBits r).size defs :=
    hk.trans (length_le_listBitEncodingSize (foldDefBits r) defs)
  -- every frame of the state is compact
  have hframe : ∀ f ∈ st.2, (recordFrameCodeBits d).size f ≤
      (7 + 2 * (d + 1) * (2 * finBitEncodingUniformBound d + 5)) * (n + 1) ^ 2 := by
    intro f hf
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
    obtain ⟨hfor, hsmall⟩ := hframes j hj
    exact (recordFrameCode_size_le _ hfor.markers hfor.rowLength hsmall).trans
      (compactRecordFrameBitBound_le_quadratic d n)
  have hlist := listBitEncoding_size_le (recordFrameCodeBits d) st.2 _ hframe
  rw [hlen] at hlist
  rw [hst, frameFoldCoeff]
  generalize (frameFoldInputBits (d := d) bits r).size (((domCode, baseCodes), c), defs) = s at hin ⊢
  generalize 7 + 2 * (d + 1) * (2 * finBitEncodingUniformBound d + 5) = c' at hlist ⊢
  generalize (listBitEncoding (recordFrameCodeBits d)).size st.2 = L at hlist ⊢
  -- the cubic bound
  have hNs : n ≤ s := by omega
  have hKs : consumed.length ≤ s := by omega
  have hL : L ≤ 2 * (s * (c' * (s + 1) ^ 2 + 1) + 1) := hlist.trans (by gcongr)
  have hcube : s + 1 ≤ (s + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hprod : s * (c' * (s + 1) ^ 2 + 1) ≤ c' * (s + 1) ^ 3 + (s + 1) := by
    have e : (s + 1) * (c' * (s + 1) ^ 2 + 1) = c' * (s + 1) ^ 3 + (s + 1) := by ring
    rw [← e]
    exact Nat.mul_le_mul_right _ (Nat.le_succ s)
  have e2 : (8 + 2 * c') * (s + 1) ^ 3 = 8 * (s + 1) ^ 3 + 2 * (c' * (s + 1) ^ 3) := by ring
  rw [e2]
  omega

/-- **The frames of all definitions** (Lemma 12.9): under the hypotheses of a fold, the program prints, for
every definition, a frame of its relation. -/
theorem frameFoldProgram_for [NeZero r] (malTsev : IsMalTsev op)
    (H : FoldHyps op dom base lab query c domCode baseCodes defs) :
    ((frameFoldProgram bits fallback op query).run (((domCode, baseCodes), c), defs)).length = defs.length ∧
      ∀ i (h : i < ((frameFoldProgram bits fallback op query).run (((domCode, baseCodes), c), defs)).length),
        RecordFrameFor (FoldRel dom base lab defs i)
          ((frameFoldProgram bits fallback op query).run (((domCode, baseCodes), c), defs))[i] := by
  rw [frameFoldProgram_run bits fallback op query _ c defs (stateAfter_foldStep_size fallback malTsev H)]
  obtain ⟨-, hlen, hframes⟩ := stateAfter_foldStep fallback malTsev H defs.length le_rfl
  have htake : (defs.map fun df => (df, c)).take defs.length = defs.map fun df => (df, c) := by
    rw [List.take_of_length_le (by rw [List.length_map])]
  rw [htake] at hlen hframes
  exact ⟨hlen, fun i hi => (hframes i hi).1⟩

end Correct

/-! ## Supports as folds -/

section Support

variable {Context : Type} (bits : BitEncoding Context) (d r : ℕ) (op : Fin d → Fin d → Fin d → Fin d)

/-- **A support in the form of a fold** (for Lemma 12.9): at every context, a domain, base
relations, labels and definitions, the frames of the domain and of the base relations and the definitions given by
programs, the labels read by a query program; the hypotheses of the fold hold, and the support is the relation of the
last definition. -/
structure SupportFoldProgram (arity : Context → ℕ) (support : (x : Context) → (Fin (arity x) → Fin d) → Prop) where
  dom : (x : Context) → (Fin (arity x) → Fin d) → Prop
  base : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Prop
  lab : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r
  query : Program ((Context × ℕ) × List (Fin d)) (Fin r)
    (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding d))) (finBitEncoding r)
  frames : Program Context (FrameCtx d) bits (frameCtxBits d)
  defs : Program Context (FoldDefs r) bits (foldDefsBits r)
  hyps : ∀ x, FoldHyps op (dom x) (base x) (lab x) query x (frames.run x).1 (frames.run x).2 (defs.run x)
  nonempty : ∀ x, defs.run x ≠ []
  last : ∀ x z, support x z ↔ FoldRel (dom x) (base x) (lab x) (defs.run x) ((defs.run x).length - 1) z

variable {bits d r op}

namespace SupportFoldProgram

variable {arity : Context → ℕ} {support : (x : Context) → (Fin (arity x) → Fin d) → Prop}

/-- **The witness program of a support in the form of a fold**: the last frame printed by the fold. -/
def witnessProgram [NeZero r] (P : SupportFoldProgram bits d r op arity support) (fallback : Fin d) :
    Program Context (List Unit × List (List (Fin d))) bits (physicalTypeSearchSourceEncoding d) :=
  lastRecordFrameProgram.comp ((frameFoldProgram bits fallback op P.query).comp
    ((P.frames.fanout (Program.identity bits)).fanout P.defs))

/-- **A support in the form of a fold has a witness** (Section 12): the witness program prints, at every context,
the markers of the arity and rows of that length forming a frame of the support. -/
theorem witnessProgram_for [NeZero r] (P : SupportFoldProgram bits d r op arity support) (fallback : Fin d)
    (malTsev : IsMalTsev op) (x : Context) :
    ((P.witnessProgram fallback).run x).1.length = arity x ∧
      (∀ row ∈ ((P.witnessProgram fallback).run x).2, row.length = arity x) ∧
        MalTsevFrame (support x) (fun z => List.ofFn z ∈ ((P.witnessProgram fallback).run x).2) := by
  have hrun : (P.witnessProgram fallback).run x = lastRecordFrameProgram.run
      ((frameFoldProgram bits fallback op P.query).run ((((P.frames.run x).1, (P.frames.run x).2), x),
        P.defs.run x)) := by
    simp only [witnessProgram, Program.comp_run, Program.fanout_run, Program.identity_run, Prod.mk.eta]
  obtain ⟨hlen, hfor⟩ := frameFoldProgram_for fallback malTsev (P.hyps x)
  generalize hout : (frameFoldProgram bits fallback op P.query).run ((((P.frames.run x).1, (P.frames.run x).2), x),
    P.defs.run x) = out at hlen hfor hrun
  have hne : out ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    exact P.nonempty x (List.length_eq_zero_iff.mp hlen.symm)
  have hidx : out.length - 1 < out.length := by
    have := List.length_pos_of_ne_nil hne
    omega
  have hframe := hfor (out.length - 1) hidx
  have same : FoldRel (P.dom x) (P.base x) (P.lab x) (P.defs.run x) (out.length - 1) = support x := by
    rw [hlen]
    exact funext fun z => propext (P.last x z).symm
  rw [same] at hframe
  have hfr : RecordFrameFor (support x) ((P.witnessProgram fallback).run x) := by
    rw [hrun, lastRecordFrameProgram_run out hne]
    exact hframe
  exact ⟨hfr.markers, hfr.rowLength, hfr.frame⟩

/-- **The witness of a record from a fold of its support** (Lemma 12.9). -/
theorem isSupportWitness [NeZero r] (L : PlanarCounting.Statement.ExactFieldPresentation)
    {record : (x : Context) → (Fin (arity x) → Fin d) → L.K}
    (P : SupportFoldProgram bits d r op arity fun x z => record x z ≠ 0) (fallback : Fin d) (malTsev : IsMalTsev op)
    (x : Context) : IsSupportWitness L (record x) ((P.witnessProgram fallback).run x) := by
  obtain ⟨h1, h2, h3⟩ := P.witnessProgram_for fallback malTsev x
  exact ⟨h1, h2, h3⟩

end SupportFoldProgram

end Support

end SymPlGH.Evaluation.Summation
