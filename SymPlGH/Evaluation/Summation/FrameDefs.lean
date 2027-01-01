module

public import SymPlGH.Evaluation.Summation.Common
public import SymPlGH.Problem.Record.RecordIntersectionFold
public import SymPlGH.Problem.Record.RecordUnionFrame
public import SymPlGH.Complexity.Structured.FramedListGather
public import SymPlGH.Complexity.Structured.FramedListCons

/-!
# Frames of relations defined by unions of intersections

Lemma 12.5 (a frame of an intersection of witnessed preserved relations, and of a
preserved union of polynomially many of them), as used bottom-up in Lemma 14.36 (the support and the
direction fibres of a node are unions, over the local data and the directions of its children, of intersections of
their fibres).

A frame program over a domain and base relations is a list of definitions; a definition is a list of pieces, and a piece
names base relations and earlier definitions. The relation of a definition holds at a tuple when some piece holds there,
a piece holding at the tuples of the domain lying in its base relations and its earlier definitions (`FrameDefRel`).
When the domain and the base relations come with frames and every defined relation is preserved, one capped fold prints
frames of all definitions (`frameDefsProgram`, `frameDefsProgram_for`): a piece is the intersection of its frames
(`recordIntersectFramesProgram`), a definition the union of the frames of its pieces (`recordUnionFrameProgram`).

`SupportFrameProgram` is a support in this form at every context: a domain, base relations and definitions given by
programs, the support being the relation of the last definition. `SupportFrameProgram.witnessProgram` prints a witness
of the support in the convention of Section 12 (`SupportFrameProgram.witnessProgram_for`,
`SupportFrameProgram.isSupportWitness`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record
open SymPlGH.Problem.CaiChen (physicalTypeSearchSourceEncoding)
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter stateAfter_nil stateAfter_append_singleton
  foldWords_eq_stateAfter)

/-! ## Definitions by unions of intersections -/

/-- A piece of a definition: the indices of its base relations and of its earlier definitions. -/
abbrev FramePiece := List ℕ × List ℕ

/-- The definitions of a frame program, in order, each a list of pieces. -/
abbrev FrameDefs := List (List FramePiece)

section Relations

variable {n d : ℕ} (dom : (Fin n → Fin d) → Prop) (base : ℕ → (Fin n → Fin d) → Prop)

/-- **The relation of a piece** after the relations `acc` of the earlier definitions: the tuples of the domain in its
base relations and in its earlier definitions. -/
def FramePieceRel (acc : List ((Fin n → Fin d) → Prop)) (pc : FramePiece) (z : Fin n → Fin d) : Prop :=
  dom z ∧ (∀ b ∈ pc.1, base b z) ∧ ∀ j ∈ pc.2, (acc.getD j fun _ => False) z

/-- **The relation of a definition**: the union of its pieces. -/
def DefRel (acc : List ((Fin n → Fin d) → Prop)) (pcs : List FramePiece) (z : Fin n → Fin d) : Prop :=
  ∃ pc ∈ pcs, FramePieceRel dom base acc pc z

/-- The relations of the definitions `defs` after the relations `acc`, in order. -/
def frameDefRels (acc : List ((Fin n → Fin d) → Prop)) (defs : FrameDefs) : List ((Fin n → Fin d) → Prop) :=
  defs.foldl (fun acc pcs => acc ++ [DefRel dom base acc pcs]) acc

/-- **The relation of the definition `i`** of a frame program (empty when there is no such definition). -/
def FrameDefRel (defs : FrameDefs) (i : ℕ) : (Fin n → Fin d) → Prop :=
  (frameDefRels dom base [] defs).getD i fun _ => False

/-- The relations of concatenated frame definitions are those of the second part over those of the
    first. -/
theorem frameDefRels_append (acc : List ((Fin n → Fin d) → Prop)) (l₁ l₂ : FrameDefs) :
    frameDefRels dom base acc (l₁ ++ l₂) = frameDefRels dom base (frameDefRels dom base acc l₁) l₂ := by
  simp only [frameDefRels, List.foldl_append]

/-- One frame definition appends its relation `DefRel dom base acc pcs` to the accumulated
    relations. -/
theorem frameDefRels_singleton (acc : List ((Fin n → Fin d) → Prop)) (pcs : List FramePiece) :
    frameDefRels dom base acc [pcs] = acc ++ [DefRel dom base acc pcs] := rfl

/-- The relations extend the accumulated relations. -/
theorem exists_frameDefRels_eq (acc : List ((Fin n → Fin d) → Prop)) (defs : FrameDefs) :
    ∃ rest, frameDefRels dom base acc defs = acc ++ rest ∧ rest.length = defs.length := by
  induction defs generalizing acc with
  | nil => exact ⟨[], by simp [frameDefRels], rfl⟩
  | cons pcs defs ih =>
      obtain ⟨rest, hrest, hlen⟩ := ih (acc ++ [DefRel dom base acc pcs])
      refine ⟨DefRel dom base acc pcs :: rest, ?_, by simp [hlen]⟩
      change frameDefRels dom base (acc ++ [DefRel dom base acc pcs]) defs = _
      rw [hrest, List.append_assoc]
      rfl

/-- Each frame definition adds one relation. -/
theorem length_frameDefRels (acc : List ((Fin n → Fin d) → Prop)) (defs : FrameDefs) :
    (frameDefRels dom base acc defs).length = acc.length + defs.length := by
  obtain ⟨rest, hrest, hlen⟩ := exists_frameDefRels_eq dom base acc defs
  rw [hrest, List.length_append, hlen]

/-- The frame definitions keep the earlier relations. -/
theorem getD_frameDefRels_of_lt (acc : List ((Fin n → Fin d) → Prop)) (defs : FrameDefs) {j : ℕ}
    (hj : j < acc.length) (F : (Fin n → Fin d) → Prop) :
    (frameDefRels dom base acc defs).getD j F = acc.getD j F := by
  obtain ⟨rest, hrest, -⟩ := exists_frameDefRels_eq dom base acc defs
  rw [hrest, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

/-- The number of relations of a prefix of the definitions. -/
theorem length_frameDefRels_take (defs : FrameDefs) {k : ℕ} (hk : k ≤ defs.length) :
    (frameDefRels dom base [] (defs.take k)).length = k := by
  rw [length_frameDefRels, List.length_take, List.length_nil, Nat.zero_add]
  omega

/-- The relations of the first `k` definitions are those of the frame program. -/
theorem getD_frameDefRels_take (defs : FrameDefs) {k j : ℕ} (hk : k ≤ defs.length) (hj : j < k) :
    (frameDefRels dom base [] (defs.take k)).getD j (fun _ => False) = FrameDefRel dom base defs j := by
  unfold FrameDefRel
  conv_rhs => rw [← List.take_append_drop k defs, frameDefRels_append]
  have hlen : j < (frameDefRels dom base [] (defs.take k)).length := by
    rw [length_frameDefRels_take dom base defs hk]
    exact hj
  rw [getD_frameDefRels_of_lt dom base _ _ hlen]

/-- **The relation of the definition `k`** is the union of its pieces over the relations of the earlier ones. -/
theorem frameDefRel_eq (defs : FrameDefs) {k : ℕ} (hk : k < defs.length) :
    FrameDefRel dom base defs k = DefRel dom base (frameDefRels dom base [] (defs.take k)) defs[k] := by
  unfold FrameDefRel
  have split : defs = defs.take k ++ ([defs[k]] ++ defs.drop (k + 1)) := by
    rw [← List.append_assoc, ← List.take_succ_eq_append_getElem hk, List.take_append_drop]
  have hlen := length_frameDefRels_take dom base defs (Nat.le_of_lt hk)
  conv_lhs => rw [split, frameDefRels_append, frameDefRels_append, frameDefRels_singleton]
  rw [getD_frameDefRels_of_lt dom base _ _ (by rw [List.length_append, hlen, List.length_singleton]; omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
  rfl

end Relations

/-! ## The program -/

section Program

variable {d : ℕ}

local notation "FB" => recordFrameCodeBits d
local notation "FsB" => listBitEncoding (recordFrameCodeBits d)
local notation "ML" => listBitEncoding unitBitEncoding
local notation "RB" => listBitEncoding (listBitEncoding (finBitEncoding d))
local notation "NL" => listBitEncoding natBitEncoding

/-- Bits of a piece. -/
abbrev framePieceBits : BitEncoding FramePiece :=
  prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)

/-- Bits of a definition. -/
abbrev frameDefBits : BitEncoding (List FramePiece) := listBitEncoding framePieceBits

/-- Bits of the definitions of a frame program. -/
abbrev frameDefsBits : BitEncoding FrameDefs := listBitEncoding frameDefBits

/-- The fixed frames of a frame program: the frame of the domain and the frames of the base relations. -/
abbrev FrameCtx (d : ℕ) := RecordFrameCode d × List (RecordFrameCode d)

/-- Bits of the fixed frames. -/
abbrev frameCtxBits (d : ℕ) : BitEncoding (FrameCtx d) :=
  prodBitEncoding (recordFrameCodeBits d) (listBitEncoding (recordFrameCodeBits d))

/-- The state of the fold: the fixed frames and the frames of the definitions so far. -/
abbrev FrameState (d : ℕ) := FrameCtx d × List (RecordFrameCode d)

/-- Bits of the state of the fold. -/
abbrev frameStateBits (d : ℕ) : BitEncoding (FrameState d) :=
  prodBitEncoding (frameCtxBits d) (listBitEncoding (recordFrameCodeBits d))

/-- The frames of a piece at a state: the domain, its base relations and its earlier definitions. -/
def framePieceCodes (st : FrameState d) (pc : FramePiece) : List (RecordFrameCode d) :=
  st.1.1 :: ((pc.1.map fun b => st.1.2[b]?.getD ([], [])) ++ pc.2.map fun j => st.2[j]?.getD ([], []))

/-- The frames of a piece at a state, as a program. -/
def framePieceCodesProgram : Program (FrameState d × FramePiece) (List (RecordFrameCode d))
    (prodBitEncoding (frameStateBits d) framePieceBits) FsB := by
  let st := projectFirst (frameStateBits d) framePieceBits
  let pc := projectSecond (frameStateBits d) framePieceBits
  let ctx := (projectFirst (frameCtxBits d) FsB).comp st
  let dom := (projectFirst FB FsB).comp ctx
  let bases := (projectSecond FB FsB).comp ctx
  let frames := (projectSecond (frameCtxBits d) FsB).comp st
  let bs := (projectFirst NL NL).comp pc
  let js := (projectSecond NL NL).comp pc
  let gb := (gatherFramedList FB (([], []) : RecordFrameCode d)).comp (bases.fanout bs)
  let gj := (gatherFramedList FB (([], []) : RecordFrameCode d)).comp (frames.fanout js)
  exact (consFramedList FB).comp (dom.fanout ((appendFramedList FB).comp (gb.fanout gj)))

/-- The frame piece codes program computes the codes of a piece. -/
theorem framePieceCodesProgram_run (st : FrameState d) (pc : FramePiece) :
    (framePieceCodesProgram (d := d)).run (st, pc) = framePieceCodes st pc := by
  simp only [framePieceCodesProgram, framePieceCodes, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, gatherFramedList_run, consFramedList_run, appendFramedList_run]

variable (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d)

/-- **The frame of a piece** at a state: the intersection of its frames on the markers of the domain. -/
def framePieceProgram : Program (FrameState d × FramePiece) (RecordFrameCode d)
    (prodBitEncoding (frameStateBits d) framePieceBits) FB := by
  let markers := (projectFirst ML RB).comp ((projectFirst FB FsB).comp ((projectFirst (frameCtxBits d) FsB).comp
    (projectFirst (frameStateBits d) framePieceBits)))
  exact (recordIntersectFramesProgram fallback op).comp (markers.fanout framePieceCodesProgram)

/-- The frame piece program performs one frame step. -/
theorem framePieceProgram_run (st : FrameState d) (pc : FramePiece) :
    (framePieceProgram fallback op).run (st, pc) =
      (recordIntersectFramesProgram fallback op).run (st.1.1.1, framePieceCodes st pc) := by
  simp only [framePieceProgram, Program.comp_run, Program.fanout_run, projectFirst_run, framePieceCodesProgram_run]

/-- The frame of a definition at a state: the union of the frames of its pieces. -/
def frameDefFrame (st : FrameState d) (pcs : List FramePiece) : RecordFrameCode d :=
  (recordUnionFrameProgram d fallback op).run
    (st.1.1.1, pcs.map fun pc => (recordIntersectFramesProgram fallback op).run (st.1.1.1, framePieceCodes st pc))

/-- **One definition**: the frames of the definitions so far, followed by the frame of the next one. -/
def frameDefStepProgram : Program (FrameState d × List FramePiece) (FrameState d)
    (prodBitEncoding (frameStateBits d) frameDefBits) (frameStateBits d) := by
  let st := projectFirst (frameStateBits d) frameDefBits
  let pcs := projectSecond (frameStateBits d) frameDefBits
  let ctx := (projectFirst (frameCtxBits d) FsB).comp st
  let frames := (projectSecond (frameCtxBits d) FsB).comp st
  let markers := (projectFirst ML RB).comp ((projectFirst FB FsB).comp ctx)
  let pieces := (retainedWordRow (framePieceProgram fallback op)).comp (st.fanout pcs)
  let union := (recordUnionFrameProgram d fallback op).comp (markers.fanout pieces)
  exact ctx.fanout ((appendFramedList FB).comp (frames.fanout ((singletonFramedList FB).comp union)))

/-- The frame definition step program performs one definition step. -/
theorem frameDefStepProgram_run (st : FrameState d) (pcs : List FramePiece) :
    (frameDefStepProgram fallback op).run (st, pcs) = (st.1, st.2 ++ [frameDefFrame fallback op st pcs]) := by
  simp only [frameDefStepProgram, frameDefFrame, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    retainedWordRow_run, framePieceProgram_run, appendFramedList_run, singletonFramedList_run]

/-- The coefficient of the cubic cap of the fold. -/
def frameDefsCoeff (d : ℕ) : ℕ := 8 + 2 * (7 + 2 * (d + 1) * (2 * finBitEncodingUniformBound d + 5))

/-- **The frames of all definitions** of a frame program from the frames of its domain and base relations: one fold
over the definitions, capped by a cubic budget of its input. -/
def frameDefsProgram : Program (FrameCtx d × FrameDefs) (List (RecordFrameCode d))
    (prodBitEncoding (frameCtxBits d) frameDefsBits) FsB := by
  let I := prodBitEncoding (frameCtxBits d) frameDefsBits
  let ctx := projectFirst (frameCtxBits d) frameDefsBits
  let defs := projectSecond (frameCtxBits d) frameDefsBits
  let initial : Program (FrameCtx d × FrameDefs) (FrameState d) I (frameStateBits d) :=
    ctx.fanout (constant I FsB [])
  let cap := physicalMonomialBudget I (frameDefsCoeff d) 3
  let fold := cappedThreadFold (frameStateBits d) frameDefBits (frameDefStepProgram fallback op)
    (((([], []), []), []) : FrameState d)
  exact (projectSecond (frameCtxBits d) FsB).comp ((projectSecond unaryNatBitEncoding (frameStateBits d)).comp
    (fold.comp ((cap.fanout initial).fanout defs)))

/-- The frame definitions program computes the frames of the definitions. -/
theorem frameDefsProgram_run (ctx : FrameCtx d) (defs : FrameDefs)
    (fits : ∀ consumed remaining, defs = consumed ++ remaining →
      (frameStateBits d).size (stateAfter (frameDefStepProgram fallback op).run (ctx, []) consumed) ≤
        (physicalMonomialBudget (prodBitEncoding (frameCtxBits d) frameDefsBits) (frameDefsCoeff d) 3).run
          (ctx, defs)) :
    (frameDefsProgram fallback op).run (ctx, defs) = (stateAfter (frameDefStepProgram fallback op).run (ctx, []) defs).2 := by
  have h := cappedThreadFold_run_of_prefixBound (frameStateBits d) frameDefBits (frameDefStepProgram fallback op)
    (((([], []), []), []) : FrameState d) (ctx, []) _ defs fits
  change ((cappedThreadFold (frameStateBits d) frameDefBits (frameDefStepProgram fallback op)
    (((([], []), []), []) : FrameState d)).run
      (((physicalMonomialBudget (prodBitEncoding (frameCtxBits d) frameDefsBits) (frameDefsCoeff d) 3).run (ctx, defs),
        (ctx, [])), defs)).2.2 = _
  rw [h, foldWords_eq_stateAfter]

end Program

/-! ## Correctness -/

section Correct

variable {d n : ℕ} (fallback : Fin d) {op : Fin d → Fin d → Fin d → Fin d}
  {dom : (Fin n → Fin d) → Prop} {base : ℕ → (Fin n → Fin d) → Prop}
  {domCode : RecordFrameCode d} {baseCodes : List (RecordFrameCode d)} {defs : FrameDefs}

variable (op dom base domCode baseCodes defs) in
/-- **The hypotheses of a frame program** (for Lemma 12.5): frames of the domain and of the base relations, all
preserved; the pieces name base relations that are given and earlier definitions; every defined relation is
preserved. -/
structure FrameDefsHyps : Prop where
  domFor : RecordFrameFor dom domCode
  domClosed : PreservesRelation op dom
  baseFor : ∀ b (h : b < baseCodes.length), RecordFrameFor (base b) baseCodes[b]
  baseClosed : ∀ b < baseCodes.length, PreservesRelation op (base b)
  refs : ∀ pcs ∈ defs, ∀ pc ∈ pcs, ∀ b ∈ pc.1, b < baseCodes.length
  earlier : ∀ i (h : i < defs.length), ∀ pc ∈ defs[i], ∀ j ∈ pc.2, j < i
  closed : ∀ i < defs.length, PreservesRelation op (FrameDefRel dom base defs i)

/-- The keys of the frames of a piece: the domain, its base relations and its earlier definitions. -/
def framePieceKeys (pc : FramePiece) : List (Option (ℕ ⊕ ℕ)) :=
  none :: ((pc.1.map fun b => some (Sum.inl b)) ++ pc.2.map fun j => some (Sum.inr j))

/-- The frame of a key at a state. -/
def frameKeyCode (st : FrameState d) : Option (ℕ ⊕ ℕ) → RecordFrameCode d
  | none => st.1.1
  | some (Sum.inl b) => st.1.2[b]?.getD ([], [])
  | some (Sum.inr j) => st.2[j]?.getD ([], [])

variable (dom base) in
/-- The relation of a key after the relations `acc`. -/
def frameKeyRel (acc : List ((Fin n → Fin d) → Prop)) : Option (ℕ ⊕ ℕ) → (Fin n → Fin d) → Prop
  | none => dom
  | some (Sum.inl b) => base b
  | some (Sum.inr j) => acc.getD j fun _ => False

/-- The codes of the keys of a frame piece are the frame piece codes. -/
theorem map_frameKeyCode (st : FrameState d) (pc : FramePiece) :
    (framePieceKeys pc).map (frameKeyCode st) = framePieceCodes st pc := by
  simp [framePieceKeys, framePieceCodes, frameKeyCode, List.map_append, List.map_map, Function.comp_def]

variable (dom base) in
/-- A tuple satisfies all key relations of a piece iff it satisfies the piece. -/
theorem forall_frameKeyRel (acc : List ((Fin n → Fin d) → Prop)) (pc : FramePiece) (z : Fin n → Fin d) :
    (∀ key ∈ framePieceKeys pc, frameKeyRel dom base acc key z) ↔ FramePieceRel dom base acc pc z := by
  simp only [framePieceKeys, FramePieceRel, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, frameKeyRel]

/-- **The invariant of the fold**: after the first `k` definitions the state holds the fixed frames and a frame of
each of the first `k` defined relations, with at most `1 + n d` rows. -/
theorem stateAfter_frameDefStep (malTsev : IsMalTsev op)
    (H : FrameDefsHyps op dom base domCode baseCodes defs) :
    ∀ k ≤ defs.length,
      (stateAfter (frameDefStepProgram fallback op).run ((domCode, baseCodes), []) (defs.take k)).1 =
          (domCode, baseCodes) ∧
        (stateAfter (frameDefStepProgram fallback op).run ((domCode, baseCodes), []) (defs.take k)).2.length = k ∧
        ∀ j (hj : j < (stateAfter (frameDefStepProgram fallback op).run ((domCode, baseCodes), []) (defs.take k)).2.length),
          RecordFrameFor (FrameDefRel dom base defs j)
              (stateAfter (frameDefStepProgram fallback op).run ((domCode, baseCodes), []) (defs.take k)).2[j] ∧
            (stateAfter (frameDefStepProgram fallback op).run ((domCode, baseCodes), []) (defs.take k)).2[j].2.length ≤
              1 + n * d := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨rfl, rfl, fun j hj => absurd hj ?_⟩
      simp [stateAfter]
  | succ k ih =>
      intro hk
      have hk' : k < defs.length := hk
      have hstep : stateAfter (frameDefStepProgram fallback op).run ((domCode, baseCodes), []) (defs.take (k + 1)) =
          ((stateAfter (frameDefStepProgram fallback op).run ((domCode, baseCodes), []) (defs.take k)).1,
            (stateAfter (frameDefStepProgram fallback op).run ((domCode, baseCodes), []) (defs.take k)).2 ++
              [frameDefFrame fallback op (stateAfter (frameDefStepProgram fallback op).run ((domCode, baseCodes), [])
                (defs.take k)) defs[k]]) := by
        rw [List.take_succ_eq_append_getElem hk', stateAfter_append_singleton, frameDefStepProgram_run]
      obtain ⟨hctx, hlen, hframes⟩ := ih (Nat.le_of_lt hk')
      rw [hstep]
      dsimp only
      generalize stateAfter (frameDefStepProgram fallback op).run ((domCode, baseCodes), []) (defs.take k) = st
        at hctx hlen hframes ⊢
      -- the relations of the earlier definitions
      have accLen : (frameDefRels dom base [] (defs.take k)).length = k :=
        length_frameDefRels_take dom base defs (Nat.le_of_lt hk')
      have accRel : ∀ j < k, (frameDefRels dom base [] (defs.take k)).getD j (fun _ => False) =
          FrameDefRel dom base defs j :=
        fun j hj => getD_frameDefRels_take dom base defs (Nat.le_of_lt hk') hj
      have hmk : st.1.1.1.length = n := by rw [hctx]; exact H.domFor.markers
      -- every key of a piece is certified and preserved
      have keyFor : ∀ pc ∈ defs[k], ∀ key ∈ framePieceKeys pc,
          RecordFrameFor (frameKeyRel dom base (frameDefRels dom base [] (defs.take k)) key) (frameKeyCode st key) ∧
            PreservesRelation op (frameKeyRel dom base (frameDefRels dom base [] (defs.take k)) key) := by
        intro pc hpc key hkey
        simp only [framePieceKeys, List.mem_cons, List.mem_append, List.mem_map] at hkey
        rcases hkey with rfl | ⟨b, hb, rfl⟩ | ⟨j, hj, rfl⟩
        · simp only [frameKeyRel, frameKeyCode, hctx]
          exact ⟨H.domFor, H.domClosed⟩
        · have hb' := H.refs _ (List.getElem_mem hk') pc hpc b hb
          simp only [frameKeyRel, frameKeyCode, hctx, List.getElem?_eq_getElem hb', Option.getD_some]
          exact ⟨H.baseFor b hb', H.baseClosed b hb'⟩
        · have hj' : j < k := H.earlier k hk' pc hpc j hj
          have hjs : j < st.2.length := by rw [hlen]; exact hj'
          simp only [frameKeyRel, frameKeyCode, List.getElem?_eq_getElem hjs, Option.getD_some, accRel j hj']
          exact ⟨(hframes j hjs).1, H.closed j (lt_trans hj' hk')⟩
      -- the frame of every piece
      have pieceFor : ∀ pc ∈ defs[k],
          RecordFrameFor (FramePieceRel dom base (frameDefRels dom base [] (defs.take k)) pc)
            ((recordIntersectFramesProgram fallback op).run (st.1.1.1, framePieceCodes st pc)) := by
        intro pc hpc
        have h := recordIntersectFramesProgram_for fallback op malTsev st.1.1.1 hmk (framePieceKeys pc)
          (frameKeyCode st) (frameKeyRel dom base (frameDefRels dom base [] (defs.take k)))
          (fun key hkey => (keyFor pc hpc key hkey).2) (fun key hkey => (keyFor pc hpc key hkey).1)
        simp only [map_frameKeyCode] at h
        have same : (fun x => ∀ key ∈ framePieceKeys pc, frameKeyRel dom base (frameDefRels dom base [] (defs.take k)) key x) =
            FramePieceRel dom base (frameDefRels dom base [] (defs.take k)) pc :=
          funext fun x => propext (forall_frameKeyRel dom base _ pc x)
        have h1 := h.1
        rw [same] at h1
        exact h1
      have pieceClosed : ∀ pc ∈ defs[k],
          PreservesRelation op (FramePieceRel dom base (frameDefRels dom base [] (defs.take k)) pc) := by
        intro pc hpc
        have same : FramePieceRel dom base (frameDefRels dom base [] (defs.take k)) pc =
            fun x => ∀ key ∈ framePieceKeys pc, frameKeyRel dom base (frameDefRels dom base [] (defs.take k)) key x :=
          funext fun x => propext (forall_frameKeyRel dom base _ pc x).symm
        rw [same]
        intro x y z hx hy hz key hkey
        exact (keyFor pc hpc key hkey).2 _ _ _ (hx key hkey) (hy key hkey) (hz key hkey)
      have unionRel : (fun a => ∃ pc ∈ defs[k], FramePieceRel dom base (frameDefRels dom base [] (defs.take k)) pc a) =
          FrameDefRel dom base defs k := by
        rw [frameDefRel_eq dom base defs hk']
        rfl
      have defFor : RecordFrameFor (FrameDefRel dom base defs k) (frameDefFrame fallback op st defs[k]) := by
        have h := recordUnionFrameProgram_for fallback op malTsev
          (FramePieceRel dom base (frameDefRels dom base [] (defs.take k)))
          (fun pc => (recordIntersectFramesProgram fallback op).run (st.1.1.1, framePieceCodes st pc)) defs[k]
          pieceFor pieceClosed (by rw [unionRel]; exact H.closed k hk') st.1.1.1 hmk
        rw [unionRel] at h
        exact h
      have defSmall : (frameDefFrame fallback op st defs[k]).2.length ≤ 1 + n * d := by
        have h := recordUnionFrameProgram_rowCount_le fallback op st.1.1.1
          (defs[k].map fun pc => (recordIntersectFramesProgram fallback op).run (st.1.1.1, framePieceCodes st pc))
        rw [hmk] at h
        exact h
      refine ⟨hctx, by simp [hlen], fun j hj => ?_⟩
      rcases Nat.lt_or_ge j st.2.length with hjs | hjs
      · rw [List.getElem_append_left hjs]
        exact hframes j hjs
      · have hjk : j = st.2.length := by
          simp only [List.length_append, List.length_singleton] at hj
          omega
        subst hjk
        have e : (st.2 ++ [frameDefFrame fallback op st defs[k]])[st.2.length]'hj = frameDefFrame fallback op st defs[k] := by
          simp
        rw [e, hlen]
        exact ⟨defFor, defSmall⟩

/-- The size of the state of the fold at a prefix of the definitions is below the cubic cap. -/
theorem stateAfter_frameDefStep_size (malTsev : IsMalTsev op) (H : FrameDefsHyps op dom base domCode baseCodes defs) :
    ∀ consumed remaining, defs = consumed ++ remaining →
      (frameStateBits d).size (stateAfter (frameDefStepProgram fallback op).run ((domCode, baseCodes), []) consumed) ≤
        (physicalMonomialBudget (prodBitEncoding (frameCtxBits d) frameDefsBits) (frameDefsCoeff d) 3).run
          ((domCode, baseCodes), defs) := by
  intro consumed remaining split
  rw [physicalMonomialBudget_run]
  have htake : consumed = defs.take consumed.length := by
    rw [split, List.take_append_of_le_length le_rfl, List.take_length]
  have hk : consumed.length ≤ defs.length := by rw [split, List.length_append]; omega
  obtain ⟨hctx, hlen, hframes⟩ := stateAfter_frameDefStep fallback malTsev H consumed.length hk
  rw [← htake] at hctx hlen hframes
  generalize stateAfter (frameDefStepProgram fallback op).run ((domCode, baseCodes), []) consumed = st
    at hctx hlen hframes ⊢
  -- the sizes of the input and of the state
  have hdom : (recordFrameCodeBits d).size domCode =
      2 * (listBitEncoding unitBitEncoding).size domCode.1 + 1 +
        (listBitEncoding (listBitEncoding (finBitEncoding d))).size domCode.2 :=
    prodBitEncoding_size _ _ _
  have hctxS : (frameCtxBits d).size (domCode, baseCodes) =
      2 * (recordFrameCodeBits d).size domCode + 1 + (listBitEncoding (recordFrameCodeBits d)).size baseCodes :=
    prodBitEncoding_size _ _ _
  have hin : (prodBitEncoding (frameCtxBits d) frameDefsBits).size ((domCode, baseCodes), defs) =
      2 * (frameCtxBits d).size (domCode, baseCodes) + 1 + frameDefsBits.size defs :=
    prodBitEncoding_size _ _ _
  have hst : (frameStateBits d).size st =
      2 * (frameCtxBits d).size st.1 + 1 + (listBitEncoding (recordFrameCodeBits d)).size st.2 :=
    prodBitEncoding_size _ _ _
  rw [hctx] at hst
  have hn : n ≤ (listBitEncoding unitBitEncoding).size domCode.1 := by
    rw [← H.domFor.markers]
    exact length_le_listBitEncodingSize unitBitEncoding domCode.1
  have hkS : consumed.length ≤ frameDefsBits.size defs :=
    hk.trans (length_le_listBitEncodingSize frameDefBits defs)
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
  rw [hst, frameDefsCoeff]
  generalize (prodBitEncoding (frameCtxBits d) frameDefsBits).size ((domCode, baseCodes), defs) = s at hin ⊢
  generalize 7 + 2 * (d + 1) * (2 * finBitEncodingUniformBound d + 5) = c at hlist ⊢
  generalize (listBitEncoding (recordFrameCodeBits d)).size st.2 = L at hlist ⊢
  -- the cubic bound
  have hNs : n ≤ s := by omega
  have hKs : consumed.length ≤ s := by omega
  have hL : L ≤ 2 * (s * (c * (s + 1) ^ 2 + 1) + 1) := hlist.trans (by gcongr)
  have hcube : s + 1 ≤ (s + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hprod : s * (c * (s + 1) ^ 2 + 1) ≤ c * (s + 1) ^ 3 + (s + 1) := by
    have e : (s + 1) * (c * (s + 1) ^ 2 + 1) = c * (s + 1) ^ 3 + (s + 1) := by ring
    rw [← e]
    exact Nat.mul_le_mul_right _ (Nat.le_succ s)
  have e2 : (8 + 2 * c) * (s + 1) ^ 3 = 8 * (s + 1) ^ 3 + 2 * (c * (s + 1) ^ 3) := by ring
  rw [e2]
  omega

/-- **The frames of all definitions** (Lemma 12.5): under the hypotheses of a frame program, the fold
prints, for every definition, a frame of its relation. -/
theorem frameDefsProgram_for (malTsev : IsMalTsev op) (H : FrameDefsHyps op dom base domCode baseCodes defs) :
    ((frameDefsProgram fallback op).run ((domCode, baseCodes), defs)).length = defs.length ∧
      ∀ i (h : i < ((frameDefsProgram fallback op).run ((domCode, baseCodes), defs)).length),
        RecordFrameFor (FrameDefRel dom base defs i) ((frameDefsProgram fallback op).run ((domCode, baseCodes), defs))[i] := by
  rw [frameDefsProgram_run fallback op _ defs (stateAfter_frameDefStep_size fallback malTsev H)]
  obtain ⟨-, hlen, hframes⟩ := stateAfter_frameDefStep fallback malTsev H defs.length le_rfl
  rw [List.take_length] at hlen hframes
  exact ⟨hlen, fun i hi => (hframes i hi).1⟩

end Correct

/-! ## Supports as frame programs -/

section Support

variable {Context : Type} (bits : BitEncoding Context) (d : ℕ) (op : Fin d → Fin d → Fin d → Fin d)

/-- **A support in the form of a frame program** (Lemmas 12.9 and 14.36): at every context, a domain,
base relations and definitions given by programs, with frames of the domain and of the base relations; every defined
relation is preserved, and the support is the relation of the last definition. -/
structure SupportFrameProgram (arity : Context → ℕ) (support : (x : Context) → (Fin (arity x) → Fin d) → Prop) where
  dom : (x : Context) → (Fin (arity x) → Fin d) → Prop
  base : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Prop
  frames : Program Context (FrameCtx d) bits (frameCtxBits d)
  defs : Program Context FrameDefs bits frameDefsBits
  hyps : ∀ x, FrameDefsHyps op (dom x) (base x) (frames.run x).1 (frames.run x).2 (defs.run x)
  nonempty : ∀ x, defs.run x ≠ []
  last : ∀ x z, support x z ↔ FrameDefRel (dom x) (base x) (defs.run x) ((defs.run x).length - 1) z

variable {bits d op}

/-- The last frame of a list (a fixed default on the empty list). -/
def lastRecordFrameProgram : Program (List (RecordFrameCode d)) (RecordFrameCode d)
    (listBitEncoding (recordFrameCodeBits d)) (recordFrameCodeBits d) :=
  (selectFramedListGetD (recordFrameCodeBits d) (([], []) : RecordFrameCode d)).comp
    ((constant (listBitEncoding (recordFrameCodeBits d)) natBitEncoding 0).fanout
      (reverseFramedList (recordFrameCodeBits d)))

/-- The last frame program returns the last frame. -/
theorem lastRecordFrameProgram_run (frames : List (RecordFrameCode d)) (h : frames ≠ []) :
    (lastRecordFrameProgram (d := d)).run frames = frames[frames.length - 1]'(by
      have := List.length_pos_of_ne_nil h
      omega) := by
  simp only [lastRecordFrameProgram, Program.comp_run, Program.fanout_run, constant_run, reverseFramedList_run,
    selectFramedListGetD_run]
  have hpos := List.length_pos_of_ne_nil h
  rw [List.getElem?_reverse hpos, Nat.sub_zero, List.getElem?_eq_getElem (by omega), Option.getD_some]

namespace SupportFrameProgram

variable {arity : Context → ℕ} {support : (x : Context) → (Fin (arity x) → Fin d) → Prop}

/-- **The witness program of a support in the form of a frame program**: the last frame printed by the fold. -/
def witnessProgram (P : SupportFrameProgram bits d op arity support) (fallback : Fin d) :
    Program Context (List Unit × List (List (Fin d))) bits (physicalTypeSearchSourceEncoding d) :=
  lastRecordFrameProgram.comp ((frameDefsProgram fallback op).comp (P.frames.fanout P.defs))

/-- **A support in the form of a frame program has a witness** (Section 12): the witness program prints, at every
context, the markers of the arity and rows of that length forming a frame of the support. -/
theorem witnessProgram_for (P : SupportFrameProgram bits d op arity support) (fallback : Fin d)
    (malTsev : IsMalTsev op) (x : Context) :
    ((P.witnessProgram fallback).run x).1.length = arity x ∧
      (∀ row ∈ ((P.witnessProgram fallback).run x).2, row.length = arity x) ∧
        MalTsevFrame (support x) (fun z => List.ofFn z ∈ ((P.witnessProgram fallback).run x).2) := by
  have hrun : (P.witnessProgram fallback).run x = lastRecordFrameProgram.run
      ((frameDefsProgram fallback op).run (((P.frames.run x).1, (P.frames.run x).2), P.defs.run x)) := by
    simp only [witnessProgram, Program.comp_run, Program.fanout_run, Prod.mk.eta]
  obtain ⟨hlen, hfor⟩ := frameDefsProgram_for fallback malTsev (P.hyps x)
  generalize hout : (frameDefsProgram fallback op).run (((P.frames.run x).1, (P.frames.run x).2), P.defs.run x) = out
    at hlen hfor hrun
  have hne : out ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    exact P.nonempty x (List.length_eq_zero_iff.mp hlen.symm)
  have hidx : out.length - 1 < out.length := by
    have := List.length_pos_of_ne_nil hne
    omega
  have hframe := hfor (out.length - 1) hidx
  have same : FrameDefRel (P.dom x) (P.base x) (P.defs.run x) (out.length - 1) = support x := by
    rw [hlen]
    exact funext fun z => propext (P.last x z).symm
  rw [same] at hframe
  have hfr : RecordFrameFor (support x) ((P.witnessProgram fallback).run x) := by
    rw [hrun, lastRecordFrameProgram_run out hne]
    exact hframe
  exact ⟨hfr.markers, hfr.rowLength, hfr.frame⟩

/-- **The witness of a record from a frame program of its support** (Lemma 12.9). -/
theorem isSupportWitness (L : PlanarCounting.Statement.ExactFieldPresentation)
    {record : (x : Context) → (Fin (arity x) → Fin d) → L.K}
    (P : SupportFrameProgram bits d op arity fun x z => record x z ≠ 0) (fallback : Fin d) (malTsev : IsMalTsev op)
    (x : Context) : IsSupportWitness L (record x) ((P.witnessProgram fallback).run x) := by
  obtain ⟨h1, h2, h3⟩ := P.witnessProgram_for fallback malTsev x
  exact ⟨h1, h2, h3⟩

end SupportFrameProgram

end Support

end SymPlGH.Evaluation.Summation
