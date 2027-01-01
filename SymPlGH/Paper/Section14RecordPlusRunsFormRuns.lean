module

public import SymPlGH.Paper.Section14RecordPlusRunsSeries

/-!
# The runs of the stored forms (Lemma 14.39, `A rotation, and the stored forms`)

The map of the stored base-vector form of a content joins its legs as the content joins them, each run being
subdivided by the colour wires of the maps it passes, and its displacement wires are additions. On the expansions:
let `Em` be the expansion with markers of the map of the form and `Ec` that of its node. Then (`Record.FormRunsE`):

* the **displacement letters** `NewM` of `Em` are closed along its runs, contain its source and none of its target,
  and every run of them has exactly two ends among the markers and the source letters of `Em`, and exactly one start
  letter (a marker of a leaving auxiliary leg, or a source letter read forwards on whose run no marker starts,
  `SrcStart`: the source letter stands for the leg of the base vector, entered when the marker leaves), the ends counted as end points
  (`RunEndPt`: a marker, or a place of the source, so that a leg of a local tensor at the source is two ends); the
  displacement letters `NewC`
  of `Ec` are closed along its runs and contain none of its target;
* on the other letters, `back` takes the letters of `Em` to letters of `Ec` and `fwd` back: every join of either goes
  into a run of the other, every letter of `Em` lies on the run of the image of its image, the two maps are inverse
  bijections between the markers, and two corresponding markers carry the same leaf letter, the same start and the
  same auxiliary flag; the targets correspond letter by letter;
* every occurrence of a letter of a leaf of the program in `Em` is no displacement letter and lies, through `back`,
  on the run of an occurrence of the same letter in `Ec`; the occurrences of a node and the steps of their chains
  go into chains, as for a subdivision;
* the markers of `Em` carry distinct codes, none of them the code of a marker of another content;
* every occurrence of a node in `Ec` whose letters stand at places of its target has an occurrence in `Em` whose
  letters stand at the same places of the target of `Em`, chained to its image (so a part placed after both, a bend or a cup,
  joins the two in the same way).

`Record.FormRuns Cat K r fm` asks for such maps; the invariant of the expansion asks for it at the form of every
content (`Record.FormsRun`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- The letters on one run of an expression. -/
abbrev ExprLinked (W : WordProgram) (c : CExpr P.R.signature) : ℕ × ℕ → ℕ × ℕ → Prop := RunLinked W c

/-- The end letter of a marker of an expression. -/
def ExprEnd (c : CExpr P.R.signature) (x : ℕ × ℕ) : Prop := ∃ e ∈ markers c, x = (e.1, 0)

/-- A letter of the source of an expression. -/
def ExprSrc (W : WordProgram) (c : CExpr P.R.signature) (x : ℕ × ℕ) : Prop := ∃ b, (x, b) ∈ runSrc W c 0

/-- **An end point of a run of an expression**: the marker at a leaf, or a place of its source. A source letter that
is also the letter of a marker (a leg of a local tensor at the source) is two end points. -/
inductive RunEndPt where
  | marker (o : ℕ)
  | src (k : ℕ)
  deriving DecidableEq

/-- An end point that the expression has: a marker at that leaf, or a place of its source. -/
def RunEndPt.Valid {n : ℕ} {S : CouponSignature n} (W : WordProgram) (c : CExpr S) : RunEndPt → Prop
  | .marker o => ∃ e ∈ markers c, e.1 = o
  | .src k => k < (runSrc W c 0).length

/-- The letter of an end point: the letter of the marker, or the letter at that place of the source. -/
def RunEndPt.letter {n : ℕ} {S : CouponSignature n} (W : WordProgram) (c : CExpr S) : RunEndPt → ℕ × ℕ
  | .marker o => (o, 0)
  | .src k => ((runSrc W c 0).getD k ((0, 0), false)).1

/-- **A start at a place of the source**: a letter of the source read forwards, on whose run no marker starts. -/
def SrcStart {n : ℕ} {S : CouponSignature n} (W : WordProgram) (c : CExpr S) (st : ℕ → Bool) (a : ℕ × ℕ) : Prop :=
  (a, false) ∈ runSrc W c 0 ∧ ∀ e ∈ markers c, st e.2.1 = true → ¬ RunLinked W c a (e.1, 0)

/-- **One start among the markers and the source letters read forwards gives one start** when a source letter on
the run of a starting marker no longer counts: the two would be one letter. -/
theorem existsUnique_srcStart_of {n : ℕ} {S : CouponSignature n} {W : WordProgram} {c : CExpr S} {st : ℕ → Bool}
    {x : ℕ × ℕ}
    (h : ∃! a, ((∃ e ∈ markers c, a = (e.1, 0) ∧ st e.2.1 = true) ∨ (a, false) ∈ runSrc W c 0) ∧ RunLinked W c x a) :
    ∃! a, ((∃ e ∈ markers c, a = (e.1, 0) ∧ st e.2.1 = true) ∨ SrcStart W c st a) ∧ RunLinked W c x a := by
  obtain ⟨a, ⟨ha, hl⟩, hu⟩ := h
  refine ⟨a, ⟨?_, hl⟩, fun a' ⟨ha', hl'⟩ => hu a' ⟨ha'.imp id (fun h => h.1), hl'⟩⟩
  by_cases hm : ∃ e ∈ markers c, a = (e.1, 0) ∧ st e.2.1 = true
  · exact .inl hm
  · rcases ha with h | h
    · exact absurd h hm
    · refine .inr ⟨h, fun e he hs hle => hm ⟨e, he, ?_, hs⟩⟩
      exact (hu (e.1, 0) ⟨.inl ⟨e, he, rfl, hs⟩, Relation.EqvGen.trans _ _ _ hl hle⟩).symm

/-- **The runs of the map of the stored form `fm` against those of its node**, with the maps of the letters `back`,
`fwd`, of the occurrences `bBack`, `bFwd`, and the displacement letters `NewM` of the map and `NewC` of the node
(see the head of the file). -/
structure Record.FormRunsE (r : Record) (fm : BVForm) (back fwd : ℕ × ℕ → ℕ × ℕ)
    (bBack bFwd : ℕ → OccBlock → OccBlock) (NewM NewC : ℕ × ℕ → Prop) : Prop where
  newClosedM : ∀ x y, ExprLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x y → NewM x → NewM y
  newClosedC : ∀ x y, ExprLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) x y →
    NewC x → NewC y
  newSrc : ∀ x, ExprSrc (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x → NewM x
  newTgtM : ∀ vb ∈ runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) 0, ¬ NewM vb.1
  newTgtC : ∀ vb ∈ runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) 0, ¬ NewC vb.1
  newRuns : ∀ x, RunLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x → NewM x →
    ∃ a b : RunEndPt, a ≠ b ∧
      a.Valid (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) ∧
      b.Valid (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) ∧
      ExprLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x
        (a.letter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map)) ∧
      ExprLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x
        (b.letter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map)) ∧
      ∀ c : RunEndPt, c.Valid (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) →
        ExprLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x
          (c.letter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map)) → c = a ∨ c = b
  newStart : ∀ x, RunLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x → NewM x →
    ∃! a, ((∃ e ∈ markers (Record.nodeTagged Cat K r fm.map), a = (e.1, 0) ∧
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true) ∨
      SrcStart (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map)
        (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) a) ∧
      ExprLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x a
  letter : ∀ x, RunLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x → ¬ NewM x →
    RunLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) (back x) ∧ ¬ NewC (back x)
  join : ∀ a b φ, RunJoins (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) 0 a b φ → ¬ NewC a →
    ExprLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (fwd a) (fwd b)
  join' : ∀ a b φ, RunJoins (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) 0 a b φ → ¬ NewM a →
    ExprLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) (back a) (back b)
  bf : ∀ x, RunLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x → ¬ NewM x →
    ExprLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) x (fwd (back x))
  tgt : (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) 0).map (fun vb => back vb.1) =
    (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) 0).map Prod.fst
  tgtFwd : ∀ vb ∈ runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) 0, fwd (back vb.1) = vb.1
  marker : ∀ e ∈ markers (Record.nodeTagged Cat K r fm.map), ¬ NewM (e.1, 0) →
    ∃ e₀ ∈ markers (Record.nodeTagged Cat K r fm.node), back (e.1, 0) = (e₀.1, 0) ∧ fwd (e₀.1, 0) = (e.1, 0) ∧
      Record.markerLeaf Cat r e₀ = Record.markerLeaf Cat r e ∧
      Record.runStarts Cat K r (legOfCode e₀.2.1).1 (legOfCode e₀.2.1).2.1 (legOfCode e₀.2.1).2.2 =
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 ∧
      Record.markerAux Cat K r e₀ = Record.markerAux Cat K r e
  marker' : ∀ e₀ ∈ markers (Record.nodeTagged Cat K r fm.node), ¬ NewC (e₀.1, 0) →
    ∃ e ∈ markers (Record.nodeTagged Cat K r fm.map), ¬ NewM (e.1, 0) ∧ back (e.1, 0) = (e₀.1, 0) ∧
      fwd (e₀.1, 0) = (e.1, 0)
  occ : ∀ q p x, IsProgLeaf r.program q → ¬ Record.SharedLeaf K r q →
    OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (Cat.flatAddr r.program q) p x →
    ¬ NewM x ∧ ∃ y, OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node)
      (Cat.flatAddr r.program q) p y ∧ ExprLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) y (back x)
  sharedNoOcc : ∀ q p x, Record.SharedLeaf K r q →
    ¬ OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (Cat.flatAddr r.program q) p x
  block : ∀ q, q < r.program.length → ¬ Record.SharedLeaf K r q → ∀ B,
    OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (Cat.flatAddr r.program q) B →
    OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) (Cat.flatAddr r.program q) (bBack q B)
  step : ∀ q, q < r.program.length → ¬ Record.SharedLeaf K r q → ∀ B B',
    OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) (Cat.flatAddr r.program q) B →
    OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) (Cat.flatAddr r.program q) B' →
    ChainStep (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) (Cat.flatAddr r.program q) B B' →
    ChainLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (Cat.flatAddr r.program q)
      (bFwd q B) (bFwd q B')
  backFwd : ∀ q, q < r.program.length → ¬ Record.SharedLeaf K r q → ∀ B,
    OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (Cat.flatAddr r.program q) B →
    ChainLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (Cat.flatAddr r.program q) B
      (bFwd q (bBack q B))
  codes : ∀ e ∈ markers (Record.nodeTagged Cat K r fm.map), ∀ e' ∈ markers (Record.nodeTagged Cat K r fm.map),
    e.2.1 = e'.2.1 → e = e'
  codesOther : ∀ e ∈ markers (Record.nodeTagged Cat K r fm.map), ∀ f < r.faces.length,
    Record.faceContent r f ≠ fm.node →
    ∀ e' ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)), e.2.1 ≠ e'.2.1
  tgtBlock : ∀ q, q < r.program.length → ¬ Record.SharedLeaf K r q → ∀ B (ks : ℕ → ℕ),
    OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) (Cat.flatAddr r.program q) B →
    (∀ p < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length, ∃ a,
      (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.node) 0)[ks p]? =
        some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p, a)) →
    ∃ D, OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (Cat.flatAddr r.program q) D ∧
      (∀ p < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length, ∃ a,
        (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) 0)[ks p]? =
          some (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) D p, a)) ∧
      ChainLinked (Cat.plusProgram r.program) (Record.nodeTagged Cat K r fm.map) (Cat.flatAddr r.program q)
        (bFwd q B) D

/-- **The runs of the map of a stored form** follow those of its node. -/
def Record.FormRuns (r : Record) (fm : BVForm) : Prop :=
  ∃ back fwd bBack bFwd NewM NewC, Record.FormRunsE Cat K r fm back fwd bBack bFwd NewM NewC

/-- **The runs of the stored forms of the contents** (the clause `forms` of the invariant of the expansion). -/
def Record.FormsRun (r : Record) : Prop :=
  ∀ fm ∈ r.forms, ∀ f < r.faces.length, Record.faceContent r f = fm.node → Record.FormRuns Cat K r fm

/-! ## Records with the same program, expressions, contents and forms -/

section Same

variable {Cat K}

/-- **The runs of the stored forms depend only on the program, the expressions, the contents and the forms**, and on
the shared leaves. -/
theorem formsRun_of_eq {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs)
    (hfl : r'.faces.length = r.faces.length) (hc : ∀ f, Record.faceContent r' f = Record.faceContent r f)
    (hfm : r'.forms = r.forms) (hsh : ∀ q, Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q)
    (h : Record.FormsRun Cat K r) : Record.FormsRun Cat K r' := by
  have e1 : Record.nodeTagged Cat K r' = Record.nodeTagged Cat K r := by
    funext i; unfold Record.nodeTagged Record.exprLegs; rw [hp, he]
  have e2 : Record.legWords Cat K r' = Record.legWords Cat K r := by
    funext i j; unfold Record.legWords; rw [hp, he]
  have e3 : Record.markerLeaf Cat r' = Record.markerLeaf Cat r := by
    funext e; unfold Record.markerLeaf Record.legLeaf; rw [hp, he]
  have e4 : Record.runStarts Cat K r' = Record.runStarts Cat K r := by
    funext i j o; unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter; rw [e2]
  have e5 : Record.markerAux Cat K r' = Record.markerAux Cat K r := by
    funext e; unfold Record.markerAux Record.legAux Record.legLetter; rw [e2]
  have e6 : Record.SharedLeaf K r' = Record.SharedLeaf K r := funext fun q => propext (hsh q)
  have e7 : Record.faceContent r' = Record.faceContent r := funext hc
  intro fm hfm' f hf hcf
  rw [hfm] at hfm'
  rw [hfl] at hf
  rw [e7] at hcf
  obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, H⟩ := h fm hfm' f hf hcf
  refine ⟨back, fwd, bBack, bFwd, NewM, NewC, ?_⟩
  cases H
  constructor <;> simp only [e1, e3, e4, e5, e6, e7, hp, hfl] <;> assumption

end Same

end SymPlGH.Paper.Section14Record
