module

public import SymPlGH.Paper.Section14RecordPlusRunsChainWhole
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceStrands

/-!
# The content of the merged face, against the contents of the two faces (Theorem 14.10, `The diagram`)

The merge writes the content of the merged face from the contents of the face beyond the stem (`fB`) and of the
disk (`fD`): rotations, their juxtaposition, the closing of the far side `S` of the crossing of `P` against its near
side `c`, a rotation. `Record.MergeContent` states what the runs of the diagram after the merge need from it: a map
`β` of the letters of the new content `E'` (the content of the face `f'` of `r'`) to letters of the two old contents,
under which

* two letters of `E'` lie on one run of `E'` exactly when their images lie on one run of the old contents joined
  at the closed pairs `cut` (`Record.CutLinked`);
* the target of `E'` reads, letter by letter, the old letters `tgt` (the letters of `U`, `a`, `V` of the readings);
* the markers of `E'` are those of the two old contents, with the same codes;
* an occurrence of a node of the program in `E'` lies on the run of a letter whose image lies on the run of an
  occurrence of the node in the diagram before, and the steps of the chains of the old contents go into chains.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **Two letters of the old contents of the faces `fB` and `fD` on one run**, the runs of each content joined at the
closed pairs `cut`. -/
def Record.CutLinked (r : Record) (fB fD : ℕ) (cut : List (WPos × WPos)) : WPos → WPos → Prop :=
  Relation.EqvGen fun a b =>
    (∃ fx x y φ, (fx = fB ∨ fx = fD) ∧ a = .content fx x ∧ b = .content fx y ∧
      RunJoins (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx)) 0 x y φ) ∨
    (a, b) ∈ cut

/-- **The content of the merged face against the contents of the two faces** (see the head of the file). -/
structure Record.MergeContent (r r' : Record) (fB fD f' : ℕ) (β : ℕ × ℕ → WPos) (cut : List (WPos × WPos))
    (tgt : List WPos) (bOcc : ℕ → OccBlock → WBlock) (fOcc : ℕ → WBlock → OccBlock) : Prop where
  letter : ∀ u, RunLetter (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' (Record.faceContent r' f')) u →
    ∃ fx y, (fx = fB ∨ fx = fD) ∧ β u = .content fx y ∧
      RunLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx)) y
  linked : ∀ u v, RunLetter (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' (Record.faceContent r' f')) u →
    RunLetter (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' (Record.faceContent r' f')) v →
    (RunLinked (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' (Record.faceContent r' f')) u v ↔
      Record.CutLinked Cat K r fB fD cut (β u) (β v))
  cutEnds : ∀ ab ∈ cut, ∃ fx y, (fx = fB ∨ fx = fD) ∧ ab.1 = .content fx y ∧
    (y, false) ∈ runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx)) 0 ∨
    (y, true) ∈ runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx)) 0
  tgt : (tgtL (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' (Record.faceContent r' f')) 0).map β = tgt
  marker : ∀ e ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f')), ∃ fx e₀, (fx = fB ∨ fx = fD) ∧
    e₀ ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r fx)) ∧ β (e.1, 0) = .content fx (e₀.1, 0) ∧
    e.2.1 = e₀.2.1
  marker' : ∀ fx, (fx = fB ∨ fx = fD) → ∀ e₀ ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r fx)),
    ∃ e ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f')), β (e.1, 0) = .content fx (e₀.1, 0)
  occ : ∀ q < r.program.length, ∀ p u,
    OccLetter (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' (Record.faceContent r' f'))
      (Cat.flatAddr r'.program q) p u →
    ∃ u', RunLinked (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' (Record.faceContent r' f')) u u' ∧
      ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y (β u')
  newOcc : ∀ q, r.program.length ≤ q → q < r'.program.length → ∀ p u,
    ¬ OccLetter (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' (Record.faceContent r' f'))
      (Cat.flatAddr r'.program q) p u
  block : ∀ q < r.program.length, ∀ B,
    OccAt (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' (Record.faceContent r' f'))
      (Cat.flatAddr r'.program q) B → Record.WBlockAt Cat K r q (bOcc q B)
  step : ∀ q < r.program.length, ∀ fx, (fx = fB ∨ fx = fD) → ∀ B B',
    OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx))
      (Cat.flatAddr r.program q) B →
    OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx))
      (Cat.flatAddr r.program q) B' →
    ChainStep (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx))
      (Cat.flatAddr r.program q) B B' →
    ChainLinked (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' (Record.faceContent r' f'))
      (Cat.flatAddr r'.program q) (fOcc q (.content fx B)) (fOcc q (.content fx B'))

end SymPlGH.Paper.Section14Record
