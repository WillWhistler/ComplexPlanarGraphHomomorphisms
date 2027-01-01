module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkEvalLeaves
public import SymPlGH.Paper.Section14RecordPlusClose
public import SymPlGH.Paper.Section14RecordPlusCloseNodes
public import SymPlGH.Paper.Section14RecordPlusCloseNode
public import SymPlGH.Paper.Section14RecordPlusWords

/-!
# The leaves outside the island cores of the evaluation expression of a typed record

On a word program `ws'` agreeing with the program of the expansion of a record at its nodes, the leaves of the
evaluation expression outside its island cores (`privOutLeaf`) are transport tables at the transport label of the
catalogue with a property `TL`, caps closing words off the rails, and reader layers of at most `m` letters, when the
record is covered, its flattened words and wire types have old names that are off the rails, its legs have items in
the program, the transports of bank currents past ports of old names have `TL`, and the reader layers of its fixed
tensors are short (`leavesOut_privOut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **The leaves outside the island cores of the evaluation expression**: a table at the transport label with the
property `TL`, a cap closing a word off the rails on the program `ws'`, a reader layer of at most `m` letters. -/
def privOutLeaf (ws' : WordProgram) (rail : Letter → Bool) (TL : CExpr P.R.signature → Prop) (m : ℕ)
    (s : CExpr P.R.signature) : Prop :=
  (∀ l a b, s = .table l a b → l = Cat.transLabel ∧ TL s) ∧
    (∀ q, s = .cap q → ∀ a ∈ portWordAt ws' q, rail a = false) ∧ (∀ ls, s = .select ls → ls.length ≤ m)

variable {Cat} (Ev : EvalData (P := P)) (K : RecordKit)

theorem privOutLeaf_of {ws' : WordProgram} {rail : Letter → Bool} {TL : CExpr P.R.signature → Prop} {m : ℕ}
    {s : CExpr P.R.signature} (ht : ∀ l a b, s ≠ .table l a b) (hc : ∀ q, s ≠ .cap q) (hs : ∀ ls, s ≠ .select ls) :
    privOutLeaf Cat ws' rail TL m s :=
  ⟨fun l a b h => absurd h (ht l a b), fun q h => absurd h (hc q), fun ls h => absurd h (hs ls)⟩

/-- **The evaluation expression of a typed record has its leaves outside the island cores** with `privOutLeaf`. -/
theorem leavesOut_privOut (r : Record) (hcov : r.Covered Cat K) (ws' : WordProgram)
    (hpre : ∀ q : ℕ × Bool, q.1 < (Cat.plusProgram r.program).length →
      portWordAt ws' q = portWordAt (Cat.plusProgram r.program) q)
    (rail : Letter → Bool) (hrail : ∀ a : Letter, a.1 ∈ Cat.oldNames → rail a = false)
    (hold : Cat.OldWords r.program) (hwo : Cat.WiresOld)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (TL : CExpr P.R.signature → Prop)
    (hTL : ∀ (a : ℕ × Bool) (M : ℕ) (N : Letter), Cat.PortOK r.program a → Cat.bank M →
      TL (.table Cat.transLabel (Cat.transAddr r.program a.1 a.2 (M, false) true, false)
        (Cat.transAddr r.program a.1 a.2 N false, false)))
    (m : ℕ) (hm : 1 ≤ m)
    (hsel : ∀ t s g k, Cat.fixed t (legWord r.program s) (legWord r.program g) = some k →
      ((Cat.flatW (legWord r.program g)).map P.X.letterOf).length ≤ m)
    (sel starts : ℕ → ℕ → ℕ → Bool) {island : CExpr P.R.signature → Bool} {Core : CExpr P.R.signature → Prop}
    (hcore : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree) (core : CExpr P.R.signature),
      evalDetached Cat Ev K r.program t w = some sg →
      islandCore (islandPortsAt (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1)
        (evalBase Cat Ev K r i) sg.2.2 (Cat.emptyAddr r.program, false) (Ev.labCl sg.1 sg.2.1)
        (Ev.labCu sg.1) (Ev.labDp sg.1) (Ev.labSl sg.1) (Ev.labDl sg.1) (Ev.decs sg.1))
        (Ev.bankP r.program sg.2.1) (sg.2.2.toG (Cat.plusProgram r.program).word (Ev.decL sg.1) (Ev.decZ sg.1)) =
          some core → island core = true ∧ Core core) :
    LeavesOut island (privOutLeaf Cat ws' rail TL m) Core
      (Record.evalWithG Cat Ev K (Cat.stdLegS r.program sel starts) r).2 := by
  have hlt : ∀ q, Cat.PortOK r.program q → q.1 < (Cat.plusProgram r.program).length := fun q hq => by
    have := PlusCatalogue.le_length_plusProgram (Cat := Cat) r.program
    have := hq.1
    omega
  have hcapP : ∀ q, Cat.PortOK r.program q → privOutLeaf Cat ws' rail TL m (.cap q) := by
    intro q hq
    refine ⟨(fun _ _ _ h => by cases h), ?_, (fun _ h => by cases h)⟩
    intro q' h a ha
    cases h
    rw [hpre q (hlt q hq)] at ha
    exact hrail a (hq.2 a ha)
  refine leavesOut_evalWithG Cat Ev K _ (fun p => privOutLeaf_of (fun _ _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h)) ?_ r hcov (Cat.PortOK r.program)
    (fun p => privOutLeaf_of (fun _ _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
    (fun a => privOutLeaf_of (fun _ _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
    (fun k => privOutLeaf_of (fun _ _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
    hcapP (fun q hq => PlusCatalogue.portOK_flip hq)
    (fun a M N ha hM => ⟨(fun l a' b' h => by cases h; exact ⟨rfl, hTL a M N ha hM⟩), (fun _ h => by cases h),
      (fun _ h => by cases h)⟩)
    (fun a x hx => by
      have hxl := Cat.wl_listed a x hx
      have hxf : (x.1, false) ∈ Cat.letters := by
        rcases x with ⟨n, o⟩
        cases o
        · exact hxl
        · simpa using Cat.letters_dual _ hxl
      refine hcapP _ ⟨Cat.leafAddr_lt r.program _ hxf, fun y hy => ?_⟩
      simp [portWordAt, Cat.word_leafAddr r.program _ hxf] at hy
      rw [hy]
      exact hwo a x hx)
    (fun t s g k hk => ⟨(fun _ _ _ h => by cases h), (fun _ h => by cases h),
      (fun ls h => by cases h; exact hsel t s g k hk)⟩)
    (fun j l hj it hit q hq => PlusCatalogue.portOK_itemPorts hold hwo [it]
      (fun it' h => by rw [List.mem_singleton.mp h]; exact hin j l hj it hit) q
      (by simpa [PlusCatalogue.ports] using hq))
    (fun p b hp => PlusCatalogue.portOK_flatAddr hold p hp b) hcore
  intro i j o a
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split_ifs
  · exact ⟨(fun _ _ _ h => by cases h), (fun _ h => by cases h), (fun ls h => by cases h; simpa using hm)⟩
  · exact privOutLeaf_of (fun _ _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  · exact privOutLeaf_of (fun _ _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)

end SymPlGH.Paper.Section14Record
