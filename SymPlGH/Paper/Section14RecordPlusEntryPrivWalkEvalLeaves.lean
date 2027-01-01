module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkPlusShape

/-!
# The leaves outside the island cores of the evaluation expression of `D⁺` (Section 14.10)

The evaluation expression of a covered record has its leaves outside the island cores with a property `Lf`
(`leavesOut_evalWithG`) when:

* `Lf` holds at the identities, cups, readers and occurrences, at the caps of the ports of a class `Pok` and of the
  leaves of the letters of the wire types, and at the transports of bank currents past ports of `Pok` (the expansion
  of `D⁺` at its other nodes, `leavesOut_nodePlus`);
* the legs have their leaves outside the cores with `Lf`, and the reader layers of the fixed tensors have `Lf`
  (`leavesOut_evalFixed`);
* the island cores of the detached trees pass the island test and have the property `Core` (`leavesOut_evalIsland`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **The island core of a tree** is the closure at the bank port and the unit of the enlarged COPY before the enlarged
recursion of the tree. -/
theorem islandCore_eq {n : ℕ} {S : CouponSignature n} (I : IslandPorts S) {pN : ℕ × Bool} {g : GTree} {c : CExpr S}
    (h : islandCore I pN g = some c) : ∃ e, islandBody I g 0 = some e ∧
      c = .comp (.table I.labCl pN I.root) (.comp (.table I.labCu I.root I.leg) e) := by
  unfold islandCore at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨e, he, rfl⟩

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {island : CExpr P.R.signature → Bool} {Lf Core : CExpr P.R.signature → Prop}
  (hid : ∀ p, Lf (.identity p))
  (hleg : ∀ i j o a, LeavesOut island Lf Core (leg i j o a))

include hid hleg in
theorem leavesOut_readsAt (ws : WordProgram) (i j : ℕ) :
    ∀ (offset : ℕ) (w : Word), LeavesOut island Lf Core (Cat.readsAt ws (leg i j) offset w)
  | _, [] => hid _
  | offset, _ :: rest => LeavesOut.tensor (hleg i j offset _) (leavesOut_readsAt ws i j (offset + 1) rest)

include hid hleg in
/-- **A fixed tensor read at its outputs has its leaves outside the island cores with `Lf`** when its legs, its
coupon and its reader layer have. -/
theorem leavesOut_evalFixed (ws : WordProgram) (hocc : ∀ k, Lf (.occ k))
    (hsel : ∀ t s g k, Cat.fixed t (legWord ws s) (legWord ws g) = some k →
      Lf (.select ((Cat.flatW (legWord ws g)).map P.X.letterOf))) (i t : ℕ) (s g : List ℕ) (c : CExpr P.R.signature)
    (h : evalFixed Cat leg ws i t s g = some c) : LeavesOut island Lf Core c := by
  unfold evalFixed at h
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  exact LeavesOut.comp (leavesOut_readsAt Cat leg hid hleg ws i 0 0 _)
    (LeavesOut.comp (hocc k) (hsel t s g k hk))

include hid hleg in
/-- **The island core of a detached tree has its leaves outside the island cores with `Lf`** when the island core
of its tree passes the island test with the property `Core` and the legs of the inclusion have their leaves outside
the cores. -/
theorem leavesOut_evalIsland (r : Record) (i : ℕ)
    (hcore : ∀ (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree) (core : CExpr P.R.signature),
      evalDetached Cat Ev K r.program t w = some sg →
      islandCore (islandPortsAt (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1)
        (evalBase Cat Ev K r i) sg.2.2 (Cat.emptyAddr r.program, false) (Ev.labCl sg.1 sg.2.1)
        (Ev.labCu sg.1) (Ev.labDp sg.1) (Ev.labSl sg.1) (Ev.labDl sg.1) (Ev.decs sg.1))
        (Ev.bankP r.program sg.2.1) (sg.2.2.toG (Cat.plusProgram r.program).word (Ev.decL sg.1) (Ev.decZ sg.1)) =
          some core → island core = true ∧ Core core)
    (t : RTree) (w : ℕ) (c : CExpr P.R.signature) (h : evalIsland Cat Ev K leg r i t w = some c) :
    LeavesOut island Lf Core c := by
  unfold evalIsland at h
  obtain ⟨sg, hsg, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨core, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hi, hC⟩ := hcore t w sg core hsg hc
  obtain ⟨e, -, rfl⟩ := islandCore_eq _ hc
  exact LeavesOut.tensor (hid _) (LeavesOut.comp (leavesOut_readsAt Cat leg hid hleg r.program i 0 0 _)
    (LeavesOut.core hi hC))

include hid hleg in
/-- **The evaluation expression of a covered record has its leaves outside the island cores with `Lf`**: the expansion of `D⁺` at the nodes other than the detached trees and the fixed tensors
(`leavesOut_nodePlus`), the fixed tensors read at their outputs (`leavesOut_evalFixed`) and the island cores of the
detached trees (`leavesOut_evalIsland`). -/
theorem leavesOut_evalWithG (r : Record) (hcov : r.Covered Cat K) (Pok : ℕ × Bool → Prop)
    (hcup : ∀ p, Lf (.cup p)) (hread : ∀ a, Lf (.read a)) (hocc : ∀ k, Lf (.occ k))
    (hcapP : ∀ q, Pok q → Lf (.cap q)) (hflip : ∀ q, Pok q → Pok (q.1, !q.2))
    (htrB : ∀ (a : ℕ × Bool) (M : ℕ) (N : Letter), Pok a → Cat.bank M →
      Lf (.table Cat.transLabel (Cat.transAddr r.program a.1 a.2 (M, false) true, false)
        (Cat.transAddr r.program a.1 a.2 N false, false)))
    (hcapW : ∀ (a : Letter) (x : Letter), x ∈ Cat.wl a → Lf (.cap (Cat.leafAddr r.program (x.1, false), false)))
    (hsel : ∀ t s g k, Cat.fixed t (legWord r.program s) (legWord r.program g) = some k →
      Lf (.select ((Cat.flatW (legWord r.program g)).map P.X.letterOf)))
    (hPitem : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, ∀ q ∈ Cat.itemPorts r.program it, Pok q)
    (hPflat : ∀ p b, p < r.program.length → Pok (Cat.flatAddr r.program p, b))
    (hcore : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree) (core : CExpr P.R.signature),
      evalDetached Cat Ev K r.program t w = some sg →
      islandCore (islandPortsAt (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1)
        (evalBase Cat Ev K r i) sg.2.2 (Cat.emptyAddr r.program, false) (Ev.labCl sg.1 sg.2.1)
        (Ev.labCu sg.1) (Ev.labDp sg.1) (Ev.labSl sg.1) (Ev.labDl sg.1) (Ev.decs sg.1))
        (Ev.bankP r.program sg.2.1) (sg.2.2.toG (Cat.plusProgram r.program).word (Ev.decL sg.1) (Ev.decZ sg.1)) =
          some core → island core = true ∧ Core core) :
    LeavesOut island Lf Core (Record.evalWithG Cat Ev K leg r).2 := by
  refine evalWithG_all Cat Ev K leg (LeavesOut island Lf Core) r (hid _) ?_
  intro env i e c he henv hc
  refine evalNode_of Cat Ev K leg (LeavesOut island Lf Core) r (r.exprLegs K) env i e
    (fun t w c h => leavesOut_evalIsland Cat Ev K leg hid hleg r i (hcore i) t w c h)
    (fun t s g c h => leavesOut_evalFixed Cat leg hid hleg r.program hocc hsel i t s g c h)
    (fun c hdet hfx hfm h => PlusCatalogue.leavesOut_nodePlus r.program Pok hid hcup hread hcapP hflip htrB hcapW
      leg K (r.exprLegs K) env henv hPitem hPflat i e (hcov e he) hdet hfx hfm c h) c hc

end SymPlGH.Paper.Section14Record
