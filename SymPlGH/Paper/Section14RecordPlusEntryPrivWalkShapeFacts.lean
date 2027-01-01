module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkShapeOut
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkCoreTab

/-!
# The shape of the evaluation expression of a typed record

The evaluation expression of a covered typed record, read on a word program `ws'` agreeing with the program of the
expansion at its nodes, with island cores whose labels have the classes of a closure, local, strip and leaf test and
differ from the transport label (`privEvalShape`):

* the tables of the labels other than the transport label lie inside the island cores;
* the caps outside the cores close words off the rails;
* every node of every composite passing the island test has the condition of the tables of the cores;
* the reader layers have at most `couponArity` letters;
* every table of the transport label has the property `TL` of the transports of bank currents past ports of old names.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} (Ev : EvalData (P := P)) (K : RecordKit)

/-- **The shape of the evaluation expression of a covered typed record**. -/
theorem privEvalShape (r : Record) (hcov : r.Covered Cat K) (ws' : WordProgram)
    (hpre : ∀ q : ℕ × Bool, q.1 < (Cat.plusProgram r.program).length →
      portWordAt ws' q = portWordAt (Cat.plusProgram r.program) q)
    (rail : Letter → Bool) (hrail : ∀ a : Letter, a.1 ∈ Cat.oldNames → rail a = false)
    (hold : Cat.OldWords r.program) (hwo : Cat.WiresOld)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (TL : CExpr P.R.signature → Prop)
    (hTL : ∀ (a : ℕ × Bool) (M : ℕ) (N : Letter), Cat.PortOK r.program a → Cat.bank M →
      TL (.table Cat.transLabel (Cat.transAddr r.program a.1 a.2 (M, false) true, false)
        (Cat.transAddr r.program a.1 a.2 N false, false)))
    (hm : 1 ≤ couponArity P.R.signature)
    (hsel : ∀ t s g k, Cat.fixed t (legWord r.program s) (legWord r.program g) = some k →
      ((Cat.flatW (legWord r.program g)).map P.X.letterOf).length ≤ couponArity P.R.signature)
    (sel starts : ℕ → ℕ → ℕ → Bool) (closeL localL stripL leafL : ℕ → Bool) (Zs : List Word) (trLabel : ℕ)
    (htr : Cat.transLabel = trLabel) (hclTr : closeL trLabel = false)
    (hCl : ∀ s b, closeL (Ev.labCl s b) = true) (hCu : ∀ s, localL (Ev.labCu s) = true)
    (hDp : ∀ s, localL (Ev.labDp s) = true) (hSl : ∀ s, stripL (Ev.labSl s) = true)
    (hDl : ∀ s, leafL (Ev.labDl s) = true) (hClT : ∀ s b, Ev.labCl s b ≠ trLabel) (hCuT : ∀ s, Ev.labCu s ≠ trLabel)
    (hDpT : ∀ s, Ev.labDp s ≠ trLabel) (hSlT : ∀ s, Ev.labSl s ≠ trLabel) (hDlT : ∀ s, Ev.labDl s ≠ trLabel)
    (hZ : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), evalDetached Cat Ev K r.program t w = some sg →
      islandDecWords (islandPortsAt (Ev.leafP r.program) (Cat.colourLetter sg.1 false) (Ev.decZ sg.1)
        (evalBase Cat Ev K r i) sg.2.2 (Cat.emptyAddr r.program, false) (Ev.labCl sg.1 sg.2.1)
        (Ev.labCu sg.1) (Ev.labDp sg.1) (Ev.labSl sg.1) (Ev.labDl sg.1) (Ev.decs sg.1)) ws' Zs
        (sg.2.2.toG (Cat.plusProgram r.program).word (Ev.decL sg.1) (Ev.decZ sg.1)) 0) :
    CExpr.CoreTablesIn (fun l => decide (l ≠ trLabel)) (isIslandC closeL)
        (Record.evalWithG Cat Ev K (Cat.stdLegS r.program sel starts) r).2 ∧
      CExpr.CapsOffRailsC (isIslandC closeL) ws' rail
        (Record.evalWithG Cat Ev K (Cat.stdLegS r.program sel starts) r).2 ∧
      (∀ J, COccurs J (Record.evalWithG Cat Ev K (Cat.stdLegS r.program sel starts) r).2 →
        isIslandC closeL J = true → ∀ g, COccurs g J → CoreTab closeL localL stripL leafL Zs ws' trLabel g) ∧
      (Record.evalWithG Cat Ev K (Cat.stdLegS r.program sel starts) r).2.LayersLE (couponArity P.R.signature) ∧
      (∀ g, COccurs g (Record.evalWithG Cat Ev K (Cat.stdLegS r.program sel starts) r).2 →
        ∀ l a b, g = .table l a b → l = trLabel → TL g) := by
  set Core : CExpr P.R.signature → Prop := fun s =>
    (∀ g', COccurs g' s → CoreTab closeL localL stripL leafL Zs ws' trLabel g') ∧ s.LayersLE (couponArity P.R.signature)
  have hLO := leavesOut_privOut Ev K r hcov ws' hpre rail hrail hold hwo hin TL hTL _ hm hsel sel starts
    (island := isIslandC closeL) (Core := Core) (fun i t w sg core hsg hc => by
      obtain ⟨hi, hct, hlay⟩ := islandCore_facts (hDp sg.1) (fun _ => hSl sg.1) (fun _ => hDl sg.1) (hDpT sg.1)
        (fun _ => hSlT sg.1) (fun _ => hDlT sg.1) (hCl sg.1 sg.2.1) (hCu sg.1) (hClT sg.1 sg.2.1) (hCuT sg.1) hc
        (hZ i t w sg hsg)
      exact ⟨hi, hct, hlay⟩)
  refine ⟨hLO.coreTablesIn _ (fun l a b h => by simp [h.1 l a b rfl |>.1, htr]),
    hLO.capsOffRails ws' rail (fun q h => h.2.1 q rfl),
    hLO.cores _ (fun s h => h.1) (fun l a b h g => by
      show closeL l = false
      rw [(h.1 l a b rfl).1, htr]; exact hclTr) (fun J h => ?_),
    hLO.layersLE _ (fun ls h => h.2.2 ls rfl) (fun s h => h.2), ?_⟩
  · unfold isIslandC at h
    split at h
    · exact ⟨_, _, _, _, rfl⟩
    · cases h
  · refine hLO.nodes _ (fun s h l a b hs _ => (h.1 l a b hs).2) (fun s h g hg l a b hgt hl => ?_)
      (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
    have hct := h.1 g hg
    subst hgt
    exact absurd hl hct.1

end SymPlGH.Paper.Section14Record
