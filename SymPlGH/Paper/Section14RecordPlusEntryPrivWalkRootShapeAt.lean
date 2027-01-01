module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkShapeFacts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootOccs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslPForms

/-!
# The shape of the evaluation expression of a typed record at the closures of its detached trees

As `privEvalShape`, with the class of a closure label and its difference from the transport label asked only at the
closures and the decoder words of the island cores of the detached trees of the record, at their indices
(`privEvalShapeAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} (Ev : EvalData (P := P)) (K : RecordKit)


/-- **The leaves outside the island cores of the evaluation expression**, as `leavesOut_privOut`, the island cores
asked only at the detached trees of the record, by their indices. -/
theorem leavesOut_privOutMem (r : Record) (hcov : r.Covered Cat K) (ws' : WordProgram)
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
      r.exprs[i]? = some (.detached t w) → evalDetached Cat Ev K r.program t w = some sg →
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
  refine leavesOut_evalWithGAt _ Ev K _ (fun p => privOutLeaf_of (fun _ _ _ h => by cases h) (fun _ h => by cases h)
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


/-- **The shape of the evaluation expression of a covered typed record**, the closure labels
tested at the detached trees of the record. -/
theorem privEvalShapeAt (r : Record) (hcov : r.Covered Cat K) (ws' : WordProgram)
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
    (hCl : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached Cat Ev K r.program t w = some sg → closeL (Ev.labCl sg.1 sg.2.1) = true)
    (hCu : ∀ s, localL (Ev.labCu s) = true)
    (hDp : ∀ s, localL (Ev.labDp s) = true) (hSl : ∀ s, stripL (Ev.labSl s) = true)
    (hDl : ∀ s, leafL (Ev.labDl s) = true)
    (hClT : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached Cat Ev K r.program t w = some sg → Ev.labCl sg.1 sg.2.1 ≠ trLabel)
    (hCuT : ∀ s, Ev.labCu s ≠ trLabel)
    (hDpT : ∀ s, Ev.labDp s ≠ trLabel) (hSlT : ∀ s, Ev.labSl s ≠ trLabel) (hDlT : ∀ s, Ev.labDl s ≠ trLabel)
    (hZ : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached Cat Ev K r.program t w = some sg →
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
  have hLO := leavesOut_privOutMem Ev K r hcov ws' hpre rail hrail hold hwo hin TL hTL _ hm hsel sel starts
    (island := isIslandC closeL) (Core := Core) (fun i t w sg core hm hsg hc => by
      obtain ⟨hi, hct, hlay⟩ := islandCore_facts (hDp sg.1) (fun _ => hSl sg.1) (fun _ => hDl sg.1) (hDpT sg.1)
        (fun _ => hSlT sg.1) (fun _ => hDlT sg.1) (hCl i t w sg hm hsg) (hCu sg.1) (hClT i t w sg hm hsg) (hCuT sg.1) hc
        (hZ i t w sg hm hsg)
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
