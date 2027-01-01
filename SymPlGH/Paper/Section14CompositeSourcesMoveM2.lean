module

public import SymPlGH.Paper.Section14CompositeSourcesStages
public import SymPlGH.Paper.Section14RecordProgramOpsM2Cups
public import SymPlGH.Paper.Section14RecordMoveM2Bounds
public import SymPlGH.Paper.Section14RecordMoveM2InvRun

/-!
# The sources at the contraction (Lemma 14.8 on records; Section 14.10, Lemma 14.43, 'A port is bounded')

The contraction (`m2Op`) appends the nodes of a rotation (`rotateNodes`: two sides, the map of the rotation, a fixed
scalar and the rotated node), the cups of the pieces (`cupChain`) and two closings, and extends the program. None of
these nodes is critical, so the contraction checks the sources (`m2_moveSpecSrc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The rotation of the content of a face** appends the nodes of a rotation, none critical. -/
theorem rotFace_new (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fi p k : ℕ) :
    ∃ new, (r.rotFace ops fi p k).exprs = r.exprs ++ new ∧ ∀ e ∈ new, ¬ ENode.Critical e := by
  unfold Record.rotFace
  split
  · exact ⟨[], by simp, fun e he => by simp at he⟩
  · next fm _ =>
      refine ⟨rotateNodes ops r fm p k, ?_, rotateNodes_not_critical ops _ _ _ _⟩
      simp [Record.setForm, Record.setContent, Record.pushExprs_exprs]

/-- **The contraction extends the record and appends no critical node.** -/
theorem m2Op_new (ops : KitFormOps K Kt letters bank Gen) {r r' : Record} {d : ℕ} (hI : RunInv K r)
    (h : m2Op ops r d = some r') :
    r.Extends r' ∧ ∃ new, r'.exprs = r.exprs ++ new ∧ ∀ e ∈ new, ¬ ENode.Critical e := by
  unfold m2Op at h
  dsimp only at h
  rcases hc : m2Core (m2RotStage ops r d) d with _ | r₂
  · rw [hc] at h; exact absurd h (by simp)
  rw [hc, Option.map_some, Option.some.injEq] at h
  subst h
  -- the rotation stage
  have h₁ : (∃ more, (m2RotStage ops r d).program = r.program ++ more) ∧
      ∃ new, (m2RotStage ops r d).exprs = r.exprs ++ new ∧ ∀ e ∈ new, ¬ ENode.Critical e := by
    unfold m2RotStage
    split
    · refine ⟨?_, ?_⟩
      · rw [rotFace_program]
        refine (pushAll_spec hI.backward _ fun x hx => ?_).1
        simp only [List.mem_map, List.mem_reverse] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact m2RotItems_below hI y hy
      · obtain ⟨new, hn, hnc⟩ := rotFace_new ops ({ r with program := (r.m2RotDual d).2 } : Record)
          (r.m2WhiteIdx d) (r.m2RotDual d).1 ((r.m2RotDual d).2.word (r.m2RotDual d).1).length
        exact ⟨new, hn, hnc⟩
    · exact ⟨⟨[], by simp⟩, [], by simp, fun e he => by simp at he⟩
  obtain ⟨⟨m₁, hm₁⟩, l₁, e₁, c₁⟩ := h₁
  -- the core
  obtain ⟨m₂, hm₂⟩ := m2Core_program hc
  have e₂ := m2Core_exprs hc
  -- the closing
  set s := m2RotStage ops r d
  have h₃ : (∃ more, (m2CloseStage (s.m2Dead d) (s.m2CupTop d) (s.m2CloseAt d) (s.m2Wy d).2 r₂).program =
      r₂.program ++ more) ∧ ∃ new, (m2CloseStage (s.m2Dead d) (s.m2CupTop d) (s.m2CloseAt d) (s.m2Wy d).2 r₂).exprs =
        r₂.exprs ++ new ∧ ∀ e ∈ new, ¬ ENode.Critical e := by
    unfold m2CloseStage
    split
    · refine ⟨⟨_, rfl⟩, _, rfl, fun e he => ?_⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> simp [ENode.Critical]
    · exact ⟨⟨[], by simp⟩, [], by simp, fun e he => by simp at he⟩
  obtain ⟨⟨m₃, hm₃⟩, l₃, e₃, c₃⟩ := h₃
  set C₁ := cupChain (s.m2Nf d).2.1.1 (s.m2Pn d) (s.m2CupFace d).2.2 (s.m2Pos d) s.exprs.length
  set C₂ := cupChain (s.m2Nf d).2.1.1 (s.m2Pn d) (s.m2Form d).map (s.m2Pos d) (s.exprs.length + (s.m2Pn d).length)
  have e₂' : r₂.exprs = r.exprs ++ (l₁ ++ (C₁ ++ C₂)) := by
    rw [e₂]; nth_rewrite 1 [e₁]; simp only [List.append_assoc]
  have eL : (m2CloseStage (s.m2Dead d) (s.m2CupTop d) (s.m2CloseAt d) (s.m2Wy d).2 r₂).exprs =
      r.exprs ++ (l₁ ++ (C₁ ++ C₂) ++ l₃) := by
    rw [e₃, e₂']; simp only [List.append_assoc]
  refine ⟨⟨⟨m₁ ++ m₂ ++ m₃, by rw [hm₃, hm₂, hm₁]; simp⟩, ⟨_, eL⟩⟩, _, eL, fun e he => ?_⟩
  simp only [List.mem_append] at he
  rcases he with (he | he | he) | he
  · exact c₁ e he
  · exact cupChain_not_critical _ _ _ _ _ e he
  · exact cupChain_not_critical _ _ _ _ _ e he
  · exact c₃ e he

section Move

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The contraction checks the sources** (Lemma 14.8 on records). -/
theorem m2_moveSpecSrc (ops : KitFormOps K Kt letters bank Gen) :
    MoveSpecSrc D K Kt letters decs PM .contraction (m2Op ops) := by
  intro x r r' d hH _ _ _ hop _
  obtain ⟨hext, new, hn, hc⟩ := m2Op_new ops hH.1 hop
  exact ⟨hext, critical_none hn hc⟩

end Move

end SymPlGH.Paper.Section14Composite
