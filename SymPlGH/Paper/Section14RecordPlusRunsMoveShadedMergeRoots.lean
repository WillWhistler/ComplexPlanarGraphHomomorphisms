module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeSbRow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexReach

/-!
# The closings reach the nodes of the removed crossings (proof of Lemma 14.23)

Each closing of the merged content uses as a port the node of its removed crossing, or the dual written for it
(`Record.sbCloses_roots`), so the expressions of the move reach the nodes of the removed crossings
(`Record.sbPreMerge_stub_roots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

namespace Record

include Cat K in
/-- **The closings use the nodes of the removed crossings as ports**, or the duals written for them. -/
theorem sbCloses_roots (ws : WordProgram) : ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (pr : Record),
    (∀ h ∈ pr.forms, h.node < pr.exprs.length) → pr.Found 0 → 0 < pr.faces.length →
    (∀ e ∈ l, e.2.1 < pr.program.length) → ∀ R : Record, (Record.sbCloses ws 0 l its pr).Extends R →
    ∀ e ∈ l, ∃ p₀ ∈ R.exprs.flatMap ENode.portRoots, ProgReach R.program p₀ e.2.1
  | [], _, _, _, _, _, _, _, _, e, he => by simp at he
  | (key, p, inv) :: rest, its, pr, hn, hFd, hfi, hl, R, hR, e, he => by
    set pos := sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key))
    have hpl : p < pr.program.length := hl _ List.mem_cons_self
    have h₁ := Record.FaceStepE.sbClose (Cat := Cat) (K := K) hn 0 pos p hpl (!inv)
    have hrw : Record.sbCloses ws 0 ((key, p, inv) :: rest) its pr =
        Record.sbCloses ws 0 rest (its.filter fun it => decide (it.key ≠ key)) (pr.sbClose 0 pos p (!inv)) := rfl
    rw [hrw] at hR
    have hbd : ∀ e ∈ rest, e.2.1 < (pr.sbClose 0 pos p (!inv)).program.length := fun e he' =>
      lt_of_lt_of_le (hl e (List.mem_cons_of_mem _ he')) h₁.ext.programLength_le
    rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨-, hex⟩ := Record.sbClose_node hFd hfi pos p (!inv)
      have hR' : (pr.sbClose 0 pos p (!inv)).Extends R :=
        (Record.FaceStepE.sbCloses (Cat := Cat) (K := K) ws 0 rest _ h₁.nodes hbd).ext.trans_mg hR
      have hexR := hR'.getElem?_mg hex
      refine ⟨if !inv then pr.program.length else p, List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hexR, ?_⟩, ?_⟩
      · simp [ENode.portRoots]
      · cases inv
        · simp only [Bool.not_false, ↓reduceIte]
          obtain ⟨more, hm⟩ := hR'.program
          have hprog : (pr.sbClose 0 pos p (!false)).program = pr.program ++ [.dual p] :=
            sbClose_match_program ({ pr with program := pr.program ++ [.dual p] } : Record) 0 pos _
          refine ProgReach.dual (a := p) ?_ (ProgReach.refl p)
          rw [hm, hprog, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp)]
          simp
        · exact ProgReach.refl p
    · exact sbCloses_roots ws rest _ _ h₁.nodes (Record.found_sbClose hFd hfi pos p (!inv))
        (by rw [h₁.faces]; exact hfi) hbd R hR e he

variable {r : Record} {d : ℕ}

include Cat in
/-- **The expressions reach the nodes of the removed crossings.** -/
theorem sbPreMerge_stub_roots (ops : KitFormOps K Kt letters bank Gen) (hI : RunInv K r) (hfs : r.FormsSound K Kt)
    (hFS : SBFaceShape r d) :
    ∀ e ∈ NormStep.stubs (r.sbParts d).steps, ∃ p₀ ∈ (r.sbPreMerge d ops).exprs.flatMap ENode.portRoots,
      ProgReach (r.sbPreMerge d ops).program p₀ e.2.1 := by
  obtain ⟨hn₄, hF₄₀, hF₄₁, hfl₄, hne₄⟩ := Record.sbPr₄_stage r d ops Cat hI hfs hFS
  set pr₄ := r.sbPr₄ d ops with hpr₄
  set pr₅ := (pr₄.sbJuxt ops 1 0).dropFace 0 with hpr₅
  set pr₆ := Record.rotItems ops 0 (r.sbRotItems d) pr₅ with hpr₆
  have hpipe : r.sbPipe d ops = Record.sbCloses (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps)
      (r.sbReading₀ d) pr₆ := rfl
  have hpipeS : (r.sbPipe d ops).Extends (r.sbPreMerge d ops) :=
    ⟨⟨[], (List.append_nil _).symm⟩, ⟨[], (List.append_nil _).symm⟩⟩
  obtain ⟨-, J₂, J₃, -⟩ := Record.sbJuxt_exp (Cat := Cat) (K := K) ops hn₄ hfl₄ hF₄₁ hF₄₀
  have hn₅ : ∀ h ∈ pr₅.forms, h.node < pr₅.exprs.length := J₃
  have A₆ := Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0 (r.sbRotItems d) hn₅
  obtain ⟨m₄, hm₄⟩ := Record.sbPr₄_grows r d ops
  obtain ⟨m₅, hm₅⟩ := Record.sbJuxt_grows ops pr₄ 1 0
  obtain ⟨m₆, hm₆⟩ := Record.rotItems_grows ops 0 (r.sbRotItems d) pr₅
  have hp₆ : pr₆.program = (r.sb d).program ++ (m₄ ++ m₅ ++ m₆) := by
    rw [hm₆]; show (pr₄.sbJuxt ops 1 0).program ++ m₆ = _; rw [hm₅, hm₄]; simp
  have hstub : ∀ x ∈ NormStep.stubs (r.sbParts d).steps, x.2.1 < pr₆.program.length := fun x hx => by
    have := Record.sb_stub_lt hI d x hx
    rw [hp₆, List.length_append]; omega
  have hF₅ : pr₅.Found 0 := Record.dropFace_found_zero (Record.found_sbJuxt ops hfl₄ hF₄₁ hF₄₀ hne₄.symm)
  have hfl₅ : 0 < pr₅.faces.length := by
    show 0 < ((pr₄.sbJuxt ops 1 0).faces.eraseIdx 0).length
    rw [List.length_eraseIdx]; rw [J₂]; split <;> omega
  have K₆ := Record.FaceKeep.rotItems (Cat := Cat) (K := K) ops 0 (r.sbRotItems d) hn₅ hfl₅
  rw [hpipe] at hpipeS
  exact sbCloses_roots (Cat := Cat) (K := K) (r.sb d).program _ _ pr₆ A₆.nodes (K₆.found hF₅)
    (by rw [A₆.faces]; exact hfl₅) hstub _ hpipeS

end Record

end SymPlGH.Paper.Section14Record
