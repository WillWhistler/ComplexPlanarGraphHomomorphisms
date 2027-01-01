module

public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverNormStub
public import SymPlGH.Paper.Section14RecordPlusRunsLinks

/-!
# The steps of the normal forms on the runs (Lemma 14.40)

Along a run of steps of the normal forms without removals, each merging of two crossings and each absorption of a
crossing into a readout leaf takes the record with the crossings and readout leaves of the state to that of the next
state (`mergeItems_of_stepB`, `absorbItems_of_stepB`); both keep the runs of the diagram. So the steps are a row of
operations that keep the runs of the diagram (`runs_foldB`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

section FoldB

variable {R : Record} {lo B : ℕ} (hF : Cat.FlatCat)
include hF

/-- **Along a run of steps without removals, the records with the crossings and readout leaves of the states are a
row of operations that keep the runs of the diagram**, the nodes from those of the states up to `B` occurring
nowhere. -/
theorem runs_foldB : ∀ (tr : List TStep) (σ σe : NState) (L : List (List ℕ × List (List RItem) × ℕ)),
    NRun tr σ σe → (∃ more, R.program = σe.ws ++ more) → σe.ws.length ≤ B →
    Record.AbsentAbove (Cat := Cat) (K := K) R L lo B → Record.StepInvB Cat K R σ L B → lo ≤ σ.ws.length →
    PiecesOK σ.cits L →
    ∃ (rs : List Record) (σ' : NState), σ'.Eqv σe ∧
      Record.StepInvB Cat K R σ' (facesAfter (tr.map TStep.step) L) B ∧
      List.IsChain (Record.RunLink Cat K) (R.withState σ L :: rs) ∧
      rs.getLastD (R.withState σ L) = R.withState σ' (facesAfter (tr.map TStep.step) L)
  | [], σ, _, L, h, _, _, _, hI, _, _ =>
    ⟨[], σ, h, by rw [List.map_nil, facesAfter_nil]; exact hI, .singleton _,
      by rw [List.map_nil, facesAfter_nil]; rfl⟩
  | x :: tr, σ, σe, L, ⟨hp, h⟩, hRe, hBe, hab, hI, hle, hpc => by
    obtain ⟨m, hm⟩ := NRun.ws_prefix h
    obtain ⟨m', hm'⟩ := hRe
    have hpre : ∃ more, R.program = (x.apply σ).ws ++ more := ⟨m ++ m', by rw [hm', hm, List.append_assoc]⟩
    have hBd : (x.apply σ).ws.length ≤ B := by
      have := congrArg List.length hm; rw [List.length_append] at this; omega
    rw [List.map_cons, facesAfter_cons]
    cases x with
    | stub => exact hp.elim
    | merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws =>
      have hM := mergeItems_of_stepB hF hI hp hpre hBd (mergeSegs_of_pieces hp.2.2.2.2.2 hpc)
      obtain ⟨hI', hle'⟩ := stepInvB_merge hab hI hp hpre hle
      obtain ⟨rs, σ', he, hI'', hch, hl⟩ := runs_foldB tr _ σe _ h ⟨m', hm'⟩ hBe (hab.ofStep _) hI' hle'
        (piecesOK_step _ hpc)
      refine ⟨_ :: rs, σ', he, hI'', .cons_cons (Record.RunLink.merge hM) hch, ?_⟩
      rw [List.getLastD_cons]; exact hl
    | absorb key kc kr pc inv z d ws =>
      have hA := absorbItems_of_stepB hF hI hp hpre hBd (absorbSegs_of_pieces hp.2.2.2.2 hpc)
      obtain ⟨hI', hle'⟩ := stepInvB_absorb hab hI hp hpre hle
      obtain ⟨rs, σ', he, hI'', hch, hl⟩ := runs_foldB tr _ σe _ h ⟨m', hm'⟩ hBe (hab.ofStep _) hI' hle'
        (piecesOK_step _ hpc)
      refine ⟨_ :: rs, σ', he, hI'', .cons_cons (Record.RunLink.absorb hA) hch, ?_⟩
      rw [List.getLastD_cons]; exact hl

end FoldB

end SymPlGH.Paper.Section14Record
