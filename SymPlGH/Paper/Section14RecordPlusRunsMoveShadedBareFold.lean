module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBareReading

/-!
# The normal forms with a new content (proof of Lemma 14.23)

The nodes written by the normal forms occur nowhere in a record whose contents are old contents and new contents
whose leaves read only renamed ports of the old program (`Record.absentAbove_of_leaves`): so a face whose content is
written on the program of the move, without the nodes of the normal forms, can be carried through the normal forms.
Along a run of steps with the removals, none read by the readings, the readings keep their letters
(`slotsLength_foldDB`): every merging and every absorption renames the letters of the readings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## Leaves reading renamed ports -/

theorem LeavesIn.congr_ws {ws ws' : WordProgram} {σ : ℕ → ℕ} {c : CExpr P.R.signature} (h : LeavesIn ws σ c) :
    LeavesIn ws' σ c := by
  intro o e he bp hbp
  cases h₂ : e.2 with
  | table l s t =>
    rw [h₂] at hbp
    simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
    rcases hbp with rfl | rfl
    · exact h o e he (0, s) (by rw [h₂]; simp [leafPorts])
    · exact h o e he ((portWordAt ws s).length, t) (by rw [h₂]; simp [leafPorts])
  | identity w => rw [h₂] at hbp; exact h o e he bp (by rw [h₂]; exact hbp)
  | cup w => rw [h₂] at hbp; exact h o e he bp (by rw [h₂]; exact hbp)
  | cap w => rw [h₂] at hbp; exact h o e he bp (by rw [h₂]; exact hbp)
  | occ k => rw [h₂] at hbp; simp [leafPorts] at hbp
  | read a => rw [h₂] at hbp; simp [leafPorts] at hbp
  | select l => rw [h₂] at hbp; simp [leafPorts] at hbp
  | comp f g => rw [h₂] at hbp; simp [leafPorts] at hbp
  | tensor f g => rw [h₂] at hbp; simp [leafPorts] at hbp

theorem leavesIn_renameP {A A' : WordProgram} {σ : ℕ → ℕ} (h : ProgRename A A' σ) (c : CExpr P.R.signature) :
    LeavesIn A' σ (renameP σ c) := by
  intro o e he bp hbp
  rw [leavesFrom_renameP] at he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  have hbp' : bp ∈ leafPorts A' (renameP σ e₀.2) := hbp
  rw [leafPorts_renameP (wordsKept_of_leaf (wordsKept_of_progRename h _) he₀)] at hbp'
  obtain ⟨bp₀, -, rfl⟩ := List.mem_map.mp hbp'
  exact ⟨bp₀.2.1, rfl⟩

/-! ## The nodes of the normal forms occur nowhere -/

/-- **The nodes beyond the program of `r` occur nowhere** in the records with the crossings and readout leaves of the
states, when the contents of the faces read only renamed ports of the program of `r`. -/
theorem Record.absentAbove_of_leaves {r R₁ R : Record} (E : Record.ExtOK Cat K r R₁) (hp : R.program = R₁.program)
    (hF : Cat.FlatCat) (hRB : Backward R.program) (L : List (List ℕ × List (List RItem) × ℕ))
    (hports : ∀ f ∈ L, ∀ e ∈ leavesFrom (Record.nodeTagged Cat K R f.2.2) 0,
      ∀ bp ∈ leafPorts (Cat.plusProgram R.program) e.2, ∃ a, bp.2.1 = extRen Cat r R₁ a) :
    Record.AbsentAbove (Cat := Cat) (K := K) R L r.program.length R.program.length := by
  intro σ hc hr hle q h₁ h₂
  have hren : ProgRename (Cat.plusProgram r.program) (Cat.plusProgram (R.withState σ L).program) (extRen Cat r R₁) := by
    show ProgRename _ (Cat.plusProgram R.program) _
    rw [hp]; exact E.ren
  refine Record.absent_of_outside (Cat := Cat) (K := K) (r := R.withState σ L) (A := Cat.plusProgram r.program)
    (σ := extRen Cat r R₁) hren (fun a => ?_) ?_ ?_ ?_
  · show extRen Cat r R₁ a ≠ Cat.flatAddr R.program q
    rw [hp]; exact E.newAddr (by omega) (by rw [← hp]; exact h₂) a
  · intro f hf e he bp hbp
    have hf' : f < L.length := hf
    have hmem : L.getD f ([], [], 0) ∈ L := by rw [List.getD_eq_getElem _ _ hf']; exact List.getElem_mem hf'
    exact hports _ hmem e he bp hbp
  · intro x hx
    rw [Record.withState_cross] at hx
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hx
    have := hc c hc'
    exact (hF R.program hRB c.2.1 (by omega) q h₂).2.2 (by omega)
  · intro x hx
    rw [Record.withState_reads] at hx
    have := hr x hx
    exact (hF R.program hRB x.2.1 (by omega) q h₂).2.2 (by omega)

/-! ## The letters of the readings along the steps -/

section FoldLen

variable {R : Record} {lo B : ℕ} (hF : Cat.FlatCat)
include hF

/-- **Along a run of steps with the removals, none read by the readings, the readings keep their letters.** -/
theorem slotsLength_foldDB : ∀ (tr : List TStep) (σ σe : NState) (L : List (List ℕ × List (List RItem) × ℕ)),
    NRunD tr σ σe → (∃ more, R.program = σe.ws ++ more) → σe.ws.length ≤ B →
    Record.AbsentAbove (Cat := Cat) (K := K) R L lo B → Record.StepInvB Cat K R σ L B → lo ≤ σ.ws.length →
    PiecesOK σ.cits L → StubsUnread tr σ.b L →
    ∀ f, (Record.readingSlots Cat (R.withState σ (facesAfter (tr.map TStep.step) L)) f).length =
      (Record.readingSlots Cat (R.withState σ L) f).length
  | [], σ, _, L, _, _, _, _, _, _, _, _ => fun f => by rw [List.map_nil, facesAfter_nil]
  | x :: tr, σ, σe, L, ⟨hp, h⟩, hRe, hBe, hab, hI, hle, hpc, hu => by
    obtain ⟨m', hm'⟩ := hRe
    have hpre : ∃ more, R.program = (x.applyD σ).ws ++ more := by
      obtain ⟨m, hm⟩ := NRunD.ws_prefix h
      exact ⟨m ++ m', by rw [hm', hm, List.append_assoc]⟩
    intro f
    rw [List.map_cons, facesAfter_cons]
    cases x with
    | stub key p inv =>
      obtain ⟨-, hk⟩ := hu key p inv List.mem_cons_self
      have hI' := stepInvB_stub hab hI key p inv hle
      have hL := stepFaces_stub_fresh (p := p) (inv := inv) hk
      have hpc' := piecesOK_step (NormStep.stub key p inv) hpc
      have hu' : StubsUnread tr ((TStep.stub key p inv).applyD σ).b
          (stepFaces (TStep.stub key p inv).step L) := by
        rw [hL]; exact fun k p' i hm => hu k p' i (List.mem_cons_of_mem _ hm)
      have ih := slotsLength_foldDB tr _ σe _ h ⟨m', hm'⟩ hBe (hab.ofStep _) hI' hle hpc' hu' f
      have e : (L.map fun f => (f.1, f.2.1.map (TStep.stub key p inv).step.applyItems, f.2.2)) =
          stepFaces (TStep.stub key p inv).step L := rfl
      rw [e, hL]
      rw [hL] at ih
      exact ih
    | merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws =>
      have hp' : (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).Pre σ := hp
      have hpre' : ∃ more, R.program = ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ).ws ++ more := hpre
      have hBd : ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).applyD σ).ws.length ≤ B := by
        obtain ⟨m₀, hm₀⟩ := NRunD.ws_prefix h
        have := congrArg List.length hm₀; rw [List.length_append] at this; omega
      have hM := mergeItems_of_stepB hF hI hp' hpre' hBd (mergeSegs_of_pieces hp'.2.2.2.2.2 hpc)
      obtain ⟨hI', hle'⟩ := stepInvB_merge hab hI hp' hpre' hle
      have hu' : StubsUnread tr ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ).b
          (stepFaces (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).step L) := by
        intro k p' i hmem
        obtain ⟨hkb, hk⟩ := hu k p' i (List.mem_cons_of_mem _ hmem)
        refine ⟨by show k < σ.b + 1; omega, fun g hg its hits it hit => ?_⟩
        obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
        obtain ⟨its₀, hits₀, rfl⟩ := List.mem_map.mp hits
        rcases applyItems_merge_key hit with h' | h'
        · exact hk g₀ hg₀ its₀ hits₀ it h'
        · rw [h', hp'.2.1]; omega
      have ih := slotsLength_foldDB tr _ σe _ h ⟨m', hm'⟩ hBe (hab.ofStep _) hI' hle' (piecesOK_step _ hpc) hu' f
      have e : (L.map fun f => (f.1, f.2.1.map (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).step.applyItems, f.2.2)) =
          stepFaces (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).step L := rfl
      rw [e]
      exact ih.trans ((congrArg List.length (hM.readingSlots f)).trans (List.length_map _))
    | absorb key kc kr pc inv z d ws =>
      have hp' : (TStep.absorb key kc kr pc inv z d ws).Pre σ := hp
      have hpre' : ∃ more, R.program = ((TStep.absorb key kc kr pc inv z d ws).apply σ).ws ++ more := hpre
      have hBd : ((TStep.absorb key kc kr pc inv z d ws).applyD σ).ws.length ≤ B := by
        obtain ⟨m₀, hm₀⟩ := NRunD.ws_prefix h
        have := congrArg List.length hm₀; rw [List.length_append] at this; omega
      have hA := absorbItems_of_stepB hF hI hp' hpre' hBd (absorbSegs_of_pieces hp'.2.2.2.2 hpc)
      obtain ⟨hI', hle'⟩ := stepInvB_absorb hab hI hp' hpre' hle
      have hu' : StubsUnread tr ((TStep.absorb key kc kr pc inv z d ws).apply σ).b
          (stepFaces (TStep.absorb key kc kr pc inv z d ws).step L) := by
        intro k p' i hmem
        obtain ⟨hkb, hk⟩ := hu k p' i (List.mem_cons_of_mem _ hmem)
        refine ⟨by show k < σ.b + 1; omega, fun g hg its hits it hit => ?_⟩
        obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
        obtain ⟨its₀, hits₀, rfl⟩ := List.mem_map.mp hits
        rcases applyItems_absorb_key hit with h' | h'
        · exact hk g₀ hg₀ its₀ hits₀ it h'
        · rw [h', hp'.2.1]; omega
      have ih := slotsLength_foldDB tr _ σe _ h ⟨m', hm'⟩ hBe (hab.ofStep _) hI' hle' (piecesOK_step _ hpc) hu' f
      have e : (L.map fun f => (f.1, f.2.1.map (TStep.absorb key kc kr pc inv z d ws).step.applyItems, f.2.2)) =
          stepFaces (TStep.absorb key kc kr pc inv z d ws).step L := rfl
      rw [e]
      exact ih.trans ((congrArg List.length (hA.readingSlots f)).trans (List.length_map _))

end FoldLen

end SymPlGH.Paper.Section14Record
