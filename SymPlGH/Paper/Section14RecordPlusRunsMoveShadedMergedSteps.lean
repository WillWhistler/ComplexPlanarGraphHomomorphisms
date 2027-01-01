module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergedCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverFaces

/-!
# The merged face after the shaded bigon when both contents are stepped (Lemma 14.23)

After a step of a content the target reads the letters of its ports (`tgtLen_of_sbStep`). So when each of the two
old contents is taken by at least one step (a rotation or a cup), the juxtaposition carries the occurrences of its
ports at its target (`PortBlocks.tensor`), and the merged face is covered even without a last step
(`Record.sbF_mergedCover'`): the merged face is covered unless no last step is made and one of the two old contents
is taken by no step.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {ws : WordProgram}

/-- The target of a placed cup reads the runs of its identities and of its cup. -/
theorem tgtL_cupStep_runs (x : CExpr P.R.signature) (A B : List (ℕ × Bool)) (y : ℕ × Bool) :
    tgtL (Cat.plusProgram ws) (.comp x (Cat.cupStepM ws A y B)) 0 =
      Cat.runsLetters ws (idRuns A (leafCount x) ++
        [(leafCount x + leafCount (Cat.idPorts ws A), y, false),
          (leafCount x + leafCount (Cat.idPorts ws A), dualP y, true)] ++
        idRuns B (leafCount x + leafCount (Cat.idPorts ws A) + 1)) := by
  rw [tgtL_comp, Nat.zero_add]
  show (runTgt (Cat.plusProgram ws) (Cat.cupStepM ws A y B) (leafCount x)).map Prod.fst = _
  rw [PlusCatalogue.runTgt_cupStepM, List.map_append, List.map_append, runsLetters_append, runsLetters_append]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (tgtL_idPorts_runs Cat ws A _) ?_)
    (tgtL_idPorts_runs Cat ws B _)
  simp only [List.map_append, List.map_reverse, lettersAt_fst_lts, PlusCatalogue.runsLetters, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, PlusCatalogue.runLetters, Bool.false_eq_true, ↓reduceIte, plen_dualP]
  rfl

/-- **After a step of a content the target reads the letters of its ports.** -/
theorem tgtLen_of_sbStep {a b : CExpr P.R.signature × List Item} (h : SbStep Cat ws a b) :
    (tgtL (Cat.plusProgram ws) b.1 0).length = Cat.pLen ws (Cat.ports ws b.2) := by
  cases h with
  | @rot x t cY cC k h =>
    show (tgtL (Cat.plusProgram ws) (Cat.rotE ws x (Cat.ports ws cY) (Cat.ports ws cC)) 0).length = _
    rw [length_tgtL_rotE, show Cat.ports ws (cC ++ cY) = Cat.ports ws cC ++ Cat.ports ws cY by
      simp [PlusCatalogue.ports], pLen_append]
  | @cup x t c₁ c₂ p n h =>
    show (tgtL (Cat.plusProgram ws) (.comp x (Cat.cupStepM ws (Cat.ports ws c₁) (Cat.flatAddr ws p, false)
      (Cat.ports ws c₂))) 0).length = _
    rw [tgtL_cupStep_runs, length_runsLetters]
    congr 1
    simp [List.map_append, idRuns_ports, PlusCatalogue.ports, PlusCatalogue.itemPorts, dualP]
  | @close x t c₁ c₂ d₁ d₂ pos p hp h₁ h₂ hw =>
    show (tgtL (Cat.plusProgram ws) (.comp x (Cat.capStepM ws (Cat.ports ws c₁) (Cat.flatAddr ws p, true)
      (Cat.ports ws d₂))) 0).length = _
    rw [length_tgtL_close, show Cat.ports ws (c₁ ++ d₂) = Cat.ports ws c₁ ++ Cat.ports ws d₂ by
      simp [PlusCatalogue.ports], pLen_append]

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The merged face after the shaded bigon is covered, or one old content is taken by no step and no last step is
made.** -/
theorem Record.sbF_mergedCover' (hCat : Cat.FlatRename) (hK : K.DetachedLocal) {r : Record} {d : ℕ}
    (hI : RunInv K r) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) (hcov : r.Covered Cat K) (hl : Cat.WordsListed r.program)
    (hold : Cat.OldWords r.program) (hS' : StageInv K letters (r.sbF d ops))
    (hl' : Cat.WordsListed (r.sbF d ops).program) (hold' : Cat.OldWords (r.sbF d ops).program)
    (hcov' : (r.sbF d ops).Covered Cat K) :
    FaceCoverAt (Cat := Cat) (K := K) (r.sbF d ops) (r.sbMi d) ∨
    ∃ (x₁ x₂ y₁ y₂ : CExpr P.R.signature) (t₁ t₂ u₁ u₂ : List Item),
      Record.ExpAt Cat K (r.sbF d ops) (r.sbF₁ d).2.2 x₁ t₁ ∧ Record.ExpAt Cat K (r.sbF d ops) (r.sbF₂ d).2.2 x₂ t₂ ∧
      SbSteps Cat (r.sbF d ops).program (x₁, t₁) (y₁, u₁) ∧ SbSteps Cat (r.sbF d ops).program (x₂, t₂) (y₂, u₂) ∧
      Record.ExpAt Cat K (r.sbF d ops) ((r.sbPipe d ops).contentOf 0) (.tensor y₂ y₁) (u₂ ++ u₁) ∧
      ((y₁, u₁) = (x₁, t₁) ∨ (y₂, u₂) = (x₂, t₂)) := by
  rcases Record.sbF_mergedCover ops hCat hK hI hon hfs hFS hcov hl hold hS' hl' hold' hcov' with hc | hdeg
  · exact .inl hc
  obtain ⟨x₁, x₂, y₁, y₂, t₁, t₂, u₁, u₂, X₁, X₂, s₁, s₂, hz⟩ := hdeg
  rcases Relation.ReflTransGen.cases_tail s₁ with e₁ | ⟨b₁, -, hb₁⟩
  · exact .inr ⟨x₁, x₂, y₁, y₂, t₁, t₂, u₁, u₂, X₁, X₂, s₁, s₂, hz, .inl e₁⟩
  rcases Relation.ReflTransGen.cases_tail s₂ with e₂ | ⟨b₂, -, hb₂⟩
  · exact .inr ⟨x₁, x₂, y₁, y₂, t₁, t₂, u₁, u₂, X₁, X₂, s₁, s₂, hz, .inr e₂⟩
  left
  intro t ht
  rw [Record.sbF_faceContent_mi] at ht ⊢
  rw [hz.2] at ht
  cases ht
  have htag : Record.nodeTagged Cat K (r.sbF d ops) ((r.sbPipe d ops).contentOf 0) = .tensor y₂ y₁ := by
    have e : Record.plusAt Cat (Cat.legTag (r.sbF d ops).program) K (r.sbF d ops) ((r.sbPipe d ops).contentOf 0) =
      some (.tensor y₂ y₁) := hz.1
    unfold Record.plusAt at e
    unfold Record.nodeTagged; rw [e]; rfl
  have hports : Cat.ports (r.sbF d ops).program (u₂ ++ u₁) =
      Cat.ports (r.sbF d ops).program u₂ ++ Cat.ports (r.sbF d ops).program u₁ := by simp [PlusCatalogue.ports]
  have h' := Record.faceCoverAt_of_portBlocks hS' hl' hold' hcov' (r.sbMi_lt ops d)
    (by rw [Record.sbF_faceContent_mi]; exact hz.2)
    (fun q _ => by
      rw [Record.sbF_faceContent_mi, htag, hports]
      exact PortBlocks.tensor (tgtLen_of_sbStep hb₂) (portBlocks_of_sbStep hb₂ _) (portBlocks_of_sbStep hb₁ _))
  rw [Record.sbF_faceContent_mi] at h'
  exact h'

end SymPlGH.Paper.Section14Record
