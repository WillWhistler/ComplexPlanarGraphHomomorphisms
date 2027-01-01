module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormRecInv
public import SymPlGH.Paper.Section14RecordWiringSeriesOccs

/-!
# The normal form of the trees sends the occurrences of the old nodes back (Lemma 14.39 (b))

The normal form of the trees (`normRec`) first writes its program (`Record.ExtOK`), then passes to the records with
the crossings and readout leaves of the states, merging crossings and absorbing crossings into readout leaves; each
step renames the letters of the diagram, its old nodes being all nodes below the program of its state other than the
nodes it writes. So every occurrence of a node below the program of the record before the normal form has an
occurrence of the same letter of the node before it, and the shared old leaves stay shared (`normRec_oldOccBack`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

theorem mergeNodes_fst_ge (ws : WordProgram) (p₁ : ℕ) (inv₁ : Bool) (p₂ : ℕ) (inv₂ : Bool) :
    ws.length ≤ (mergeNodes ws p₁ inv₁ p₂ inv₂).1 := by
  unfold mergeNodes; split_ifs <;> simp

section Fold

variable {r R : Record} (E : Record.ExtOK Cat K r R) (hF : Cat.FlatCat) (hRB : Backward R.program)
include E hF hRB

/-- **Along a run of steps of the normal form, the old occurrences go back.** -/
theorem oldOccBack_fold {N : ℕ} (hN : N ≤ r.program.length) :
    ∀ (tr : List TStep) (σ σe : NState) (L : List (List ℕ × List (List RItem) × ℕ)),
    NRun tr σ σe → R.program = σe.ws → Record.StepInv Cat K R σ L → r.program.length ≤ σ.ws.length →
    PiecesOK σ.cits L →
    ∃ σ' : NState, σ'.Eqv σe ∧ Record.StepInv Cat K R σ' (facesAfter (tr.map TStep.step) L) ∧
      Record.OldOccBack Cat K N (R.withState σ L) (R.withState σ' (facesAfter (tr.map TStep.step) L))
  | [], σ, _, L, h, _, hI, _, _ =>
    ⟨σ, h, by rw [List.map_nil, facesAfter_nil]; exact hI,
      by rw [List.map_nil, facesAfter_nil]; exact Record.OldOccBack.refl N _⟩
  | x :: tr, σ, σe, L, ⟨hp, h⟩, hRe, hI, hle, hpc => by
    obtain ⟨m, hm⟩ := NRun.ws_prefix h
    have hpre : ∃ more, R.program = (x.apply σ).ws ++ more := ⟨m, by rw [hRe, hm]⟩
    have hRl : σ.ws.length ≤ R.program.length := len_le_of_pre hI.pre
    rw [List.map_cons, facesAfter_cons]
    cases x with
    | stub => exact hp.elim
    | merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws =>
      have hM := mergeItems_of_step hF hI hp hpre (mergeSegs_of_pieces hp.2.2.2.2.2 hpc)
      obtain ⟨hI', hle'⟩ := stepInv_merge E hF hRB hI hp hpre hle
      obtain ⟨σ', hEq, hI'', hO⟩ := oldOccBack_fold hN tr _ σe _ h hRe hI' hle' (piecesOK_step _ hpc)
      have hws : ws = σ.ws := hp.1
      have hPge := mergeNodes_fst_ge ws p₁ inv₁ p₂ inv₂
      refine ⟨σ', hEq, hI'', Record.OldOccBack.trans ?_ hO⟩
      refine (runIso_merge hM).oldOccBack fun q hq => ⟨?_, ?_, ?_⟩
      · show q < R.program.length; omega
      · subst hws; omega
      · subst hws; omega
    | absorb key kc kr pc inv z d ws =>
      have hA := absorbItems_of_step hF hI hp hpre (absorbSegs_of_pieces hp.2.2.2.2 hpc)
      obtain ⟨hI', hle'⟩ := stepInv_absorb E hF hRB hI hp hpre hle
      obtain ⟨σ', hEq, hI'', hO⟩ := oldOccBack_fold hN tr _ σe _ h hRe hI' hle' (piecesOK_step _ hpc)
      have hws : ws = σ.ws := hp.1
      refine ⟨σ', hEq, hI'', Record.OldOccBack.trans ?_ hO⟩
      refine (runIso_absorb hA).oldOccBack fun q hq => ⟨?_, ?_, ?_, ?_⟩
      · show q < R.program.length; omega
      all_goals subst hws; omega

end Fold

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **The normal form of the trees writes its program after the one before and sends the occurrences of the old
nodes back** (Lemma 14.39 (b)), under the hypotheses of `plusInv_normRec`, below any bound up to the length of the
program. -/
theorem normRec_oldOccBack (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hng : NoGhost st)
    (hs : StageInv K letters r) (hK : K.DetachedLocal) (hfs : r.FormsSound K Kt) (hF : Cat.FlatCat)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hr : PlusInv Cat K r) {N : ℕ} (hN : N ≤ r.program.length) :
    r.program <+: (normRec r).program ∧ Record.OldOccBack Cat K N r (normRec r) := by
  have hready := normReady hd hu hng hs
  have hL := normList_spec Kt r.trees _ hready
  obtain ⟨more, hmore⟩ := hL.ok.grow
  set R : Record := { r with program := (normRun r).2.1.1 } with hRdef
  have hgrow : Record.ProgGrow r R := ⟨⟨more, hmore⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r R := ⟨hCat, hNew, hK, hs.growInv, hr.covered, hgrow⟩
  have hRB : Backward R.program := (normRec_runInv hd hu hng hs hK hfs).backward
  have hrun := (normList_run (sepTrees r.trees) (r.program, r.normKey)
    (by rw [sep_keys]; exact hs.keysNodup)
    (fun κ h => by rw [sep_keys] at h; exact r.lt_normKey_trees h) (sep_stubFree hready.stubFree)).1
  simp only [normListT_sep, normList_sep, flatMap_sep RTree.crossT rfl,
    flatMap_sep RTree.readoutsKND rfl] at hrun
  have hcl : ∀ c ∈ r.trees.flatMap RTree.crossT, c.1 < r.normKey ∧ c.2.1 < r.program.length := by
    intro c hc
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    refine ⟨r.lt_normKey_trees (List.mem_flatMap.mpr ⟨t, ht, RTree.crossT_keys t c hct⟩), ?_⟩
    exact RTree.crossKN_below t (hs.treesBelow t ht) (c.1, c.2.1)
      (by rw [← RTree.crossT_kn]; exact List.mem_map_of_mem hct)
  have hrl : ∀ c ∈ r.trees.flatMap RTree.readoutsKND, c.1 < r.normKey ∧ c.2.1 < r.program.length := by
    intro c hc
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    exact ⟨r.lt_normKey_trees (List.mem_flatMap.mpr ⟨t, ht, RTree.readouts_keys t c hct⟩),
      RTree.readKND_below t (hs.treesBelow t ht) c hct⟩
  set σ₀ : NState := ⟨r.trees.flatMap RTree.crossT, r.trees.flatMap RTree.readoutsKND,
    (sepTrees r.trees).flatMap RTree.citems, r.program, r.normKey⟩ with hσ₀
  have hI₀ : Record.StepInv Cat K R σ₀ r.faces :=
    { pre := ⟨more, hmore⟩
      backward := hRB
      keysNd := (keys_perm_flat r.trees).nodup_iff.mp hs.keysNodup
      crossLt := hcl
      readLt := hrl
      itemsLt := fun f hf its hits it hit =>
        r.lt_normKey_items (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨its, hits, hit⟩⟩)
      absentNew := E.absent_withState hF hRB (fun c h => (hcl c h).2) (fun c h => (hrl c h).2) (le_refl _) }
  have hS₀ : Record.SameItems R (R.withState σ₀ r.faces) := by
    refine ⟨rfl, rfl, rfl, rfl, fun x => ?_, fun x => ?_, fun κ => ?_⟩
    · rw [Record.withState_cross, crossT_kn_flat]; rfl
    · rw [Record.withState_reads]; rfl
    · rw [Record.withState_invs, crossT_ki_flat]; rfl
  obtain ⟨σ', hEq, hI', hO⟩ := oldOccBack_fold E hF hRB hN _ σ₀ _ r.faces hrun rfl hI₀ (le_refl _)
    (piecesOK_init hd hu hng hs)
  have htrees := (normRec_fill r hL.pairs).2.2
  have hS₁ : Record.SameItems
      (R.withState σ' (facesAfter ((normListT r.trees (r.program, r.normKey)).map TStep.step) r.faces))
      (normRec r) := by
    refine ⟨rfl, rfl, ?_, rfl, fun x => ?_, fun x => ?_, fun κ => ?_⟩
    · show r.faces.map _ = facesAfter _ r.faces
      rw [normListT_step]; rfl
    · rw [Record.withState_cross]
      unfold Record.crossingItems
      rw [htrees, ← crossT_kn_flat]
      simp only [List.mem_map]
      exact ⟨fun ⟨c, hc, e⟩ => ⟨c, (hEq.1 c).mpr hc, e⟩, fun ⟨c, hc, e⟩ => ⟨c, (hEq.1 c).mp hc, e⟩⟩
    · rw [Record.withState_reads]
      unfold Record.readoutItems
      rw [htrees]
      exact ⟨fun hx => (hEq.2.1 x).mpr hx, fun hx => (hEq.2.1 x).mp hx⟩
    · rw [Record.withState_invs]
      unfold Record.crossingInvs
      rw [htrees, ← crossT_ki_flat]
      exact lookup_ki_eq hI'.crossNd κ (fun c hc => (hEq.1 c).mpr hc) (fun c hc _ => (hEq.1 c).mp hc)
  refine ⟨?_, (E.oldOccBack hN).trans (((runIso_sameItems hS₀).oldOccBack fun _ _ => trivial).trans
    (hO.trans ((runIso_sameItems hS₁).oldOccBack fun _ _ => trivial)))⟩
  rw [hS₁.program]
  exact E.prefix

end SymPlGH.Paper.Section14Record
