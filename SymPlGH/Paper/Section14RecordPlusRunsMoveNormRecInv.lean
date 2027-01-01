module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormBridge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormGroups

/-!
# The normal form of the trees keeps the invariant of the expansion (Lemma 14.40)

`plusInv_normRec`: the normal form of the trees of a record that describes an unmarked state with the invariant and
without ghosts keeps the invariant of the expansion. The record with the program after all steps keeps it
(`plusInv_extend`), and so does the record with the crossings and readout leaves of its trees (`plusInv_sameItems`).
Along the steps of the normal form the records with the crossings and readout leaves of the states keep it: each
step is a merging or an absorption on them (`mergeItems_of_step`, `absorbItems_of_step`), its sides in groups in every
entry since every entry is a concatenation of runs of the contour (`PiecesOK`), and the nodes it writes occur nowhere
(`Record.ExtOK.absent_withState`). The record after the last step has the crossings and readout leaves, the readings
and the program of the normal form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-! ## The new nodes occur nowhere -/

section Absent

variable {r R : Record} (E : Record.ExtOK Cat K r R)
include E

/-- **The nodes written after the program of a state occur nowhere** in the record with its crossings and readout
leaves, over the program grown from that of `r`. -/
theorem Record.ExtOK.absent_withState (hF : Cat.FlatCat) (hRB : Backward R.program) {σ : NState}
    {L : List (List ℕ × List (List RItem) × ℕ)} (hc : ∀ c ∈ σ.cross, c.2.1 < σ.ws.length)
    (hr : ∀ c ∈ σ.reads, c.2.1 < σ.ws.length) (hle : r.program.length ≤ σ.ws.length) :
    ∀ q, σ.ws.length ≤ q → q < R.program.length →
      (∀ p x, ¬ Record.WOcc Cat K (R.withState σ L) q p x) ∧ ∀ B, ¬ Record.WBlockAt Cat K (R.withState σ L) q B := by
  intro q h₁ h₂
  refine Record.absent_of_outside (Cat := Cat) (K := K) (r := R.withState σ L) (A := Cat.plusProgram r.program)
    (σ := extRen Cat r R) E.ren (fun a => E.newAddr (by omega) h₂ a) ?_ ?_ ?_
  · intro f _ e he bp hbp
    have ht : Record.nodeTagged Cat K (R.withState σ L) (Record.faceContent (R.withState σ L) f) =
        renameP (extRen Cat r R) (Record.nodeTagged Cat K r (Record.faceContent (R.withState σ L) f)) :=
      E.taggedAll _
    rw [ht, leavesFrom_renameP] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hbp' : bp ∈ leafPorts (Cat.plusProgram R.program) (renameP (extRen Cat r R) e₀.2) := hbp
    rw [leafPorts_renameP (wordsKept_of_leaf (wordsKept_of_progRename E.ren _) he₀)] at hbp'
    obtain ⟨bp₀, -, rfl⟩ := List.mem_map.mp hbp'
    exact ⟨bp₀.2.1, rfl⟩
  · intro x hx
    rw [Record.withState_cross] at hx
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hx
    have := hc c hc'
    exact (hF R.program hRB c.2.1 (by omega) q h₂).2.2 (by omega)
  · intro x hx
    rw [Record.withState_reads] at hx
    have := hr x hx
    exact (hF R.program hRB x.2.1 (by omega) q h₂).2.2 (by omega)

end Absent

/-- **The nodes of the program from those of a state up to `B` occur nowhere** in the records with the crossings and
readout leaves of the states whose nodes lie below their programs, and from at least `lo` nodes. -/
def Record.AbsentAbove (R : Record) (L : List (List ℕ × List (List RItem) × ℕ)) (lo B : ℕ) : Prop :=
  ∀ σ : NState, (∀ c ∈ σ.cross, c.2.1 < σ.ws.length) → (∀ c ∈ σ.reads, c.2.1 < σ.ws.length) → lo ≤ σ.ws.length →
    ∀ q, σ.ws.length ≤ q → q < B →
      (∀ p x, ¬ Record.WOcc Cat K (R.withState σ L) q p x) ∧ ∀ X, ¬ Record.WBlockAt Cat K (R.withState σ L) q X

theorem Record.ExtOK.absentAbove {r R : Record} (E : Record.ExtOK Cat K r R) (hF : Cat.FlatCat)
    (hRB : Backward R.program) (L : List (List ℕ × List (List RItem) × ℕ)) :
    Record.AbsentAbove (Cat := Cat) (K := K) R L r.program.length R.program.length :=
  fun _ hc hr hle => E.absent_withState hF hRB hc hr hle

/-- The readings changed by a step, the contents staying, the nodes still occur nowhere. -/
theorem Record.AbsentAbove.ofStep {R : Record} {L : List (List ℕ × List (List RItem) × ℕ)} {lo B : ℕ}
    (h : Record.AbsentAbove (Cat := Cat) (K := K) R L lo B) (x : NormStep) :
    Record.AbsentAbove (Cat := Cat) (K := K) R (stepFaces x L) lo B := by
  intro σ hc hr hle q h₁ h₂
  have hlen : (R.withState σ (stepFaces x L)).faces.length = (R.withState σ L).faces.length := by
    simp [Record.withState, stepFaces]
  have hfc : ∀ f, Record.faceContent (R.withState σ (stepFaces x L)) f = Record.faceContent (R.withState σ L) f := by
    intro f
    simp only [Record.withState, stepFaces, Record.faceContent, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases L[f]? <;> rfl
  have hnt : Record.nodeTagged Cat K (R.withState σ (stepFaces x L)) = Record.nodeTagged Cat K (R.withState σ L) := rfl
  have e₁ : Record.WOcc Cat K (R.withState σ (stepFaces x L)) = Record.WOcc Cat K (R.withState σ L) := by
    funext q' p y
    cases y with
    | content f u => simp only [Record.WOcc, hlen, hfc, hnt]; rfl
    | side κ c k => rfl
  have e₂ : Record.WBlockAt Cat K (R.withState σ (stepFaces x L)) = Record.WBlockAt Cat K (R.withState σ L) := by
    funext q' X
    cases X with
    | content f Y => simp only [Record.WBlockAt, hlen, hfc, hnt]; rfl
    | side κ c off rev => rfl
  rw [e₁, e₂]
  exact h σ hc hr hle q h₁ h₂

/-! ## What a step keeps -/

section KeepB

variable {R : Record} {lo B : ℕ} {σ : NState} {L : List (List ℕ × List (List RItem) × ℕ)}
  (hab : Record.AbsentAbove (Cat := Cat) (K := K) R L lo B) (hI : Record.StepInvB Cat K R σ L B)
include hab hI

theorem stepInvB_merge {key k₁ k₂ p₁ : ℕ} {inv₁ : Bool} {p₂ : ℕ} {inv₂ : Bool} {ws : WordProgram}
    (hp : (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).Pre σ)
    (hpre : ∃ more, R.program = ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ).ws ++ more)
    (hle : lo ≤ σ.ws.length) :
    Record.StepInvB Cat K R ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ)
        (stepFaces (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).step L) B ∧
      lo ≤ ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ).ws.length := by
  obtain ⟨hws, hkey, -, -, -, -⟩ := hp
  subst hws hkey
  obtain ⟨⟨m', hm'⟩, hPlt⟩ := mergeNodes_append_lt σ.ws p₁ inv₁ p₂ inv₂
  have hwl : σ.ws.length ≤ (mergeNodes σ.ws p₁ inv₁ p₂ inv₂).2.2.length := by
    rw [hm', List.length_append]; omega
  have hc : ∀ c ∈ ((TStep.merge σ.b k₁ k₂ p₁ inv₁ p₂ inv₂ σ.ws).apply σ).cross,
      c.1 < σ.b + 1 ∧ c.2.1 < (mergeNodes σ.ws p₁ inv₁ p₂ inv₂).2.2.length := by
    intro c hc
    simp only [TStep.apply, List.mem_cons, List.mem_filter] at hc
    rcases hc with rfl | ⟨hc, -⟩
    · exact ⟨Nat.lt_succ_self _, hPlt⟩
    · have := hI.crossLt c hc; omega
  have hr : ∀ c ∈ σ.reads, c.1 < σ.b + 1 ∧ c.2.1 < (mergeNodes σ.ws p₁ inv₁ p₂ inv₂).2.2.length := fun c hc => by
    have := hI.readLt c hc; omega
  refine ⟨{ pre := hpre
            backward := hI.backward
            keysNd := ?_
            crossLt := hc
            readLt := hr
            itemsLt := ?_
            absentNew := (hab.ofStep _) _ (fun c h => (hc c h).2) (fun c h => (hr c h).2) (by show lo ≤ (mergeNodes σ.ws p₁ inv₁ p₂ inv₂).2.2.length; omega) },
    ?_⟩
  · simp only [TStep.apply, List.map_cons, List.cons_append, List.nodup_cons]
    refine ⟨fun hmem => ?_, (((List.filter_sublist).map _).append (List.Sublist.refl _)).nodup hI.keysNd⟩
    rcases List.mem_append.mp hmem with h | h
    · obtain ⟨c, hc', e⟩ := List.mem_map.mp h
      have := (hI.crossLt c (List.mem_filter.mp hc').1).1
      omega
    · obtain ⟨c, hc', e⟩ := List.mem_map.mp h
      have := (hI.readLt c hc').1
      omega
  · intro f hf its hits it hit
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
    obtain ⟨its₀, hits₀, rfl⟩ := List.mem_map.mp hits
    simp only [TStep.step] at hit
    rcases applyItems_merge_key hit with h | h
    · have := hI.itemsLt f₀ hf₀ its₀ hits₀ it h
      show it.key < σ.b + 1
      omega
    · show it.key < σ.b + 1
      rw [h]; omega
  · show lo ≤ (mergeNodes σ.ws p₁ inv₁ p₂ inv₂).2.2.length
    omega

theorem stepInvB_absorb {key kc kr pc : ℕ} {inv : Bool} {z d : ℕ} {ws : WordProgram}
    (hp : (TStep.absorb key kc kr pc inv z d ws).Pre σ)
    (hpre : ∃ more, R.program = ((TStep.absorb key kc kr pc inv z d ws).apply σ).ws ++ more)
    (hle : lo ≤ σ.ws.length) :
    Record.StepInvB Cat K R ((TStep.absorb key kc kr pc inv z d ws).apply σ)
        (stepFaces (TStep.absorb key kc kr pc inv z d ws).step L) B ∧
      lo ≤ ((TStep.absorb key kc kr pc inv z d ws).apply σ).ws.length := by
  obtain ⟨hws, hkey, -, -, -⟩ := hp
  subst hws hkey
  have hlen : (σ.ws ++ absorbNodes σ.ws pc z inv).length = σ.ws.length + 3 := by
    rw [List.length_append, absorbNodes_length]
  have hc : ∀ c ∈ σ.cross.filter (fun c => c.1 ≠ kc),
      c.1 < σ.b + 1 ∧ c.2.1 < (σ.ws ++ absorbNodes σ.ws pc z inv).length := fun c h => by
    have := hI.crossLt c (List.mem_filter.mp h).1; omega
  have hr : ∀ c ∈ (σ.b, σ.ws.length + 2, d + 1) :: σ.reads.filter (fun c => c.1 ≠ kr),
      c.1 < σ.b + 1 ∧ c.2.1 < (σ.ws ++ absorbNodes σ.ws pc z inv).length := by
    intro c h
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨Nat.lt_succ_self _, ?_⟩
      show σ.ws.length + 2 < _
      rw [hlen]; omega
    · have := hI.readLt c (List.mem_filter.mp h).1; omega
  refine ⟨{ pre := hpre
            backward := hI.backward
            keysNd := ?_
            crossLt := hc
            readLt := hr
            itemsLt := ?_
            absentNew := (hab.ofStep _) _ (fun c h => (hc c h).2) (fun c h => (hr c h).2) (by show lo ≤ (σ.ws ++ absorbNodes σ.ws pc z inv).length; omega) },
    ?_⟩
  · simp only [TStep.apply, List.map_cons]
    rw [List.nodup_middle, List.nodup_cons]
    refine ⟨fun hmem => ?_, (((List.filter_sublist).map _).append ((List.filter_sublist).map _)).nodup hI.keysNd⟩
    rcases List.mem_append.mp hmem with h | h
    · obtain ⟨c, hc', e⟩ := List.mem_map.mp h
      have := (hI.crossLt c (List.mem_filter.mp hc').1).1
      omega
    · obtain ⟨c, hc', e⟩ := List.mem_map.mp h
      have := (hI.readLt c (List.mem_filter.mp hc').1).1
      omega
  · intro f hf its hits it hit
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
    obtain ⟨its₀, hits₀, rfl⟩ := List.mem_map.mp hits
    simp only [TStep.step] at hit
    rcases applyItems_absorb_key hit with h | h
    · have := hI.itemsLt f₀ hf₀ its₀ hits₀ it h
      show it.key < σ.b + 1
      omega
    · show it.key < σ.b + 1
      rw [h]; omega
  · show lo ≤ (σ.ws ++ absorbNodes σ.ws pc z inv).length
    omega

end KeepB

section Keep

variable {r R : Record} (E : Record.ExtOK Cat K r R) (hF : Cat.FlatCat) (hRB : Backward R.program)
  {σ : NState} {L : List (List ℕ × List (List RItem) × ℕ)} (hI : Record.StepInv Cat K R σ L)
include E hF hRB hI

theorem stepInv_merge {key k₁ k₂ p₁ : ℕ} {inv₁ : Bool} {p₂ : ℕ} {inv₂ : Bool} {ws : WordProgram}
    (hp : (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).Pre σ)
    (hpre : ∃ more, R.program = ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ).ws ++ more)
    (hle : r.program.length ≤ σ.ws.length) :
    Record.StepInv Cat K R ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ)
        (stepFaces (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).step L) ∧
      r.program.length ≤ ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ).ws.length :=
  stepInvB_merge (E.absentAbove hF hRB L) hI hp hpre hle

theorem stepInv_absorb {key kc kr pc : ℕ} {inv : Bool} {z d : ℕ} {ws : WordProgram}
    (hp : (TStep.absorb key kc kr pc inv z d ws).Pre σ)
    (hpre : ∃ more, R.program = ((TStep.absorb key kc kr pc inv z d ws).apply σ).ws ++ more)
    (hle : r.program.length ≤ σ.ws.length) :
    Record.StepInv Cat K R ((TStep.absorb key kc kr pc inv z d ws).apply σ)
        (stepFaces (TStep.absorb key kc kr pc inv z d ws).step L) ∧
      r.program.length ≤ ((TStep.absorb key kc kr pc inv z d ws).apply σ).ws.length :=
  stepInvB_absorb (E.absentAbove hF hRB L) hI hp hpre hle

end Keep

/-! ## Along the steps -/

section Fold

variable {r R : Record} (E : Record.ExtOK Cat K r R) (hF : Cat.FlatCat) (hRB : Backward R.program)
include E hF hRB

/-- **Along a run of steps of the normal form, the records with the crossings and readout leaves of the states keep
the invariant of the expansion.** -/
theorem plusInv_fold : ∀ (tr : List TStep) (σ σe : NState) (L : List (List ℕ × List (List RItem) × ℕ)),
    NRun tr σ σe → R.program = σe.ws → Record.StepInv Cat K R σ L → r.program.length ≤ σ.ws.length →
    PiecesOK σ.cits L → PlusInv Cat K (R.withState σ L) →
    ∃ σ' : NState, σ'.Eqv σe ∧ Record.StepInv Cat K R σ' (facesAfter (tr.map TStep.step) L) ∧
      PlusInv Cat K (R.withState σ' (facesAfter (tr.map TStep.step) L))
  | [], σ, _, L, h, _, hI, _, _, hP =>
    ⟨σ, h, by rw [List.map_nil, facesAfter_nil]; exact hI, by rw [List.map_nil, facesAfter_nil]; exact hP⟩
  | x :: tr, σ, σe, L, ⟨hp, h⟩, hRe, hI, hle, hpc, hP => by
    obtain ⟨m, hm⟩ := NRun.ws_prefix h
    have hpre : ∃ more, R.program = (x.apply σ).ws ++ more := ⟨m, by rw [hRe, hm]⟩
    rw [List.map_cons, facesAfter_cons]
    cases x with
    | stub => exact hp.elim
    | merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws =>
      have hM := mergeItems_of_step hF hI hp hpre (mergeSegs_of_pieces hp.2.2.2.2.2 hpc)
      obtain ⟨hI', hle'⟩ := stepInv_merge E hF hRB hI hp hpre hle
      exact plusInv_fold tr _ σe _ h hRe hI' hle' (piecesOK_step _ hpc) (plusInv_merge Cat K hM hP)
    | absorb key kc kr pc inv z d ws =>
      have hA := absorbItems_of_step hF hI hp hpre (absorbSegs_of_pieces hp.2.2.2.2 hpc)
      obtain ⟨hI', hle'⟩ := stepInv_absorb E hF hRB hI hp hpre hle
      exact plusInv_fold tr _ σe _ h hRe hI' hle' (piecesOK_step _ hpc) (plusInv_absorb Cat K hA hP)

end Fold

/-! ## The normal form of the trees -/

section Main

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **The normal form of the trees keeps the invariant of the expansion** (Lemma 14.40). -/
theorem plusInv_normRec (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hng : NoGhost st)
    (hs : StageInv K letters r) (hK : K.DetachedLocal) (hfs : r.FormsSound K Kt) (hF : Cat.FlatCat)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hr : PlusInv Cat K r) : PlusInv Cat K (normRec r) := by
  have hready := normReady hd hu hng hs
  have hL := normList_spec Kt r.trees _ hready
  obtain ⟨more, hmore⟩ := hL.ok.grow
  set R : Record := { r with program := (normRun r).2.1.1 } with hRdef
  have hgrow : Record.ProgGrow r R := ⟨⟨more, hmore⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hR : PlusInv Cat K R := plusInv_extend Cat K hCat hNew hK hs.growInv hgrow hr
  have E : Record.ExtOK Cat K r R := ⟨hCat, hNew, hK, hs.growInv, hr.covered, hgrow⟩
  have hRB : Backward R.program := (normRec_runInv hd hu hng hs hK hfs).backward
  -- the run of the steps, with a corner leaf after every tree
  have hrun := (normList_run (sepTrees r.trees) (r.program, r.normKey)
    (by rw [sep_keys]; exact hs.keysNodup)
    (fun κ h => by rw [sep_keys] at h; exact r.lt_normKey_trees h) (sep_stubFree hready.stubFree)).1
  simp only [normListT_sep, normList_sep, flatMap_sep RTree.crossT rfl,
    flatMap_sep RTree.readoutsKND rfl] at hrun
  -- the state at the start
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
  have hV₀ : PlusInv Cat K (R.withState σ₀ r.faces) := by
    refine plusInv_sameItems Cat K (r := R) (r' := R.withState σ₀ r.faces)
      ⟨rfl, rfl, rfl, rfl, fun x => ?_, fun x => ?_, fun κ => ?_⟩ hR
    · rw [Record.withState_cross, crossT_kn_flat]; rfl
    · rw [Record.withState_reads]; rfl
    · rw [Record.withState_invs, crossT_ki_flat]; rfl
  obtain ⟨σ', hEq, hI', hP'⟩ := plusInv_fold E hF hRB _ σ₀ _ r.faces hrun rfl hI₀ (le_refl _)
    (piecesOK_init hd hu hng hs) hV₀
  -- the record after the last step
  have htrees := (normRec_fill r hL.pairs).2.2
  refine plusInv_sameItems Cat K
    (r := R.withState σ' (facesAfter ((normListT r.trees (r.program, r.normKey)).map TStep.step) r.faces))
    (r' := normRec r) ⟨rfl, rfl, ?_, rfl, fun x => ?_, fun x => ?_, fun κ => ?_⟩ hP'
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

end Main

end SymPlGH.Paper.Section14Record
