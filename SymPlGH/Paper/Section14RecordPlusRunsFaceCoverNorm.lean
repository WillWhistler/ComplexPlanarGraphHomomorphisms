module

public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverGrow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormRecInv

/-!
# The normal form of the trees keeps the cover of the faces

A record with the same contents whose readings rename the letters of the old readings, so that every occurrence of an
old node at a side moves, with all its letters, to an occurrence at a side whose letters are the renamed ones, keeps
the cover of the faces (`faceCover_of_same`). Merging two crossings (`faceCover_merge`) and absorbing a crossing into a
readout leaf (`faceCover_absorb`) are of this kind, by the forward maps of the blocks; the new nodes occur nowhere in
the old record. So the steps of the normal form keep the cover, and so does the normal form of the trees
(`faceCover_normRec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-! ## Renamed readings -/

section Same

variable {r r' : Record} (hS : Record.SameContents r r') (τ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
  (hside : ∀ q < r.program.length, 0 < Record.itemLen Cat r q → ∀ κ c sd, Record.SideOcc Cat r q κ c sd →
    ∃ κ' c' sd', Record.SideOcc Cat r' q κ' c' sd' ∧ ∀ p < Record.itemLen Cat r q,
      τ (κ, c, occPos (Record.itemLen Cat r q) sd p) = (κ', c', occPos (Record.itemLen Cat r q) sd' p))
include hS hside

theorem itemLen_of_same (q : ℕ) : Record.itemLen Cat r' q = Record.itemLen Cat r q := by
  unfold Record.itemLen; rw [hS.program]

/-- **Renamed letters of a reading against the same ports.** -/
theorem Record.SlotOcc.map_same {W : List (ℕ × Bool)} {S : List (ℕ × ℕ × ℕ)} {T : List WPos}
    (h : Record.SlotOcc Cat K r W S T) : Record.SlotOcc Cat K r' W (S.map τ) T := by
  have hlen := itemLen_of_same (Cat := Cat) hS τ hside
  refine ⟨by rw [List.length_map, h.1, hS.program], by rw [List.length_map, h.2.1],
    fun q hq hpos L w R hW kd hk => ?_⟩
  rw [hS.program] at hq hk
  rw [hlen] at hpos ⊢
  rw [hS.program]
  rcases h.2.2 q hq hpos L w R hW kd hk with ⟨κ, c, sd, hs, hS'⟩ | ⟨f, X, hX, hT⟩
  · obtain ⟨κ', c', sd', hs', he⟩ := hside q hq hpos κ c sd hs
    refine .inl ⟨κ', c', sd', hs', fun p hp => ?_⟩
    rw [List.getElem?_map, hS' p hp, Option.map_some, he p hp]
  · refine .inr ⟨f, X, ?_, fun p hp => ?_⟩
    · simp only [Record.WBlockAt, hS.faces, contentTagged_of_same hS, hS.program] at hX ⊢
      exact hX
    · rw [hT p hp]; simp only [Record.wLetter, hS.program]

/-- **A record with the same contents and renamed readings keeps the cover of the faces.** -/
theorem faceCover_of_same (hslots : ∀ f, Record.readingSlots Cat r' f = (Record.readingSlots Cat r f).map τ)
    (hc : FaceCover Cat K r) : FaceCover Cat K r' := by
  intro f hf t h
  rw [hS.faces] at hf
  rw [hS.content f] at h
  have hl : r'.exprLegs K = r.exprLegs K := by
    funext i; unfold Record.exprLegs; rw [hS.program, hS.exprs]
  rw [hl] at h
  rw [hS.program, hslots f, contentTagged_of_same hS f]
  exact (hc f hf t h).map_same hS τ hside

end Same

/-! ## Merging and absorbing -/

theorem mergeFwdB_side (key k₁ k₂ L₁ L₂ κ c off : ℕ) (rev : Bool) :
    ∃ κ' c' off' rev', mergeFwdB key k₁ k₂ L₁ L₂ (.side κ c off rev) = .side κ' c' off' rev' := by
  simp only [mergeFwdB]; split_ifs <;> exact ⟨_, _, _, _, rfl⟩

theorem absorbFwdB_side (key kc kr Lc Lz κ c off : ℕ) (rev : Bool) :
    ∃ κ' c' off' rev', absorbFwdB key kc kr Lc Lz (.side κ c off rev) = .side κ' c' off' rev' := by
  simp only [absorbFwdB]; split_ifs <;> exact ⟨_, _, _, _, rfl⟩

/-- **Merging two crossings keeps the cover of the faces.** -/
theorem faceCover_merge {r r' : Record} {key k₁ k₂ n₁ n₂ p₁ p₂ P D : ℕ}
    (h : Record.MergeItems Cat K r r' key k₁ k₂ n₁ n₂ p₁ p₂ P D) (hc : FaceCover Cat K r) : FaceCover Cat K r' := by
  refine faceCover_of_same h.same (mergeT key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂)) ?_
    h.readingSlots hc
  intro q hq _ κ c sd hs
  have hB : Record.WBlockAt Cat K r q (.side κ c sd.1 sd.2) := (wBlockAt_side_iff Cat K r q κ c sd.1 sd.2).mpr hs
  by_cases hnew : q = P ∨ q = D
  · exact absurd hB ((h.newAbsent q hnew).2 _)
  push Not at hnew
  obtain ⟨hB', hlet⟩ := h.block_fwd hq hnew.1 hnew.2 hB
  obtain ⟨κ', c', off', rev', e⟩ := mergeFwdB_side key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂)
    κ c sd.1 sd.2
  rw [e] at hB' hlet
  refine ⟨κ', c', (off', rev'), (wBlockAt_side_iff Cat K r' q κ' c' off' rev').mp hB', fun p hp => ?_⟩
  have hl := hlet p hp
  rw [wLetter_side, wLetter_side, h.itemLen] at hl
  simp only [mergeW, WPos.side.injEq] at hl
  obtain ⟨e1, e2, e3⟩ := hl
  exact Prod.ext e1.symm (Prod.ext e2.symm e3.symm)

/-- **Absorbing a crossing into a readout leaf keeps the cover of the faces.** -/
theorem faceCover_absorb {r r' : Record} {key kc kr n m pc z d dx x N₀ N₁ P : ℕ}
    (h : Record.AbsorbItems Cat K r r' key kc kr n m pc z d dx x N₀ N₁ P) (hc : FaceCover Cat K r) :
    FaceCover Cat K r' := by
  refine faceCover_of_same h.same (absorbT key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z)) ?_
    h.readingSlots hc
  intro q hq _ κ c sd hs
  have hB : Record.WBlockAt Cat K r q (.side κ c sd.1 sd.2) := (wBlockAt_side_iff Cat K r q κ c sd.1 sd.2).mpr hs
  by_cases hnew : q = N₀ ∨ q = N₁ ∨ q = P
  · exact absurd hB ((h.newAbsent q hnew).2 _)
  push Not at hnew
  obtain ⟨hB', hlet⟩ := h.block_fwd hq hnew.1 hnew.2.1 hnew.2.2 hB
  obtain ⟨κ', c', off', rev', e⟩ := absorbFwdB_side key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z)
    κ c sd.1 sd.2
  rw [e] at hB' hlet
  refine ⟨κ', c', (off', rev'), (wBlockAt_side_iff Cat K r' q κ' c' off' rev').mp hB', fun p hp => ?_⟩
  have hl := hlet p hp
  rw [wLetter_side, wLetter_side, h.itemLen] at hl
  simp only [absorbW, WPos.side.injEq] at hl
  obtain ⟨e1, e2, e3⟩ := hl
  exact Prod.ext e1.symm (Prod.ext e2.symm e3.symm)

/-- **Records with the same diagram data keep the cover of the faces together.** -/
theorem faceCover_sameItems {r r' : Record} (h : Record.SameItems r r') (hc : FaceCover Cat K r) :
    FaceCover Cat K r' := by
  refine faceCover_of_same h.same id ?_ (fun f => by rw [h.readingSlots, List.map_id]) hc
  intro q _ _ κ c sd hs
  refine ⟨κ, c, sd, ?_, fun p _ => rfl⟩
  obtain ⟨h1, p', h2, h3⟩ := hs
  refine ⟨?_, p', ?_, ?_⟩
  · rcases h1 with ⟨p'', hp, hc⟩ | ⟨p'', d, hp, hc⟩
    · exact .inl ⟨p'', (h.cross _).mpr hp, hc⟩
    · exact .inr ⟨p'', d, (h.reads _).mpr hp, hc⟩
  · rcases h2 with hp | ⟨d, hp⟩
    · exact .inl ((h.cross _).mpr hp)
    · exact .inr ⟨d, (h.reads _).mpr hp⟩
  · rw [h.program, h.sideDual]; exact h3

open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Along the steps -/

section Fold

variable {r R : Record} (E : Record.ExtOK Cat K r R) (hF : Cat.FlatCat) (hRB : Backward R.program)
include E hF hRB

/-- **Along a run of steps of the normal form, the records with the crossings and readout leaves of the states keep
the cover of the faces.** -/
theorem faceCover_fold : ∀ (tr : List TStep) (σ σe : NState) (L : List (List ℕ × List (List RItem) × ℕ)),
    NRun tr σ σe → R.program = σe.ws → Record.StepInv Cat K R σ L → r.program.length ≤ σ.ws.length →
    PiecesOK σ.cits L → FaceCover Cat K (R.withState σ L) →
    ∃ σ' : NState, σ'.Eqv σe ∧ Record.StepInv Cat K R σ' (facesAfter (tr.map TStep.step) L) ∧
      FaceCover Cat K (R.withState σ' (facesAfter (tr.map TStep.step) L))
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
      exact faceCover_fold tr _ σe _ h hRe hI' hle' (piecesOK_step _ hpc) (faceCover_merge hM hP)
    | absorb key kc kr pc inv z d ws =>
      have hA := absorbItems_of_step hF hI hp hpre (absorbSegs_of_pieces hp.2.2.2.2 hpc)
      obtain ⟨hI', hle'⟩ := stepInv_absorb E hF hRB hI hp hpre hle
      exact faceCover_fold tr _ σe _ h hRe hI' hle' (piecesOK_step _ hpc) (faceCover_absorb hA hP)

end Fold

/-! ## The normal form of the trees -/

section Main

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **The normal form of the trees keeps the cover of the faces.** -/
theorem faceCover_normRec (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hng : NoGhost st)
    (hs : StageInv K letters r) (hK : K.DetachedLocal) (hfs : r.FormsSound K Kt) (hF : Cat.FlatCat)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hr : PlusInv Cat K r) (hcv : FaceCover Cat K r) :
    FaceCover Cat K (normRec r) := by
  have hready := normReady hd hu hng hs
  have hL := normList_spec Kt r.trees _ hready
  obtain ⟨more, hmore⟩ := hL.ok.grow
  set R : Record := { r with program := (normRun r).2.1.1 } with hRdef
  have hgrow : Record.ProgGrow r R := ⟨⟨more, hmore⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hR : FaceCover Cat K R := faceCover_extend hCat hNew hK hs.growInv hgrow hr hcv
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
  have hV₀ : FaceCover Cat K (R.withState σ₀ r.faces) := by
    refine faceCover_sameItems (r := R) (r' := R.withState σ₀ r.faces)
      ⟨rfl, rfl, rfl, rfl, fun x => ?_, fun x => ?_, fun κ => ?_⟩ hR
    · rw [Record.withState_cross, crossT_kn_flat]; rfl
    · rw [Record.withState_reads]; rfl
    · rw [Record.withState_invs, crossT_ki_flat]; rfl
  obtain ⟨σ', hEq, hI', hP'⟩ := faceCover_fold E hF hRB _ σ₀ _ r.faces hrun rfl hI₀ (le_refl _)
    (piecesOK_init hd hu hng hs) hV₀
  -- the record after the last step
  have htrees := (normRec_fill r hL.pairs).2.2
  refine faceCover_sameItems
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
