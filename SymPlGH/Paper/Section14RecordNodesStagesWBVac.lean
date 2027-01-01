module

public import SymPlGH.Paper.Section14RecordWiringSeriesWBVac
public import SymPlGH.Paper.Section14RecordWiringSeriesMoveOcc
public import SymPlGH.Paper.Section14RecordNodesShadedBigon

/-!
# The record of the vacuum step after the addition (Lemma 14.39 (b))

Inside the vacuum step at the bigon, the record after the addition of the crossing by the letter `M` and before its
merging (`Record.vacTrack₃`) keeps the runs of the diagram and is reached from the record before the step by a step
of the wiring record (`vacTrack₃_stage`): its program is that of the record after the step, every occurrence of an old
node goes back through the first rotation and the addition, and its crossings and readout leaves have distinct keys
on its program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit} {letters : List ℕ}

/-- **The crossings and readout leaves after the addition have distinct keys**: those of the record, and the key of
the crossing by `M`, above all of them. -/
theorem vacState₃_keys_nodup {r : Record} (hS : StageInv K letters r) (i : ℕ) :
    ((r.vacState₃ i).cross.map Prod.fst ++ (r.vacState₃ i).reads.map Prod.fst).Nodup := by
  have hsplit := (flatMap_keys_perm_split r.rtrees).nodup_iff.mp hS.keysNodup
  have hc : (r.trees.flatMap RTree.crossT).map Prod.fst = r.rtrees.flatMap RTree.crossingKeys := by
    rw [List.map_flatMap]; simp only [RTree.vacAddCrossT_keys]; rfl
  have hr : (Record.readoutItems r).map Prod.fst = r.rtrees.flatMap RTree.readoutKeys := by
    unfold Record.readoutItems; rw [List.map_flatMap]; simp only [RTree.vacAddReadouts_keys]; rfl
  have hlt : ∀ x ∈ r.rtrees.flatMap RTree.crossingKeys ++ r.rtrees.flatMap RTree.readoutKeys, x < r.vacKM i := by
    intro x hx
    have hk : x ∈ r.rtrees.flatMap RTree.keys := (flatMap_keys_perm_split r.rtrees).mem_iff.mpr hx
    have := Record.key_lt_vacFreshKey hk
    unfold Record.vacKM; split_ifs <;> omega
  show ((r.trees.flatMap RTree.crossT ++ [(r.vacKM i, r.program.length, false)]).map Prod.fst ++
    (Record.readoutItems r).map Prod.fst).Nodup
  rw [List.map_append, hc, hr, List.map_singleton, List.append_assoc, List.singleton_append, List.nodup_middle,
    List.nodup_cons]
  exact ⟨fun h => absurd (hlt _ h) (lt_irrefl _), hsplit⟩

/-- **The record after the addition is a stage of the vacuum step** (Lemma 14.39 (b)): it keeps the runs of the
diagram, it is reached from the record before the step by a step of the wiring record, and its program is that of the
record after the step. -/
theorem vacTrack₃_stage
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (htr : Cat.TransColour)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hFC : Cat.FormsCovered K ops) (hinj : Cat.LettersApart) (hSp : Cat.LettersSpelled letters)
    (hw1 : ∀ b s, K.bank s (K.wire b) → (Cat.wl (K.wire b)).length = 1) (hFc : Cat.FlatCat) (hFR : Cat.FlatReach)
    {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    {fm fm₂ : BVForm} {N : ℕ} (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm)
    (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (hP : PlusInv Cat K r) (hFCr : FaceCover Cat K r) :
    PlusRunInvW Cat K (r.vacTrack₃ ops i N fm fm₂) ∧ Record.RunRow Cat K r (r.vacTrack₃ ops i N fm fm₂) ∧
      (r.vacTrack₃ ops i N fm fm₂).program = (r.vacFull ops i).program := by
  have hS := C.stage
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hEF, -⟩ :=
    vac_beyond_stage C hF hK hdim PL ops hrot M hbl hvac hfm hL hfm₂
  have hpF : r.program <+: (r.vacFull ops i).program := by
    obtain ⟨more, hm⟩ := hEF.program
    exact ⟨more, hm.symm⟩
  have hpre : r.program <+: (r.vacTrack₃ ops i N fm fm₂).program := by
    rw [Record.vacTrack₃_program]; exact hpF
  obtain ⟨hR₂, F₂⟩ := Record.vacTrackY₁_facts C hF hK hdim PL ops hrot M hbl hvac hCat hNew htr hWL hOW hrc hFC hfm hL
    hfm₂ hP hFCr
  have o₁ := Record.vacTrackY₁_occBack C hF hK hdim PL ops hrot M hbl hvac hCat hNew htr hWL hOW hrc hFC hfm hL
    hfm₂ hP hFCr
  obtain ⟨hR₃, F₃⟩ := Record.vacAdd_facts ops C hF hK hdim PL hrot M hbl hvac hCat hNew htr hinj hWL hOW hSp hw1 hFc hFR
    hfm hL hfm₂ hP hR₂ F₂
  have o₂ : Record.OccBack Cat K r.program.length (r.vacTrackY₁ ops i N fm fm₂) (r.vacTrack₃ ops i N fm fm₂) := by
    rcases hRb : fm.right with _ | b
    · exact (Record.vacAdd_crossNoneOcc ops C hF hK hdim PL hrot M hbl hvac hCat hNew htr hinj hWL hOW hSp hw1 hFc hFR
        hfm hL hfm₂ hRb hP hR₂ F₂).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2
    · exact (Record.vacAdd_crossSomeOcc ops C hF hK hdim PL hrot M hbl hvac hCat hNew htr hinj hWL hOW hSp hw1 hFc hFR
        hfm hL hfm₂ hRb hP hR₂ F₂).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2
  have hl₂ : r.program.length ≤ (r.vacTrackY₁ ops i N fm fm₂).program.length := by
    rw [Record.vacTrackY₁_program]; exact hpF.length_le
  have hO : Record.OldOccs Cat K r.program.length r (r.vacTrack₃ ops i N fm fm₂) :=
    Record.OldOccs.of_back hR₃ hpre.length_le (o₁.trans o₂ hR₂ hl₂)
  have hOL : Record.OccLetters Cat K (r.vacTrack₃ ops i N fm fm₂) := by
    refine Record.withState_occLetters _ _ _ (vacState₃_keys_nodup hS i) (fun c hc => ?_) (fun c hc => ?_)
    · have h := F₃.crossLt c.1 c.2.1 (by
        show (c.1, c.2.1) ∈ Record.crossingItems (r.vacTrack₃ ops i N fm fm₂)
        unfold Record.vacTrack₃; rw [Record.withState_cross]; exact List.mem_map_of_mem hc)
      exact h
    · have h := F₃.readLt c.1 c.2.1 c.2.2 (by
        show (c.1, c.2.1, c.2.2) ∈ Record.readoutItems (r.vacTrack₃ ops i N fm fm₂)
        unfold Record.vacTrack₃; rw [Record.withState_reads]; exact hc)
      exact h
  exact ⟨hR₃, Record.RunRow.of_step ⟨hpre, Record.RunSeriesBelow.of_occ hFc hS.backward F₃.backward le_rfl hpre
    hP.runs hR₃ (Record.occLetters_of hS.keysNodup hS.treesBelow) hOL hO⟩, Record.vacTrack₃_program _⟩

end SymPlGH.Paper.Section14Record
