module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacRot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormBridge
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesConj

/-!
# The records of the row of the runs of the vacuum step (Theorem 14.10, Lemma 14.40)

After the first rotation (`Record.vacTrackY₁`) the row of the runs of the vacuum step continues on records with the
program and the expressions of the record after the step and with the crossings listed by a state
(`Record.withState`):

* the **addition** (`Record.vacTrack₃`): a crossing `kM` by the letter `M` of the left wire, with one letter; its
  near side read last in the disk, after the near side of the crossing above the leaf of the deleted `Q`
  (`Record.vacUnmerge`), its far side read last in the face beyond; the disk holds the emitted vector and the face
  beyond the juxtaposition with `β_N` (`Record.vacJ`);
* the rotation of the content of the face beyond by the letters of the items `Y₂` (`Record.vacTrack₄`);
* when a crossing stood above the leaf, the merging of that crossing (outer) with `kM` (inner) into the joined
  crossing of the record after the step, a step of the normal form (`mergeNodes` writes the nodes of
  `vacNodes`).

`VacAddRuns`: the addition keeps the runs of the diagram and the facts of the row.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open Classical

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

namespace Record

variable (r : Record) (i : ℕ)

/-- The key of the crossing by the letter `M`: the fresh key when no crossing stands above the leaf, the next one
otherwise. -/
def vacKM : ℕ := if r.vacCross i = none then r.vacFreshKey else r.vacFreshKey + 1

/-- The near side of the crossing by the letter `M`. -/
def vacNM : RItem := ⟨r.vacKM i, some false, r.program.length⟩

/-- The far side of the crossing by the letter `M`. -/
def vacMM : RItem := ⟨r.vacKM i, some true, r.program.length⟩

/-- The near side of the joined crossing read as the near sides of the crossing above the leaf and of `kM`. -/
def vacUnmerge (it : RItem) : List RItem := if it = r.vacNear i then r.vacOldNear i ++ [r.vacNM i] else [it]

/-- The crossings of the record with the crossing `kM`. -/
def vacState₃ : NState := ⟨r.trees.flatMap RTree.crossT ++ [(r.vacKM i, r.program.length, false)],
  Record.readoutItems r, [], r.program, 0⟩

end Record

section Defs

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (r : Record) (i N : ℕ) (fm fm₂ : BVForm)

/-- The juxtaposition of the rotated content of the face beyond with `β_N`, with its form. -/
def Record.vacJ : Record × BVForm :=
  vacJuxtStep ops N r.program.length (vacRotStep ops r (r.vacSplit i (K.wire N)).1 (r.vacDiskRec ops i N fm, fm₂))

/-- The faces after the addition, place by place. -/
def Record.vacFace₃ (k : ℕ) (f : List ℕ × List (List RItem) × ℕ) : List ℕ × List (List RItem) × ℕ :=
  if k = r.vacFaceIdx i then
    (f.1, (r.vacFaceOf i f).2.1.map (List.flatMap (r.vacUnmerge i)), vacDiskNode r.exprs.length fm.right)
  else if k = r.vacFaceIdx (r.graph.vacKb i) then
    (f.1, [(r.vacSplit i (K.wire N)).2 ++ (r.vacSplit i (K.wire N)).1 ++ [r.vacMM i]],
      (r.vacJ ops i N fm fm₂).2.node)
  else f

/-- **The record of the row after the addition.** -/
def Record.vacTrack₃ : Record :=
  (r.withPEOf (r.vacFull ops i)).withState (r.vacState₃ i) (r.faces.mapIdx (r.vacFace₃ ops i N fm fm₂))

/-- **The record of the row after the second rotation**, by the letters of `Y₂` (when `Y₂` is not empty). -/
def Record.vacTrack₄ : Record :=
  if (r.vacSplit i (K.wire N)).2 = [] then r.vacTrack₃ ops i N fm fm₂
  else (r.vacTrack₃ ops i N fm fm₂).rotWrap (r.vacFaceIdx (r.graph.vacKb i))
    ((r.vacSplit i (K.wire N)).1 ++ [r.vacMM i] ++ (r.vacSplit i (K.wire N)).2)
    (vacRotStep ops r (r.vacSplit i (K.wire N)).2 (r.vacJ ops i N fm fm₂)).2.node

end Defs

variable {vac : Letter → ℕ → ℂ}

variable (Cat Kt K letters vac) in
/-- **The addition keeps the runs of the diagram and the facts of the row.** -/
def VacAddRuns (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) :
    Prop :=
  ∀ {r : Record} {i kb kz : ℕ} {ps : StripStack}, VacCtx K letters r i kb kz ps → r.FormsSound K Kt →
    K.DetachedLocal → K.A.dim = Kt.dim → PassLaws Kt letters →
    MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f) →
    (∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) →
    (∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) →
    (∀ b, K.bank false (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) →
    ∀ {fm fm₂ : BVForm} {N : ℕ}, r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm →
      fm.left = some N →
      r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂ →
    PlusInv Cat K r → FaceCover Cat K r →
    PlusRunInvW Cat K (r.vacTrackY₁ ops i N fm fm₂) → Record.WrapFacts Cat K (r.vacTrackY₁ ops i N fm fm₂) →
    PlusRunInvW Cat K (r.vacTrack₃ ops i N fm fm₂) ∧ Record.WrapFacts Cat K (r.vacTrack₃ ops i N fm fm₂)

section Rot₂

variable {r : Record} {i kb kz : ℕ} {ps : StripStack}

theorem itemsLetters'_congr {s : Record} {Y : List RItem} (hY : ∀ it ∈ Y, it.node < r.program.length)
    (hp : ∃ more, s.program = r.program ++ more) : itemsLetters' r Y = (Y.flatMap s.itemWord).length := by
  obtain ⟨more, hm⟩ := hp
  unfold itemsLetters'
  simp only [List.length_flatMap, itemWord_length_rs]
  congr 1
  refine List.map_congr_left fun it hit => ?_
  rw [hm, word_prefix _ _ _ (hY it hit)]

/-- **The second rotation keeps the runs of the diagram and the facts of the row.** -/
theorem Record.vacTrack₄_facts (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    {fm fm₂ : BVForm} {N : ℕ} (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm)
    (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (hR₃ : PlusRunInvW Cat K (r.vacTrack₃ ops i N fm fm₂)) (F₃ : Record.WrapFacts Cat K (r.vacTrack₃ ops i N fm fm₂)) :
    PlusRunInvW Cat K (r.vacTrack₄ ops i N fm fm₂) ∧ Record.WrapFacts Cat K (r.vacTrack₄ ops i N fm fm₂) := by
  unfold Record.vacTrack₄
  split_ifs with hY
  · exact ⟨hR₃, F₃⟩
  set Y₁ := (r.vacSplit i (K.wire N)).1 with hY₁
  set Y₂ := (r.vacSplit i (K.wire N)).2 with hY₂
  set fB := r.vacFaceIdx (r.graph.vacKb i) with hfB
  set fD := r.vacFaceIdx i with hfD
  set rfJ := r.vacJ ops i N fm fm₂ with hrfJ
  set s₃ := r.vacTrack₃ ops i N fm fm₂ with hs₃
  obtain ⟨hmem₂, hnode₂⟩ := vac_formOfNode_mem hfm₂
  obtain ⟨hYn, -, -, -, -⟩ := vac_split_inputs C hF (K.wire N) hmem₂ hnode₂
  have hne : fB ≠ fD := fun h => C.site.ne h.symm
  have hfBl : fB < r.faces.length := C.site.fj_lt
  have hget : s₃.faces.getD fB ([], [], 0) = ((r.faces.getD fB ([], [], 0)).1, [Y₂ ++ Y₁ ++ [r.vacMM i]], rfJ.2.node) := by
    show (r.faces.mapIdx (r.vacFace₃ ops i N fm fm₂)).getD fB ([], [], 0) = _
    rw [List.getD_eq_getElem _ _ (by simpa using hfBl), List.getElem_mapIdx, ← List.getD_eq_getElem _ _ hfBl]
    unfold Record.vacFace₃
    rw [if_neg hne, if_pos rfl]
  have hcB : Record.faceContent s₃ fB = rfJ.2.node := by unfold Record.faceContent; rw [hget]
  have hrB : Record.faceReading (s₃.faces.getD fB ([], [], 0)) = Y₂ ++ (Y₁ ++ [r.vacMM i]) := by
    rw [hget, faceReading_single, List.append_assoc]
  -- the rotation node
  set ch := dualChain r rfJ.1.program.length Y₂ with hch
  have heq := vacRotStep_eq ops r hY rfJ
  have hrotE : (vacRotStep ops r Y₂ rfJ).1.exprs[rfJ.1.exprs.length + 4]? =
      some (.rotate rfJ.2.node (itemsLetters' r Y₂)) := by
    rw [heq]; exact pushExprs_getElem? (rfJ.1.vacPushWords ch.1) _ 4 _ rfl
  have hnodeE : (vacRotStep ops r Y₂ rfJ).2.node = rfJ.1.exprs.length + 4 := by rw [heq]; rfl
  have hfr : r.vacFull ops i = vacBeyondStep ops r N r.program.length fB fm₂ Y₁ Y₂ (r.vacDiskRec ops i N fm) :=
    vacFull_eq ops hfm hL hfm₂
  have hext : (vacRotStep ops r Y₂ rfJ).1.Extends (r.vacFull ops i) := by
    rw [hfr]; unfold vacBeyondStep
    exact (vacExt_setContent _ _ _).vacTrans (vacExt_setForm _ _ _)
  obtain ⟨new, hnew⟩ := hext.exprs
  have hFrot : s₃.exprs[rfJ.1.exprs.length + 4]? = some (.rotate rfJ.2.node (itemsLetters' r Y₂)) := by
    show (r.vacFull ops i).exprs[_]? = _
    rw [hnew, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hrotE).1]
    exact hrotE
  have hJlt : rfJ.2.node < rfJ.1.exprs.length := by
    obtain ⟨he, -, -, -, h2⟩ := vacJuxtStep_eq ops N r.program.length
      (vacRotStep ops r Y₁ (r.vacDiskRec ops i N fm, fm₂))
    show (vacJuxtStep _ _ _ _).2.node < (vacJuxtStep _ _ _ _).1.exprs.length
    rw [h2, he, List.length_append]; simp [vacJuxtNodes, juxtNodes]
  have hpre : ∃ more, s₃.program = r.program ++ more := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hEF, -⟩ := vac_beyond_stage C hF hK hdim PL ops hrot M hbl hvac hfm hL hfm₂
    exact hEF.program
  have hn : itemsLetters' r Y₂ = (Y₂.flatMap s₃.itemWord).length :=
    itemsLetters'_congr (fun it hit => hYn it (List.mem_append_right _ hit)) hpre
  have hfi : fB < s₃.faces.length := by show fB < (r.faces.mapIdx _).length; simpa using hfBl
  obtain ⟨hlink, F₄, -⟩ := Record.rotWrap_link (c'' := (vacRotStep ops r Y₂ rfJ).2.node) F₃ (hWL _) (hOW _) hfi hrB
    (by rw [hnodeE, hcB]; exact hFrot) (by rw [hcB, hnodeE]; omega) hn
  have e : (Y₁ ++ [r.vacMM i]) ++ Y₂ = Y₁ ++ [r.vacMM i] ++ Y₂ := rfl
  exact ⟨hlink.plusRunInvW hR₃, F₄⟩

end Rot₂

end SymPlGH.Paper.Section14Record
