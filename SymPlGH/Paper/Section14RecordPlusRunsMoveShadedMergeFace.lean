module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeSteps

/-!
# Two faces merged into one by a juxtaposition and a row of steps (Theorem 14.10, `The diagram`; Lemma 14.23)

The merged content `sbmE` is the juxtaposition of the contents `xB`, `xD` of the faces `fB`, `fD` of `r` followed by
a row of steps (`MgStep`: rotations and closings). Its letters go back by `sbmBack` to letters of the two contents,
the pairs of the readings of the two faces with the letters of their targets move through the row (`sbmPairs`), and
the closed pairs of the row are `sbmCut`. `Record.MergeRun` collects the facts on the merged record `R`: its merged
face holds the merged content, read at the letters of the pairs, the keys not closed by the row kept, the closings
at the near and the far side of their crossings next to each other (`MgRunRegions`). Then a closed pair joins the
letters of the diagram at the two sides of its crossing (`sbmCut_linked`), and the two sides of a closed crossing
meet in a closed pair (`sbmCut_exists`); a pair of a key not closed stays (`mem_sbmPairs_kept`); and the merged
record merges the two faces (`Record.MergeRun.faceMerge`, `Record.FaceMerge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem zip_fst_snd_self {α β : Type} (l : List (α × β)) : (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

section Defs

variable (Cat) (ws : WordProgram) (fB fD : ℕ) (xB xD : CExpr P.R.signature) (ss : List MgStep)

/-- The letters of the juxtaposition, at the two faces. -/
def sbmBase : ℕ × ℕ → WPos := fun u =>
  if u.1 < leafCount xB then .content fB u else .content fD (unshiftL (leafCount xB) u)

/-- **The merged content**: the juxtaposition, then the row of steps. -/
def sbmE : CExpr P.R.signature := mgRunE Cat ws ss (.tensor xB xD)

/-- **The letters of the merged content at the two faces.** -/
def sbmBack : ℕ × ℕ → WPos := sbmBase fB fD xB ∘ mgRunBack Cat ws ss (.tensor xB xD)

/-- **The closed pairs of the row.** -/
def sbmCut : List (WPos × WPos) := mgRunCut Cat ws ss (.tensor xB xD) (sbmBase fB fD xB)

/-- **The inherited occurrence of an old occurrence of one of the two contents.** -/
def sbmInhB (fx : ℕ) (B : OccBlock) : OccBlock :=
  shiftB (mgRunShift Cat ws ss) (if fx = fB then B else shiftB (leafCount xB) B)

/-- The occurrences of the juxtaposition inherited from the two contents. -/
def sbmInh0 (Q : ℕ) (B : OccBlock) : Prop :=
  OccAtO Cat ws xB 0 Q B ∨ ∃ B₀, OccAtO Cat ws xD 0 Q B₀ ∧ B = shiftB (leafCount xB) B₀

end Defs

variable (Cat K) in
/-- **The pairs of the merged content**: those of the two faces, read through the row. -/
def Record.sbmPairs (r : Record) (fB fD : ℕ) (ss : List MgStep) : List ((ℕ × ℕ × ℕ) × WPos) :=
  mgRunL Cat r.program ss (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD)

variable (Cat) in
/-- **The occurrence at the bend of an occurrence at a closed side**: at the first closing of its key, the near side
read first, moved through the rest of the row. -/
def Record.sbmCap (r : Record) : List MgStep → CExpr P.R.signature → ℕ → ℕ → ℕ → ℕ → Bool → OccBlock
  | [], _, _, _, _, _, _ => ⟨0, 0, 0, false⟩
  | s :: ss, x, q, κ, c, off, rev =>
    match s.close with
    | some t => if s.key = κ then shiftB (mgRunShift Cat r.program ss)
        (capBlock (Cat := Cat) (ws := r.program) (Cat.rotO r.program s.rot x) t.1
          (capBend (Record.itemLen Cat r s.node) (Record.itemLen Cat r q) c nearSide (off, rev)))
        else Record.sbmCap r ss (s.exp Cat r.program x) q κ c off rev
    | none => Record.sbmCap r ss (s.exp Cat r.program x) q κ c off rev

set_option hygiene false in
local notation "XB" => Record.nodeTagged Cat K r (Record.faceContent r fB)
set_option hygiene false in
local notation "XD" => Record.nodeTagged Cat K r (Record.faceContent r fD)

variable (Cat K) in
/-- **The merged content against the two faces, through the row** (see the head of the file). -/
structure Record.MergeRun (r R : Record) (fB fD mF : ℕ) (ss : List MgStep) (WB WD : List (ℕ × Bool)) : Prop where
  prog : R.program = r.program
  fB_lt : fB < r.faces.length
  fD_lt : fD < r.faces.length
  fB_ne : fB ≠ fD
  mF_lt : mF < R.faces.length
  tag : Record.nodeTagged Cat K R (Record.faceContent R mF) = sbmE Cat r.program XB XD ss
  sB : StepState (Cat := Cat) (ws := r.program) XB WB
  sD : StepState (Cat := Cat) (ws := r.program) XD WD
  fits : MgRunFits Cat r.program ss (WB ++ WD)
  lB : (Record.readingSlots Cat r fB).length = (tgtL (Cat.plusProgram r.program) XB 0).length
  lD : (Record.readingSlots Cat r fD).length = (tgtL (Cat.plusProgram r.program) XD 0).length
  zB : (Record.readingSlots Cat r fB).length = Cat.pLen r.program WB
  zD : (Record.readingSlots Cat r fD).length = Cat.pLen r.program WD
  slots : Record.readingSlots Cat R mF = (Record.sbmPairs Cat K r fB fD ss).map Prod.fst
  regions : MgRunRegions Cat r ss ((Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.fst)
  kept : ∀ κ, ¬ mgRunGone ss κ → Record.SideAgree r R κ
  keyed : ∀ fx, (fx = fB ∨ fx = fD) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
    (Record.readingSlots Cat r fx)[j]? = some (κ, c, k) → j = b + k
  tgtCov : ∀ fx, (fx = fB ∨ fx = fD) → ∀ q < r.program.length,
    TgtCover Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fx)) (if fx = fB then WB else WD)
      (Cat.flatAddr r.program q)

/-! ## Pairs through the row -/

section Pairs

variable {r : Record}

/-- **A closed pair of the row joins the letters of the diagram at the two sides of its crossing.** -/
theorem mgRunCut_linked : ∀ {ss : List MgStep} {x : CExpr P.R.signature} {W : List (ℕ × Bool)}
    {Z : List ((ℕ × ℕ × ℕ) × WPos)} {β : ℕ × ℕ → WPos},
    StepState (Cat := Cat) (ws := r.program) x W → MgRunFits Cat r.program ss W →
    Z.length = Cat.pLen r.program W → (tgtL (Cat.plusProgram r.program) x 0).map β = Z.map Prod.snd →
    MgRunRegions Cat r ss (Z.map Prod.fst) →
    (∀ z ∈ Z, Record.WLinked Cat K r (.side z.1.1 z.1.2.1 z.1.2.2) z.2) →
    ∀ a b, (a, b) ∈ mgRunCut Cat r.program ss x β → Record.WLinked Cat K r a b
  | [], _, _, _, _, _, _, _, _, _, _, a, b, hab => by simp [mgRunCut] at hab
  | s :: ss, x, W, Z, β, hs, hf, hZ, hT, hM, hl, a, b, hab => by
    set ws := r.program
    rcases List.mem_append.mp hab with hab | hab
    · -- the closing of the step
      unfold MgStep.cut at hab
      cases ht : s.close with
      | none => rw [ht] at hab; simp [closeOCut] at hab
      | some t =>
        rw [ht] at hab
        obtain ⟨X₁, X₂, hcr, hS, hA, hm⟩ := hM.1 t ht
        have hL : (tgtL (Cat.plusProgram ws) (Cat.rotO ws s.rot x) 0).map (β ∘ Cat.rotOBack ws s.rot x) =
            (Z.rotate (Cat.rotOLen ws s.rot)).map Prod.snd := by
          rw [tgtL_rotO_back' hs hf.1.1, hT, List.map_rotate]
        have hS' : (Z.rotate (Cat.rotOLen ws s.rot)).map Prod.fst =
            Record.itemSlots Cat r (X₁ ++ ⟨s.key, some false, s.node⟩ :: ⟨s.key, some true, s.node⟩ :: X₂) := by
          rw [List.map_rotate]; exact hS
        obtain ⟨-, hiff, -⟩ := closeCut_pair (Cat := Cat) (r := r) hL (X₁ := X₁) (X₂ := X₂)
          (i₁ := ⟨s.key, some false, s.node⟩) (i₂ := ⟨s.key, some true, s.node⟩) rfl hS' (by simp) hA hm
        obtain ⟨k, hk, h1, h2, -, -⟩ := (hiff a b).mp hab
        rw [zip_fst_snd_self] at h1 h2
        have l1 := hl _ (List.mem_rotate.mp h1)
        have l2 := hl _ (List.mem_rotate.mp h2)
        simp only [RItem.sideCode, nearSide, farSide] at l1 l2
        exact cut_linked_sides hcr rfl hk l1 l2
    · -- the rest of the row
      exact mgRunCut_linked (ss := ss) (Z := s.list Cat ws Z) (MgStep.stepState hs hf.1) hf.2
        (MgStep.length_list hf.1 hZ) (by rw [MgStep.tgt hs hf.1, hT, MgStep.list_map])
        (by rw [MgStep.list_map]; exact hM.2) (fun z hz => hl z (MgStep.mem_list hz)) a b hab

/-- **The two sides of a closed crossing meet in a closed pair of the row.** -/
theorem mgRunCut_exists (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems r → (κ, p') ∈ Record.crossingItems r → p = p') :
    ∀ {ss : List MgStep} {x : CExpr P.R.signature} {W : List (ℕ × Bool)}
    {Z : List ((ℕ × ℕ × ℕ) × WPos)} {β : ℕ × ℕ → WPos} {κ p : ℕ},
    StepState (Cat := Cat) (ws := r.program) x W → MgRunFits Cat r.program ss W →
    Z.length = Cat.pLen r.program W → (tgtL (Cat.plusProgram r.program) x 0).map β = Z.map Prod.snd →
    MgRunRegions Cat r ss (Z.map Prod.fst) → mgRunGone ss κ → (κ, p) ∈ Record.crossingItems r →
    ∀ k < Record.itemLen Cat r p, ∃ a b, (a, b) ∈ mgRunCut Cat r.program ss x β ∧
      ((κ, 0, k), a) ∈ Z ∧ ((κ, 1, Record.itemLen Cat r p - 1 - k), b) ∈ Z
  | [], _, _, _, _, _, _, _, _, _, _, _, hg, _ => by obtain ⟨s, hs, -⟩ := hg; simp at hs
  | s :: ss, x, W, Z, β, κ, p, hs, hf, hZ, hT, hM, hg, hp => by
    set ws := r.program
    intro k hk
    by_cases hc : s.Closes κ
    · obtain ⟨⟨t, ht⟩, hκ⟩ := hc
      subst hκ
      obtain ⟨X₁, X₂, hcr, hS, hA, hm⟩ := hM.1 t ht
      have hpp : s.node = p := hcu _ _ _ hcr hp
      subst hpp
      have hL : (tgtL (Cat.plusProgram ws) (Cat.rotO ws s.rot x) 0).map (β ∘ Cat.rotOBack ws s.rot x) =
          (Z.rotate (Cat.rotOLen ws s.rot)).map Prod.snd := by
        rw [tgtL_rotO_back' hs hf.1.1, hT, List.map_rotate]
      have hS' : (Z.rotate (Cat.rotOLen ws s.rot)).map Prod.fst =
          Record.itemSlots Cat r (X₁ ++ ⟨s.key, some false, s.node⟩ :: ⟨s.key, some true, s.node⟩ :: X₂) := by
        rw [List.map_rotate]; exact hS
      obtain ⟨-, -, hex⟩ := closeCut_pair (Cat := Cat) (r := r) hL (X₁ := X₁) (X₂ := X₂)
        (i₁ := ⟨s.key, some false, s.node⟩) (i₂ := ⟨s.key, some true, s.node⟩) rfl hS' (by simp) hA hm
      obtain ⟨a, b, hab, h1, h2⟩ := hex k hk
      rw [zip_fst_snd_self] at h1 h2
      refine ⟨a, b, List.mem_append_left _ ?_, List.mem_rotate.mp h1, List.mem_rotate.mp h2⟩
      unfold MgStep.cut; rw [ht]; exact hab
    · have hg' : mgRunGone ss κ := by
        rcases mgRunGone_cons.mp hg with h | h
        · exact absurd h hc
        · exact h
      obtain ⟨a, b, hab, h1, h2⟩ := mgRunCut_exists hcu (ss := ss) (Z := s.list Cat ws Z) (MgStep.stepState hs hf.1)
        hf.2 (MgStep.length_list hf.1 hZ) (by rw [MgStep.tgt hs hf.1, hT, MgStep.list_map])
        (by rw [MgStep.list_map]; exact hM.2) hg' hp k hk
      exact ⟨a, b, List.mem_append_right _ hab, MgStep.mem_list h1, MgStep.mem_list h2⟩

/-- **A pair whose key is not closed stays through the row.** -/
theorem mem_mgRunL_kept {α : Type} : ∀ {ss : List MgStep} {W : List (ℕ × Bool)} {Z : List ((ℕ × ℕ × ℕ) × α)}
    {z : (ℕ × ℕ × ℕ) × α}, MgRunFits Cat r.program ss W → Z.length = Cat.pLen r.program W →
    MgRunRegions Cat r ss (Z.map Prod.fst) → z ∈ Z → ¬ mgRunGone ss z.1.1 → z ∈ mgRunL Cat r.program ss Z
  | [], _, _, _, _, _, _, hz, _ => hz
  | s :: ss, W, Z, z, hf, hZ, hM, hz, hg => by
    set ws := r.program
    have hz1 : z ∈ s.list Cat ws Z := by
      unfold MgStep.list
      have hzr : z ∈ Z.rotate (Cat.rotOLen ws s.rot) := List.mem_rotate.mpr hz
      cases ht : s.close with
      | none => exact hzr
      | some t =>
        obtain ⟨X₁, X₂, -, hS, hA, hm⟩ := hM.1 t ht
        have hS' : (Z.rotate (Cat.rotOLen ws s.rot)).map Prod.fst =
            Record.itemSlots Cat r (X₁ ++ ⟨s.key, some false, s.node⟩ :: ⟨s.key, some true, s.node⟩ :: X₂) := by
          rw [List.map_rotate]; exact hS
        have hzz : z ∈ (Record.itemSlots Cat r (X₁ ++ ⟨s.key, some false, s.node⟩ :: ⟨s.key, some true, s.node⟩ :: X₂)).zip
            ((Z.rotate (Cat.rotOLen ws s.rot)).map Prod.snd) := by
          rw [← hS', zip_fst_snd_self]; exact hzr
        have hk : z.1.1 ≠ s.key := fun he => hg (mgRunGone_cons.mpr (.inl ⟨⟨t, ht⟩, he.symm⟩))
        have := mem_closeOTgt_zip (Cat := Cat) (ws := ws) (t := t) (by rw [← hS']; simp) hA hm hzz hk hk
        rw [← hS', zip_fst_snd_self] at this
        exact this
    exact mem_mgRunL_kept (ss := ss) hf.2 (MgStep.length_list hf.1 hZ) (by rw [MgStep.list_map]; exact hM.2) hz1
      (fun h => hg (mgRunGone_cons.mpr (.inr h)))

end Pairs

/-! ## The merged content -/

section Content

variable {r R : Record} {fB fD mF : ℕ} {ss : List MgStep} {WB WD : List (ℕ × Bool)}
  (h : Record.MergeRun Cat K r R fB fD mF ss WB WD)
include h

theorem Record.MergeRun.pairsB : (Record.facePairs Cat K r fB).length = Cat.pLen r.program WB := by
  unfold Record.facePairs; rw [List.length_zip, List.length_map, ← h.lB, Nat.min_self, h.zB]

theorem Record.MergeRun.pairsD : (Record.facePairs Cat K r fD).length = Cat.pLen r.program WD := by
  unfold Record.facePairs; rw [List.length_zip, List.length_map, ← h.lD, Nat.min_self, h.zD]

theorem Record.MergeRun.pairs0 :
    (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).length = Cat.pLen r.program (WB ++ WD) := by
  rw [List.length_append, h.pairsB, h.pairsD, pLen_append]

theorem Record.MergeRun.tgt0 :
    (tgtL (Cat.plusProgram r.program) (.tensor XB XD) 0).map (sbmBase fB fD XB) =
      (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.snd := by
  unfold sbmBase
  rw [tgtL_tensor_back, List.map_append]
  unfold Record.facePairs
  rw [List.map_snd_zip (by rw [List.length_map, h.lB]), List.map_snd_zip (by rw [List.length_map, h.lD])]

theorem Record.MergeRun.state0 : StepState (Cat := Cat) (ws := r.program) (.tensor XB XD) (WB ++ WD) :=
  h.sB.tensor h.sD

/-- **The target of the merged content, carried back**, is the letters of the pairs. -/
theorem Record.MergeRun.tgt :
    (tgtL (Cat.plusProgram r.program) (sbmE Cat r.program XB XD ss) 0).map (sbmBack Cat r.program fB fD XB XD ss) =
      (Record.sbmPairs Cat K r fB fD ss).map Prod.snd := by
  unfold sbmE sbmBack Record.sbmPairs
  rw [mgRun_tgt h.state0 h.fits, h.tgt0, mgRunL_map]

theorem Record.MergeRun.length_pairs :
    (Record.sbmPairs Cat K r fB fD ss).length = Cat.pLen r.program (mgRunPorts ss (WB ++ WD)) :=
  length_mgRunL h.fits h.pairs0

theorem Record.MergeRun.state :
    StepState (Cat := Cat) (ws := r.program) (sbmE Cat r.program XB XD ss) (mgRunPorts ss (WB ++ WD)) :=
  mgRun_stepState h.state0 h.fits

/-- **The runs of the merged content**: the runs of the two contents joined at the closed pairs. -/
theorem Record.MergeRun.runs :
    RunRep Cat r.program (sbmE Cat r.program XB XD ss)
      (fun a b => (contentJoins Cat r.program fB XB a b ∨ contentJoins Cat r.program fD XD a b) ∨
        (a, b) ∈ sbmCut Cat r.program fB fD XB XD ss)
      (fun p => (∃ z, p = .content fB z) ∨ ∃ z, p = .content fD z)
      (fun p => contentLetter Cat r.program fB XB p ∨ contentLetter Cat r.program fD XD p)
      (sbmBack Cat r.program fB fD XB XD ss) := by
  have rB := RunRep.base (Cat := Cat) (ws := r.program) XB fB
  have rD := RunRep.base (Cat := Cat) (ws := r.program) XD fD
  have rT := rB.tensor rD (face_support_disjoint h.fB_ne)
  exact mgRun_runRep rT h.state0 h.fits

omit h in
/-- **The markers of the merged content.** -/
theorem Record.MergeRun.marks :
    MarkRep (sbmE Cat r.program XB XD ss) (sbmBack Cat r.program fB fD XB XD ss)
      (fun p l => (∃ e ∈ markers XB, p = .content fB (e.1, 0) ∧ l = e.2.1) ∨
        ∃ e ∈ markers XD, p = .content fD (e.1, 0) ∧ l = e.2.1) :=
  mgRun_markRep ((MarkRep.base XB fB).tensor (MarkRep.base XD fD))

omit h in
theorem markers_sbmE (ws : WordProgram) (xB xD : CExpr P.R.signature) (ss : List MgStep) :
    markers (sbmE Cat ws xB xD ss) = (markers xB).map (fun e => (e.1 + mgRunShift Cat ws ss, e.2)) ++
      (markers xD).map (fun e => (e.1 + (leafCount xB + mgRunShift Cat ws ss), e.2)) := by
  unfold sbmE
  rw [markers_mgRunE, markers_tensor, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, Prod.mk.injEq, and_true]
  omega

/-- The pairs of the two faces are linked. -/
theorem Record.MergeRun.pairs_linked {z : (ℕ × ℕ × ℕ) × WPos}
    (hz : z ∈ Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD) :
    Record.WLinked Cat K r (.side z.1.1 z.1.2.1 z.1.2.2) z.2 :=
  pair_linked h.fB_lt h.fD_lt h.lB h.lD (List.mem_append.mp hz)

/-- **A closed pair joins the letters of the diagram at the two sides of its crossing.** -/
theorem Record.MergeRun.cut_linked {a b : WPos} (hab : (a, b) ∈ sbmCut Cat r.program fB fD XB XD ss) :
    Record.WLinked Cat K r a b :=
  mgRunCut_linked h.state0 h.fits h.pairs0 h.tgt0 h.regions (fun z hz => h.pairs_linked hz) a b hab

/-- **A pair of one of the two faces whose key is not closed is a pair of the merged content.** -/
theorem Record.MergeRun.mem_pairs_kept {z : (ℕ × ℕ × ℕ) × WPos}
    (hz : z ∈ Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD) (hg : ¬ mgRunGone ss z.1.1) :
    z ∈ Record.sbmPairs Cat K r fB fD ss :=
  mem_mgRunL_kept h.fits h.pairs0 h.regions hz hg

theorem Record.MergeRun.slots_length :
    (Record.readingSlots Cat R mF).length = (Record.sbmPairs Cat K r fB fD ss).length := by
  rw [h.slots, List.length_map]

/-- **Two faces merged into one by the merged content** (see the head of the file). -/
theorem Record.MergeRun.faceMerge {φ : ℕ → ℕ}
    (face_lt : ∀ f < R.faces.length, φ f < r.faces.length) (face_mF : φ mF = fB)
    (face_inj : ∀ f < R.faces.length, ∀ f' < R.faces.length, φ f = φ f' → f = f')
    (face_ne : ∀ f < R.faces.length, φ f ≠ fD)
    (face_onto : ∀ g < r.faces.length, g ≠ fD → ∃ f < R.faces.length, φ f = g)
    (tag : ∀ f < R.faces.length, f ≠ mF → Record.nodeTagged Cat K R (Record.faceContent R f) =
      Record.nodeTagged Cat K r (Record.faceContent r (φ f)))
    (slots : ∀ f < R.faces.length, f ≠ mF → Record.readingSlots Cat R f = Record.readingSlots Cat r (φ f))
    (goneNew : ∀ κ, mgRunGone ss κ →
      (∀ p, (κ, p) ∉ Record.crossingItems R) ∧ ∀ p d, (κ, p, d) ∉ Record.readoutItems R)
    (goneRead : ∀ κ, mgRunGone ss κ → ∀ p d, (κ, p, d) ∉ Record.readoutItems r)
    (goneFace : ∀ f < r.faces.length, ∀ j κ c k : ℕ, mgRunGone ss κ →
      (Record.readingSlots Cat r f)[j]? = some (κ, c, k) → f = fB ∨ f = fD)
    (hnd : ((Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.fst).Nodup)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems r → (κ, p') ∈ Record.crossingItems r → p = p')
    (hcodes : ∀ fx fx', (fx = fB ∨ fx = fD) → (fx' = fB ∨ fx' = fD) →
      ∀ e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r fx')), e.2.1 = e'.2.1 → fx = fx' ∧ e = e')
    (hmlet : ∀ e ∈ markers (sbmE Cat r.program XB XD ss),
      LetterAt (Cat.plusProgram r.program) (sbmE Cat r.program XB XD ss) 0 (e.1, 0))
    (legs : ∀ f < r.faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)),
      Record.markerLeaf Cat R e = Record.markerLeaf Cat r e ∧ Record.markerAux Cat K R e = Record.markerAux Cat K r e ∧
      Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2)
    (shared : ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → (∃ p x, Record.WOcc Cat K R q p x) →
      (Record.SharedLeaf K R q ↔ Record.SharedLeaf K r q)) :
    Record.FaceMerge Cat K r R fB fD mF φ (mgRunGone ss) (sbmBack Cat r.program fB fD XB XD ss)
      (Classical.choose h.runs.back)
      (fun a b => (contentJoins Cat r.program fB XB a b ∨ contentJoins Cat r.program fD XD a b) ∨
        (a, b) ∈ sbmCut Cat r.program fB fD XB XD ss)
      (Record.mgGoneLetter r fB (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD)) := by
  have runs := h.runs
  have hδ := Classical.choose_spec runs.back
  set δ := Classical.choose runs.back
  have mk := Record.MergeRun.marks (Cat := Cat) (K := K) (r := r) (fB := fB) (fD := fD) (ss := ss)
  set EE := sbmE Cat r.program XB XD ss with hEE
  set ββ := sbmBack Cat r.program fB fD XB XD ss with hββ
  set Z₀ := Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD with hZ₀
  have hEp : Record.nodeTagged Cat K R (Record.faceContent R mF) = EE := h.tag
  have hT := h.tgt
  have hSn := h.slots
  refine ⟨h.prog, h.fB_lt, h.fD_lt, h.fB_ne, h.mF_lt, face_lt, face_mF, face_inj, face_ne, face_onto, tag, slots,
    h.kept, goneNew, goneRead, goneFace, ?letter, ?linkRel, ?relLinked, ?relBack, ?letterBack, ?joinRel, ?goneJoin,
    ?goneSide, ?tgtOld, ?tgtNew, ?marker, ?marker', ?markerInj, ?markerBack, legs, shared⟩
  case letter =>
    intro u hu
    rw [hEp] at hu
    rcases runs.letter u hu with ⟨z, hz, hl⟩ | ⟨z, hz, hl⟩
    · exact ⟨fB, z, .inl rfl, hz, hl⟩
    · exact ⟨fD, z, .inr rfl, hz, hl⟩
  case linkRel =>
    intro u v hl
    rw [hEp] at hl
    exact runs.fwd u v hl
  case relLinked =>
    rintro a b ((⟨s, t, φ', rfl, rfl, hj⟩ | ⟨s, t, φ', rfl, rfl, hj⟩) | hc)
    · exact Relation.EqvGen.rel _ _ ⟨rfl, h.fB_lt, φ', hj⟩
    · exact Relation.EqvGen.rel _ _ ⟨rfl, h.fD_lt, φ', hj⟩
    · exact h.cut_linked hc
  case relBack =>
    intro a b hab
    rw [hEp]; exact hδ.1 a b hab
  case letterBack =>
    intro u hu
    rw [hEp] at hu ⊢; exact hδ.2 u hu
  case joinRel =>
    intro fx hfx y z φ' hj
    rcases hfx with rfl | rfl
    · exact .inl (.inl ⟨y, z, φ', rfl, rfl, hj⟩)
    · exact .inl (.inr ⟨y, z, φ', rfl, rfl, hj⟩)
  case goneJoin =>
    intro f y κ c k hg hj
    obtain ⟨hf, j, b, hj1, hs⟩ := hj
    have hBD := goneFace f hf j κ c k hg hs
    have hp : ((κ, c, k), WPos.content f y) ∈ Record.facePairs Cat K r f := by
      refine pair_at ?_ hs ?_
      · rw [List.length_map]
        rcases hBD with rfl | rfl
        · exact h.lB
        · exact h.lD
      · simp only [tgtL, List.map_map, List.getElem?_map, hj1]; rfl
    have hmem : ((κ, c, k), WPos.content f y) ∈ Z₀ := by
      rcases hBD with rfl | rfl
      · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ hp
    rw [mgGoneLetter_eq hnd hmem]
    exact Relation.EqvGen.refl _
  case goneSide =>
    intro κ c k κ' c' k' hg hj
    obtain ⟨rfl, hj⟩ := hj
    rcases hj with ⟨p', hp', rfl, rfl, hk, rfl⟩ | ⟨p', d, hp', -⟩
    swap
    · exact absurd hp' (goneRead κ hg p' d)
    obtain ⟨a, b, hab, ha, hb⟩ := mgRunCut_exists (Cat := Cat) hcu h.state0 h.fits h.pairs0 h.tgt0 h.regions hg
      hp' k hk
    rw [mgGoneLetter_eq hnd ha, mgGoneLetter_eq hnd hb]
    exact Relation.EqvGen.rel _ _ (.inr hab)
  case tgtOld =>
    rw [hEp, hT, hSn]
    refine ⟨by simp, fun j κ c k w hs hw => ?_⟩
    rw [List.getElem?_map] at hs hw
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hw
    obtain ⟨z', hz', hz'e⟩ := Option.map_eq_some_iff.mp hs
    rw [hz] at hz'
    cases hz'
    have hm := mem_mgRunL (List.mem_of_getElem? hz)
    have := h.pairs_linked hm
    rw [hz'e] at this
    exact this
  case tgtNew =>
    intro fx hfx j y b κ c k hj hs hg
    have hp : ((κ, c, k), WPos.content fx y) ∈ Record.facePairs Cat K r fx := by
      refine pair_at ?_ hs ?_
      · rw [List.length_map]
        rcases hfx with rfl | rfl
        · exact h.lB
        · exact h.lD
      · simp only [tgtL, List.map_map, List.getElem?_map, hj]; rfl
    have h6 := h.mem_pairs_kept (z := ((κ, c, k), WPos.content fx y))
      (by rcases hfx with rfl | rfl; exacts [List.mem_append_left _ hp, List.mem_append_right _ hp]) hg
    obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp h6
    have hw' : ((tgtL (Cat.plusProgram r.program) EE 0).map ββ)[j']? = some (WPos.content fx y) := by
      rw [hT, List.getElem?_map, hj']; rfl
    have hs' : (Record.readingSlots Cat R mF)[j']? = some (κ, c, k) := by
      rw [hSn, List.getElem?_map, hj']; rfl
    rw [List.getElem?_map] at hw'
    obtain ⟨u, hu, hβ⟩ := Option.map_eq_some_iff.mp hw'
    have hu' := hu
    simp only [tgtL, List.getElem?_map] at hu'
    obtain ⟨⟨u', b'⟩, hub, hue⟩ := Option.map_eq_some_iff.mp hu'
    simp only at hue
    subst hue
    have hlen : j' < (tgtL (Cat.plusProgram r.program) EE 0).length := (List.getElem?_eq_some_iff.mp hu).1
    have hlet := tgtL_letter (ws := Cat.plusProgram r.program) hlen
    rw [List.getD_eq_getElem?_getD, hu] at hlet
    refine ⟨j', u', b', by rw [hEp]; exact hub, hs', ?_⟩
    rw [hEp, ← hβ]
    exact hδ.2 u' hlet
  case marker =>
    intro e he
    rw [hEp] at he
    rcases mk.fwd e he with ⟨e₀, he₀, h1, h2⟩ | ⟨e₀, he₀, h1, h2⟩
    · exact ⟨fB, e₀, .inl rfl, he₀, h1, h2⟩
    · exact ⟨fD, e₀, .inr rfl, he₀, h1, h2⟩
  case marker' =>
    intro fx hfx e₀ he₀
    rcases hfx with rfl | rfl
    · obtain ⟨e, he, he'⟩ := mk.bwd _ e₀.2.1 (.inl ⟨e₀, he₀, rfl, rfl⟩)
      exact ⟨e, by rw [hEp]; exact he, he'⟩
    · obtain ⟨e, he, he'⟩ := mk.bwd _ e₀.2.1 (.inr ⟨e₀, he₀, rfl, rfl⟩)
      exact ⟨e, by rw [hEp]; exact he, he'⟩
  case markerInj =>
    intro e he e' he' hb
    rw [hEp] at he he'
    have old : ∀ x ∈ markers EE, ∃ fx x₀, (fx = fB ∨ fx = fD) ∧
        x₀ ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r fx)) ∧
        ββ (x.1, 0) = .content fx (x₀.1, 0) ∧ x.2.1 = x₀.2.1 := by
      intro x hx
      rcases mk.fwd x hx with ⟨e₀, he₀, h1, h2⟩ | ⟨e₀, he₀, h1, h2⟩
      · exact ⟨fB, e₀, .inl rfl, he₀, h1, h2⟩
      · exact ⟨fD, e₀, .inr rfl, he₀, h1, h2⟩
    obtain ⟨fx, x₀, hfx, hx₀, hb₀, hc₀⟩ := old e he
    obtain ⟨fx', x₀', hfx', hx₀', hb₀', hc₀'⟩ := old e' he'
    rw [hb, hb₀'] at hb₀
    simp only [WPos.content.injEq, Prod.mk.injEq, and_true] at hb₀
    obtain ⟨rfl, h1⟩ := hb₀
    have hxx := markers_eq_of_fst hx₀' hx₀ h1
    subst hxx
    have hc : e.2.1 = e'.2.1 := by rw [hc₀, hc₀']
    have split : ∀ x ∈ markers EE, ∃ fy y, (fy = fB ∨ fy = fD) ∧
        y ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r fy)) ∧ x.2 = y.2 ∧
        x.1 = y.1 + (if fy = fB then mgRunShift Cat r.program ss
          else leafCount XB + mgRunShift Cat r.program ss) := by
      intro x hx
      rw [hEE, markers_sbmE] at hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact ⟨fB, y, .inl rfl, hy, rfl, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact ⟨fD, y, .inr rfl, hy, rfl, by simp [Ne.symm h.fB_ne]⟩
    obtain ⟨fy, y, hfy, hy, hy2, hy1⟩ := split e he
    obtain ⟨fy', y', hfy', hy', hy2', hy1'⟩ := split e' he'
    obtain ⟨rfl, rfl⟩ := hcodes fy fy' hfy hfy' y hy y' hy' (by rw [← hy2, ← hy2', hc])
    exact Prod.ext (by rw [hy1, hy1']) (by rw [hy2, hy2'])
  case markerBack =>
    intro e he
    rw [hEp] at he ⊢
    exact hδ.2 _ (hmlet e he)

end Content

end SymPlGH.Paper.Section14Record
