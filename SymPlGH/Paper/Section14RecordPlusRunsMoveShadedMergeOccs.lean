module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeFace

/-!
# The occurrences of a merged content through a row of steps (Theorem 14.10, `The diagram`; Lemma 14.23)

`Record.MergeRunOccs`: the crossings of the closed keys, their bends reading the far sides (the ports of the closings
read the strings of the far sides), the closed keys distinct, the letters of the two readings distinct, the
occurrences at the targets of the two contents standing at the sides of their readings or at old occurrences
(`Record.SlotOcc`), and the merged reading keeping no closed key. Then the occurrences at the target stand at sides or
old occurrences through the row (`mgRun_slotOcc`); each closing meets its bend (`mgRun_caps`, from the occurrence at
the far side, `capStep_of_side`), so every occurrence of the merged content is inherited, at a bend, or chained to
the target (`Record.MergeRun.fresh`); and the old occurrences at the target are chained to inherited ones
(`Record.MergeRun.back`). An inherited occurrence after the row is an old one moved, or a bend of one closing
(`mgRunInh_cases`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

set_option hygiene false in
local notation "XB" => Record.nodeTagged Cat K r (Record.faceContent r fB)
set_option hygiene false in
local notation "XD" => Record.nodeTagged Cat K r (Record.faceContent r fD)

variable (Cat K) in
/-- **The occurrences of the merged content** (see the head of the file). -/
structure Record.MergeRunOccs (r R : Record) (fB fD mF : ℕ) (ss : List MgStep) (n₀ : ℕ) (WB WD : List (ℕ × Bool)) :
    Prop where
  n₀_le : n₀ ≤ r.program.length
  hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems r → (κ, p') ∈ Record.crossingItems r → p = p'
  hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems r → ∃ v, (Record.crossingInvs r).lookup κ = some v
  hcl : ∀ κ p, (κ, p) ∈ Record.crossingItems r → p < r.program.length
  hdisj : ∀ κ p p' d, (κ, p) ∈ Record.crossingItems r → (κ, p', d) ∈ Record.readoutItems r → False
  closes : ∀ s ∈ ss, ∀ t, s.close = some t → (s.key, s.node) ∈ Record.crossingItems r ∧
    (∀ q < r.program.length, ∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program s.node, Record.sideDual r s.key farSide) →
      kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) t.2.1) ∧
    ∀ q < n₀, ∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) t.2.1 →
      kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program s.node, Record.sideDual r s.key farSide)
  keys : ((ss.filter fun s => s.close.isSome).map MgStep.key).Nodup
  hnd : ((Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.fst).Nodup
  coverB : Record.SlotOcc Cat K r WB (Record.readingSlots Cat r fB) ((tgtL (Cat.plusProgram r.program) XB 0).map (WPos.content fB))
  coverD : Record.SlotOcc Cat K r WD (Record.readingSlots Cat r fD) ((tgtL (Cat.plusProgram r.program) XD 0).map (WPos.content fD))
  slotKept : ∀ j κ c k : ℕ, (Record.readingSlots Cat R mF)[j]? = some (κ, c, k) → ¬ mgRunGone ss κ
  newLetter : ∀ q, n₀ ≤ q → q < r.program.length → ∀ c o, r.program.getD q .empty ≠ .letter c o

section Steps

variable {r : Record}

/-- **The occurrences at the target stand at sides or old occurrences through a step.** -/
theorem MgStep.slotOcc {s : MgStep} {W : List (ℕ × Bool)} {S : List (ℕ × ℕ × ℕ)} {T : List WPos}
    (h : Record.SlotOcc Cat K r W S T) (hf : s.Fits Cat r.program W) :
    Record.SlotOcc Cat K r (s.ports W) (s.list Cat r.program S) (s.list Cat r.program T) := by
  set ws := r.program
  have hr : Record.SlotOcc Cat K r (rotOPorts s.rot W) (S.rotate (Cat.rotOLen ws s.rot))
      (T.rotate (Cat.rotOLen ws s.rot)) := by
    cases hrot : s.rot with
    | none => simpa [rotOPorts, PlusCatalogue.rotOLen] using h
    | some YC =>
      have hW := hf.1 YC hrot
      rw [hW] at h
      exact h.rotate
  unfold MgStep.ports MgStep.list
  cases hc : s.close with
  | none => exact hr
  | some t =>
    obtain ⟨M, hWM, hM⟩ := hf.2 t hc
    rw [hWM] at hr
    have h1 := (show Record.SlotOcc Cat K r (t.1 ++ (M ++ t.2.2)) _ _ by rw [← List.append_assoc]; exact hr).left
    have h2 := hr.right
    have e : Cat.pLen ws (t.1 ++ M) = Cat.pLen ws t.1 + 2 * Cat.plen ws t.2.1 := by rw [pLen_append, hM]
    rw [e] at h2
    exact h1.append h2

/-- **Through a row of steps.** -/
theorem mgRun_slotOcc : ∀ {ss : List MgStep} {W : List (ℕ × Bool)} {S : List (ℕ × ℕ × ℕ)} {T : List WPos},
    Record.SlotOcc Cat K r W S T → MgRunFits Cat r.program ss W →
    Record.SlotOcc Cat K r (mgRunPorts ss W) (mgRunL Cat r.program ss S) (mgRunL Cat r.program ss T)
  | [], _, _, _, h, _ => h
  | _ :: ss, _, _, _, h, hf => mgRun_slotOcc (ss := ss) (MgStep.slotOcc h hf.1) hf.2

/-- Old occurrences at the target through a step. -/
theorem MgStep.backRep {s : MgStep} {x : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} {I : OccBlock → Prop}
    {T : List WPos} {Old : (ℕ → WPos) → Prop} (hQ : 0 < Cat.qLen r.program Q)
    (hs : StepState (Cat := Cat) (ws := r.program) x W) (hf : s.Fits Cat r.program W)
    (hT : T.length = Cat.pLen r.program W) (h : BackRep (Cat := Cat) (ws := r.program) x W Q I T Old) :
    BackRep (Cat := Cat) (ws := r.program) (s.exp Cat r.program x) (s.ports W) Q
      (fun B => ∃ B₀, I B₀ ∧ B = shiftB (s.shift Cat r.program) B₀) (s.list Cat r.program T) Old :=
  (h.rotO' hQ hs hf.1 hT).closeO' hf.2 (by rw [List.length_rotate, hT, pLen_rotOPorts hf.1])

/-- **The closings of a row meet their bends** (see the head of the file). -/
theorem mgRun_caps
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems r → (κ, p') ∈ Record.crossingItems r → p = p')
    (hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems r → ∃ v, (Record.crossingInvs r).lookup κ = some v)
    (hcl : ∀ κ p, (κ, p) ∈ Record.crossingItems r → p < r.program.length)
    (hdisj : ∀ κ p p' d, (κ, p) ∈ Record.crossingItems r → (κ, p', d) ∈ Record.readoutItems r → False)
    {q : ℕ} (hq : q < r.program.length) (hn : 0 < Record.itemLen Cat r q) :
    ∀ {ss : List MgStep} {x : CExpr P.R.signature} {W : List (ℕ × Bool)} {Z : List ((ℕ × ℕ × ℕ) × WPos)}
      {I₀ I : OccBlock → Prop},
    StepState (Cat := Cat) (ws := r.program) x W → MgRunFits Cat r.program ss W →
    Z.length = Cat.pLen r.program W → MgRunRegions Cat r ss (Z.map Prod.fst) →
    (∀ s ∈ ss, ∀ t, s.close = some t → (s.key, s.node) ∈ Record.crossingItems r ∧
      ∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
          (Cat.flatAddr r.program s.node, Record.sideDual r s.key farSide) →
        kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) t.2.1) →
    Record.SlotOcc Cat K r W (Z.map Prod.fst) (Z.map Prod.snd) →
    BackRep (Cat := Cat) (ws := r.program) x W (Cat.flatAddr r.program q) I₀ (Z.map Prod.snd) (Record.SlotOld Cat K r q) →
    (∀ B, I₀ B → I B) →
    MgRunCaps Cat r.program (Cat.flatAddr r.program q) ss x W I
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | s :: ss, x, W, Z, I₀, I, hs, hf, hZ, hM, hcls, hSo, hBk, hII => by
    set Q := Cat.flatAddr r.program q
    have hqn : Cat.qLen r.program Q = Record.itemLen Cat r q := (itemLen_eq_qLen hq).symm
    have hQ : 0 < Cat.qLen r.program Q := by omega
    have hT : (Z.map Prod.snd).length = Cat.pLen r.program W := by rw [List.length_map, hZ]
    -- after the rotation
    have hSr : Record.SlotOcc Cat K r (rotOPorts s.rot W) ((Z.rotate (Cat.rotOLen r.program s.rot)).map Prod.fst)
        ((Z.rotate (Cat.rotOLen r.program s.rot)).map Prod.snd) := by
      have := MgStep.slotOcc (s := ⟨s.rot, none, s.key, s.node⟩) hSo ⟨hf.1.1, fun t ht => by cases ht⟩
      simp only [MgStep.ports, MgStep.list, closeOPorts, closeOTgt] at this
      rw [List.map_rotate, List.map_rotate]; exact this
    have hBr := hBk.rotO' hQ hs hf.1.1 hT
    rw [← List.map_rotate] at hBr
    refine ⟨fun t ht => ?_, ?_⟩
    · obtain ⟨M, hWM, hM'⟩ := hf.1.2 t ht
      refine ⟨M, hWM, hM', fun L w R kd TB hTB hmid => ?_⟩
      rcases hSr.clause hq hn hTB.1 hTB.2.1 with ⟨κ', c, sd, hside, hslot⟩ | ⟨g, hg, hgT⟩
      · -- at a side: the side of the closed crossing, which meets the bend
        left
        obtain ⟨L', R', hL, hM''⟩ := hmid
        obtain ⟨X₁, X₂, hcr, hS, hA, hm⟩ := hM.1 t ht
        have hS' : (Z.rotate (Cat.rotOLen r.program s.rot)).map Prod.fst =
            Record.itemSlots Cat r (X₁ ++ ⟨s.key, some false, s.node⟩ :: ⟨s.key, some true, s.node⟩ :: X₂) := by
          rw [List.map_rotate]; exact hS
        have h2m : (Record.itemSlots Cat r [⟨s.key, some false, s.node⟩, ⟨s.key, some true, s.node⟩]).length =
            Record.itemLen Cat r s.node + Record.itemLen Cat r s.node := by simp [Record.itemSlots]
        have hyl : Cat.plen r.program t.2.1 = Record.itemLen Cat r s.node := by omega
        have hw0 : occPos (Record.itemLen Cat r q) kd 0 < Cat.plen r.program w := occPos_lt_plen hq hTB.2.1 hn
        have hpM : Cat.pLen r.program M = Cat.pLen r.program L' + Cat.plen r.program w + Cat.pLen r.program R' := by
          rw [hM'', pLen_append, pLen_cons_place]; omega
        have e1 : Cat.pLen r.program L = Cat.pLen r.program t.1 + Cat.pLen r.program L' := by rw [hL, pLen_append]
        obtain ⟨sl, hsl, hks⟩ := itemSlots_mid_key (Cat := Cat) (r := r) (X₁ := X₁) (X₂ := X₂)
          (a := ⟨s.key, some false, s.node⟩) (b := ⟨s.key, some true, s.node⟩)
          (j := Cat.pLen r.program L + occPos (Record.itemLen Cat r q) kd 0) (by omega) (by omega)
        rw [← hS', hslot 0 hn] at hsl
        cases hsl
        have hκ : κ' = s.key := by rcases hks with h | h <;> exact h
        subst hκ
        have hcl' := hcl _ _ hcr
        obtain ⟨v, hv⟩ := hinv _ _ hcr
        have hdual : Record.sideDual r s.key nearSide = !Record.sideDual r s.key farSide := by
          unfold Record.sideDual; rw [hv]; simp [farSide, nearSide]
        have hkey : ∀ p', ((s.key, p') ∈ Record.crossingItems r ∨ ∃ d, (s.key, p', d) ∈ Record.readoutItems r) →
            p' = s.node := by
          rintro p' (h1 | ⟨d, h1⟩)
          · exact hcu _ _ _ h1 hcr
          · exact (hdisj _ _ _ _ hcr h1).elim
        obtain ⟨-, hkd, hstep⟩ := capStep_of_side (Cat := Cat) (r := r) (Cat.rotO r.program s.rot x)
          (A := t.1) (M := M) (B := t.2.2) (y := t.2.1) (S := (Z.rotate (Cat.rotOLen r.program s.rot)).map Prod.fst)
          (p := s.node) (q := q) (κ := s.key) (c₁ := nearSide) (c₂ := farSide) (c := c) hcl' hq hn
          (by rw [← hWM]; exact hTB) hL hM'' hside hslot (by rw [hM', hyl])
          (fun k hk => by rw [hS', hA]; exact itemSlots_getElem?_of_split Cat r X₁ _ _ hk)
          (fun k hk => by
            rw [hS', hA, show (Record.itemSlots Cat r X₁).length + Record.itemLen Cat r s.node + k =
              (Record.itemSlots Cat r (X₁ ++ [⟨s.key, some false, s.node⟩])).length + k by
                rw [itemSlots_append]; simp [Record.itemSlots],
              show X₁ ++ ⟨s.key, some false, s.node⟩ :: ⟨s.key, some true, s.node⟩ :: X₂ =
                (X₁ ++ [⟨s.key, some false, s.node⟩]) ++ ⟨s.key, some true, s.node⟩ :: X₂ by simp]
            exact itemSlots_getElem?_of_split Cat r _ _ _ hk)
          hkey hdual (fun kd₀ hk₀ => (hcls s (List.mem_cons_self ..) t ht).2 kd₀ hk₀) hyl
        exact ⟨_, hkd, hstep⟩
      · -- at an old occurrence: chained to an inherited one
        right
        obtain ⟨B', hB', hch⟩ := hBr.chain hQ hTB hg hgT
        obtain ⟨B₀, hB₀, rfl⟩ := hB'
        exact ⟨_, ⟨B₀, hII B₀ hB₀, rfl⟩, hch⟩
    · refine mgRun_caps hcu hinv hcl hdisj hq hn (ss := ss) (Z := s.list Cat r.program Z)
        (I₀ := fun B => ∃ B₀, I₀ B₀ ∧ B = shiftB (s.shift Cat r.program) B₀) (MgStep.stepState hs hf.1) hf.2
        (MgStep.length_list hf.1 hZ) (by rw [MgStep.list_map]; exact hM.2)
        (fun s' hs' => hcls s' (List.mem_cons_of_mem _ hs'))
        (by rw [MgStep.list_map, MgStep.list_map]; exact MgStep.slotOcc hSo hf.1)
        (by rw [MgStep.list_map]; exact MgStep.backRep hQ hs hf.1 hT hBk) ?_
      rintro B ⟨B₀, hB₀, rfl⟩
      exact .inl ⟨B₀, hII B₀ hB₀, rfl⟩

end Steps

/-- **An inherited occurrence after a row of steps** is an old one moved, or a bend of one closing. -/
theorem mgRunInh_cases {ws : WordProgram} {Q : ℕ} : ∀ {ss : List MgStep} {x : CExpr P.R.signature}
    {I : OccBlock → Prop} {B : OccBlock}, mgRunInh Cat ws Q ss x I B →
    (∃ B₀, I B₀ ∧ B = shiftB (mgRunShift Cat ws ss) B₀) ∨
    ∃ ss₁ s ss₂ t kd, ss = ss₁ ++ s :: ss₂ ∧ s.close = some t ∧ kd ∈ portOccs (Cat.plusProgram ws) Q t.2.1 ∧
      B = shiftB (mgRunShift Cat ws ss₂) (capBlock (Cat := Cat) (ws := ws) (Cat.rotO ws s.rot (mgRunE Cat ws ss₁ x)) t.1 kd)
  | [], _, _, _, h => .inl ⟨_, h, rfl⟩
  | s :: ss, x, I, B, h => by
    rcases mgRunInh_cases (ss := ss) h with ⟨B₁, hB₁, rfl⟩ | ⟨ss₁, s', ss₂, t, kd, rfl, ht, hk, rfl⟩
    · rcases hB₁ with ⟨B₀, hB₀, rfl⟩ | ⟨t, ht, kd, hk, rfl⟩
      · left
        refine ⟨B₀, hB₀, ?_⟩
        simp only [shiftB_shiftB, mgRunShift]
      · exact .inr ⟨[], s, ss, t, kd, rfl, ht, hk, rfl⟩
    · exact .inr ⟨s :: ss₁, s', ss₂, t, kd, rfl, ht, hk, rfl⟩

section Merged

variable {r R : Record} {fB fD mF n₀ : ℕ} {ss : List MgStep} {WB WD : List (ℕ × Bool)}
  (h : Record.MergeRun Cat K r R fB fD mF ss WB WD) (ho : Record.MergeRunOccs Cat K r R fB fD mF ss n₀ WB WD)
include h ho

theorem Record.MergeRun.cover0 :
    Record.SlotOcc Cat K r (WB ++ WD) ((Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.fst)
      ((Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.snd) := by
  have e1 : (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.fst =
      Record.readingSlots Cat r fB ++ Record.readingSlots Cat r fD := by
    unfold Record.facePairs
    rw [List.map_append, List.map_fst_zip (by simp [h.lB]), List.map_fst_zip (by simp [h.lD])]
  have e2 : (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.snd =
      (tgtL (Cat.plusProgram r.program) XB 0).map (WPos.content fB) ++
        (tgtL (Cat.plusProgram r.program) XD 0).map (WPos.content fD) := by
    unfold Record.facePairs
    rw [List.map_append, List.map_snd_zip (by simp [h.lB]), List.map_snd_zip (by simp [h.lD])]
  rw [e1, e2]
  exact ho.coverB.append ho.coverD

/-- **The occurrences at the target of the merged content** stand at sides of the merged reading or at old
occurrences. -/
theorem Record.MergeRun.track :
    Record.SlotOcc Cat K r (mgRunPorts ss (WB ++ WD)) (Record.readingSlots Cat R mF)
      ((Record.sbmPairs Cat K r fB fD ss).map Prod.snd) := by
  have := mgRun_slotOcc (h.cover0 ho) h.fits
  rw [h.slots]
  unfold Record.sbmPairs
  rw [mgRunL_map, mgRunL_map]
  exact this

omit ho in
theorem Record.MergeRun.back0 {q : ℕ} (hq : q < r.program.length) (hn : 0 < Record.itemLen Cat r q) :
    BackRep (Cat := Cat) (ws := r.program) (.tensor XB XD) (WB ++ WD) (Cat.flatAddr r.program q)
      (sbmInh0 Cat r.program XB XD (Cat.flatAddr r.program q))
      ((Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.snd) (Record.SlotOld Cat K r q) := by
  have e2 : (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.snd =
      (tgtL (Cat.plusProgram r.program) XB 0).map (WPos.content fB) ++
        (tgtL (Cat.plusProgram r.program) XD 0).map (WPos.content fD) := by
    unfold Record.facePairs
    rw [List.map_append, List.map_snd_zip (by simp [h.lB]), List.map_snd_zip (by simp [h.lD])]
  rw [e2]
  exact BackRep.tensor h.sB.2 (by rw [List.length_map, h.sB.2])
    (backRep_face (Cat := Cat) (K := K) (f := fB) hq hn) (backRep_face (Cat := Cat) (K := K) (f := fD) hq hn)

omit ho in
/-- **The old occurrences at the target of the merged content are chained to inherited ones.** -/
theorem Record.MergeRun.back {q : ℕ} (hq : q < r.program.length) (hn : 0 < Record.itemLen Cat r q) :
    BackRep (Cat := Cat) (ws := r.program) (sbmE Cat r.program XB XD ss) (mgRunPorts ss (WB ++ WD))
      (Cat.flatAddr r.program q)
      (fun B => ∃ B₀, sbmInh0 Cat r.program XB XD (Cat.flatAddr r.program q) B₀ ∧
        B = shiftB (mgRunShift Cat r.program ss) B₀)
      ((Record.sbmPairs Cat K r fB fD ss).map Prod.snd) (Record.SlotOld Cat K r q) := by
  have hQ : 0 < Cat.qLen r.program (Cat.flatAddr r.program q) := by
    have e : Cat.qLen r.program (Cat.flatAddr r.program q) = Record.itemLen Cat r q := (itemLen_eq_qLen hq).symm
    omega
  have := mgRun_backRep hQ h.state0 h.fits (by rw [List.length_map, h.pairs0]) (h.back0 hq hn)
  unfold Record.sbmPairs
  rw [mgRunL_map]
  exact this

/-- **Every occurrence of the merged content is inherited, at a bend, or chained to the target.** -/
theorem Record.MergeRun.fresh {q : ℕ} (hq : q < r.program.length) (hn : 0 < Record.itemLen Cat r q) :
    FreshRep (Cat := Cat) (ws := r.program) (sbmE Cat r.program XB XD ss)
      (mgRunInh Cat r.program (Cat.flatAddr r.program q) ss (.tensor XB XD)
        (sbmInh0 Cat r.program XB XD (Cat.flatAddr r.program q)))
      (mgRunPorts ss (WB ++ WD)) (Cat.flatAddr r.program q) := by
  have hQ : 0 < Cat.qLen r.program (Cat.flatAddr r.program q) := by
    have e : Cat.qLen r.program (Cat.flatAddr r.program q) = Record.itemLen Cat r q := (itemLen_eq_qLen hq).symm
    omega
  have f0 : FreshRep (Cat := Cat) (ws := r.program) (.tensor XB XD)
      (sbmInh0 Cat r.program XB XD (Cat.flatAddr r.program q)) (WB ++ WD) (Cat.flatAddr r.program q) :=
    FreshRep.tensor h.sB.2 (FreshRep.base XB WB _) (FreshRep.base XD WD _)
  refine mgRun_freshRep hQ h.state0 h.fits ?_ f0
  exact mgRun_caps ho.hcu ho.hinv ho.hcl ho.hdisj hq hn h.state0 h.fits h.pairs0 h.regions
    (fun s hs t ht => ⟨(ho.closes s hs t ht).1, (ho.closes s hs t ht).2.1 q hq⟩) (h.cover0 ho) (h.back0 hq hn)
    (fun _ hB => hB)

end Merged

end SymPlGH.Paper.Section14Record
