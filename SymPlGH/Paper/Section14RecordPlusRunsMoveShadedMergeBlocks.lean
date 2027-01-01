module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeOccs

/-!
# The chains of a merged content through a row of steps (Theorem 14.10, `The diagram`; Lemma 14.23)

The old occurrences move into the merged content (`Record.mergeFwdB`): an occurrence of one of the two contents to
its inherited occurrence (`sbmInhB`), an occurrence at a closed side to the bend of the first closing of its key
(`Record.sbmCap`). A step of an old chain from a content to a side stands at one occurrence at the old target, which
the row carries to the target after it as long as the side is not closed (`Record.MergeRun.carry`): to a kept side
it goes into a chain of the merged diagram (`Record.MergeRun.tgtStep`); to a closed side it is carried to the
closing, where it meets the bend (`Record.MergeRun.capStep`). The two sides of a step across a closed crossing go
to one bend (`Record.MergeRun.capSide`), and every old occurrence in the merged content is chained to an old one
moved forward (`Record.MergeRun.mergedBack`). Together: `Record.MergeRun.blocks` (`Record.FaceMergeBlocks`).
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

/-! ## Rows -/

theorem mgRunFits_append' {ws : WordProgram} {ss ss' : List MgStep} {W : List (ℕ × Bool)}
    (h₁ : MgRunFits Cat ws ss W) (h₂ : MgRunFits Cat ws ss' (mgRunPorts ss W)) : MgRunFits Cat ws (ss ++ ss') W := by
  induction ss generalizing W with
  | nil => exact h₂
  | cons s ss ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

theorem mgRunRegions_append' {r : Record} {ss ss' : List MgStep} {S : List (ℕ × ℕ × ℕ)}
    (h₁ : MgRunRegions Cat r ss S) (h₂ : MgRunRegions Cat r ss' (mgRunL Cat r.program ss S)) :
    MgRunRegions Cat r (ss ++ ss') S := by
  induction ss generalizing S with
  | nil => exact h₂
  | cons s ss ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

/-- **The first closing of a closed key.** -/
theorem mgRunGone_first : ∀ {ss : List MgStep} {κ : ℕ}, mgRunGone ss κ →
    ∃ ss₁ s ss₂, ss = ss₁ ++ s :: ss₂ ∧ s.Closes κ ∧ ¬ mgRunGone ss₁ κ
  | [], _, h => by obtain ⟨s, hs, -⟩ := h; simp at hs
  | s :: ss, κ, h => by
    by_cases hc : s.Closes κ
    · exact ⟨[], s, ss, rfl, hc, fun ⟨_, hs, _⟩ => by simp at hs⟩
    · have h' : mgRunGone ss κ := by
        rcases mgRunGone_cons.mp h with h1 | h1
        · exact absurd h1 hc
        · exact h1
      obtain ⟨ss₁, s', ss₂, rfl, hc', hn⟩ := mgRunGone_first (ss := ss) h'
      refine ⟨s :: ss₁, s', ss₂, rfl, hc', fun hg => ?_⟩
      rcases mgRunGone_cons.mp hg with h1 | h1
      · exact hc h1
      · exact hn h1

/-- **A closed key is closed once**: no closing before it names its key. -/
theorem mgRun_keys_first {ss₁ ss₂ : List MgStep} {s : MgStep} {t : List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)}
    (hk : (((ss₁ ++ s :: ss₂).filter fun s => s.close.isSome).map MgStep.key).Nodup) (ht : s.close = some t) :
    ¬ mgRunGone ss₁ s.key := by
  rintro ⟨s₀, hs₀, ⟨t₀, ht₀⟩, he⟩
  rw [List.filter_append, List.filter_cons, ht, Option.isSome_some, if_pos rfl, List.map_append, List.map_cons]
    at hk
  have hm : s.key ∈ (ss₁.filter fun s => s.close.isSome).map MgStep.key :=
    List.mem_map.mpr ⟨s₀, List.mem_filter.mpr ⟨hs₀, by rw [ht₀]; rfl⟩, he⟩
  exact (List.nodup_append.mp hk).2.2 _ hm _ (List.mem_cons_self ..) rfl

theorem sbmCap_append {r : Record} {κ : ℕ} : ∀ {ss₁ ss₂ : List MgStep} {x : CExpr P.R.signature} {q c off : ℕ}
    {rev : Bool}, ¬ mgRunGone ss₁ κ →
    Record.sbmCap Cat r (ss₁ ++ ss₂) x q κ c off rev = Record.sbmCap Cat r ss₂ (mgRunE Cat r.program ss₁ x) q κ c off rev
  | [], _, _, _, _, _, _, _ => rfl
  | s :: ss₁, ss₂, x, q, c, off, rev, hg => by
    have hg' : ¬ mgRunGone ss₁ κ := fun h => hg (mgRunGone_cons.mpr (.inr h))
    have hns : ¬ s.Closes κ := fun hc => hg (mgRunGone_cons.mpr (.inl hc))
    have e : Record.sbmCap Cat r (s :: (ss₁ ++ ss₂)) x q κ c off rev =
        Record.sbmCap Cat r (ss₁ ++ ss₂) (s.exp Cat r.program x) q κ c off rev := by
      simp only [Record.sbmCap]
      cases hc : s.close with
      | none => rfl
      | some t =>
        have hk : s.key ≠ κ := fun he => hns ⟨⟨t, hc⟩, he⟩
        simp [hk]
    rw [List.cons_append, e]
    exact sbmCap_append (ss₁ := ss₁) hg'

theorem sbmCap_closes {r : Record} {κ : ℕ} {s : MgStep} {ss₂ : List MgStep} {x : CExpr P.R.signature}
    {t : List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)} (ht : s.close = some t) (hk : s.key = κ) (q c off : ℕ)
    (rev : Bool) :
    Record.sbmCap Cat r (s :: ss₂) x q κ c off rev = shiftB (mgRunShift Cat r.program ss₂)
      (capBlock (Cat := Cat) (ws := r.program) (Cat.rotO r.program s.rot x) t.1
        (capBend (Record.itemLen Cat r s.node) (Record.itemLen Cat r q) c nearSide (off, rev))) := by
  unfold Record.sbmCap
  rw [ht]
  simp [hk]

/-! ## The steps of old chains -/

section Blocks

variable {r R : Record} {fB fD mF n₀ : ℕ} {ss : List MgStep} {WB WD : List (ℕ × Bool)}
  (h : Record.MergeRun Cat K r R fB fD mF ss WB WD)
include h

/-- **The old occurrence at the target, at its place in the ports of the two faces**, for a step to a side. -/
theorem Record.MergeRun.old_target_place {q : ℕ} (hq : q < r.program.length) (hn : 0 < Record.itemLen Cat r q)
    {fx : ℕ} (hfx : fx = fB ∨ fx = fD) {B : OccBlock} {κ c off : ℕ} {rev : Bool}
    (hB : Record.WBlockAt Cat K r q (.content fx B))
    (hst : Record.WStep Cat K r q (.content fx B) (.side κ c off rev)) :
    ∃ L w R' kd, WB ++ WD = L ++ w :: R' ∧
      kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w ∧
      ∀ p < Record.itemLen Cat r q,
        (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD)[Cat.pLen r.program L +
          Cat.occPos r.program (Cat.flatAddr r.program q) kd p]? =
          some ((κ, c, occPos (Record.itemLen Cat r q) (off, rev) p),
            .content fx (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p)) := by
  set Q := Cat.flatAddr r.program q
  set n := Record.itemLen Cat r q
  have hqn : Cat.qLen r.program Q = n := (itemLen_eq_qLen hq).symm
  have hQ : 0 < Cat.qLen r.program Q := by omega
  obtain ⟨base, hbase⟩ := h.keyed fx hfx κ c
  have hjf : ∀ p < n, ∃ b, (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx)) 0)[
      base + occPos n (off, rev) p]? = some (blockLetter (Cat.plusProgram r.program) Q B p, b) ∧
      (Record.readingSlots Cat r fx)[base + occPos n (off, rev) p]? = some (κ, c, occPos n (off, rev) p) := by
    intro p hp
    obtain ⟨-, j, b, h1, h2⟩ := hst p hp
    have hj := hbase j _ h2
    subst hj
    exact ⟨b, h1, h2⟩
  have htg : ∀ p < Cat.qLen r.program Q, (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx)) 0)[
      base + occPos n (off, rev) p]? = some (blockLetter (Cat.plusProgram r.program) Q B p) := by
    intro p hp
    obtain ⟨b, h1, -⟩ := hjf p (lt_of_lt_of_eq hp hqn)
    simp only [tgtL, List.getElem?_map, h1]; rfl
  have hadj : AdjPlaces (Cat.qLen r.program Q) fun p => base + occPos n (off, rev) p := by
    intro p hp
    simp only [occPos]
    cases rev <;> simp <;> omega
  obtain ⟨L, w, R', kd, hTB, hpos⟩ := h.tgtCov fx hfx q hq B hB.2 hQ _ hadj htg
  obtain ⟨hWfx, hk, -, -⟩ := hTB
  have hpair : ∀ p < n, (Record.facePairs Cat K r fx)[Cat.pLen r.program L + Cat.occPos r.program Q kd p]? =
      some ((κ, c, occPos n (off, rev) p), .content fx (blockLetter (Cat.plusProgram r.program) Q B p)) := by
    intro p hp
    obtain ⟨b, h1, h2⟩ := hjf p hp
    rw [hpos p (lt_of_lt_of_eq hp hqn.symm)]
    exact facePairs_at h2 h1
  have hpl : ∀ p < n, Cat.occPos r.program Q kd p < Cat.plen r.program w := fun p hp => by
    rw [← occPos_itemLen hq]; exact occPos_lt_plen hq hk hp
  rcases hfx with rfl | rfl
  · simp only [if_true] at hWfx
    obtain ⟨hW, hi⟩ := append_place_left (Cat := Cat) (ws := r.program) (W₂ := WD) (T₁ := Record.facePairs Cat K r fx)
      (T₂ := Record.facePairs Cat K r fD) h.pairsB hWfx
    exact ⟨L, w, R' ++ WD, kd, hW, hk, fun p hp => by rw [hi _ (hpl p hp)]; exact hpair p hp⟩
  · simp only [Ne.symm h.fB_ne, if_false] at hWfx
    obtain ⟨hW, hi⟩ := append_place_right (Cat := Cat) (ws := r.program) (W₁ := WB) (T₁ := Record.facePairs Cat K r fB)
      (T₂ := Record.facePairs Cat K r fx) h.pairsB hWfx
    exact ⟨WB ++ L, w, R', kd, hW, hk, fun p hp => by rw [hi _ (hpl p hp)]; exact hpair p hp⟩

/-- One old occurrence of one of the two contents, at the target of the juxtaposition. -/
theorem Record.MergeRun.single0 {q : ℕ} (hq : q < r.program.length) (hn : 0 < Record.itemLen Cat r q)
    {fx : ℕ} (hfx : fx = fB ∨ fx = fD) {B : OccBlock} (hB : Record.WBlockAt Cat K r q (.content fx B)) :
    BackRep (Cat := Cat) (ws := r.program) (.tensor XB XD) (WB ++ WD) (Cat.flatAddr r.program q)
      (· = if fx = fB then B else shiftB (leafCount XB) B)
      ((Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.snd)
      (· = fun p => .content fx (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p)) := by
  set Q := Cat.flatAddr r.program q
  have hQ : 0 < Cat.qLen r.program Q := by
    have e : Cat.qLen r.program Q = Record.itemLen Cat r q := (itemLen_eq_qLen hq).symm
    omega
  set g : ℕ → WPos := fun p => .content fx (blockLetter (Cat.plusProgram r.program) Q B p)
  have e2 : (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.snd =
      (tgtL (Cat.plusProgram r.program) XB 0).map (WPos.content fB) ++
        (tgtL (Cat.plusProgram r.program) XD 0).map (WPos.content fD) := by
    unfold Record.facePairs
    rw [List.map_append, List.map_snd_zip (by simp [h.lB]), List.map_snd_zip (by simp [h.lD])]
  rw [e2]
  have single : ∀ (W : List (ℕ × Bool)),
      BackRep (Cat := Cat) (ws := r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx)) W Q (· = B)
        ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx)) 0).map (WPos.content fx))
        (· = g) := by
    intro W
    refine backRep_single hB.2 fun L' w' R'' kd' _ _ hT p hp => ?_
    have := hT p hp
    rw [List.getElem?_map] at this
    obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp this
    simp only [g, WPos.content.injEq, true_and] at he
    rw [hu, he]
  have none_ : ∀ f, f ≠ fx → ∀ (W : List (ℕ × Bool)),
      BackRep (Cat := Cat) (ws := r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) W Q (fun _ => False)
        ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).map (WPos.content f))
        (· = g) := by
    intro f hf W
    refine backRep_none hQ fun j hj => ?_
    rw [List.getElem?_map] at hj
    obtain ⟨u, -, he⟩ := Option.map_eq_some_iff.mp hj
    simp only [g, WPos.content.injEq] at he
    exact hf he.1
  have hl : (tgtL (Cat.plusProgram r.program) XB 0).length = Cat.pLen r.program WB := h.sB.2
  have hT1 : ((tgtL (Cat.plusProgram r.program) XB 0).map (WPos.content fB)).length = Cat.pLen r.program WB := by
    rw [List.length_map, hl]
  rcases hfx with rfl | rfl
  · refine (BackRep.tensor hl hT1 (single WB) (none_ fD (Ne.symm h.fB_ne) WD)).mono fun X hX => ?_
    rcases hX with rfl | ⟨B₀, hF, -⟩
    · simp
    · exact hF.elim
  · refine (BackRep.tensor hl hT1 (none_ fB h.fB_ne WB) (single WD)).mono fun X hX => ?_
    rcases hX with hF | ⟨B₀, rfl, rfl⟩
    · exact hF.elim
    · simp [Ne.symm h.fB_ne]

/-- **An old occurrence at a step to a side not yet closed, carried through a row** (see the head of the file). -/
theorem Record.MergeRun.carry {ss' : List MgStep} (hf' : MgRunFits Cat r.program ss' (WB ++ WD))
    (hM' : MgRunRegions Cat r ss' ((Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.fst))
    {q : ℕ} (hq : q < r.program.length) (hn : 0 < Record.itemLen Cat r q) {fx : ℕ} (hfx : fx = fB ∨ fx = fD)
    {B : OccBlock} {κ c off : ℕ} {rev : Bool} (hB : Record.WBlockAt Cat K r q (.content fx B))
    (hst : Record.WStep Cat K r q (.content fx B) (.side κ c off rev)) (hg : ¬ mgRunGone ss' κ) :
    ∃ L w R' kd TB, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w ∧
      mgRunPorts ss' (WB ++ WD) = L ++ w :: R' ∧
      (∀ p < Record.itemLen Cat r q, (mgRunL Cat r.program ss'
          (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD))[Cat.pLen r.program L +
            Cat.occPos r.program (Cat.flatAddr r.program q) kd p]? =
          some ((κ, c, occPos (Record.itemLen Cat r q) (off, rev) p),
            .content fx (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p))) ∧
      TgtBlockAt (Cat := Cat) (ws := r.program) (mgRunE Cat r.program ss' (.tensor XB XD))
        (mgRunPorts ss' (WB ++ WD)) (Cat.flatAddr r.program q) TB L w R' kd ∧
      ChainO Cat r.program (mgRunE Cat r.program ss' (.tensor XB XD)) 0 (Cat.flatAddr r.program q) TB
        (sbmInhB Cat r.program fB XB ss' fx B) := by
  set Q := Cat.flatAddr r.program q
  set n := Record.itemLen Cat r q
  have hqn : Cat.qLen r.program Q = n := (itemLen_eq_qLen hq).symm
  have hQ : 0 < Cat.qLen r.program Q := by omega
  obtain ⟨L₀, w, R₀, kd, hW₀, hk, hpair⟩ := h.old_target_place hq hn hfx hB hst
  have hpl : ∀ p < n, Cat.occPos r.program Q kd p < Cat.plen r.program w := fun p hp => by
    rw [← occPos_itemLen hq]; exact occPos_lt_plen hq hk hp
  obtain ⟨L₁, R₁, hW₁, h1⟩ := mgRun_place (Cat := Cat) (r := r) hf' h.pairs0 hW₀ hM' (hpl 0 hn)
    (fun z hz => by
      rw [hpair 0 hn] at hz
      cases hz
      exact hg)
  have hZp : ∀ p < n, (mgRunL Cat r.program ss' (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD))[
      Cat.pLen r.program L₁ + Cat.occPos r.program Q kd p]? = some ((κ, c, occPos n (off, rev) p),
        .content fx (blockLetter (Cat.plusProgram r.program) Q B p)) := fun p hp => by
    rw [h1 _ (hpl p hp)]; exact hpair p hp
  have hb := mgRun_backRep hQ h.state0 hf' (by rw [List.length_map, h.pairs0]) (h.single0 hq hn hfx hB)
  rw [← mgRunL_map] at hb
  obtain ⟨TB, hTB, B', ⟨B₀, rfl, rfl⟩, hch⟩ := hb L₁ w R₁ kd _ hW₁ hk rfl (fun p hp => by
    rw [List.getElem?_map, hZp p (lt_of_lt_of_eq hp hqn)]; rfl)
  exact ⟨L₁, w, R₁, kd, TB, hk, hW₁, hZp, hTB, by unfold sbmInhB; exact hch⟩

/-- A chain inside the merged content is a chain of the merged diagram. -/
theorem Record.MergeRun.chainO_wChain {q : ℕ} {B B' : OccBlock}
    (hch : ChainO Cat r.program (sbmE Cat r.program XB XD ss) 0 (Cat.flatAddr r.program q) B B') :
    Record.WChainLinked Cat K R q (.content mF B) (.content mF B') := by
  refine wChain_of_chainLinked Cat K h.mF_lt ?_
  rw [h.tag, h.prog]
  exact ChainO.chainLinked hch

/-- **A step from an old content to a kept side, after the merge.** -/
theorem Record.MergeRun.tgtStep {q : ℕ} (hq : q < r.program.length) (hn : 0 < Record.itemLen Cat r q) {fx : ℕ}
    (hfx : fx = fB ∨ fx = fD) {B : OccBlock} {κ c off : ℕ} {rev : Bool} (hg : ¬ mgRunGone ss κ)
    (hB : Record.WBlockAt Cat K r q (.content fx B)) (hS : Record.WBlockAt Cat K r q (.side κ c off rev))
    (hst : Record.WStep Cat K r q (.content fx B) (.side κ c off rev)) :
    Record.WChainLinked Cat K R q (.content mF (sbmInhB Cat r.program fB XB ss fx B)) (.side κ c off rev) := by
  set Q := Cat.flatAddr r.program q
  set n := Record.itemLen Cat r q
  have hqn : Cat.qLen r.program Q = n := (itemLen_eq_qLen hq).symm
  obtain ⟨L, w, R', kd, TB, hk, hW, hZp, hTB, hch⟩ := h.carry h.fits h.regions hq hn hfx hB hst hg
  obtain ⟨-, -, hTBo, hlet⟩ := hTB
  have hlenR : Record.itemLen Cat R q = n := by rw [itemLen_of_program Cat h.prog]
  have hBR : Record.WBlockAt Cat K R q (.content mF TB) := by
    refine ⟨h.mF_lt, ?_⟩
    rw [h.tag, h.prog]; exact hTBo
  have hSR : Record.WBlockAt Cat K R q (.side κ c off rev) := by
    rw [wBlockAt_side_iff] at hS ⊢
    exact ((h.kept κ hg).sideOcc q c (off, rev)).mpr hS
  have hstep : Record.WStep Cat K R q (.content mF TB) (.side κ c off rev) := by
    intro p hp
    rw [hlenR] at hp
    have hl := hlet p (lt_of_lt_of_eq hp hqn.symm)
    simp only [tgtL, List.getElem?_map] at hl
    obtain ⟨⟨u, b⟩, hu, he⟩ := Option.map_eq_some_iff.mp hl
    simp only at he
    subst he
    refine ⟨h.mF_lt, Cat.pLen r.program L + Cat.occPos r.program Q kd p, b, ?_, ?_⟩
    · show (runTgt (Cat.plusProgram R.program) (Record.nodeTagged Cat K R (Record.faceContent R mF)) 0)[_]? = _
      rw [h.tag, h.prog]
      exact hu
    · show (Record.readingSlots Cat R mF)[_]? = some (κ, c, if rev then off + Record.itemLen Cat R q - 1 - p else off + p)
      rw [hlenR, h.slots, List.getElem?_map]
      unfold Record.sbmPairs
      rw [hZp p hp]; rfl
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h.chainO_wChain hch))
    (Relation.EqvGen.rel _ _ ⟨hBR, hSR, hstep⟩)

/-- **A step inside one of the two contents is a step of the merged diagram.** -/
theorem Record.MergeRun.inhStep {q : ℕ} {fx : ℕ} (hfx : fx = fB ∨ fx = fD) {B B' : OccBlock}
    (hB : Record.WBlockAt Cat K r q (.content fx B)) (hB' : Record.WBlockAt Cat K r q (.content fx B'))
    (hst : Record.WStep Cat K r q (.content fx B) (.content fx B')) :
    Record.WChainLinked Cat K R q (.content mF (sbmInhB Cat r.program fB XB ss fx B))
      (.content mF (sbmInhB Cat r.program fB XB ss fx B')) := by
  obtain ⟨-, hs⟩ := hst
  obtain ⟨o, hE, he⟩ : ∃ o, Embeds (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx)) o
      (sbmE Cat r.program XB XD ss) ∧ ∀ X, sbmInhB Cat r.program fB XB ss fx X = shiftB o X := by
    rcases hfx with rfl | rfl
    · refine ⟨0 + mgRunShift Cat r.program ss, (embeds_tensor_left _ _).trans (embeds_mgRunE ss _), fun X => ?_⟩
      simp [sbmInhB, shiftB]
    · refine ⟨leafCount XB + mgRunShift Cat r.program ss, (embeds_tensor_right _ _).trans (embeds_mgRunE ss _),
        fun X => ?_⟩
      simp only [sbmInhB, Ne.symm h.fB_ne, if_false, shiftB_shiftB]
  rw [he, he]
  refine Relation.EqvGen.rel _ _ ⟨⟨h.mF_lt, ?_⟩, ⟨h.mF_lt, ?_⟩, rfl, ?_⟩
  · rw [h.tag, h.prog]; exact hE.occAt hB.2
  · rw [h.tag, h.prog]; exact hE.occAt hB'.2
  · rw [h.tag, h.prog]; exact hE.chainStep hs

variable (ho : Record.MergeRunOccs Cat K r R fB fD mF ss n₀ WB WD)
include ho

/-- **A step from an old content to a closed side, after the merge.** -/
theorem Record.MergeRun.capStep {q : ℕ} (hq0 : q < n₀) (hn : 0 < Record.itemLen Cat r q) {fx : ℕ}
    (hfx : fx = fB ∨ fx = fD) {B : OccBlock} {κ c off : ℕ} {rev : Bool} (hg : mgRunGone ss κ)
    (hB : Record.WBlockAt Cat K r q (.content fx B)) (hS : Record.WBlockAt Cat K r q (.side κ c off rev))
    (hst : Record.WStep Cat K r q (.content fx B) (.side κ c off rev)) :
    Record.WChainLinked Cat K R q (.content mF (sbmInhB Cat r.program fB XB ss fx B))
      (.content mF (Record.sbmCap Cat r ss (.tensor XB XD) q κ c off rev)) := by
  have hq : q < r.program.length := lt_of_lt_of_le hq0 ho.n₀_le
  set Q := Cat.flatAddr r.program q
  set n := Record.itemLen Cat r q
  have hqn : Cat.qLen r.program Q = n := (itemLen_eq_qLen hq).symm
  set Z₀ := Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD with hZ₀
  set E₀ : CExpr P.R.signature := .tensor XB XD with hE₀
  obtain ⟨ss₁, s, ss₂, hss, ⟨⟨t, ht⟩, hκ⟩, hfirst⟩ := mgRunGone_first hg
  have hsm : s ∈ ss := by rw [hss]; simp
  -- the row up to the rotation of the closing step
  set s' : MgStep := ⟨s.rot, none, s.key, s.node⟩ with hs'
  have hfa := h.fits
  rw [hss] at hfa
  obtain ⟨hf₁, hf₂⟩ := mgRunFits_append hfa
  have hra := h.regions
  rw [hss] at hra
  obtain ⟨hr₁, hr₂⟩ := mgRunRegions_append hra
  have hfr : MgRunFits Cat r.program (ss₁ ++ [s']) (WB ++ WD) :=
    mgRunFits_append' hf₁ ⟨⟨hf₂.1.1, fun t' h' => (by cases h')⟩, trivial⟩
  have hrr : MgRunRegions Cat r (ss₁ ++ [s']) (Z₀.map Prod.fst) :=
    mgRunRegions_append' hr₁ ⟨fun t' h' => (by cases h'), trivial⟩
  have hgr : ¬ mgRunGone (ss₁ ++ [s']) κ := by
    intro hg'
    rcases mgRunGone_append.mp hg' with h1 | ⟨s₀, hs₀, ⟨t₀, ht₀⟩, -⟩
    · exact hfirst h1
    · simp only [List.mem_singleton] at hs₀
      subst hs₀
      cases ht₀
  obtain ⟨L, w, R', kd, TB, hk, hW, hZp, hTB, hch⟩ := h.carry hfr hrr hq hn hfx hB hst hgr
  -- the stage
  set x₁ := mgRunE Cat r.program ss₁ E₀ with hx₁
  have eE : mgRunE Cat r.program (ss₁ ++ [s']) E₀ = Cat.rotO r.program s.rot x₁ := by rw [mgRunE_append]; rfl
  have eW : mgRunPorts (ss₁ ++ [s']) (WB ++ WD) = rotOPorts s.rot (mgRunPorts ss₁ (WB ++ WD)) := by
    rw [mgRunPorts_append]; rfl
  have eZ : mgRunL Cat r.program (ss₁ ++ [s']) Z₀ =
      (mgRunL Cat r.program ss₁ Z₀).rotate (Cat.rotOLen r.program s.rot) := by
    rw [mgRunL_append]; rfl
  rw [eE, eW] at hTB
  rw [eE] at hch
  rw [eW] at hW
  rw [eZ] at hZp
  -- the closed crossing
  have hside : Record.SideOcc Cat r q κ c (off, rev) := (wBlockAt_side_iff Cat K r q κ c off rev).mp hS
  obtain ⟨hcr, hy⟩ := ho.closes s hsm t ht
  rw [hκ] at hcr hy
  have hcrossκ : ∀ p', ((κ, p') ∈ Record.crossingItems r ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r) →
      p' = s.node := by
    rintro p' (h1 | ⟨d, h1⟩)
    · exact ho.hcu _ _ _ h1 hcr
    · exact (ho.hdisj _ _ _ _ hcr h1).elim
  have hc : c = 0 ∨ c = 1 := by
    rcases hside.1 with ⟨p', hp', hc2⟩ | ⟨p', d, hp', -⟩
    · omega
    · exact (ho.hdisj _ _ _ _ hcr hp').elim
  obtain ⟨v, hv⟩ := ho.hinv _ _ hcr
  have hdual' : Record.sideDual r κ nearSide = !Record.sideDual r κ farSide := by
    unfold Record.sideDual; rw [hv]; simp [farSide, nearSide]
  have hk0 : occPos n (off, rev) 0 < Record.itemLen Cat r s.node := by
    obtain ⟨-, p', hp', hsd⟩ := hside
    rw [hcrossκ p' hp'] at hsd
    have := occPos_lt_plen hq hsd hn
    rwa [plen_flatAddr_itemLen (ho.hcl _ _ hcr)] at this
  have hp₀l := ho.hcl _ _ hcr
  -- the closing step
  obtain ⟨X₁, X₂, -, hS₀, hA, hm⟩ := hr₂.1 t ht
  rw [hκ] at hS₀ hm
  set Zr := (mgRunL Cat r.program ss₁ Z₀).rotate (Cat.rotOLen r.program s.rot) with hZr
  have hS₀' : Zr.map Prod.fst =
      Record.itemSlots Cat r (X₁ ++ ⟨κ, some false, s.node⟩ :: ⟨κ, some true, s.node⟩ :: X₂) := by
    rw [hZr, List.map_rotate, mgRunL_map]; exact hS₀
  obtain ⟨A, y, Bp⟩ := t
  simp only at hA hm
  have h2m : (Record.itemSlots Cat r [⟨κ, some false, s.node⟩, ⟨κ, some true, s.node⟩]).length =
      Record.itemLen Cat r s.node + Record.itemLen Cat r s.node := by simp [Record.itemSlots]
  have hyl : Cat.plen r.program y = Record.itemLen Cat r s.node := by omega
  obtain ⟨M, hWM, hMl⟩ := hf₂.1.2 _ ht
  simp only at hWM hMl
  have hnd5 : (Zr.map Prod.fst).Nodup := by
    rw [hZr, List.map_rotate]
    refine ((List.rotate_perm _ _).nodup_iff).mpr ?_
    rw [mgRunL_map]; exact nodup_mgRunL ho.hnd
  have hslot0 : (Zr.map Prod.fst)[Cat.pLen r.program L + Cat.occPos r.program Q kd 0]? =
      some (κ, c, occPos n (off, rev) 0) := by
    rw [List.getElem?_map, hZp 0 hn]; rfl
  have hpl := closed_place' hnd5 hS₀' hslot0 hc hk0
  rw [← hA] at hpl
  have hw0 : Cat.occPos r.program Q kd 0 < Cat.plen r.program w := by
    rw [← occPos_itemLen hq]; exact occPos_lt_plen hq hk hn
  obtain ⟨L', R'', hL, hM'⟩ : ∃ L' R'', L = A ++ L' ∧ M = L' ++ w :: R'' := by
    rcases three_split (hWM.symm.trans hW) with ⟨a, ha⟩ | hmid | ⟨L'', hLL, -⟩
    · exfalso
      have : Cat.pLen r.program L + Cat.plen r.program w ≤ Cat.pLen r.program A := by
        rw [ha, pLen_append, pLen_cons_place]; omega
      omega
    · exact hmid
    · exfalso
      have : Cat.pLen r.program A + Cat.pLen r.program M ≤ Cat.pLen r.program L := by
        rw [hLL, pLen_append, pLen_append]; omega
      omega
  obtain ⟨-, -, hTBo, hlet⟩ := hTB
  obtain ⟨-, hkd', hstep⟩ := capStep_of_side (Cat := Cat) (r := r) (Cat.rotO r.program s.rot x₁) (A := A) (M := M)
    (B := Bp) (y := y) (S := Zr.map Prod.fst) (p := s.node) (q := q) (κ := κ) (c₁ := nearSide) (c₂ := farSide)
    (c := c) hp₀l hq hn ⟨hWM.symm.trans hW, hk, hTBo, hlet⟩ hL hM' hside
    (fun p hp => by rw [occPos_itemLen hq, List.getElem?_map, hZp p hp]; rfl)
    (by rw [hMl, hyl])
    (fun k hk => by rw [hS₀', hA]; exact itemSlots_getElem?_of_split Cat r X₁ _ _ hk)
    (fun k hk => by
      rw [hS₀', hA, show (Record.itemSlots Cat r X₁).length + Record.itemLen Cat r s.node + k =
        (Record.itemSlots Cat r (X₁ ++ [⟨κ, some false, s.node⟩])).length + k by
          rw [itemSlots_append]; simp [Record.itemSlots],
        show X₁ ++ ⟨κ, some false, s.node⟩ :: ⟨κ, some true, s.node⟩ :: X₂ =
          (X₁ ++ [⟨κ, some false, s.node⟩]) ++ ⟨κ, some true, s.node⟩ :: X₂ by simp]
      exact itemSlots_getElem?_of_split Cat r _ _ _ hk)
    hcrossκ hdual' (fun kd₀ hk₀ => hy.1 q hq kd₀ hk₀) hyl
  -- inside the merged content
  have hsE : s.exp Cat r.program x₁ = .comp (Cat.rotO r.program s.rot x₁) (Cat.capStepM r.program A y Bp) := by
    unfold MgStep.exp; rw [ht]; rfl
  have hfin : sbmE Cat r.program XB XD ss = mgRunE Cat r.program ss₂ (s.exp Cat r.program x₁) := by
    unfold sbmE; rw [hss, mgRunE_append]; rfl
  have hE : Embeds (Cat.plusProgram r.program) (s.exp Cat r.program x₁) (mgRunShift Cat r.program ss₂)
      (sbmE Cat r.program XB XD ss) := by
    rw [hfin]; exact embeds_mgRunE ss₂ _
  have hE' : Embeds (Cat.plusProgram r.program) (Cat.rotO r.program s.rot x₁) (0 + mgRunShift Cat r.program ss₂)
      (sbmE Cat r.program XB XD ss) :=
    (embeds_comp_left (W := Cat.plusProgram r.program) (Cat.rotO r.program s.rot x₁) (Cat.capStepM r.program A y Bp)).trans
      (by rw [← hsE]; exact hE)
  rw [Nat.zero_add] at hE'
  have e1 : shiftB (mgRunShift Cat r.program ss₂) (sbmInhB Cat r.program fB XB (ss₁ ++ [s']) fx B) =
      sbmInhB Cat r.program fB XB ss fx B := by
    unfold sbmInhB
    rw [shiftB_shiftB, hss, mgRunShift_append, mgRunShift_append]
    simp only [mgRunShift, MgStep.shift, s']
    congr 1; omega
  have e2 : Record.sbmCap Cat r ss E₀ q κ c off rev = shiftB (mgRunShift Cat r.program ss₂)
      (capBlock (Cat := Cat) (ws := r.program) (Cat.rotO r.program s.rot x₁) A
        (capBend (Record.itemLen Cat r s.node) (Record.itemLen Cat r q) c nearSide (off, rev))) := by
    rw [hss, sbmCap_append hfirst, sbmCap_closes ht hκ]
  have c1 := hE'.chainLinked (ChainO.chainLinked hch)
  rw [e1] at c1
  have hcapE := hE.occAt (show OccAt (Cat.plusProgram r.program) (s.exp Cat r.program x₁) Q _ by
    rw [hsE]; exact occAtO_capBlock (Cat := Cat) _ A y Bp hkd')
  have hsE' := hE.chainStep (show ChainStep (Cat.plusProgram r.program) (s.exp Cat r.program x₁) Q TB _ by
    rw [hsE]; exact Or.inr hstep)
  rw [← e2] at hcapE hsE'
  have hTBE' : OccAt (Cat.plusProgram r.program) (sbmE Cat r.program XB XD ss) Q
      (shiftB (mgRunShift Cat r.program ss₂) TB) :=
    hE.occAt (show OccAt (Cat.plusProgram r.program) (s.exp Cat r.program x₁) Q TB by
      rw [hsE]; exact OccAtO.comp_left hTBo)
  refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (wChain_of_chainLinked Cat K h.mF_lt
    (by rw [h.tag, h.prog]; exact c1))) (Relation.EqvGen.rel _ _ ⟨⟨h.mF_lt, ?_⟩, ⟨h.mF_lt, ?_⟩, rfl, ?_⟩)
  · rw [h.tag, h.prog]; exact hTBE'
  · rw [h.tag, h.prog]; exact hcapE
  · rw [h.tag, h.prog]; exact hsE'

/-- **A step across a closed crossing goes to one occurrence at the bend.** -/
theorem Record.MergeRun.capSide {q : ℕ} (hq : q < r.program.length) (hn : 0 < Record.itemLen Cat r q)
    {κ c off c' off' : ℕ} {rev rev' : Bool} (hg : mgRunGone ss κ)
    (hB : Record.WBlockAt Cat K r q (.side κ c off rev)) (hB' : Record.WBlockAt Cat K r q (.side κ c' off' rev'))
    (hst : Record.WStep Cat K r q (.side κ c off rev) (.side κ c' off' rev')) :
    Record.sbmCap Cat r ss (.tensor XB XD) q κ c off rev = Record.sbmCap Cat r ss (.tensor XB XD) q κ c' off' rev' := by
  set n := Record.itemLen Cat r q
  set Q := Cat.flatAddr r.program q
  have hqn : ((Cat.plusProgram r.program).word Q).length = n := by
    rw [Cat.word_flatAddr _ _ hq]; rfl
  obtain ⟨ss₁, s, ss₂, hss, ⟨⟨t, ht⟩, hκ⟩, hfirst⟩ := mgRunGone_first hg
  have hsm : s ∈ ss := by rw [hss]; simp
  obtain ⟨hcr, -⟩ := ho.closes s hsm t ht
  rw [hκ] at hcr
  rw [hss, sbmCap_append hfirst, sbmCap_append hfirst, sbmCap_closes ht hκ, sbmCap_closes ht hκ]
  obtain ⟨-, hj0⟩ := hst 0 hn
  rcases hj0 with ⟨p₁, hp₁, rfl, rfl, -, -⟩ | ⟨p₁, d, hp₁, -, -, -⟩
  swap
  · exact (ho.hdisj _ _ _ _ hcr hp₁).elim
  have hpp : p₁ = s.node := ho.hcu _ _ _ hp₁ hcr
  subst hpp
  set m := Record.itemLen Cat r s.node
  have hmir : ∀ p < n, occPos n (off', rev') p = m - 1 - occPos n (off, rev) p := by
    intro p hp
    obtain ⟨-, hj⟩ := hst p hp
    rcases hj with ⟨p₂, hp₂, -, -, -, he⟩ | ⟨p₂, d, -, h1, -, -⟩
    · rw [ho.hcu _ _ _ hp₂ hp₁] at he
      simpa [Record.wLetter, occPos] using he
    · exact absurd h1 (by simp)
  have hmlt : ∀ p < n, occPos n (off, rev) p < m := by
    intro p hp
    obtain ⟨-, hj⟩ := hst p hp
    rcases hj with ⟨p₂, hp₂, -, -, hk, -⟩ | ⟨p₂, d, -, h1, -, -⟩
    · rw [ho.hcu _ _ _ hp₂ hp₁] at hk
      simpa [Record.wLetter, occPos] using hk
    · exact absurd h1 (by simp)
  obtain ⟨v, hv⟩ := ho.hinv _ _ hp₁
  have hsd0 : Record.sideDual r κ 0 = !v := by simp [Record.sideDual, hv]
  have hsd1 : Record.sideDual r κ 1 = v := by simp [Record.sideDual, hv]
  have hcross : ∀ {p₂ : ℕ}, ((κ, p₂) ∈ Record.crossingItems r ∨ ∃ d, (κ, p₂, d) ∈ Record.readoutItems r) →
      p₂ = s.node := by
    intro p₂ hp₂
    rcases hp₂ with h1 | ⟨d, h1⟩
    · exact ho.hcu _ _ _ h1 hp₁
    · exact (ho.hdisj _ _ _ _ hp₁ h1).elim
  obtain ⟨-, p₂, hp₂, hk⟩ := hB
  obtain ⟨-, p₃, hp₃, hk'⟩ := hB'
  rw [hcross hp₂, hsd0] at hk
  rw [hcross hp₃, hsd1] at hk'
  have hp₁l := ho.hcl _ _ hp₁
  have hpl : Cat.plen r.program (Cat.flatAddr r.program s.node, v) = m := plen_flatAddr_itemLen hp₁l v
  have hle' := occ_le Cat r.program hk'
  have hqQ : Cat.qLen r.program Q = n := (itemLen_eq_qLen hq).symm
  rw [hpl, hqQ] at hle'
  have hfl := flipK_mem Cat r.program hk'
  unfold PlusCatalogue.flipK at hfl
  rw [hpl, hqQ] at hfl
  simp only [dualP] at hfl
  have E1 : (m - off' - n, !rev') = (off, rev) := by
    refine portOccs_eq_of_occPos (by rw [hqn]; exact hn) hfl hk ?_
    rw [hqn, occPos_reflect hle' hn, hmir 0 hn]
    have := hmlt 0 hn
    omega
  simp only [Prod.mk.injEq] at E1
  obtain ⟨e1, e2⟩ := E1
  have E2 : m - off - n = off' ∧ (!rev) = rev' := by
    refine ⟨by omega, by rw [← e2]; simp⟩
  congr 2
  simp only [capBend, nearSide, show (1 : ℕ) ≠ 0 by omega, if_false, if_true]
  rw [← E2.1, ← E2.2]

/-- **An inherited occurrence of the merged content is an old occurrence moved forward.** -/
theorem Record.MergeRun.inh_back (φ : ℕ → ℕ) {q : ℕ} (hq : q < n₀) {B' : OccBlock}
    (hI : mgRunInh Cat r.program (Cat.flatAddr r.program q) ss (.tensor XB XD)
      (sbmInh0 Cat r.program XB XD (Cat.flatAddr r.program q)) B') :
    ∃ B₀, Record.WBlockAt Cat K r q B₀ ∧
      Record.mergeFwdB R fB fD mF φ (mgRunGone ss) (sbmInhB Cat r.program fB XB ss)
        (Record.sbmCap Cat r ss (.tensor XB XD)) q B₀ = .content mF B' := by
  rcases mgRunInh_cases hI with ⟨B₁, hB₁, rfl⟩ | ⟨ss₁, s, ss₂, t, kd, hss, ht, hkd, rfl⟩
  · rcases hB₁ with hB₀ | ⟨B₀, hB₀, rfl⟩
    · refine ⟨.content fB B₁, ⟨h.fB_lt, hB₀⟩, ?_⟩
      simp [Record.mergeFwdB, sbmInhB]
    · refine ⟨.content fD B₀, ⟨h.fD_lt, hB₀⟩, ?_⟩
      simp [Record.mergeFwdB, sbmInhB, Ne.symm h.fB_ne]
  · have hsm : s ∈ ss := by rw [hss]; simp
    obtain ⟨hcr, hy⟩ := ho.closes s hsm t ht
    have hfirst : ¬ mgRunGone ss₁ s.key := mgRun_keys_first (by rw [← hss]; exact ho.keys) ht
    refine ⟨.side s.key farSide kd.1 kd.2, ?_, ?_⟩
    · rw [wBlockAt_side_iff]
      exact ⟨.inl ⟨s.node, hcr, by simp [farSide]⟩, s.node, .inl hcr, hy.2 q hq kd hkd⟩
    · have hg : mgRunGone ss s.key := ⟨s, hsm, ⟨t, ht⟩, rfl⟩
      simp only [Record.mergeFwdB, hg, if_true]
      rw [hss, sbmCap_append hfirst, sbmCap_closes ht rfl]
      simp [capBend, nearSide, farSide]

/-- **Every occurrence of an old node in the merged content is chained to an old occurrence moved forward.** -/
theorem Record.MergeRun.mergedBack (φ : ℕ → ℕ) {q : ℕ} (hq0 : q < n₀) (hn : 0 < Record.itemLen Cat r q)
    {B : OccBlock}
    (hB : OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF))
      (Cat.flatAddr r.program q) B) :
    ∃ B₀, Record.WBlockAt Cat K r q B₀ ∧ Record.WChainLinked Cat K R q (.content mF B)
      (Record.mergeFwdB R fB fD mF φ (mgRunGone ss) (sbmInhB Cat r.program fB XB ss)
        (Record.sbmCap Cat r ss (.tensor XB XD)) q B₀) := by
  have hq : q < r.program.length := lt_of_lt_of_le hq0 ho.n₀_le
  set Q := Cat.flatAddr r.program q
  set n := Record.itemLen Cat r q
  have hqn : Cat.qLen r.program Q = n := (itemLen_eq_qLen hq).symm
  have hQ : 0 < Cat.qLen r.program Q := by omega
  rw [h.tag] at hB
  have hlenR : Record.itemLen Cat R q = n := by rw [itemLen_of_program Cat h.prog]
  have viaInh : ∀ B', mgRunInh Cat r.program Q ss (.tensor XB XD) (sbmInh0 Cat r.program XB XD Q) B' →
      ChainO Cat r.program (sbmE Cat r.program XB XD ss) 0 Q B B' →
      ∃ B₀, Record.WBlockAt Cat K r q B₀ ∧ Record.WChainLinked Cat K R q (.content mF B)
        (Record.mergeFwdB R fB fD mF φ (mgRunGone ss) (sbmInhB Cat r.program fB XB ss)
          (Record.sbmCap Cat r ss (.tensor XB XD)) q B₀) := by
    intro B' hI hch
    obtain ⟨B₀, hB₀, he⟩ := h.inh_back ho φ hq0 hI
    exact ⟨B₀, hB₀, by rw [he]; exact h.chainO_wChain hch⟩
  have key : ∀ (ss' : List MgStep) (x : CExpr P.R.signature) (I : OccBlock → Prop) (B'' : OccBlock),
      (∃ B₀, I B₀ ∧ B'' = shiftB (mgRunShift Cat r.program ss') B₀) → mgRunInh Cat r.program Q ss' x I B'' := by
    intro ss'
    induction ss' with
    | nil => rintro x I B'' ⟨B₀, hB₀, rfl⟩; exact hB₀
    | cons s ss' ih =>
      rintro x I B'' ⟨B₀, hB₀, rfl⟩
      refine ih _ _ _ ⟨shiftB (s.shift Cat r.program) B₀, .inl ⟨B₀, hB₀, rfl⟩, ?_⟩
      simp only [shiftB_shiftB, mgRunShift]
  rcases h.fresh ho hq hn B hB with ⟨B', hI, hch⟩ | ⟨L, w, R', kd, TB, hTB, hch⟩
  · exact viaInh B' hI hch
  obtain ⟨hW, hk, hTBo, hlet⟩ := hTB
  rcases (h.track ho).2.2 q hq hn L w R' hW kd hk with ⟨κ, c, sd, hside, hslot⟩ | ⟨f, X, hX, hT⟩
  · -- at a side of the reading of the merged face
    have hg : ¬ mgRunGone ss κ := ho.slotKept _ κ c _ (hslot 0 hn)
    refine ⟨.side κ c sd.1 sd.2, (wBlockAt_side_iff Cat K r q κ c sd.1 sd.2).mpr hside, ?_⟩
    simp only [Record.mergeFwdB, hg, if_false]
    have hBR : Record.WBlockAt Cat K R q (.content mF TB) := ⟨h.mF_lt, by rw [h.tag, h.prog]; exact hTBo⟩
    have hSR : Record.WBlockAt Cat K R q (.side κ c sd.1 sd.2) := by
      rw [wBlockAt_side_iff]
      exact ((h.kept κ hg).sideOcc q c sd).mpr hside
    refine Relation.EqvGen.trans _ _ _ (h.chainO_wChain hch) (Relation.EqvGen.rel _ _ ⟨hBR, hSR, fun p hp => ?_⟩)
    rw [hlenR] at hp
    have hl := hlet p (lt_of_lt_of_eq hp hqn.symm)
    simp only [tgtL, List.getElem?_map] at hl
    obtain ⟨⟨u, b⟩, hu, he⟩ := Option.map_eq_some_iff.mp hl
    simp only at he
    subst he
    refine ⟨h.mF_lt, Cat.pLen r.program L + Cat.occPos r.program Q kd p, b, ?_, ?_⟩
    · show (runTgt (Cat.plusProgram R.program) (Record.nodeTagged Cat K R (Record.faceContent R mF)) 0)[_]? = _
      rw [h.tag, h.prog]
      exact hu
    · have := hslot p hp
      rw [occPos_itemLen (Cat := Cat) hq kd p] at this
      show (Record.readingSlots Cat R mF)[_]? = some (κ, c, if sd.2 then sd.1 + Record.itemLen Cat R q - 1 - p else sd.1 + p)
      rw [hlenR]
      exact this
  · -- at an old occurrence at the old target
    obtain ⟨B', hI, hch'⟩ := (h.back hq hn).chain hQ ⟨hW, hk, hTBo, hlet⟩
      (g := fun p => Record.wLetter Cat r q (.content f X) p) ⟨f, X, hX, fun p _ => rfl⟩
      (fun p hp => by
        have := hT p (lt_of_lt_of_eq hp hqn)
        rw [occPos_itemLen hq] at this
        exact this)
    exact viaInh B' (key ss _ _ B' hI) (Relation.EqvGen.trans _ _ _ hch hch')

/-- **The occurrences of the merged content** (`Record.FaceMergeBlocks`), the nodes from `n₀` on chained among
themselves. -/
theorem Record.MergeRun.blocks (φ : ℕ → ℕ)
    (hnew : ∀ q, n₀ ≤ q → q < R.program.length → ¬ Record.SharedLeaf K R q → (∃ p x, Record.WOcc Cat K R q p x) →
      ∀ B B', Record.WBlockAt Cat K R q B → Record.WBlockAt Cat K R q B' → Record.WChainLinked Cat K R q B B') :
    Record.FaceMergeBlocks Cat K r R fB fD mF φ (mgRunGone ss) n₀ (sbmInhB Cat r.program fB XB ss)
      (Record.sbmCap Cat r ss (.tensor XB XD)) where
  inhStep := fun q _ _ fx hfx B B' hB hB' hst => h.inhStep hfx hB hB' hst
  tgtStep := fun q hq hn fx hfx B κ c off rev hg hB hS hst =>
    h.tgtStep (lt_of_lt_of_le hq ho.n₀_le) hn hfx hg hB hS hst
  capStep := fun q hq hn fx hfx B κ c off rev hg hB hS hst => h.capStep ho hq hn hfx hg hB hS hst
  capSide := fun q hq hn κ c off rev c' off' rev' hg hB hB' hst => by
    rw [h.capSide ho (lt_of_lt_of_le hq ho.n₀_le) hn hg hB hB' hst]
    exact Relation.EqvGen.refl _
  mergedBack := fun q hq hn B hB => h.mergedBack ho φ hq hn hB
  newChains := hnew

end Blocks

end SymPlGH.Paper.Section14Record
