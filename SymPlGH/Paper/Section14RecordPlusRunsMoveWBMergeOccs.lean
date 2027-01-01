module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCapSides

/-!
# The occurrences of the merged content, chained to old occurrences moved forward (Theorem 14.10, `The diagram`)

`Record.MergeOccs`: the occurrences of the merged content are chained to inherited ones or to its target (`FreshRep`),
the target stands at the reading of the merged face (`Record.SlotOcc`) and at old occurrences only where an inherited
one is chained to it (`BackRep`), the closed keys are those of two crossings and the bends of the two closings read
their sides. Then:

* an occurrence inherited from a content, or at the bend of a closing, is an old occurrence moved forward
  (`Record.mergeFwdB`, through `mgInhB` and `Record.mgCap`): `inh_back`;
* every occurrence of an old node in the merged content is chained to an old occurrence moved forward
  (`mergedBack_merge`);
* a step of a chain inside one of the two contents is a step of the merged content (`inhStep_merge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The occurrences of the merged content** (see the head of the file). -/
structure Record.MergeOccs (r R : Record) (fB fD mF : ℕ) (o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool)))
    (o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (kP kR pP pR n₀ : ℕ)
    (WB WD : List (ℕ × Bool)) : Prop where
  n₀_le : n₀ ≤ r.program.length
  hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems r → (κ, p') ∈ Record.crossingItems r → p = p'
  hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems r → ∃ v, (Record.crossingInvs r).lookup κ = some v
  hcl : ∀ κ p, (κ, p) ∈ Record.crossingItems r → p < r.program.length
  hdisj : ∀ κ p p' d, (κ, p) ∈ Record.crossingItems r → (κ, p', d) ∈ Record.readoutItems r → False
  hP : ∀ t, o₃ = some t → (kP, pP) ∈ Record.crossingItems r
  hR : ∀ t, o₆ = some t → (kR, pR) ∈ Record.crossingItems r
  hPR : ∀ t t', o₃ = some t → o₆ = some t' → kP ≠ kR
  y3 : ∀ t, o₃ = some t → ∀ q < n₀, ∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) t.2.1 ↔
    kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program pP,
      Record.sideDual r kP nearSide)
  y6 : ∀ t, o₆ = some t → ∀ q < n₀, ∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) t.2.1 ↔
    kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program pR,
      Record.sideDual r kR farSide)
  hnd : ((Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.fst).Nodup
  fresh : ∀ q < n₀, 0 < Record.itemLen Cat r q →
    FreshRep (Cat := Cat) (ws := r.program)
      (mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆)
      (MgInh (Cat := Cat) (ws := r.program) (xB := Record.nodeTagged Cat K r (Record.faceContent r fB))
        (xD := Record.nodeTagged Cat K r (Record.faceContent r fD)) (o₁ := o₁) (o₂ := o₂) (o₅ := o₅) (o₃ := o₃)
        (o₆ := o₆) (Cat.flatAddr r.program q))
      (mgPorts o₁ o₂ o₅ o₃ o₆ WB WD) (Cat.flatAddr r.program q)
  track : Record.SlotOcc Cat K r (mgPorts o₁ o₂ o₅ o₃ o₆ WB WD) (Record.readingSlots Cat R mF)
    (closeOTgt Cat r.program o₆ (Record.mgTgt5 Cat K r fB fD o₁ o₂ o₅ o₃))
  back : ∀ q < n₀, 0 < Record.itemLen Cat r q →
    BackRep (Cat := Cat) (ws := r.program)
      (mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆)
      (mgPorts o₁ o₂ o₅ o₃ o₆ WB WD) (Cat.flatAddr r.program q)
      (MgInh (Cat := Cat) (ws := r.program) (xB := Record.nodeTagged Cat K r (Record.faceContent r fB))
        (xD := Record.nodeTagged Cat K r (Record.faceContent r fD)) (o₁ := o₁) (o₂ := o₂) (o₅ := o₅) (o₃ := o₃)
        (o₆ := o₆) (Cat.flatAddr r.program q))
      (closeOTgt Cat r.program o₆ (Record.mgTgt5 Cat K r fB fD o₁ o₂ o₅ o₃)) (Record.SlotOld Cat K r q)
  slotKept : ∀ j κ c k : ℕ, (Record.readingSlots Cat R mF)[j]? = some (κ, c, k) → ¬ mgGone o₃ o₆ kP kR κ
  hTT : (tgtL (Cat.plusProgram r.program) (mgT Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
      (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) 0).map
    (mgBackT Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB))
      (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂) = Record.mgTgtT Cat K r fB fD o₁ o₂
  hT5 : (tgtL (Cat.plusProgram r.program) (mgZ5 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
      (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) 0).map
    (mgBack5 Cat r.program fB fD (Record.nodeTagged Cat K r (Record.faceContent r fB))
      (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃) = Record.mgTgt5 Cat K r fB fD o₁ o₂ o₅ o₃
  newAbs : ∀ q, n₀ ≤ q → q < R.program.length → 0 < Cat.qLen R.program (Cat.flatAddr R.program q) → ∀ B,
    OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF)) (Cat.flatAddr r.program q) B →
    ∃ a, R.program[q]? = some (.dual a)

section Occs

variable {Cat K} {r R : Record} {fB fD mF kP kR pP pR n₀ : ℕ}
  {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
  {o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} {WB WD : List (ℕ × Bool)}
  (h : Record.MergeSteps Cat K r R fB fD mF o₁ o₂ o₅ o₃ o₆ kP kR WB WD)
  (ho : Record.MergeOccs Cat K r R fB fD mF o₁ o₂ o₅ o₃ o₆ kP kR pP pR n₀ WB WD)

include h ho

/-- A chain inside the merged content is a chain of the merged diagram. -/
theorem Record.MergeSteps.chainO_wChain {q : ℕ} {B B' : OccBlock}
    (hch : ChainO Cat r.program (mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
      (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆) 0 (Cat.flatAddr r.program q) B B') :
    Record.WChainLinked Cat K R q (.content mF B) (.content mF B') := by
  refine wChain_of_chainLinked Cat K h.mF_lt ?_
  rw [h.tag, h.prog]
  exact ChainO.chainLinked hch

/-- **An inherited occurrence of the merged content is an old occurrence moved forward.** -/
theorem inh_back (φ : ℕ → ℕ) {q : ℕ} (hq : q < n₀) {B' : OccBlock}
    (hI : MgInh (Cat := Cat) (ws := r.program) (xB := Record.nodeTagged Cat K r (Record.faceContent r fB))
      (xD := Record.nodeTagged Cat K r (Record.faceContent r fD)) (o₁ := o₁) (o₂ := o₂) (o₅ := o₅) (o₃ := o₃)
      (o₆ := o₆) (Cat.flatAddr r.program q) B') :
    ∃ B₀, Record.WBlockAt Cat K r q B₀ ∧
      Record.mergeFwdB R fB fD mF φ (mgGone o₃ o₆ kP kR)
        (mgInhB Cat r.program fB (Record.nodeTagged Cat K r (Record.faceContent r fB)) o₁ o₂ o₅)
        (Record.mgCap Cat r (Record.nodeTagged Cat K r (Record.faceContent r fB))
          (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆ kP pP pR) q B₀ = .content mF B' := by
  have hql : q < r.program.length := lt_of_lt_of_le hq ho.n₀_le
  rcases hI with ⟨B₀, hB₀, rfl⟩ | ⟨B₀, hB₀, rfl⟩ | ⟨t, ht, kd, hkd, rfl⟩ | ⟨t, ht, kd, hkd, rfl⟩
  · refine ⟨.content fB B₀, ⟨h.fB_lt, hB₀⟩, ?_⟩
    simp [Record.mergeFwdB, mgInhB]
  · refine ⟨.content fD B₀, ⟨h.fD_lt, hB₀⟩, ?_⟩
    simp [Record.mergeFwdB, mgInhB, Ne.symm h.fB_ne]
  · have hcr := ho.hP t ht
    refine ⟨.side kP nearSide kd.1 kd.2, ?_, ?_⟩
    · rw [wBlockAt_side_iff]
      exact ⟨.inl ⟨pP, hcr, by simp [nearSide]⟩, pP, .inl hcr, (ho.y3 t ht q hq kd).mp hkd⟩
    · have hg : mgGone o₃ o₆ kP kR kP := .inl ⟨⟨t, ht⟩, rfl⟩
      simp only [Record.mergeFwdB, hg, if_true]
      rw [Record.mgCap_first ht]
      simp [capBend, nearSide, farSide]
  · have hcr := ho.hR t ht
    refine ⟨.side kR farSide kd.1 kd.2, ?_, ?_⟩
    · rw [wBlockAt_side_iff]
      exact ⟨.inl ⟨pR, hcr, by simp [farSide]⟩, pR, .inl hcr, (ho.y6 t ht q hq kd).mp hkd⟩
    · have hg : mgGone o₃ o₆ kP kR kR := .inr ⟨⟨t, ht⟩, rfl⟩
      simp only [Record.mergeFwdB, hg, if_true]
      rw [Record.mgCap_second ht (fun t' h' => Ne.symm (ho.hPR t' t h' ht))]
      simp [capBend, nearSide, farSide]

/-- **Every occurrence of an old node in the merged content is chained to an old occurrence moved forward.** -/
theorem mergedBack_merge (φ : ℕ → ℕ) {q : ℕ} (hq : q < n₀) (hn : 0 < Record.itemLen Cat r q) {B : OccBlock}
    (hB : OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF))
      (Cat.flatAddr r.program q) B) :
    ∃ B₀, Record.WBlockAt Cat K r q B₀ ∧ Record.WChainLinked Cat K R q (.content mF B)
      (Record.mergeFwdB R fB fD mF φ (mgGone o₃ o₆ kP kR)
        (mgInhB Cat r.program fB (Record.nodeTagged Cat K r (Record.faceContent r fB)) o₁ o₂ o₅)
        (Record.mgCap Cat r (Record.nodeTagged Cat K r (Record.faceContent r fB))
          (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆ kP pP pR) q B₀) := by
  have hql : q < r.program.length := lt_of_lt_of_le hq ho.n₀_le
  set ws := r.program
  set Q := Cat.flatAddr ws q
  set n := Record.itemLen Cat r q
  have hqn : Cat.qLen ws Q = n := (itemLen_eq_qLen hql).symm
  have hQ : 0 < Cat.qLen ws Q := by omega
  rw [h.tag] at hB
  have hlenR : Record.itemLen Cat R q = n := by rw [itemLen_of_program Cat h.prog]
  -- from an inherited occurrence
  have viaInh : ∀ B', MgInh (Cat := Cat) (ws := ws) (xB := Record.nodeTagged Cat K r (Record.faceContent r fB))
      (xD := Record.nodeTagged Cat K r (Record.faceContent r fD)) (o₁ := o₁) (o₂ := o₂) (o₅ := o₅) (o₃ := o₃)
      (o₆ := o₆) Q B' → ChainO Cat ws (mgZ6 Cat ws (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆) 0 Q B B' →
      ∃ B₀, Record.WBlockAt Cat K r q B₀ ∧ Record.WChainLinked Cat K R q (.content mF B)
        (Record.mergeFwdB R fB fD mF φ (mgGone o₃ o₆ kP kR)
          (mgInhB Cat ws fB (Record.nodeTagged Cat K r (Record.faceContent r fB)) o₁ o₂ o₅)
          (Record.mgCap Cat r (Record.nodeTagged Cat K r (Record.faceContent r fB))
            (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆ kP pP pR) q B₀) := by
    intro B' hI hch
    obtain ⟨B₀, hB₀, he⟩ := inh_back h ho φ hq hI
    exact ⟨B₀, hB₀, by rw [he]; exact h.chainO_wChain ho hch⟩
  rcases ho.fresh q hq hn B hB with ⟨B', hI, hch⟩ | ⟨L, w, R', kd, TB, hTB, hch⟩
  · exact viaInh B' hI hch
  obtain ⟨hW, hk, hTBo, hlet⟩ := hTB
  rcases ho.track.2.2 q hql hn L w R' hW kd hk with ⟨κ, c, sd, hside, hslot⟩ | ⟨f, X, hX, hT⟩
  · -- at a side of the reading of the merged face
    have hg : ¬ mgGone o₃ o₆ kP kR κ := ho.slotKept _ κ c _ (hslot 0 hn)
    refine ⟨.side κ c sd.1 sd.2, (wBlockAt_side_iff Cat K r q κ c sd.1 sd.2).mpr hside, ?_⟩
    simp only [Record.mergeFwdB, hg, if_false]
    have hBR : Record.WBlockAt Cat K R q (.content mF TB) := ⟨h.mF_lt, by rw [h.tag, h.prog]; exact hTBo⟩
    have hSR : Record.WBlockAt Cat K R q (.side κ c sd.1 sd.2) := by
      rw [wBlockAt_side_iff]
      exact ((h.kept κ hg).sideOcc q c sd).mpr hside
    refine Relation.EqvGen.trans _ _ _ (h.chainO_wChain ho hch) (Relation.EqvGen.rel _ _ ⟨hBR, hSR, fun p hp => ?_⟩)
    rw [hlenR] at hp
    have hl := hlet p (lt_of_lt_of_eq hp hqn.symm)
    simp only [tgtL, List.getElem?_map] at hl
    obtain ⟨⟨u, b⟩, hu, he⟩ := Option.map_eq_some_iff.mp hl
    simp only at he
    subst he
    refine ⟨h.mF_lt, Cat.pLen ws L + Cat.occPos ws Q kd p, b, ?_, ?_⟩
    · show (runTgt (Cat.plusProgram R.program) (Record.nodeTagged Cat K R (Record.faceContent R mF)) 0)[_]? = _
      rw [h.tag, h.prog]
      exact hu
    · have := hslot p hp
      rw [occPos_itemLen (Cat := Cat) hql kd p] at this
      show (Record.readingSlots Cat R mF)[_]? = some (κ, c, if sd.2 then sd.1 + Record.itemLen Cat R q - 1 - p else sd.1 + p)
      rw [hlenR]
      exact this
  · -- at an old occurrence at the old target
    obtain ⟨B', hI, hch'⟩ := (ho.back q hq hn).chain hQ ⟨hW, hk, hTBo, hlet⟩
      (g := fun p => Record.wLetter Cat r q (.content f X) p) ⟨f, X, hX, fun p _ => rfl⟩
      (fun p hp => by
        have := hT p (lt_of_lt_of_eq hp hqn)
        rw [occPos_itemLen hql] at this
        exact this)
    exact viaInh B' hI (Relation.EqvGen.trans _ _ _ hch hch')

/-- **A step inside one of the two contents is a step of the merged diagram.** -/
theorem inhStep_merge {q : ℕ} (hq : q < n₀) {fx : ℕ} (hfx : fx = fB ∨ fx = fD) {B B' : OccBlock}
    (hB : Record.WBlockAt Cat K r q (.content fx B)) (hB' : Record.WBlockAt Cat K r q (.content fx B'))
    (hst : Record.WStep Cat K r q (.content fx B) (.content fx B')) :
    Record.WChainLinked Cat K R q
      (.content mF (mgInhB Cat r.program fB (Record.nodeTagged Cat K r (Record.faceContent r fB)) o₁ o₂ o₅ fx B))
      (.content mF (mgInhB Cat r.program fB (Record.nodeTagged Cat K r (Record.faceContent r fB)) o₁ o₂ o₅ fx B')) := by
  obtain ⟨-, hs⟩ := hst
  obtain ⟨o, hE, he⟩ : ∃ o, Embeds (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fx)) o
      (mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆) ∧
      ∀ X, mgInhB Cat r.program fB (Record.nodeTagged Cat K r (Record.faceContent r fB)) o₁ o₂ o₅ fx X = shiftB o X := by
    rcases hfx with rfl | rfl
    · exact ⟨_, embeds_mgZ6_B _ _ o₁ o₂ o₅ o₃ o₆, fun X => by simp [mgInhB, shiftB_shiftB]⟩
    · refine ⟨_, embeds_mgZ6_D _ _ o₁ o₂ o₅ o₃ o₆, fun X => ?_⟩
      simp only [mgInhB, Ne.symm h.fB_ne, if_false, shiftB_shiftB]
  rw [he, he]
  refine Relation.EqvGen.rel _ _ ⟨⟨h.mF_lt, ?_⟩, ⟨h.mF_lt, ?_⟩, rfl, ?_⟩
  · rw [h.tag, h.prog]; exact hE.occAt hB.2
  · rw [h.tag, h.prog]; exact hE.occAt hB'.2
  · rw [h.tag, h.prog]; exact hE.chainStep hs

end Occs

end SymPlGH.Paper.Section14Record
