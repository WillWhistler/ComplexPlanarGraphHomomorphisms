module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergePlaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeForward
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTransferParts
public import SymPlGH.Paper.Section14RecordPlusRunsTgtCover

/-!
# A step from an old content to a side, after the merge (Theorem 14.10, `The diagram`)

`Record.MergeSteps`: the merged content of the record `R` over the contents of the faces `fB` and `fD` of `r`, with
the ports `WB`, `WD` of their targets, the steps fitting the ports, the letters of the readings through the steps
(`Record.MergeRegions`), the reading of the merged face, the keys kept, the readings of the two faces keyed (a side
stands at one interval of letters) and the occurrences at their targets standing at their ports (`TgtCover`, from
`Record.tgtBlock_of_target`).

`tgtStep_merge`: a step of the old diagram from an occurrence in one of the two contents to a kept side goes into a
chain of the merged diagram, from the inherited occurrence (`mgInhB`): the step stands at one interval of the reading
(keyed), hence at one occurrence at the old target in one port (`TgtCover`, the places next to each other); the port
stands at a place of the target of the merged content with the same pairs (`place6`); the occurrence is carried there
with its chain (`merge_back6`, from one inherited occurrence), joined there to the same side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The inherited occurrence of an old occurrence of one of the two contents.** -/
def mgInhB (ws : WordProgram) (fB : ℕ) (xB : CExpr P.R.signature) (o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool)))
    (fx : ℕ) (B : OccBlock) : OccBlock :=
  if fx = fB then shiftB (Cat.rotOShift ws o₅) (shiftB (Cat.rotOShift ws o₁) B)
  else shiftB (Cat.rotOShift ws o₅) (shiftB (leafCount (Cat.rotO ws o₁ xB)) (shiftB (Cat.rotOShift ws o₂) B))

/-- **The merged content against the two faces, through its steps** (see the head of the file). -/
structure Record.MergeSteps (r R : Record) (fB fD mF : ℕ) (o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool)))
    (o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (kP kR : ℕ) (WB WD : List (ℕ × Bool)) :
    Prop where
  prog : R.program = r.program
  fB_lt : fB < r.faces.length
  fD_lt : fD < r.faces.length
  fB_ne : fB ≠ fD
  mF_lt : mF < R.faces.length
  tag : Record.nodeTagged Cat K R (Record.faceContent R mF) =
    mgZ6 Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fB))
      (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆
  sB : StepState (Cat := Cat) (ws := r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB)) WB
  sD : StepState (Cat := Cat) (ws := r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD)) WD
  h₁ : RotFits o₁ WB
  h₂ : RotFits o₂ WD
  h₃ : CloseFits (Cat := Cat) (ws := r.program) o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD)
  h₅ : RotFits o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD))
  h₆ : CloseFits (Cat := Cat) (ws := r.program) o₆ (rotOPorts o₅ (closeOPorts o₃ (rotOPorts o₁ WB ++ rotOPorts o₂ WD)))
  lB : (Record.readingSlots Cat r fB).length =
    (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB)) 0).length
  lD : (Record.readingSlots Cat r fD).length =
    (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD)) 0).length
  zB : (Record.readingSlots Cat r fB).length = Cat.pLen r.program WB
  zD : (Record.readingSlots Cat r fD).length = Cat.pLen r.program WD
  slots : Record.readingSlots Cat R mF = closeOTgt Cat r.program o₆ (Record.mgSlots5 Cat r fB fD o₁ o₂ o₅ o₃)
  regions : Record.MergeRegions Cat r fB fD o₁ o₂ o₅ o₃ o₆ kP kR
  kept : ∀ κ, ¬ mgGone o₃ o₆ kP kR κ → Record.SideAgree r R κ
  keyed : ∀ fx, (fx = fB ∨ fx = fD) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
    (Record.readingSlots Cat r fx)[j]? = some (κ, c, k) → j = b + k
  tgtCov : ∀ fx, (fx = fB ∨ fx = fD) → ∀ q < r.program.length,
    TgtCover Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fx)) (if fx = fB then WB else WD)
      (Cat.flatAddr r.program q)

section Steps

variable {Cat K} {r R : Record} {fB fD mF kP kR : ℕ} {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
  {o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} {WB WD : List (ℕ × Bool)}

/-- The pair of a face at a place: its letter of the reading and the letter of the diagram at the target there. -/
theorem facePairs_at {f j : ℕ} {s : ℕ × ℕ × ℕ} {y : ℕ × ℕ} {b : Bool}
    (hs : (Record.readingSlots Cat r f)[j]? = some s)
    (hy : (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0)[j]? = some (y, b)) :
    (Record.facePairs Cat K r f)[j]? = some (s, .content f y) := by
  unfold Record.facePairs
  rw [List.getElem?_zip_eq_some]
  refine ⟨hs, ?_⟩
  simp only [tgtL, List.map_map, List.getElem?_map, hy]; rfl

variable (h : Record.MergeSteps Cat K r R fB fD mF o₁ o₂ o₅ o₃ o₆ kP kR WB WD)
include h

theorem Record.MergeSteps.pairsB : (Record.facePairs Cat K r fB).length = Cat.pLen r.program WB := by
  unfold Record.facePairs; rw [List.length_zip, List.length_map, ← h.lB, Nat.min_self, h.zB]

theorem Record.MergeSteps.pairsD : (Record.facePairs Cat K r fD).length = Cat.pLen r.program WD := by
  unfold Record.facePairs; rw [List.length_zip, List.length_map, ← h.lD, Nat.min_self, h.zD]

/-- The pairs of the merged content at a place: its letter of the reading and the letter of the old diagram that
the target goes back to there. -/
theorem Record.MergeSteps.pairs6_at {j : ℕ} {z : (ℕ × ℕ × ℕ) × WPos}
    (hz : (Record.mgPairs6 Cat K r fB fD o₁ o₂ o₅ o₃ o₆)[j]? = some z) :
    (Record.readingSlots Cat R mF)[j]? = some z.1 ∧
      (closeOTgt Cat r.program o₆ (Record.mgTgt5 Cat K r fB fD o₁ o₂ o₅ o₃))[j]? = some z.2 := by
  rw [mgPairs6_eq h.lB h.lD, List.getElem?_zip_eq_some] at hz
  rw [h.slots]
  exact hz

/-- **A step from an old content to a kept side, after the merge** (see the head of the file). -/
theorem tgtStep_merge {q : ℕ} (hq : q < r.program.length) (hn : 0 < Record.itemLen Cat r q) {fx : ℕ}
    (hfx : fx = fB ∨ fx = fD) {B : OccBlock} {κ c off : ℕ} {rev : Bool} (hg : ¬ mgGone o₃ o₆ kP kR κ)
    (hB : Record.WBlockAt Cat K r q (.content fx B)) (hS : Record.WBlockAt Cat K r q (.side κ c off rev))
    (hst : Record.WStep Cat K r q (.content fx B) (.side κ c off rev)) :
    Record.WChainLinked Cat K R q
      (.content mF (mgInhB Cat r.program fB (Record.nodeTagged Cat K r (Record.faceContent r fB)) o₁ o₂ o₅ fx B))
      (.side κ c off rev) := by
  set ws := r.program with hws
  set Q := Cat.flatAddr ws q with hQdef
  set n := Record.itemLen Cat r q with hndef
  have hqn : Cat.qLen ws Q = n := (itemLen_eq_qLen hq).symm
  have hQ : 0 < Cat.qLen ws Q := by omega
  set X := Record.nodeTagged Cat K r (Record.faceContent r fx) with hX
  set sd : ℕ × Bool := (off, rev)
  -- the letters of the step
  obtain ⟨base, hbase⟩ := h.keyed fx hfx κ c
  have hjf : ∀ p < n, ∃ b, (runTgt (Cat.plusProgram ws) X 0)[base + occPos n sd p]? =
      some (blockLetter (Cat.plusProgram ws) Q B p, b) ∧
      (Record.readingSlots Cat r fx)[base + occPos n sd p]? = some (κ, c, occPos n sd p) := by
    intro p hp
    obtain ⟨-, j, b, h1, h2⟩ := hst p hp
    have hj := hbase j _ h2
    subst hj
    exact ⟨b, h1, h2⟩
  have htg : ∀ p < Cat.qLen ws Q, (tgtL (Cat.plusProgram ws) X 0)[base + occPos n sd p]? =
      some (blockLetter (Cat.plusProgram ws) Q B p) := by
    intro p hp
    obtain ⟨b, h1, -⟩ := hjf p (lt_of_lt_of_eq hp hqn)
    simp only [tgtL, List.getElem?_map, h1]; rfl
  have hadj : AdjPlaces (Cat.qLen ws Q) fun p => base + occPos n sd p := by
    intro p hp
    simp only [sd, occPos]
    cases rev <;> simp <;> omega
  obtain ⟨L, w, R', kd, hTB, hpos⟩ := h.tgtCov fx hfx q hq B hB.2 hQ _ hadj htg
  obtain ⟨hWfx, hk, -, -⟩ := hTB
  -- the place of the port in the merged content
  have hW : (fx = fB ∧ WB = L ++ w :: R') ∨ (fx = fD ∧ WD = L ++ w :: R') := by
    rcases hfx with rfl | rfl
    · exact .inl ⟨rfl, by simpa using hWfx⟩
    · exact .inr ⟨rfl, by simpa [Ne.symm h.fB_ne] using hWfx⟩
  have hpair : ∀ p < n, (Record.facePairs Cat K r fx)[Cat.pLen ws L + Cat.occPos ws Q kd p]? =
      some ((κ, c, occPos n sd p), .content fx (blockLetter (Cat.plusProgram ws) Q B p)) := by
    intro p hp
    obtain ⟨b, h1, h2⟩ := hjf p hp
    rw [hpos p (lt_of_lt_of_eq hp hqn.symm)]
    exact facePairs_at h2 h1
  have hi₀ : Cat.occPos ws Q kd 0 < Cat.plen ws w := by
    rw [← occPos_itemLen hq]; exact occPos_lt_plen hq hk hn
  obtain ⟨L₆, R₆, hW₆, hZ⟩ := place6 h.regions h.lB h.lD h.pairsB h.pairsD h.h₁ h.h₂ h.h₃ h.h₅ h.h₆ hW hi₀
    (fun s hs => by
      rw [hpair 0 hn] at hs
      cases hs
      exact ⟨fun ht e => hg (.inl ⟨ht, e⟩), fun ht e => hg (.inr ⟨ht, e⟩)⟩)
  have hZp : ∀ p < n, (Record.mgPairs6 Cat K r fB fD o₁ o₂ o₅ o₃ o₆)[Cat.pLen ws L₆ + Cat.occPos ws Q kd p]? =
      some ((κ, c, occPos n sd p), .content fx (blockLetter (Cat.plusProgram ws) Q B p)) := by
    intro p hp
    rw [hZ _ (by rw [← occPos_itemLen hq]; exact occPos_lt_plen hq hk hp)]
    exact hpair p hp
  -- the occurrence carried to the target of the merged content
  set g : ℕ → WPos := fun p => .content fx (blockLetter (Cat.plusProgram ws) Q B p)
  have lTB : ((tgtL (Cat.plusProgram ws) (Record.nodeTagged Cat K r (Record.faceContent r fB)) 0).map
      (WPos.content fB)).length = Cat.pLen ws WB := by rw [List.length_map, ← h.lB, h.zB]
  have lTD : ((tgtL (Cat.plusProgram ws) (Record.nodeTagged Cat K r (Record.faceContent r fD)) 0).map
      (WPos.content fD)).length = Cat.pLen ws WD := by rw [List.length_map, ← h.lD, h.zD]
  have single : ∀ (W : List (ℕ × Bool)),
      BackRep (Cat := Cat) (ws := ws) X W Q (· = B)
        ((tgtL (Cat.plusProgram ws) X 0).map (WPos.content fx)) (· = g) := by
    intro W
    refine backRep_single hB.2 fun L' w' R'' kd' _ _ hT p hp => ?_
    have := hT p hp
    rw [List.getElem?_map] at this
    obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp this
    simp only [g, WPos.content.injEq, true_and] at he
    rw [hu, he]
  have none_ : ∀ f, f ≠ fx → ∀ (W : List (ℕ × Bool)),
      BackRep (Cat := Cat) (ws := ws) (Record.nodeTagged Cat K r (Record.faceContent r f)) W Q (fun _ => False)
        ((tgtL (Cat.plusProgram ws) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).map (WPos.content f))
        (· = g) := by
    intro f hf W
    refine backRep_none hQ fun j hj => ?_
    rw [List.getElem?_map] at hj
    obtain ⟨u, -, he⟩ := Option.map_eq_some_iff.mp hj
    simp only [g, WPos.content.injEq] at he
    exact hf he.1
  have hfin : ∀ p < Cat.qLen ws Q, (closeOTgt Cat ws o₆ (Record.mgTgt5 Cat K r fB fD o₁ o₂ o₅ o₃))[
      Cat.pLen ws L₆ + Cat.occPos ws Q kd p]? = some (g p) := by
    intro p hp
    exact (h.pairs6_at (hZp p (lt_of_lt_of_eq hp hqn))).2
  obtain ⟨TB₆, hTB₆, B', hInh, hch⟩ : ∃ TB₆, TgtBlockAt (Cat := Cat) (ws := ws)
      (mgZ6 Cat ws (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Record.nodeTagged Cat K r (Record.faceContent r fD))
        o₁ o₂ o₅ o₃ o₆) (mgPorts o₁ o₂ o₅ o₃ o₆ WB WD) Q TB₆ L₆ w R₆ kd ∧
      ∃ B', B' = mgInhB Cat ws fB (Record.nodeTagged Cat K r (Record.faceContent r fB)) o₁ o₂ o₅ fx B ∧
        ChainO Cat ws (mgZ6 Cat ws (Record.nodeTagged Cat K r (Record.faceContent r fB))
          (Record.nodeTagged Cat K r (Record.faceContent r fD)) o₁ o₂ o₅ o₃ o₆) 0 Q TB₆ B' := by
    rcases hfx with rfl | rfl
    · have b6 := merge_back6 (o₃ := o₃) (o₆ := o₆) hQ h.sB h.sD h.h₁ h.h₂ h.h₃ h.h₅ h.h₆ lTB lTD
        (single WB) (none_ fD (Ne.symm h.fB_ne) WD)
      obtain ⟨TB₆, hT6, B', hI, hc⟩ := b6 L₆ w R₆ kd g hW₆ hk rfl hfin
      refine ⟨TB₆, hT6, B', ?_, hc⟩
      rcases hI with ⟨B₀, rfl, rfl⟩ | ⟨B₀, hF, -⟩
      · simp [mgInhB]
      · exact hF.elim
    · have b6 := merge_back6 (o₃ := o₃) (o₆ := o₆) hQ h.sB h.sD h.h₁ h.h₂ h.h₃ h.h₅ h.h₆ lTB lTD
        (none_ fB h.fB_ne WB) (single WD)
      obtain ⟨TB₆, hT6, B', hI, hc⟩ := b6 L₆ w R₆ kd g hW₆ hk rfl hfin
      refine ⟨TB₆, hT6, B', ?_, hc⟩
      rcases hI with ⟨B₀, hF, -⟩ | ⟨B₀, rfl, rfl⟩
      · exact hF.elim
      · simp [mgInhB, Ne.symm h.fB_ne]
  subst hInh
  obtain ⟨-, -, hTBo, hlet⟩ := hTB₆
  -- the step in the merged diagram
  have hlenR : Record.itemLen Cat R q = n := by rw [itemLen_of_program Cat h.prog]
  have hBR : Record.WBlockAt Cat K R q (.content mF TB₆) := by
    refine ⟨h.mF_lt, ?_⟩
    rw [h.tag, h.prog]; exact hTBo
  have hSR : Record.WBlockAt Cat K R q (.side κ c off rev) := by
    rw [wBlockAt_side_iff] at hS ⊢
    exact ((h.kept κ hg).sideOcc q c (off, rev)).mpr hS
  have hstep : Record.WStep Cat K R q (.content mF TB₆) (.side κ c off rev) := by
    intro p hp
    rw [hlenR] at hp
    have hl := hlet p (lt_of_lt_of_eq hp hqn.symm)
    simp only [tgtL, List.getElem?_map] at hl
    obtain ⟨⟨u, b⟩, hu, he⟩ := Option.map_eq_some_iff.mp hl
    simp only at he
    subst he
    refine ⟨h.mF_lt, Cat.pLen ws L₆ + Cat.occPos ws Q kd p, b, ?_, ?_⟩
    · show (runTgt (Cat.plusProgram R.program) (Record.nodeTagged Cat K R (Record.faceContent R mF)) 0)[_]? = _
      rw [h.tag, h.prog]
      exact hu
    · have := (h.pairs6_at (hZp p hp)).1
      show (Record.readingSlots Cat R mF)[_]? = some (κ, c, if rev then off + Record.itemLen Cat R q - 1 - p else off + p)
      rw [hlenR]; exact this
  have hcR : Record.WChainLinked Cat K R q (.content mF TB₆)
      (.content mF (mgInhB Cat ws fB (Record.nodeTagged Cat K r (Record.faceContent r fB)) o₁ o₂ o₅ fx B)) := by
    refine wChain_of_chainLinked Cat K h.mF_lt ?_
    rw [h.tag, h.prog]
    exact ChainO.chainLinked hch
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hcR) (Relation.EqvGen.rel _ _ ⟨hBR, hSR, hstep⟩)

end Steps

end SymPlGH.Paper.Section14Record
