module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeItems

/-!
# A row of steps rotating past several items at once (Theorem 14.10, `The diagram`; Lemma 14.23)

`MgItemsRunL r x t X ss x' t' X'`: as `MgItemsRun`, but a rotation moves a nonempty list of items at the head of the
reading to the back at once (its letters, `RotItems`), as the content of the face beyond the unshaded doubled leaf is
rotated by one rotation past the items of the stretch, the readout and the items after `U`. The row fits the ports of
the target, its closings meet the near and the far sides of their crossings, and the letters of the reading pass
through it as the letters of the target (`MgItemsRunL.spec`); two faces merged by such a row from their juxtaposition
are a `Record.MergeRun` (`Record.mergeRun_of_itemsL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable (Cat) in
/-- **A row of steps on the target items and the reading they read**, a rotation moving a nonempty list of items at
the head of the reading to its back (see the head of the file). -/
inductive MgItemsRunL (r : Record) : CExpr P.R.signature → List Item → List RItem → List MgStep →
    CExpr P.R.signature → List Item → List RItem → Prop
  | nil (x : CExpr P.R.signature) (t : List Item) (X : List RItem) : MgItemsRunL r x t X [] x t X
  | rot {x x' : CExpr P.R.signature} {t t' t'' : List Item} {A Y X' : List RItem}
      {YC : List (ℕ × Bool) × List (ℕ × Bool)} {κ p : ℕ} {ss : List MgStep}
      (hr : RotItems Cat r.program (A.flatMap r.itemWord).length t (some YC) t')
      (h : MgItemsRunL r (Cat.rotE r.program x YC.1 YC.2) t' (Y ++ A) ss x' t'' X') :
      MgItemsRunL r x t (A ++ Y) (⟨some YC, none, κ, p⟩ :: ss) x' t'' X'
  | close {x x' : CExpr P.R.signature} {t t' t'' : List Item} {X₁ X₂ X' : List RItem} {κ p : ℕ}
      {Ayb : List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)} {ss : List MgStep}
      (hcr : (κ, p) ∈ Record.crossingItems r)
      (hc : CloseItems Cat r.program (X₁.flatMap r.itemWord).length t (some Ayb) t')
      (hab : ∀ p', Ayb.2.1.1 = Cat.flatAddr r.program p' → p' < r.program.length →
        (r.itemWord ⟨κ, some false, p⟩ ++ r.itemWord ⟨κ, some true, p⟩).length = 2 * (r.program.word p').length)
      (h : MgItemsRunL r (.comp x (Cat.capStepM r.program Ayb.1 Ayb.2.1 Ayb.2.2)) t' (X₁ ++ X₂) ss x' t'' X') :
      MgItemsRunL r x t (X₁ ++ ⟨κ, some false, p⟩ :: ⟨κ, some true, p⟩ :: X₂) (⟨none, some Ayb, κ, p⟩ :: ss) x' t'' X'

/-- **The row on the expansions, the ports and the reading.** -/
theorem MgItemsRunL.spec {r : Record} {x x' : CExpr P.R.signature} {t t' : List Item} {X X' : List RItem}
    {ss : List MgStep} (h : MgItemsRunL Cat r x t X ss x' t' X') (hs : SlotTrack r t X) :
    x' = mgRunE Cat r.program ss x ∧ MgRunFits Cat r.program ss (Cat.ports r.program t) ∧
      mgRunPorts ss (Cat.ports r.program t) = Cat.ports r.program t' ∧
      MgRunRegions Cat r ss (Record.itemSlots Cat r X) ∧
      mgRunL Cat r.program ss (Record.itemSlots Cat r X) = Record.itemSlots Cat r X' ∧ SlotTrack r t' X' := by
  induction h with
  | nil x t X => exact ⟨rfl, trivial, rfl, trivial, rfl, hs⟩
  | @rot x x' t t' t'' A Y X' YC κ p ss hr h ih =>
    obtain ⟨hs', hl, hrot⟩ := SlotTrack.rot (X := A) (Y := Y) hs hr (fun h' => by cases h')
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ih hs'
    have hp := rotItems_ports hr
    refine ⟨e1, ⟨⟨fun YC' h' => ?_, fun t' h' => (by cases h')⟩, ?_⟩, ?_, ⟨fun t' h' => (by cases h'), ?_⟩, ?_, e6⟩
    · cases h'; exact hp.1 YC rfl
    · show MgRunFits Cat r.program ss (closeOPorts none (rotOPorts (some YC) (Cat.ports r.program t)))
      simp only [closeOPorts]; rw [hp.2]; exact e2
    · show mgRunPorts ss (closeOPorts none (rotOPorts (some YC) (Cat.ports r.program t))) = _
      simp only [closeOPorts]; rw [hp.2]; exact e3
    · show MgRunRegions Cat r ss (closeOTgt Cat r.program none ((Record.itemSlots Cat r (A ++ Y)).rotate
        (Cat.rotOLen r.program (some YC))))
      simp only [closeOTgt]
      rw [← hrot]; exact e4
    · show mgRunL Cat r.program ss (closeOTgt Cat r.program none ((Record.itemSlots Cat r (A ++ Y)).rotate
        (Cat.rotOLen r.program (some YC)))) = _
      simp only [closeOTgt]
      rw [← hrot]; exact e5
  | @close x x' t t' t'' X₁ X₂ X' κ p Ayb ss hcr hc hab h ih =>
    obtain ⟨hs', hA, hm⟩ := SlotTrack.close hs hc hab
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ih hs'
    have hp := closeItems_ports hc hs.prog
    have hlen0 : Cat.rotOLen r.program (none : Option (List (ℕ × Bool) × List (ℕ × Bool))) = 0 := rfl
    have hsl : closeOTgt Cat r.program (some Ayb) ((Record.itemSlots Cat r
        (X₁ ++ ⟨κ, some false, p⟩ :: ⟨κ, some true, p⟩ :: X₂)).rotate 0) = Record.itemSlots Cat r (X₁ ++ X₂) := by
      rw [List.rotate_zero]
      simp only [closeOTgt]
      rw [itemSlots_close r X₁ X₂ _ _ hA hm]
    refine ⟨e1, ⟨⟨fun YC' h' => (by cases h'), fun t₀ h' => ?_⟩, ?_⟩, ?_, ⟨fun t₀ h' => ?_, ?_⟩, ?_, e6⟩
    · cases h'
      obtain ⟨M, hM, hMl⟩ := hp.1 Ayb rfl
      exact ⟨M, hM, hMl⟩
    · show MgRunFits Cat r.program ss (closeOPorts (some Ayb) (rotOPorts none (Cat.ports r.program t)))
      simp only [rotOPorts]; rw [hp.2]; exact e2
    · show mgRunPorts ss (closeOPorts (some Ayb) (rotOPorts none (Cat.ports r.program t))) = _
      simp only [rotOPorts]; rw [hp.2]; exact e3
    · cases h'
      refine ⟨X₁, X₂, hcr, ?_, hA, hm⟩
      rw [hlen0, List.rotate_zero]
    · show MgRunRegions Cat r ss (MgStep.list Cat r.program ⟨none, some Ayb, κ, p⟩ _)
      unfold MgStep.list; rw [hlen0, hsl]; exact e4
    · show mgRunL Cat r.program ss (MgStep.list Cat r.program ⟨none, some Ayb, κ, p⟩ _) = _
      unfold MgStep.list; rw [hlen0, hsl]; exact e5

/-- Two rows one after the other. -/
theorem MgItemsRunL.append {r : Record} {x x' x'' : CExpr P.R.signature} {t t' t'' : List Item}
    {X X' X'' : List RItem} {ss ss' : List MgStep} (h : MgItemsRunL Cat r x t X ss x' t' X')
    (h' : MgItemsRunL Cat r x' t' X' ss' x'' t'' X'') : MgItemsRunL Cat r x t X (ss ++ ss') x'' t'' X'' := by
  induction h with
  | nil => exact h'
  | rot hr _ ih => exact .rot hr (ih h')
  | close hcr hc hab _ ih => exact .close hcr hc hab (ih h')

/-- **The keys closed by a row** are the keys of its closings. -/
theorem MgItemsRunL.gone_key {r : Record} {x x' : CExpr P.R.signature} {t t' : List Item} {X X' : List RItem}
    {ss : List MgStep} (h : MgItemsRunL Cat r x t X ss x' t' X') :
    ∀ s ∈ ss, ∀ t₀, s.close = some t₀ → (s.key, s.node) ∈ Record.crossingItems r := by
  induction h with
  | nil => intro s hs; simp at hs
  | rot _ _ ih =>
    intro s hs t₀ ht
    rcases List.mem_cons.mp hs with rfl | hs
    · cases ht
    · exact ih s hs t₀ ht
  | close hcr _ _ _ ih =>
    intro s hs t₀ ht
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hcr
    · exact ih s hs t₀ ht

set_option hygiene false in
local notation "XB" => Record.nodeTagged Cat K r (Record.faceContent r fB)
set_option hygiene false in
local notation "XD" => Record.nodeTagged Cat K r (Record.faceContent r fD)

/-- **The merged content from a row of rotations past several items and closings on the target items of the two
faces** (`Record.MergeRun`), as `Record.mergeRun_of_items`. -/
theorem Record.mergeRun_of_itemsL {r R : Record} {fB fD mF : ℕ} {ss : List MgStep} {E' : CExpr P.R.signature}
    {tB tD t' : List Item} {X' : List RItem} (prog : R.program = r.program) (hfB : fB < r.faces.length)
    (hfD : fD < r.faces.length) (hne : fB ≠ fD) (hmF : mF < R.faces.length)
    (sB : StepState (Cat := Cat) (ws := r.program) XB (Cat.ports r.program tB))
    (sD : StepState (Cat := Cat) (ws := r.program) XD (Cat.ports r.program tD))
    (wB : SlotTrack r tB (Record.faceReading (r.faces.getD fB ([], [], 0))))
    (wD : SlotTrack r tD (Record.faceReading (r.faces.getD fD ([], [], 0))))
    (hrun : MgItemsRunL Cat r (.tensor XB XD) (tB ++ tD)
      (Record.faceReading (r.faces.getD fB ([], [], 0)) ++ Record.faceReading (r.faces.getD fD ([], [], 0)))
      ss E' t' X')
    (htag : Record.nodeTagged Cat K R (Record.faceContent R mF) = E')
    (hread : Record.readingSlots Cat R mF = Record.itemSlots Cat r X')
    (kept : ∀ κ, ¬ mgRunGone ss κ → Record.SideAgree r R κ)
    (keyed : ∀ fx, (fx = fB ∨ fx = fD) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat r fx)[j]? = some (κ, c, k) → j = b + k)
    (tgtCov : ∀ fx, (fx = fB ∨ fx = fD) → ∀ q < r.program.length,
      TgtCover Cat r.program (Record.nodeTagged Cat K r (Record.faceContent r fx))
        (if fx = fB then Cat.ports r.program tB else Cat.ports r.program tD) (Cat.flatAddr r.program q)) :
    Record.MergeRun Cat K r R fB fD mF ss (Cat.ports r.program tB) (Cat.ports r.program tD) := by
  obtain ⟨e1, hfits, -, hreg, hL, -⟩ := hrun.spec (wB.append wD)
  have zB : (Record.readingSlots Cat r fB).length = Cat.pLen r.program (Cat.ports r.program tB) := by
    rw [readingSlots_eq_itemSlots, wB.pLen_ports]
  have zD : (Record.readingSlots Cat r fD).length = Cat.pLen r.program (Cat.ports r.program tD) := by
    rw [readingSlots_eq_itemSlots, wD.pLen_ports]
  have lB : (Record.readingSlots Cat r fB).length = (tgtL (Cat.plusProgram r.program) XB 0).length := by
    rw [zB, sB.2]
  have lD : (Record.readingSlots Cat r fD).length = (tgtL (Cat.plusProgram r.program) XD 0).length := by
    rw [zD, sD.2]
  have hZ : (Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD).map Prod.fst =
      Record.itemSlots Cat r (Record.faceReading (r.faces.getD fB ([], [], 0)) ++
        Record.faceReading (r.faces.getD fD ([], [], 0))) := by
    unfold Record.facePairs
    rw [List.map_append, List.map_fst_zip (by simp [lB]), List.map_fst_zip (by simp [lD]), itemSlots_append,
      readingSlots_eq_itemSlots, readingSlots_eq_itemSlots]
  rw [ports_append_items] at hfits
  refine ⟨prog, hfB, hfD, hne, hmF, by rw [htag, e1]; rfl, sB, sD, hfits, lB, lD, zB, zD, ?_, by rw [hZ]; exact hreg,
    kept, keyed, tgtCov⟩
  unfold Record.sbmPairs
  rw [mgRunL_map, hZ, hL, hread]

end SymPlGH.Paper.Section14Record
