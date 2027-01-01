module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeRuns

/-!
# A row of steps on the target items and the reading they read (Theorem 14.10, `The diagram`; Lemma 14.23)

`MgItemsRun r x t X ss x' t' X'`: from the expansion `x` with the target items `t` reading the items `X` of a reading,
the row `ss` of steps reaches `x'`, `t'`, `X'`: a rotation past the first item of the reading (its letters, `RotItems`)
moves that item to the back; a closing (`CloseItems`) at the near side and then the far side of the crossing of a key
by a node, next to each other in the reading, takes the two sides out. Then the row fits the ports of the target, its
closings meet the near and the far sides of their crossings (`MgRunRegions`), and the letters of the reading pass
through the row as the letters of the target (`MgItemsRun.spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable (Cat) in
/-- **A row of steps on the target items and the reading they read** (see the head of the file). -/
inductive MgItemsRun (r : Record) : CExpr P.R.signature → List Item → List RItem → List MgStep →
    CExpr P.R.signature → List Item → List RItem → Prop
  | nil (x : CExpr P.R.signature) (t : List Item) (X : List RItem) : MgItemsRun r x t X [] x t X
  | rot {x x' : CExpr P.R.signature} {t t' t'' : List Item} {a : RItem} {Y X' : List RItem}
      {YC : List (ℕ × Bool) × List (ℕ × Bool)} {κ p : ℕ} {ss : List MgStep}
      (hr : RotItems Cat r.program (r.itemWord a).length t (some YC) t')
      (h : MgItemsRun r (Cat.rotE r.program x YC.1 YC.2) t' (Y ++ [a]) ss x' t'' X') :
      MgItemsRun r x t (a :: Y) (⟨some YC, none, κ, p⟩ :: ss) x' t'' X'
  | close {x x' : CExpr P.R.signature} {t t' t'' : List Item} {X₁ X₂ X' : List RItem} {κ p : ℕ}
      {Ayb : List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)} {ss : List MgStep}
      (hcr : (κ, p) ∈ Record.crossingItems r)
      (hc : CloseItems Cat r.program (X₁.flatMap r.itemWord).length t (some Ayb) t')
      (hab : ∀ p', Ayb.2.1.1 = Cat.flatAddr r.program p' → p' < r.program.length →
        (r.itemWord ⟨κ, some false, p⟩ ++ r.itemWord ⟨κ, some true, p⟩).length = 2 * (r.program.word p').length)
      (h : MgItemsRun r (.comp x (Cat.capStepM r.program Ayb.1 Ayb.2.1 Ayb.2.2)) t' (X₁ ++ X₂) ss x' t'' X') :
      MgItemsRun r x t (X₁ ++ ⟨κ, some false, p⟩ :: ⟨κ, some true, p⟩ :: X₂) (⟨none, some Ayb, κ, p⟩ :: ss) x' t'' X'

/-- **The row on the expansions, the ports and the reading** (see the head of the file). -/
theorem MgItemsRun.spec {r : Record} {x x' : CExpr P.R.signature} {t t' : List Item} {X X' : List RItem}
    {ss : List MgStep} (h : MgItemsRun Cat r x t X ss x' t' X') (hs : SlotTrack r t X) :
    x' = mgRunE Cat r.program ss x ∧ MgRunFits Cat r.program ss (Cat.ports r.program t) ∧
      mgRunPorts ss (Cat.ports r.program t) = Cat.ports r.program t' ∧
      MgRunRegions Cat r ss (Record.itemSlots Cat r X) ∧
      mgRunL Cat r.program ss (Record.itemSlots Cat r X) = Record.itemSlots Cat r X' ∧ SlotTrack r t' X' := by
  induction h with
  | nil x t X => exact ⟨rfl, trivial, rfl, trivial, rfl, hs⟩
  | @rot x x' t t' t'' a Y X' YC κ p ss hr h ih =>
    obtain ⟨hs', hl, hrot⟩ := SlotTrack.rot (X := [a]) (Y := Y) hs (by simpa using hr) (fun h' => by cases h')
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ih hs'
    have hp := rotItems_ports hr
    refine ⟨e1, ⟨⟨fun YC' h' => ?_, fun t' h' => (by cases h')⟩, ?_⟩, ?_, ⟨fun t' h' => (by cases h'), ?_⟩, ?_, e6⟩
    · cases h'; exact hp.1 YC rfl
    · show MgRunFits Cat r.program ss (closeOPorts none (rotOPorts (some YC) (Cat.ports r.program t)))
      simp only [closeOPorts]; rw [hp.2]; exact e2
    · show mgRunPorts ss (closeOPorts none (rotOPorts (some YC) (Cat.ports r.program t))) = _
      simp only [closeOPorts]; rw [hp.2]; exact e3
    · show MgRunRegions Cat r ss (closeOTgt Cat r.program none ((Record.itemSlots Cat r (a :: Y)).rotate
        (Cat.rotOLen r.program (some YC))))
      simp only [closeOTgt]
      rw [show a :: Y = [a] ++ Y from rfl, ← hrot]; exact e4
    · show mgRunL Cat r.program ss (closeOTgt Cat r.program none ((Record.itemSlots Cat r (a :: Y)).rotate
        (Cat.rotOLen r.program (some YC)))) = _
      simp only [closeOTgt]
      rw [show a :: Y = [a] ++ Y from rfl, ← hrot]; exact e5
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
theorem MgItemsRun.append {r : Record} {x x' x'' : CExpr P.R.signature} {t t' t'' : List Item}
    {X X' X'' : List RItem} {ss ss' : List MgStep} (h : MgItemsRun Cat r x t X ss x' t' X')
    (h' : MgItemsRun Cat r x' t' X' ss' x'' t'' X'') : MgItemsRun Cat r x t X (ss ++ ss') x'' t'' X'' := by
  induction h with
  | nil => exact h'
  | rot hr _ ih => exact .rot hr (ih h')
  | close hcr hc hab _ ih => exact .close hcr hc hab (ih h')

/-- **The keys closed by a row** are the keys of its closings. -/
theorem MgItemsRun.gone_key {r : Record} {x x' : CExpr P.R.signature} {t t' : List Item} {X X' : List RItem}
    {ss : List MgStep} (h : MgItemsRun Cat r x t X ss x' t' X') :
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

/-- The ports of target items reading a reading have as many letters as the reading. -/
theorem SlotTrack.pLen_ports {r : Record} {t : List Item} {X : List RItem} (h : SlotTrack r t X) :
    Cat.pLen r.program (Cat.ports r.program t) = (Record.itemSlots Cat r X).length := by
  rw [pLen_ports_flatW t h.prog, h.word, flatW_flatMap_itemWord_length]

set_option hygiene false in
local notation "XB" => Record.nodeTagged Cat K r (Record.faceContent r fB)
set_option hygiene false in
local notation "XD" => Record.nodeTagged Cat K r (Record.faceContent r fD)

/-- **The merged content from a row on the target items of the two faces** (`Record.MergeRun`): the contents of the
two faces read their readings at their target items, the row goes from their juxtaposition to the merged content of
`R`, and the merged face of `R` reads the reading reached by the row. -/
theorem Record.mergeRun_of_items {r R : Record} {fB fD mF : ℕ} {ss : List MgStep} {E' : CExpr P.R.signature}
    {tB tD t' : List Item} {X' : List RItem} (prog : R.program = r.program) (hfB : fB < r.faces.length)
    (hfD : fD < r.faces.length) (hne : fB ≠ fD) (hmF : mF < R.faces.length)
    (sB : StepState (Cat := Cat) (ws := r.program) XB (Cat.ports r.program tB))
    (sD : StepState (Cat := Cat) (ws := r.program) XD (Cat.ports r.program tD))
    (wB : SlotTrack r tB (Record.faceReading (r.faces.getD fB ([], [], 0))))
    (wD : SlotTrack r tD (Record.faceReading (r.faces.getD fD ([], [], 0))))
    (hrun : MgItemsRun Cat r (.tensor XB XD) (tB ++ tD)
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
