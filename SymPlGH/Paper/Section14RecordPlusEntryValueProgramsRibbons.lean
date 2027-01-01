module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsSteps
public import SymPlGH.Paper.Section14RecordPlusRunsChainInduction

/-!
# The values of the ribbons and of the corrections as tables (Section 14.10, Lemma 14.47; Lemma 14.37)

The value of the ribbon of a flattened node (`Record.ribbonValF`, with fuel) reads the values of the ribbons of its
parents through slots, which are flattened nodes. So the values at fuel `f` of all the flattened nodes are a table
(`ribTable f`), computed from the table at fuel `f - 1` by one pass over the nodes (`ribLayer`), and the value of any
node at fuel `f + 1` is read off the table at fuel `f` (`ribAt`, `ribAt_ribTable`). Likewise the corrections
(`Record.refCorrF`, `refTable`, `refAt_refTable`): a node without decoration in a parent reads the correction of the
parent, a flattened node. The values along the pieces of a ribbon, from the first end, read the ribbons of the parents
off the table at full fuel plus one (`pieceVals_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record

section Tables

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) {M : Type} [Group M]
  (step : ℕ → OccBlock → OccBlock → M)

theorem piecesVals_congrV (X : ℕ) (pv pv' : Piece → M) (ends : Piece → OccBlock × OccBlock) :
    ∀ (ps : List Piece) (acc : M) (prev : Option OccBlock), (∀ p ∈ ps, pv p = pv' p) →
      piecesVals step X pv ends acc prev ps = piecesVals step X pv' ends acc prev ps
  | [], _, _, _ => rfl
  | p :: ps, acc, prev, h => by
      simp only [piecesVals, h p List.mem_cons_self]
      rw [piecesVals_congrV X pv pv' ends ps _ _ (fun q hq => h q (List.mem_cons_of_mem _ hq))]

/-- The pieces of the ribbon of a node. -/
def Record.ribPieces (X : ℕ) : List Piece := (Record.chainOfF Cat K r X).map Prod.fst |>.getD []

/-- The value of a piece, the values of the ribbons of the parents read off a table. -/
def ribPV (tab : List M) (p : Piece) : M :=
  match p.src with
  | .root _ => 1
  | .slot i _ => if p.flip then (tab.getD i 1)⁻¹ else tab.getD i 1

/-- **The value of the ribbon of a node**, the values of the ribbons of its parents read off a table. -/
def ribAt (tab : List M) (X : ℕ) : M :=
  piecesTotal step X (ribPV tab) (Record.pieceEndsD Cat K r X) (Record.ribPieces Cat K r X)

/-- **One pass over the flattened nodes.** -/
def ribLayer (tab : List M) : List M := (List.range (Cat.n0 r.program)).map (ribAt Cat K r step tab)

/-- **The values of the ribbons of the flattened nodes at fuel `f`.** -/
def ribTable (f : ℕ) : List M := (ribLayer Cat K r step)^[f] ((List.range (Cat.n0 r.program)).map fun _ => 1)

theorem slot_lt_n0 {X i c : ℕ} {p : Piece} (hp : p ∈ Record.ribPieces Cat K r X) (hs : p.src = .slot i c) :
    i < Cat.n0 r.program := by
  unfold Record.ribPieces at hp
  cases hC : Record.chainOfF Cat K r X with
  | none => rw [hC] at hp; simp at hp
  | some C =>
      rw [hC] at hp
      have h := mem_slot_of_chain Cat K r hC hp hs
      simp only [Record.flatSlots, List.mem_flatMap, List.mem_filter, List.mem_range] at h
      obtain ⟨i', ⟨hi', -⟩, hc⟩ := h
      simp only [List.mem_map] at hc
      obtain ⟨c', -, hc'⟩ := hc
      cases hc'
      exact hi'

theorem getD_map_rangeV {β : Type} (g : ℕ → β) (n i : ℕ) (dflt : β) (hi : i < n) :
    ((List.range n).map g).getD i dflt = g i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp

theorem ribAt_map (f : ℕ) (X : ℕ) :
    ribAt Cat K r step ((List.range (Cat.n0 r.program)).map (Record.ribbonValF Cat K step r f)) X =
      Record.ribbonValF Cat K step r (f + 1) X := by
  unfold ribAt
  rw [Record.ribbonValF]
  unfold piecesTotal
  refine congrArg (fun l => (Option.map Prod.snd l.getLast?).getD 1) (piecesVals_congrV step X _ _ _ _ 1 none ?_)
  intro p hp
  unfold ribPV
  cases hs : p.src with
  | root _ => rfl
  | slot i c =>
      try simp only []
      rw [getD_map_rangeV _ _ _ _ (slot_lt_n0 Cat K r hp hs)]

/-- **The table at fuel `f` holds the values of the ribbons at fuel `f`.** -/
theorem ribTable_eq : ∀ f : ℕ,
    ribTable Cat K r step f = (List.range (Cat.n0 r.program)).map (Record.ribbonValF Cat K step r f)
  | 0 => by simp [ribTable, Record.ribbonValF]
  | f + 1 => by
      rw [ribTable, Function.iterate_succ_apply', ← ribTable, ribTable_eq f, ribLayer]
      simp only [List.map_inj_left]
      intro X _
      exact ribAt_map Cat K r step f X

/-- **The value of the ribbon of any node** is read off the table at full fuel. -/
theorem ribAt_ribTable (X : ℕ) :
    ribAt Cat K r step (ribTable Cat K r step (Cat.n0 r.program)) X = Record.ribbonVal Cat K step r X := by
  rw [ribTable_eq, ribAt_map]
  rfl

/-- **The values along the pieces of the ribbon of a node** read the ribbons of the parents off the table at full fuel
plus one. -/
theorem pieceVals_eq (X : ℕ) :
    piecesVals step X (ribPV (ribTable Cat K r step (Cat.n0 r.program + 1))) (Record.pieceEndsD Cat K r X) 1 none
        (Record.ribPieces Cat K r X) = Record.pieceVals Cat K step r X := by
  unfold Record.pieceVals
  apply piecesVals_congrV
  intro p hp
  unfold ribPV Record.pieceVal
  cases hs : p.src with
  | root _ => rfl
  | slot i c =>
      try simp only []
      rw [ribTable_eq, getD_map_rangeV _ _ _ _ (slot_lt_n0 Cat K r hp hs)]
      rfl

end Tables

/-! ## The corrections as tables -/

section RefTables

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (r : Record) (y : List (Fin d))

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- **The correction of a node**, the corrections of the parents read off a table. -/
def refAt (tab : List VG) (X : ℕ) : VG :=
  match Record.plainParent Cat K r X with
  | some (i, c) => tab.getD i 1 * Record.slotEnd Cat K TL hτ code r y X i c
  | none => 1

/-- One pass of the corrections over the flattened nodes. -/
def refLayer (tab : List VG) : List VG := (List.range (Cat.n0 r.program)).map (refAt Cat K TL hτ code r y tab)

/-- **The corrections of the flattened nodes at fuel `f`.** -/
def refTable (f : ℕ) : List VG := (refLayer Cat K TL hτ code r y)^[f] ((List.range (Cat.n0 r.program)).map fun _ => 1)

theorem plainParent_lt {X i c : ℕ} (h : Record.plainParent Cat K r X = some (i, c)) : i < Cat.n0 r.program := by
  unfold Record.plainParent at h
  have hm := List.mem_of_find?_eq_some h
  simp only [Record.flatSlots, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map] at hm
  obtain ⟨i', ⟨hi', -⟩, c', -, hc'⟩ := hm
  cases hc'
  exact hi'

theorem refAt_map (f X : ℕ) :
    refAt Cat K TL hτ code r y ((List.range (Cat.n0 r.program)).map (Record.refCorrF Cat K TL hτ code r y f)) X =
      Record.refCorrF Cat K TL hτ code r y (f + 1) X := by
  unfold refAt
  rw [Record.refCorrF]
  cases h : Record.plainParent Cat K r X with
  | none => rfl
  | some ic =>
      obtain ⟨i, c⟩ := ic
      try simp only []
      rw [getD_map_rangeV _ _ _ _ (plainParent_lt Cat K r h)]

theorem refTable_eq : ∀ f : ℕ,
    refTable Cat K TL hτ code r y f = (List.range (Cat.n0 r.program)).map (Record.refCorrF Cat K TL hτ code r y f)
  | 0 => by simp [refTable, Record.refCorrF]
  | f + 1 => by
      rw [refTable, Function.iterate_succ_apply', ← refTable, refTable_eq f, refLayer]
      simp only [List.map_inj_left]
      intro X _
      exact refAt_map Cat K TL hτ code r y f X

/-- **The correction of any node** is read off the table at full fuel. -/
theorem refAt_refTable (X : ℕ) :
    refAt Cat K TL hτ code r y (refTable Cat K TL hτ code r y (Cat.n0 r.program)) X = Record.refCorr Cat K TL hτ code r y X := by
  rw [refTable_eq, refAt_map]
  rfl

end RefTables

end SymPlGH.Paper.Section14Record
