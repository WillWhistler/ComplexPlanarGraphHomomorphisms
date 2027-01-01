module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTrees
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv

/-!
# The letters of the sides after the merge (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

The letters of the sides of the crossings and of the strings of the readout leaves with the key `κ` depend only on
the program, on the crossings and readout leaves with that key, and on the orientation of the crossing
(`Record.SideAgree`): the letters, the ends, the auxiliary ends and the starts, the occurrences and the joins
between them agree (`Record.SideAgree.letter`, ...).

After the merge (`Record.mergeOp`) every key that is not that of a dropped chain (`Record.MgGone`) keeps its side
letters, against the record before the merge with the program of the merge (`Record.mgProgRec`, which grows the
program only: `progGrow_mgProgRec`): `sideAgree_mergeOp`. A key of a dropped chain has no side letter left
(`mergeOp_gone_letter`, ...).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-! ## Records with the same program and the same items of one key -/

/-- **Two records with the same program and the same crossings, readout leaves and orientations of the key `κ`.** -/
structure Record.SideAgree (s s' : Record) (κ : ℕ) : Prop where
  program : s'.program = s.program
  cross : ∀ p, (κ, p) ∈ Record.crossingItems s' ↔ (κ, p) ∈ Record.crossingItems s
  read : ∀ p d, (κ, p, d) ∈ Record.readoutItems s' ↔ (κ, p, d) ∈ Record.readoutItems s
  dual : ∀ c, Record.sideDual s' κ c = Record.sideDual s κ c

theorem itemLen_of_program {s s' : Record} (h : s'.program = s.program) : Record.itemLen Cat s' = Record.itemLen Cat s := by
  funext q; unfold Record.itemLen; rw [h]

theorem readoutPairs_of_program {s s' : Record} (h : s'.program = s.program) :
    Record.readoutPairs Cat s' = Record.readoutPairs Cat s := by
  funext p d
  induction d generalizing p with
  | zero => funext off; rfl
  | succ d ih =>
    funext off
    simp only [Record.readoutPairs, h, itemLen_of_program Cat h]
    split <;> try rfl
    split <;> try rfl
    rw [ih]

namespace Record.SideAgree

variable {Cat K} {s s' : Record} {κ : ℕ} (h : Record.SideAgree s s' κ)
include h

theorem letter (c k : ℕ) : Record.WLetter Cat K s' (.side κ c k) ↔ Record.WLetter Cat K s (.side κ c k) := by
  simp only [Record.WLetter, itemLen_of_program Cat h.program, h.cross, h.read]

theorem wend (c k : ℕ) : Record.WEnd Cat K s' (.side κ c k) ↔ Record.WEnd Cat K s (.side κ c k) := by
  simp only [Record.WEnd, itemLen_of_program Cat h.program, readoutPairs_of_program Cat h.program, h.read]

theorem sideAux (k : ℕ) : Record.WSideAux Cat s' κ k ↔ Record.WSideAux Cat s κ k := by
  simp only [Record.WSideAux, itemLen_of_program Cat h.program, readoutPairs_of_program Cat h.program, h.read,
    h.program]

theorem sideStart (k : ℕ) : Record.WSideStart Cat s' κ k ↔ Record.WSideStart Cat s κ k := by
  simp only [Record.WSideStart, itemLen_of_program Cat h.program, readoutPairs_of_program Cat h.program, h.read,
    h.program]

theorem sideOcc (q c : ℕ) (kd : ℕ × Bool) : Record.SideOcc Cat s' q κ c kd ↔ Record.SideOcc Cat s q κ c kd := by
  simp only [Record.SideOcc, h.cross, h.read, h.program, h.dual]

theorem occ (q p c k : ℕ) : Record.WOcc Cat K s' q p (.side κ c k) ↔ Record.WOcc Cat K s q p (.side κ c k) := by
  rw [wOcc_side_iff, wOcc_side_iff, itemLen_of_program Cat h.program]
  simp only [h.sideOcc]

theorem join (c k κ' c' k' : ℕ) :
    Record.WJoin Cat K s' (.side κ c k) (.side κ' c' k') ↔ Record.WJoin Cat K s (.side κ c k) (.side κ' c' k') := by
  simp only [Record.WJoin]
  constructor
  · rintro ⟨rfl, hj⟩
    refine ⟨rfl, ?_⟩
    simpa only [itemLen_of_program Cat h.program, readoutPairs_of_program Cat h.program, h.cross, h.read] using hj
  · rintro ⟨rfl, hj⟩
    refine ⟨rfl, ?_⟩
    simpa only [itemLen_of_program Cat h.program, readoutPairs_of_program Cat h.program, h.cross, h.read] using hj

end Record.SideAgree

/-! ## The sides after the merge -/

section MergeOp

variable {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (r : Record) (i : ℕ) (vis : Bool)

/-- **The record before the merge, with the program of the merge.** -/
def Record.mgProgRec : Record := { r with program := (r.mergeOp i vis ops).program }

/-- The record with the program of the merge grows the program only. -/
theorem progGrow_mgProgRec : Record.ProgGrow r (r.mgProgRec K ops i vis) := by
  obtain ⟨more, hm⟩ := (mgContent_agree ops r i vis).program
  exact ⟨⟨more, hm⟩, rfl, rfl, rfl, rfl, rfl⟩


theorem mgGone_congr {s : Record} (hA : M2RotAgree r s) (ρ : Option (ℕ × ℕ × Bool)) (κ : ℕ) :
    s.MgGone i ρ κ ↔ r.MgGone i ρ κ := by
  unfold Record.MgGone Record.mgKzN Record.mgKbN
  rw [hA.vertexTrees, hA.graph]

variable (hS : ∀ s ∈ r.stretches, ubKeep r.graph i s.1 = false → s.2 = [])
  (hk : (r.trees.flatMap RTree.keys).Nodup)
include hS hk

/-- **Every key that is not that of a dropped chain keeps its side letters after the merge**, against the record
before it with the program of the merge. -/
theorem sideAgree_mergeOp {κ : ℕ} (hg : ¬ r.MgGone i (r.mgRoot i vis) κ) :
    Record.SideAgree (r.mgProgRec K ops i vis) (r.mergeOp i vis ops) κ := by
  have hA := mgContent_agree ops r i vis
  set r₅ := r.mgContent i vis ops with hr₅
  have hS₅ : ∀ s ∈ r₅.stretches, ubKeep r₅.graph i s.1 = false → s.2 = [] := by
    rw [hA.stretches, hA.graph]; exact hS
  have hk₅ : (r₅.trees.flatMap RTree.keys).Nodup := by rw [hA.trees]; exact hk
  have hg₅ : ¬ r₅.MgGone i (r.mgRoot i vis) κ := by rw [mgGone_congr r i hA]; exact hg
  have hC : Record.crossingItems r₅ = Record.crossingItems r := by unfold Record.crossingItems; rw [hA.trees]
  have hI : Record.crossingInvs r₅ = Record.crossingInvs r := by unfold Record.crossingInvs; rw [hA.trees]
  have hR : Record.readoutItems r₅ = Record.readoutItems r := by unfold Record.readoutItems; rw [hA.trees]
  refine ⟨rfl, fun p => ?_, fun p d => ?_, fun c => ?_⟩
  · show (κ, p) ∈ Record.crossingItems (r₅.mgBase i (r.mgRoot i vis)) ↔ (κ, p) ∈ Record.crossingItems r
    rw [← hC]
    exact ⟨crossingItems_mgBase_sub r₅ i _ hS₅, fun h => crossingItems_mgBase_kept r₅ i _ hS₅ h hg₅⟩
  · show (κ, p, d) ∈ Record.readoutItems (r₅.mgBase i (r.mgRoot i vis)) ↔ (κ, p, d) ∈ Record.readoutItems r
    rw [readoutItems_mgBase r₅ i _ hS₅, hR]
  · show Record.sideDual (r₅.mgBase i (r.mgRoot i vis)) κ c = Record.sideDual r κ c
    rw [sideDual_mgBase r₅ i _ hS₅ hk₅ hg₅]
    unfold Record.sideDual; rw [hI]

/-- **A key of a dropped chain names no crossing and no readout leaf after the merge.** -/
theorem mergeOp_gone_items {κ : ℕ} (hg : r.MgGone i (r.mgRoot i vis) κ) :
    (∀ p, (κ, p) ∉ Record.crossingItems (r.mergeOp i vis ops)) ∧
      ∀ p d, (κ, p, d) ∉ Record.readoutItems (r.mergeOp i vis ops) := by
  have hA := mgContent_agree ops r i vis
  set r₅ := r.mgContent i vis ops with hr₅
  have hS₅ : ∀ s ∈ r₅.stretches, ubKeep r₅.graph i s.1 = false → s.2 = [] := by
    rw [hA.stretches, hA.graph]; exact hS
  have hk₅ : (r₅.trees.flatMap RTree.keys).Nodup := by rw [hA.trees]; exact hk
  have hg₅ : r₅.MgGone i (r.mgRoot i vis) κ := by rw [mgGone_congr r i hA]; exact hg
  have habs := mgGone_absent r₅ i _ hS₅ hk₅ hg₅
  refine ⟨fun p hp => habs ?_, fun p d hp => habs ?_⟩
  · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hp
    exact List.mem_flatMap.mpr ⟨t, ht, RTree.crossingsKN_keys t _ hx⟩
  · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hp
    exact List.mem_flatMap.mpr ⟨t, ht, RTree.readoutsKND_keys t _ hx⟩

/-- **A key of a dropped chain has no side letter after the merge.** -/
theorem mergeOp_gone_letter {κ : ℕ} (hg : r.MgGone i (r.mgRoot i vis) κ) (c k : ℕ) :
    ¬ Record.WLetter Cat K (r.mergeOp i vis ops) (.side κ c k) := by
  obtain ⟨h1, h2⟩ := mergeOp_gone_items K ops r i vis hS hk hg
  rintro (⟨p, hp, -⟩ | ⟨p, d, hp, -⟩)
  · exact h1 p hp
  · exact h2 p d hp

theorem mergeOp_gone_occ {κ : ℕ} (hg : r.MgGone i (r.mgRoot i vis) κ) (q p c k : ℕ) :
    ¬ Record.WOcc Cat K (r.mergeOp i vis ops) q p (.side κ c k) := by
  obtain ⟨h1, h2⟩ := mergeOp_gone_items K ops r i vis hS hk hg
  rintro ⟨-, (⟨p', hp, -⟩ | ⟨p', d, hp, -⟩), -⟩
  · exact h1 p' hp
  · exact h2 p' d hp

theorem mergeOp_gone_join {κ : ℕ} (hg : r.MgGone i (r.mgRoot i vis) κ) (c k : ℕ) (b : WPos) :
    ¬ Record.WJoin Cat K (r.mergeOp i vis ops) (.side κ c k) b := by
  obtain ⟨h1, h2⟩ := mergeOp_gone_items K ops r i vis hS hk hg
  cases b with
  | content f x => exact fun h => h
  | side κ' c' k' =>
    rintro ⟨-, (⟨p, hp, -⟩ | ⟨p, d, hp, -⟩)⟩
    · exact h1 p hp
    · exact h2 p d hp

theorem mergeOp_gone_end {κ : ℕ} (hg : r.MgGone i (r.mgRoot i vis) κ) (c k : ℕ) :
    ¬ Record.WEnd Cat K (r.mergeOp i vis ops) (.side κ c k) := by
  obtain ⟨-, h2⟩ := mergeOp_gone_items K ops r i vis hS hk hg
  rintro ⟨p, d, hp, -⟩
  exact h2 p d hp

end MergeOp

end SymPlGH.Paper.Section14Record
