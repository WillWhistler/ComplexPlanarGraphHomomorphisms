module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveReroot
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverNorm

/-!
# Renaming the keys keeps the runs of the diagram (Theorem 14.10, `Clearing`; Lemma 14.23)

`Record.KeySwap`: the record `r'` is the record `r` with the keys renamed by a map `σ` that is its own inverse: the
program, the expressions, the contents and the forms stay, the letters of the readings, the crossings, the readout
leaves and the passages follow `σ`, and the shared leaves stay. Renaming the key of every letter of a side
(`keySwapW`) takes the letters, the joins, the ends and the occurrences of each diagram to those of the other
(`Record.KeySwap.swapRunIso`), so renaming the keys keeps the invariant of the expansion and the cover of the faces
(`Record.KeySwap.swapPlusInvCover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

variable (Cat K) in
/-- **The record `r'` is the record `r` with its keys renamed by `σ`** (see the head of the file). -/
structure Record.KeySwap (r r' : Record) (σ : ℕ → ℕ) : Prop where
  invol : ∀ x, σ (σ x) = x
  same : Record.SameContents r r'
  slots : ∀ f, Record.readingSlots Cat r' f = (Record.readingSlots Cat r f).map fun t => (σ t.1, t.2)
  crossings : ∀ κ p, (κ, p) ∈ Record.crossingItems r' ↔ (σ κ, p) ∈ Record.crossingItems r
  readouts : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r' ↔ (σ κ, p, d) ∈ Record.readoutItems r
  sideDual : ∀ κ c, Record.sideDual r' κ c = Record.sideDual r (σ κ) c
  shared : ∀ q, Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q

/-- **The letter with its key renamed.** -/
def keySwapW (σ : ℕ → ℕ) : WPos → WPos
  | .content f y => .content f y
  | .side κ c k => .side (σ κ) c k

/-- **The occurrence with its key renamed.** -/
def keySwapB (σ : ℕ → ℕ) : WBlock → WBlock
  | .content f B => .content f B
  | .side κ c off rev => .side (σ κ) c off rev

namespace Record.KeySwap

variable {r r' : Record} {σ : ℕ → ℕ} (h : Record.KeySwap Cat K r r' σ)
include h

theorem swapSymm : Record.KeySwap Cat K r' r σ where
  invol := h.invol
  same := ⟨h.same.program.symm, h.same.exprs.symm, h.same.faces.symm, fun f => (h.same.content f).symm,
    h.same.forms.symm⟩
  slots f := by
    rw [h.slots, List.map_map]
    conv_lhs => rw [← List.map_id (Record.readingSlots Cat r f)]
    apply List.map_congr_left
    intro t _
    simp [h.invol]
  crossings κ p := by rw [h.crossings, h.invol]
  readouts κ p d := by rw [h.readouts, h.invol]
  sideDual κ c := by rw [h.sideDual, h.invol]
  shared q := (h.shared q).symm

theorem itemLen' : Record.itemLen Cat r' = Record.itemLen Cat r := by
  funext q; unfold Record.itemLen; rw [h.same.program]

theorem readoutPairs' : Record.readoutPairs Cat r' = Record.readoutPairs Cat r := by
  funext p d
  induction d generalizing p with
  | zero => funext off; rfl
  | succ d ih =>
    funext off
    simp only [Record.readoutPairs, h.same.program, h.itemLen', ih]

theorem swapTag (f : ℕ) : Record.nodeTagged Cat K r' (Record.faceContent r' f) =
    Record.nodeTagged Cat K r (Record.faceContent r f) := contentTagged_of_same h.same f

theorem keySwapW_invol (x : WPos) : keySwapW σ (keySwapW σ x) = x := by
  cases x <;> simp [keySwapW, h.invol]

theorem keySwapB_invol (B : WBlock) : keySwapB σ (keySwapB σ B) = B := by
  cases B <;> simp [keySwapB, h.invol]

theorem cross_fwd {κ p : ℕ} (hc : (κ, p) ∈ Record.crossingItems r) : (σ κ, p) ∈ Record.crossingItems r' := by
  rw [h.crossings, h.invol]; exact hc

theorem read_fwd {κ p d : ℕ} (hc : (κ, p, d) ∈ Record.readoutItems r) : (σ κ, p, d) ∈ Record.readoutItems r' := by
  rw [h.readouts, h.invol]; exact hc

theorem sideDual_fwd (κ c : ℕ) : Record.sideDual r' (σ κ) c = Record.sideDual r κ c := by
  rw [h.sideDual, h.invol]

theorem slot_fwd {f j κ c k : ℕ} (hs : (Record.readingSlots Cat r f)[j]? = some (κ, c, k)) :
    (Record.readingSlots Cat r' f)[j]? = some (σ κ, c, k) := by
  rw [h.slots, List.getElem?_map, hs]; rfl

theorem letter_fwd (x : WPos) (hx : Record.WLetter Cat K r x) : Record.WLetter Cat K r' (keySwapW σ x) := by
  cases x with
  | content f y =>
    obtain ⟨hf, hl⟩ := hx
    exact ⟨by rw [h.same.faces]; exact hf, by rw [h.swapTag, h.same.program]; exact hl⟩
  | side κ c k =>
    rcases hx with ⟨p, hc, h2, h3⟩ | ⟨p, d, hc, h2, h3⟩
    · exact .inl ⟨p, h.cross_fwd hc, h2, by rw [h.itemLen']; exact h3⟩
    · exact .inr ⟨p, d, h.read_fwd hc, h2, by rw [h.itemLen']; exact h3⟩

theorem join_fwd (a b : WPos) (hab : Record.WJoin Cat K r a b) :
    Record.WJoin Cat K r' (keySwapW σ a) (keySwapW σ b) := by
  cases a with
  | content f x =>
    cases b with
    | content f' y =>
      obtain ⟨e, hf, φ, hφ⟩ := hab
      exact ⟨e, by rw [h.same.faces]; exact hf, φ, by rw [h.swapTag, h.same.program]; exact hφ⟩
    | side κ c k =>
      obtain ⟨hf, j, bb, h1, h2⟩ := hab
      exact ⟨by rw [h.same.faces]; exact hf, j, bb, by rw [h.swapTag, h.same.program]; exact h1, h.slot_fwd h2⟩
  | side κ c k =>
    cases b with
    | content f y => exact hab.elim
    | side κ' c' k' =>
      obtain ⟨e, hj⟩ := hab
      refine ⟨by rw [e], ?_⟩
      rcases hj with ⟨p, hc, h1, h2, h3, h4⟩ | ⟨p, d, hc, h1, h2, h3⟩
      · exact .inl ⟨p, h.cross_fwd hc, h1, h2, by rw [h.itemLen']; exact h3, by rw [h.itemLen']; exact h4⟩
      · exact .inr ⟨p, d, h.read_fwd hc, h1, h2, by rw [h.readoutPairs']; exact h3⟩

theorem end_fwd (x : WPos) (hx : Record.WEnd Cat K r x) : Record.WEnd Cat K r' (keySwapW σ x) := by
  cases x with
  | content f y =>
    obtain ⟨hf, e, he, hy⟩ := hx
    exact ⟨by rw [h.same.faces]; exact hf, e, by rw [h.swapTag]; exact he, hy⟩
  | side κ c k =>
    obtain ⟨p, d, hc, h1, h2, h3⟩ := hx
    exact ⟨p, d, h.read_fwd hc, h1, by rw [h.itemLen']; exact h2, by rw [h.readoutPairs']; exact h3⟩

theorem occ_fwd (q p : ℕ) (x : WPos) (hx : Record.WOcc Cat K r q p x) : Record.WOcc Cat K r' q p (keySwapW σ x) := by
  cases x with
  | content f y =>
    obtain ⟨hf, hl⟩ := hx
    exact ⟨by rw [h.same.faces]; exact hf, by rw [h.swapTag, h.same.program]; exact hl⟩
  | side κ c k =>
    obtain ⟨hp, h1, p', h2, kd, hkd, hk⟩ := hx
    refine ⟨by rw [h.itemLen']; exact hp, ?_, p', ?_, kd, ?_, by rw [h.itemLen']; exact hk⟩
    · rcases h1 with ⟨p'', hc, hc2⟩ | ⟨p'', d, hc, hc2⟩
      · exact .inl ⟨p'', h.cross_fwd hc, hc2⟩
      · exact .inr ⟨p'', d, h.read_fwd hc, hc2⟩
    · rcases h2 with hc | ⟨d, hc⟩
      · exact .inl (h.cross_fwd hc)
      · exact .inr ⟨d, h.read_fwd hc⟩
    · rw [h.same.program, h.sideDual_fwd]; exact hkd

theorem sideAux_fwd (κ k : ℕ) (ha : Record.WSideAux Cat r κ k) : Record.WSideAux Cat r' (σ κ) k := by
  obtain ⟨p, d, hc, h1, h2, a, ha, hca⟩ := ha
  exact ⟨p, d, h.read_fwd hc, by rw [h.itemLen']; exact h1, by rw [h.readoutPairs']; exact h2, a,
    by rw [h.same.program]; exact ha, hca⟩

theorem sideStart_fwd (κ k : ℕ) (ha : Record.WSideStart Cat r κ k) : Record.WSideStart Cat r' (σ κ) k := by
  obtain ⟨p, d, hc, h1, h2, a, ha, hca, hb⟩ := ha
  exact ⟨p, d, h.read_fwd hc, by rw [h.itemLen']; exact h1, by rw [h.readoutPairs']; exact h2, a,
    by rw [h.same.program]; exact ha, hca, hb⟩

theorem block_fwd (q : ℕ) (B : WBlock) (hB : Record.WBlockAt Cat K r q B) :
    Record.WBlockAt Cat K r' q (keySwapB σ B) := by
  cases B with
  | content f X =>
    obtain ⟨hf, hX⟩ := hB
    exact ⟨by rw [h.same.faces]; exact hf, by rw [h.swapTag, h.same.program]; exact hX⟩
  | side κ c off rev =>
    obtain ⟨h1, p', h2, hkd⟩ := hB
    refine ⟨?_, p', ?_, ?_⟩
    · rcases h1 with ⟨p'', hc, hc2⟩ | ⟨p'', d, hc, hc2⟩
      · exact .inl ⟨p'', h.cross_fwd hc, hc2⟩
      · exact .inr ⟨p'', d, h.read_fwd hc, hc2⟩
    · rcases h2 with hc | ⟨d, hc⟩
      · exact .inl (h.cross_fwd hc)
      · exact .inr ⟨d, h.read_fwd hc⟩
    · rw [h.same.program, h.sideDual_fwd]; exact hkd

theorem wLetter_fwd (q : ℕ) (B : WBlock) (p : ℕ) :
    Record.wLetter Cat r' q (keySwapB σ B) p = keySwapW σ (Record.wLetter Cat r q B p) := by
  cases B <;> simp [Record.wLetter, keySwapB, keySwapW, h.same.program, h.itemLen']

theorem step_fwd (q : ℕ) (B B' : WBlock) (hs : Record.WStep Cat K r q B B') :
    Record.WStep Cat K r' q (keySwapB σ B) (keySwapB σ B') := by
  cases B with
  | content f X =>
    cases B' with
    | content f' X' =>
      obtain ⟨e, hc⟩ := hs
      exact ⟨e, by rw [h.swapTag, h.same.program]; exact hc⟩
    | side κ c off rev =>
      intro p hp
      rw [h.itemLen'] at hp
      have e := h.join_fwd _ _ (hs p hp)
      rw [← h.wLetter_fwd, ← h.wLetter_fwd] at e
      exact e
  | side κ c off rev =>
    cases B' with
    | content f X => exact hs.elim
    | side κ' c' off' rev' =>
      intro p hp
      rw [h.itemLen'] at hp
      have e := h.join_fwd _ _ (hs p hp)
      rw [← h.wLetter_fwd, ← h.wLetter_fwd] at e
      exact e

/-- **Renaming the keys renames the letters of the diagram.** -/
theorem swapRunIso : Record.RunIso Cat K r r' (keySwapW σ) (fun _ => keySwapB σ) (fun _ => keySwapB σ) (fun _ => True) where
  same := h.same
  inv := h.keySwapW_invol
  content _ _ := rfl
  letter x hx := h.swapSymm.letter_fwd x hx
  join a b hab := Relation.EqvGen.rel _ _ (h.join_fwd a b hab)
  join' a b hab := Relation.EqvGen.rel _ _ (h.swapSymm.join_fwd a b hab)
  wend x hx := h.end_fwd x hx
  wend' x hx := h.swapSymm.end_fwd x hx
  occ q _ p x hx := h.occ_fwd q p x hx
  occ' q _ p x hx := h.swapSymm.occ_fwd q p x hx
  shared := h.shared
  sideAux κ k ha := ⟨σ κ, k, rfl, h.swapSymm.sideAux_fwd κ k ha⟩
  sideStart κ k ha := ⟨σ κ, k, rfl, h.sideStart_fwd κ k ha⟩
  sideStart' κ k ha := ⟨σ κ, k, rfl, h.swapSymm.sideStart_fwd κ k ha⟩
  block' q _ B hB := h.swapSymm.block_fwd q B hB
  step q _ B B' hB hB' hs := Relation.EqvGen.rel _ _ ⟨h.block_fwd q B hB, h.block_fwd q B' hB', h.step_fwd q B B' hs⟩
  backFwd q _ B _ := by rw [h.keySwapB_invol]; exact Relation.EqvGen.refl _
  newLeaf _ hq := absurd trivial hq
  newRibbons _ _ hq := absurd trivial hq
  newChains _ _ hq := absurd trivial hq

/-- **Renaming the keys keeps the invariant of the expansion and the cover of the faces.** -/
theorem swapPlusInvCover (hP : PlusInv Cat K r ∧ FaceCover Cat K r) : PlusInv Cat K r' ∧ FaceCover Cat K r' := by
  refine ⟨plusInv_of_runIso h.swapRunIso hP.1, faceCover_of_same h.same (fun t => (σ t.1, t.2)) ?_ h.slots hP.2⟩
  intro q hq _ κ c sd hs
  refine ⟨σ κ, c, sd, ?_, fun _ _ => rfl⟩
  exact (wBlockAt_side_iff Cat K r' q (σ κ) c sd.1 sd.2).mp
    (h.block_fwd q (.side κ c sd.1 sd.2) ((wBlockAt_side_iff Cat K r q κ c sd.1 sd.2).mpr hs))

end Record.KeySwap

end SymPlGH.Paper.Section14Record
