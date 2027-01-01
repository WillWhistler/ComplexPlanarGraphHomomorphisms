module

public import SymPlGH.Paper.Section14RecordPlusRunsLinks
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotContent
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseDiagram
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSides
public import SymPlGH.Paper.Section14RecordPlusRunsStarts
public import SymPlGH.Paper.Section14RecordPlusDecoRunOccurs
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf

/-!
# A content replaced in its face, with a new readout leaf beside it (Lemma 14.40)

Let the record `s'` have the program and the expressions of `s`, and differ from it only at the face `fi` and in one
new readout leaf: the face `fi` has the new content `E` in place of the content `C`, and its reading is the reading
of `s` with the items of the new readout leaf (key `κ₀`, node `pD`, no absorbed crossings) before it (`side`) or
after it; the trees of `s'` are those of `s` with that leaf added (`Record.SwapContent`). The letters of `E` away from
the created runs (`NewE`) go back to letters of `C` away from the removed runs (`GoneC`) by `bE`, and the letters of
`C` forward by `fE`; the joins, the targets, the markers and the occurrences correspond as for a stored form
(`FormRunsX`), the target of `E` being that of `C` with the letters of the readout beside it.

Then `s'` transfers the runs of `s` (`Record.SwapContent.runTransferN`): the created runs are those of the letters
`NewE` of the face `fi` and the letters of the new readout leaf, the removed runs those of the letters `GoneC`, and the
nodes `NewLeaf` are new leaves on the created runs, once the created runs have their ends and starts, the codes of the
markers are distinct, the chains of `s'` are given and two new leaves on one run are the same letter of the same
leaf.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-! ## Facts of records with the same program and expressions -/

section Congr

variable {Cat K}

theorem legWords_congr_sw {s s' : Record} (hp : s'.program = s.program) (he : s'.exprs = s.exprs) :
    Record.legWords Cat K s' = Record.legWords Cat K s := by
  funext i j; unfold Record.legWords; rw [hp, he]

theorem runStarts_congr_sw {s s' : Record} (hp : s'.program = s.program) (he : s'.exprs = s.exprs) :
    Record.runStarts Cat K s' = Record.runStarts Cat K s := by
  funext i j o
  unfold Record.runStarts Record.legLeaving Record.legAux Record.legLetter
  rw [legWords_congr_sw hp he]

theorem markerAux_congr_sw {s s' : Record} (hp : s'.program = s.program) (he : s'.exprs = s.exprs) :
    Record.markerAux Cat K s' = Record.markerAux Cat K s := by
  funext e
  unfold Record.markerAux Record.legAux Record.legLetter
  rw [legWords_congr_sw hp he]

theorem markerLeaf_congr_sw {s s' : Record} (hp : s'.program = s.program) (he : s'.exprs = s.exprs) :
    Record.markerLeaf Cat s' = Record.markerLeaf Cat s := by
  funext e
  unfold Record.markerLeaf Record.legLeaf
  rw [hp, he]

end Congr

/-! ## The hypotheses -/

/-- The letters of the readout leaf with key `κ₀` on the node `pD`, as the slots of a reading. -/
def swapSlots (s : Record) (κ₀ pD : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (Record.itemLen Cat s pD)).map fun k => (κ₀, readSide, k)

/-- **A content replaced in its face, with a new readout leaf beside it** (see the head of the file). -/
structure Record.SwapContent (s s' : Record) (fi κ₀ pD : ℕ) (side : Bool) (E C : CExpr P.R.signature)
    (NewE GoneC : ℕ × ℕ → Prop) (bE fE : ℕ × ℕ → ℕ × ℕ) (TE OE : List ((ℕ × ℕ) × Bool)) : Prop where
  program : s'.program = s.program
  exprs : s'.exprs = s.exprs
  length : s'.faces.length = s.faces.length
  fi_lt : fi < s.faces.length
  other : ∀ f, f ≠ fi → s'.faces.getD f ([], [], 0) = s.faces.getD f ([], [], 0)
  newC : Record.nodeTagged Cat K s (Record.faceContent s' fi) = E
  oldC : Record.nodeTagged Cat K s (Record.faceContent s fi) = C
  cross : ∀ κ p, (κ, p) ∈ Record.crossingItems s' ↔ (κ, p) ∈ Record.crossingItems s
  invs : ∀ κ, (Record.crossingInvs s').lookup κ = (Record.crossingInvs s).lookup κ
  readouts : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems s' ↔
    (κ, p, d) ∈ Record.readoutItems s ∨ (κ = κ₀ ∧ p = pD ∧ d = 0)
  freshCross : ∀ p, (κ₀, p) ∉ Record.crossingItems s
  freshRead : ∀ p d, (κ₀, p, d) ∉ Record.readoutItems s
  freshFaces : ∀ f, ∀ it ∈ Record.faceReading (s.faces.getD f ([], [], 0)), it.key ≠ κ₀
  slots : Record.readingSlots Cat s' fi =
    if side then swapSlots Cat s κ₀ pD ++ Record.readingSlots Cat s fi
    else Record.readingSlots Cat s fi ++ swapSlots Cat s κ₀ pD
  tgt : runTgt (Cat.plusProgram s.program) E 0 = if side then TE ++ OE else OE ++ TE
  tgtLenT : TE.length = Record.itemLen Cat s pD
  tgtLenC : (runTgt (Cat.plusProgram s.program) C 0).length = (Record.readingSlots Cat s fi).length
  tgtNew : ∀ vb ∈ TE, NewE vb.1
  tgtOld : ∀ vb ∈ OE, ¬ NewE vb.1
  tgtBack : OE.map (fun vb => bE vb.1) = (runTgt (Cat.plusProgram s.program) C 0).map Prod.fst
  tgtFwd : ∀ vb ∈ OE, fE (bE vb.1) = vb.1
  tgtGone : ∀ vb ∈ runTgt (Cat.plusProgram s.program) C 0, ¬ GoneC vb.1
  newJoin : ∀ x y φ, RunJoins (Cat.plusProgram s.program) E 0 x y φ → (NewE x ↔ NewE y)
  goneJoin : ∀ x y φ, RunJoins (Cat.plusProgram s.program) C 0 x y φ → (GoneC x ↔ GoneC y)
  letter : ∀ x, RunLetter (Cat.plusProgram s.program) E x → ¬ NewE x →
    RunLetter (Cat.plusProgram s.program) C (bE x) ∧ ¬ GoneC (bE x)
  join : ∀ a b φ, RunJoins (Cat.plusProgram s.program) C 0 a b φ → ¬ GoneC a →
    ExprLinked (Cat.plusProgram s.program) E (fE a) (fE b)
  join' : ∀ a b φ, RunJoins (Cat.plusProgram s.program) E 0 a b φ → ¬ NewE a →
    ExprLinked (Cat.plusProgram s.program) C (bE a) (bE b)
  bf : ∀ x, RunLetter (Cat.plusProgram s.program) E x → ¬ NewE x →
    ExprLinked (Cat.plusProgram s.program) E x (fE (bE x))
  marker : ∀ e ∈ markers E, ¬ NewE (e.1, 0) →
    ∃ e₀ ∈ markers C, bE (e.1, 0) = (e₀.1, 0) ∧ fE (e₀.1, 0) = (e.1, 0) ∧
      Record.markerLeaf Cat s e₀ = Record.markerLeaf Cat s e ∧
      Record.runStarts Cat K s (legOfCode e₀.2.1).1 (legOfCode e₀.2.1).2.1 (legOfCode e₀.2.1).2.2 =
        Record.runStarts Cat K s (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 ∧
      Record.markerAux Cat K s e₀ = Record.markerAux Cat K s e
  marker' : ∀ e₀ ∈ markers C, ¬ GoneC (e₀.1, 0) →
    ∃ e ∈ markers E, ¬ NewE (e.1, 0) ∧ bE (e.1, 0) = (e₀.1, 0) ∧ fE (e₀.1, 0) = (e.1, 0)

/-! ## The maps of the transfer -/

/-- The letter that every letter of a created run goes back to. -/
def swapJunk (κ₀ : ℕ) : WPos := .side κ₀ 0 0

/-- **The letters of `s'` go back to letters of `s`**: the letters of the new content by `bE`, the letters of the
created runs to one fixed letter, every other letter to itself. -/
def swapBack (fi κ₀ : ℕ) (NewE : ℕ × ℕ → Prop) (bE : ℕ × ℕ → ℕ × ℕ) : WPos → WPos
  | .content f x => if f = fi then (if NewE x then swapJunk κ₀ else .content fi (bE x)) else .content f x
  | .side κ c k => if κ = κ₀ then swapJunk κ₀ else .side κ c k

/-- **The letters of `s` go forward to letters of `s'`**: the letters of the old content by `fE`, every other letter
to itself. -/
def swapFwd (fi : ℕ) (fE : ℕ × ℕ → ℕ × ℕ) : WPos → WPos
  | .content f y => if f = fi then .content fi (fE y) else .content f y
  | .side κ c k => .side κ c k

/-- The created letters: the letters `NewE` of the face `fi` and the letters of the new readout leaf. -/
def swapNew (fi κ₀ : ℕ) (NewE : ℕ × ℕ → Prop) : WPos → Prop
  | .content f x => f = fi ∧ NewE x
  | .side κ _ _ => κ = κ₀

/-- The removed letters: the letters `GoneC` of the face `fi`. -/
def swapGone (fi : ℕ) (GoneC : ℕ × ℕ → Prop) : WPos → Prop
  | .content f y => f = fi ∧ GoneC y
  | .side _ _ _ => False

section Swap

variable {Cat K} {s s' : Record} {fi κ₀ pD : ℕ} {side : Bool} {E C : CExpr P.R.signature}
  {NewE GoneC : ℕ × ℕ → Prop} {bE fE : ℕ × ℕ → ℕ × ℕ} {TE OE : List ((ℕ × ℕ) × Bool)}
  (H : Record.SwapContent Cat K s s' fi κ₀ pD side E C NewE GoneC bE fE TE OE)
include H

theorem Record.SwapContent.tagged : Record.nodeTagged Cat K s' = Record.nodeTagged Cat K s :=
  nodeTagged_congr H.program H.exprs

theorem Record.SwapContent.content_fi : Record.nodeTagged Cat K s' (Record.faceContent s' fi) = E := by
  rw [H.tagged]; exact H.newC

theorem Record.SwapContent.content_other {f : ℕ} (hf : f ≠ fi) :
    Record.nodeTagged Cat K s' (Record.faceContent s' f) = Record.nodeTagged Cat K s (Record.faceContent s f) := by
  rw [H.tagged]; unfold Record.faceContent; rw [H.other f hf]

theorem Record.SwapContent.plusProgram : Cat.plusProgram s'.program = Cat.plusProgram s.program := by
  rw [H.program]

theorem Record.SwapContent.itemLen : Record.itemLen Cat s' = Record.itemLen Cat s := itemLen_of_program (Cat := Cat) H.program

theorem Record.SwapContent.pairs : Record.readoutPairs Cat s' = Record.readoutPairs Cat s :=
  readoutPairs_of_program (Cat := Cat) H.program

theorem Record.SwapContent.sideDual : Record.sideDual s' = Record.sideDual s := by
  funext κ c; unfold Record.sideDual; rw [H.invs κ]

theorem Record.SwapContent.slots_other {f : ℕ} (hf : f ≠ fi) :
    Record.readingSlots Cat s' f = Record.readingSlots Cat s f := by
  unfold Record.readingSlots; rw [H.other f hf, H.itemLen]

theorem Record.SwapContent.readout_old {κ p d : ℕ} (hκ : κ ≠ κ₀) :
    (κ, p, d) ∈ Record.readoutItems s' ↔ (κ, p, d) ∈ Record.readoutItems s := by
  rw [H.readouts]; exact ⟨fun h => h.resolve_right (fun h' => hκ h'.1), Or.inl⟩

/-- The keys of the slots of a face of `s` are not the new key. -/
theorem Record.SwapContent.slot_key {f j κ c k : ℕ} (h : (Record.readingSlots Cat s f)[j]? = some (κ, c, k)) :
    κ ≠ κ₀ := by
  have hm := List.mem_of_getElem? h
  unfold Record.readingSlots at hm
  obtain ⟨it, hit, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨k', -, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  rw [← he.1]; exact H.freshFaces f it hit

omit H in
theorem Record.SwapContent.swapSlots_key {j κ c k : ℕ} (h : (swapSlots Cat s κ₀ pD)[j]? = some (κ, c, k)) :
    κ = κ₀ ∧ c = readSide ∧ k = j ∧ j < Record.itemLen Cat s pD := by
  unfold swapSlots at h
  rw [List.getElem?_map] at h
  by_cases hj : j < Record.itemLen Cat s pD
  · rw [List.getElem?_range hj] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm, hj⟩
  · rw [List.getElem?_eq_none (by simpa using hj)] at h; cases h


theorem Record.SwapContent.lenOE : OE.length = (Record.readingSlots Cat s fi).length := by
  rw [← H.tgtLenC]
  have := congrArg List.length H.tgtBack
  simpa using this

theorem Record.SwapContent.lenT : (swapSlots Cat s κ₀ pD).length = TE.length := by
  unfold swapSlots; rw [List.length_map, List.length_range, H.tgtLenT]

/-- A letter of `OE` at the place `j'` goes back to the letter of the target of `C` at that place. -/
theorem Record.SwapContent.oe_back {j' : ℕ} {x : ℕ × ℕ} {b : Bool} (h : OE[j']? = some (x, b)) :
    ∃ b', (runTgt (Cat.plusProgram s.program) C 0)[j']? = some (bE x, b') := by
  have h1 : (OE.map (fun vb => bE vb.1))[j']? = some (bE x) := by rw [List.getElem?_map, h]; rfl
  rw [H.tgtBack, List.getElem?_map] at h1
  cases h2 : (runTgt (Cat.plusProgram s.program) C 0)[j']? with
  | none => rw [h2] at h1; cases h1
  | some vb =>
    rw [h2] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    exact ⟨vb.2, by rw [← h1]⟩

/-- A letter of the target of `C` at the place `j'` has a letter of `OE` at that place, which it goes forward to. -/
theorem Record.SwapContent.c_fwd {j' : ℕ} {u : ℕ × ℕ} {b : Bool}
    (h : (runTgt (Cat.plusProgram s.program) C 0)[j']? = some (u, b)) :
    ∃ b', OE[j']? = some (fE u, b') ∧ bE (fE u) = u := by
  have h1 : ((runTgt (Cat.plusProgram s.program) C 0).map Prod.fst)[j']? = some u := by
    rw [List.getElem?_map, h]; rfl
  rw [← H.tgtBack, List.getElem?_map] at h1
  cases h2 : OE[j']? with
  | none => rw [h2] at h1; cases h1
  | some vb =>
    rw [h2] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    have hf := H.tgtFwd vb (List.mem_of_getElem? h2)
    rw [h1] at hf
    refine ⟨vb.2, ?_, by rw [hf, h1]⟩
    rw [hf]

/-- **A slot of the face `fi` of `s'`**: a letter of the new readout, or the slot of the letter of `C` it goes back
to. -/
theorem Record.SwapContent.slotE {j : ℕ} {x : ℕ × ℕ} {b : Bool} {κ c k : ℕ}
    (hx : (runTgt (Cat.plusProgram s.program) E 0)[j]? = some (x, b))
    (hk : (Record.readingSlots Cat s' fi)[j]? = some (κ, c, k)) :
    (NewE x ∧ κ = κ₀ ∧ c = readSide) ∨
      (¬ NewE x ∧ κ ≠ κ₀ ∧ ∃ (j' : ℕ) (b' : Bool), (runTgt (Cat.plusProgram s.program) C 0)[j']? = some (bE x, b') ∧
        (Record.readingSlots Cat s fi)[j']? = some (κ, c, k)) := by
  rw [H.tgt] at hx
  rw [H.slots] at hk
  have hT := H.lenT
  have hO := H.lenOE
  cases side with
  | true =>
    simp only [ite_true] at hx hk
    by_cases hj : j < TE.length
    · rw [List.getElem?_append_left hj] at hx
      rw [List.getElem?_append_left (by omega)] at hk
      obtain ⟨h1, h2, -, -⟩ := Record.SwapContent.swapSlots_key hk
      exact .inl ⟨H.tgtNew _ (List.mem_of_getElem? hx), h1, h2⟩
    · rw [List.getElem?_append_right (by omega)] at hx
      rw [List.getElem?_append_right (by omega), hT] at hk
      obtain ⟨b', hb'⟩ := H.oe_back hx
      exact .inr ⟨H.tgtOld _ (List.mem_of_getElem? hx), H.slot_key hk, _, b', hb', hk⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hx hk
    by_cases hj : j < OE.length
    · rw [List.getElem?_append_left hj] at hx
      rw [List.getElem?_append_left (by omega)] at hk
      obtain ⟨b', hb'⟩ := H.oe_back hx
      exact .inr ⟨H.tgtOld _ (List.mem_of_getElem? hx), H.slot_key hk, _, b', hb', hk⟩
    · rw [List.getElem?_append_right (by omega)] at hx
      rw [List.getElem?_append_right (by omega), ← hO] at hk
      obtain ⟨h1, h2, -, -⟩ := Record.SwapContent.swapSlots_key hk
      exact .inl ⟨H.tgtNew _ (List.mem_of_getElem? hx), h1, h2⟩

/-- **A slot of the face `fi` of `s`** stands at a slot of `s'`, at the letter of `E` it goes forward to. -/
theorem Record.SwapContent.slotC {j' : ℕ} {u : ℕ × ℕ} {b : Bool} {κ c k : ℕ}
    (hu : (runTgt (Cat.plusProgram s.program) C 0)[j']? = some (u, b))
    (hk : (Record.readingSlots Cat s fi)[j']? = some (κ, c, k)) :
    ∃ (j : ℕ) (b' : Bool), (runTgt (Cat.plusProgram s.program) E 0)[j]? = some (fE u, b') ∧
      (Record.readingSlots Cat s' fi)[j]? = some (κ, c, k) := by
  obtain ⟨b', hb', -⟩ := H.c_fwd hu
  have hj' : j' < OE.length := (List.getElem?_eq_some_iff.mp hb').1
  have hT := H.lenT
  have hO := H.lenOE
  rw [H.tgt, H.slots]
  cases side with
  | true =>
    refine ⟨TE.length + j', b', ?_, ?_⟩
    · simp only [ite_true]; rw [List.getElem?_append_right (by omega)]; simpa using hb'
    · simp only [ite_true]; rw [List.getElem?_append_right (by omega), hT]; simpa using hk
  | false =>
    refine ⟨j', b', ?_, ?_⟩
    · simp only [Bool.false_eq_true, ite_false]; rw [List.getElem?_append_left hj']; exact hb'
    · simp only [Bool.false_eq_true, ite_false]; rw [List.getElem?_append_left (by omega)]; exact hk


/-! ## The created and the removed runs are closed -/

omit H in
theorem eqvGen_iff_of_steps_sw {α : Type} {J : α → α → Prop} {N : α → Prop} (h : ∀ a b, J a b → (N a ↔ N b))
    {a b : α} (hab : Relation.EqvGen J a b) : (N a ↔ N b) := by
  induction hab with
  | rel a b hr => exact h a b hr
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit H in
theorem eqvGen_map_sw {α γ : Type} {J : α → α → Prop} {J' : γ → γ → Prop} (g : α → γ)
    (h : ∀ a b, J a b → Relation.EqvGen J' (g a) (g b)) {a b : α} (hab : Relation.EqvGen J a b) :
    Relation.EqvGen J' (g a) (g b) := by
  induction hab with
  | rel a b hr => exact h a b hr
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem Record.SwapContent.new_join (a b : WPos) (h : Record.WJoin Cat K s' a b) :
    (swapNew fi κ₀ NewE a ↔ swapNew fi κ₀ NewE b) := by
  cases a with
  | content f x =>
    cases b with
    | content f' y =>
      obtain ⟨rfl, -, φ, hj⟩ := h
      by_cases hf : f = fi
      · subst hf
        rw [H.plusProgram, H.content_fi] at hj
        simp only [swapNew, true_and]
        exact H.newJoin x y φ hj
      · simp [swapNew, hf]
    | side κ c k =>
      obtain ⟨-, j, b, hx, hk⟩ := h
      by_cases hf : f = fi
      · subst hf
        rw [H.plusProgram, H.content_fi] at hx
        rcases H.slotE hx hk with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
        · simp [swapNew, h1, h2]
        · simp [swapNew, h1, h2]
      · rw [H.slots_other hf] at hk
        simp [swapNew, hf, H.slot_key hk]
  | side κ c k =>
    cases b with
    | content f' y => exact absurd h id
    | side κ' c' k' =>
      obtain ⟨rfl, -⟩ := h
      exact Iff.rfl

theorem Record.SwapContent.newClosed (a b : WPos) (hab : Record.WLinked Cat K s' a b)
    (ha : swapNew fi κ₀ NewE a) : swapNew fi κ₀ NewE b :=
  (eqvGen_iff_of_steps_sw H.new_join hab).mp ha

theorem Record.SwapContent.gone_join (a b : WPos) (h : Record.WJoin Cat K s a b) :
    (swapGone fi GoneC a ↔ swapGone fi GoneC b) := by
  cases a with
  | content f x =>
    cases b with
    | content f' y =>
      obtain ⟨rfl, -, φ, hj⟩ := h
      by_cases hf : f = fi
      · subst hf
        rw [H.oldC] at hj
        simp only [swapGone, true_and]
        exact H.goneJoin x y φ hj
      · simp [swapGone, hf]
    | side κ c k =>
      obtain ⟨-, j, b, hx, -⟩ := h
      by_cases hf : f = fi
      · subst hf
        rw [H.oldC] at hx
        simp only [swapGone, true_and, iff_false]
        exact H.tgtGone _ (List.mem_of_getElem? hx)
      · simp [swapGone, hf]
  | side κ c k =>
    cases b with
    | content f' y => exact absurd h id
    | side κ' c' k' => exact Iff.rfl

theorem Record.SwapContent.goneClosed (a b : WPos) (hab : Record.WLinked Cat K s a b)
    (ha : swapGone fi GoneC a) : swapGone fi GoneC b :=
  (eqvGen_iff_of_steps_sw H.gone_join hab).mp ha

/-! ## The letters go back -/

theorem Record.SwapContent.letter_back (x : WPos) (hx : Record.WLetter Cat K s' x) (hn : ¬ swapNew fi κ₀ NewE x) :
    Record.WLetter Cat K s (swapBack fi κ₀ NewE bE x) ∧ ¬ swapGone fi GoneC (swapBack fi κ₀ NewE bE x) := by
  cases x with
  | content f y =>
    obtain ⟨hf, hl⟩ := hx
    by_cases hfi : f = fi
    · subst hfi
      have hny : ¬ NewE y := fun h => hn ⟨rfl, h⟩
      rw [H.plusProgram, H.content_fi] at hl
      obtain ⟨h1, h2⟩ := H.letter y hl hny
      simp only [swapBack, ite_true, hny, ite_false]
      refine ⟨⟨H.fi_lt, ?_⟩, fun h => h2 h.2⟩
      rw [H.oldC]; exact h1
    · simp only [swapBack, hfi, ite_false]
      refine ⟨⟨by rw [← H.length]; exact hf, ?_⟩, fun h => hfi h.1⟩
      rw [H.plusProgram, H.content_other hfi] at hl; exact hl
  | side κ c k =>
    have hκ : κ ≠ κ₀ := hn
    simp only [swapBack, hκ, ite_false]
    refine ⟨?_, fun h => h⟩
    unfold Record.WLetter at hx ⊢
    rw [H.itemLen] at hx
    rcases hx with ⟨p, hp, hc, hk⟩ | ⟨p, d, hp, hc, hk⟩
    · exact .inl ⟨p, (H.cross κ p).mp hp, hc, hk⟩
    · exact .inr ⟨p, d, (H.readout_old hκ).mp hp, hc, hk⟩

theorem Record.SwapContent.back_join (a b : WPos) (h : Record.WJoin Cat K s' a b) :
    Record.WLinked Cat K s (swapBack fi κ₀ NewE bE a) (swapBack fi κ₀ NewE bE b) := by
  cases a with
  | content f x =>
    cases b with
    | content f' y =>
      obtain ⟨rfl, hfl, φ, hj⟩ := h
      by_cases hf : f = fi
      · subst hf
        rw [H.plusProgram, H.content_fi] at hj
        by_cases hx : NewE x
        · have hy := (H.newJoin x y φ hj).mp hx
          simp only [swapBack, ite_true, hx, hy]
          exact Relation.EqvGen.refl _
        · have hy : ¬ NewE y := fun hy => hx ((H.newJoin x y φ hj).mpr hy)
          simp only [swapBack, ite_true, hx, hy, ite_false]
          have := H.join' x y φ hj hx
          rw [← H.oldC] at this
          exact linkedAt_wLinked Cat K H.fi_lt this
      · simp only [swapBack, hf, ite_false]
        refine Relation.EqvGen.rel _ _ ⟨rfl, by rw [← H.length]; exact hfl, φ, ?_⟩
        rw [H.plusProgram, H.content_other hf] at hj; exact hj
    | side κ c k =>
      obtain ⟨hfl, j, b, hx, hk⟩ := h
      by_cases hf : f = fi
      · subst hf
        rw [H.plusProgram, H.content_fi] at hx
        rcases H.slotE hx hk with ⟨h1, h2, -⟩ | ⟨h1, h2, j', b', hj', hk'⟩
        · simp only [swapBack, ite_true, h1, h2]
          exact Relation.EqvGen.refl _
        · simp only [swapBack, ite_true, h1, h2, ite_false]
          refine Relation.EqvGen.rel _ _ ⟨H.fi_lt, j', b', ?_, hk'⟩
          rw [H.oldC]; exact hj'
      · rw [H.slots_other hf] at hk
        have hκ := H.slot_key hk
        simp only [swapBack, hf, hκ, ite_false]
        refine Relation.EqvGen.rel _ _ ⟨by rw [← H.length]; exact hfl, j, b, ?_, hk⟩
        rw [H.plusProgram, H.content_other hf] at hx; exact hx
  | side κ c k =>
    cases b with
    | content f' y => exact absurd h id
    | side κ' c' k' =>
      obtain ⟨rfl, h⟩ := h
      by_cases hκ : κ = κ₀
      · simp only [swapBack, hκ, ite_true]; exact Relation.EqvGen.refl _
      · simp only [swapBack, hκ, ite_false]
        refine Relation.EqvGen.rel _ _ ⟨rfl, ?_⟩
        rw [H.itemLen, H.pairs] at h
        rcases h with ⟨p, hp, h1, h2, h3, h4⟩ | ⟨p, d, hp, h1, h2, h3⟩
        · exact .inl ⟨p, (H.cross κ p).mp hp, h1, h2, h3, h4⟩
        · exact .inr ⟨p, d, (H.readout_old hκ).mp hp, h1, h2, h3⟩

theorem Record.SwapContent.linkBack (a b : WPos) (hab : Record.WLinked Cat K s' a b) :
    Record.WLinked Cat K s (swapBack fi κ₀ NewE bE a) (swapBack fi κ₀ NewE bE b) :=
  eqvGen_map_sw _ H.back_join hab

/-! ## The letters go forward -/

/-- A letter of `s` has no new key. -/
theorem Record.SwapContent.side_old_key {κ c k : ℕ} (hx : Record.WLetter Cat K s (.side κ c k)) : κ ≠ κ₀ := by
  rintro rfl
  rcases hx with ⟨p, hp, -⟩ | ⟨p, d, hp, -⟩
  · exact H.freshCross p hp
  · exact H.freshRead p d hp

theorem Record.SwapContent.fwd_join (a b : WPos) (h : Record.WJoin Cat K s a b) (ha : ¬ swapGone fi GoneC a) :
    Record.WLinked Cat K s' (swapFwd fi fE a) (swapFwd fi fE b) := by
  cases a with
  | content f x =>
    cases b with
    | content f' y =>
      obtain ⟨rfl, hfl, φ, hj⟩ := h
      by_cases hf : f = fi
      · subst hf
        rw [H.oldC] at hj
        simp only [swapFwd, ite_true]
        have := H.join x y φ hj (fun h => ha ⟨rfl, h⟩)
        rw [← H.content_fi, ← H.plusProgram] at this
        exact linkedAt_wLinked Cat K (by rw [H.length]; exact H.fi_lt) this
      · simp only [swapFwd, hf, ite_false]
        refine Relation.EqvGen.rel _ _ ⟨rfl, by rw [H.length]; exact hfl, φ, ?_⟩
        rw [H.plusProgram, H.content_other hf]; exact hj
    | side κ c k =>
      obtain ⟨hfl, j, b, hx, hk⟩ := h
      by_cases hf : f = fi
      · subst hf
        rw [H.oldC] at hx
        obtain ⟨j₁, b₁, hx₁, hk₁⟩ := H.slotC hx hk
        simp only [swapFwd, ite_true]
        refine Relation.EqvGen.rel _ _ ⟨by rw [H.length]; exact H.fi_lt, j₁, b₁, ?_, hk₁⟩
        rw [H.plusProgram, H.content_fi]; exact hx₁
      · simp only [swapFwd, hf, ite_false]
        refine Relation.EqvGen.rel _ _ ⟨by rw [H.length]; exact hfl, j, b, ?_, ?_⟩
        · rw [H.plusProgram, H.content_other hf]; exact hx
        · rw [H.slots_other hf]; exact hk
  | side κ c k =>
    cases b with
    | content f' y => exact absurd h id
    | side κ' c' k' =>
      obtain ⟨rfl, h⟩ := h
      refine Relation.EqvGen.rel _ _ ⟨rfl, ?_⟩
      rw [H.itemLen, H.pairs]
      rcases h with ⟨p, hp, h1, h2, h3, h4⟩ | ⟨p, d, hp, h1, h2, h3⟩
      · exact .inl ⟨p, (H.cross κ p).mpr hp, h1, h2, h3, h4⟩
      · exact .inr ⟨p, d, (H.readouts κ p d).mpr (.inl hp), h1, h2, h3⟩

theorem Record.SwapContent.fwd_linked {a b : WPos} (hab : Record.WLinked Cat K s a b) (ha : ¬ swapGone fi GoneC a) :
    Record.WLinked Cat K s' (swapFwd fi fE a) (swapFwd fi fE b) := by
  induction hab with
  | rel a b hr => exact H.fwd_join a b hr ha
  | refl => exact Relation.EqvGen.refl _
  | symm a b hab ih =>
    exact Relation.EqvGen.symm _ _ (ih (fun hb => ha (H.goneClosed _ _ hab hb)))
  | trans a b c hab _ ih₁ ih₂ =>
    exact Relation.EqvGen.trans _ _ _ (ih₁ ha)
      (ih₂ (fun hb => ha (H.goneClosed _ _ (Relation.EqvGen.symm _ _ hab) hb)))

/-- A letter away from the created runs lies on the run of the image of its image. -/
theorem Record.SwapContent.fwd_back {x : WPos} (hn : ¬ swapNew fi κ₀ NewE x)
    (hl : ∀ y, x = .content fi y → RunLetter (Cat.plusProgram s.program) E y) :
    Record.WLinked Cat K s' x (swapFwd fi fE (swapBack fi κ₀ NewE bE x)) := by
  cases x with
  | content f y =>
    by_cases hf : f = fi
    · subst hf
      have hny : ¬ NewE y := fun h => hn ⟨rfl, h⟩
      simp only [swapBack, ite_true, hny, ite_false, swapFwd]
      have := H.bf y (hl y rfl) hny
      rw [← H.content_fi, ← H.plusProgram] at this
      exact linkedAt_wLinked Cat K (by rw [H.length]; exact H.fi_lt) this
    · simp only [swapBack, hf, ite_false, swapFwd]; exact Relation.EqvGen.refl _
  | side κ c k =>
    have hκ : κ ≠ κ₀ := hn
    simp only [swapBack, hκ, ite_false, swapFwd]; exact Relation.EqvGen.refl _


/-! ## The ends -/

theorem Record.SwapContent.end_fwd_back {a : WPos} (ha : Record.WEnd Cat K s' a) (hn : ¬ swapNew fi κ₀ NewE a) :
    swapFwd fi fE (swapBack fi κ₀ NewE bE a) = a := by
  cases a with
  | content f x =>
    by_cases hf : f = fi
    · subst hf
      have hnx : ¬ NewE x := fun h => hn ⟨rfl, h⟩
      obtain ⟨-, e, he, rfl⟩ := ha
      rw [H.content_fi] at he
      obtain ⟨e₀, -, hb, hf, -⟩ := H.marker e he hnx
      simp only [swapBack, ite_true, hnx, ite_false, swapFwd, hb, hf]
    · simp only [swapBack, hf, ite_false, swapFwd]
  | side κ c k =>
    have hκ : κ ≠ κ₀ := hn
    simp only [swapBack, hκ, ite_false, swapFwd]

theorem Record.SwapContent.wend_back {a : WPos} (ha : Record.WEnd Cat K s' a) (hn : ¬ swapNew fi κ₀ NewE a) :
    Record.WEnd Cat K s (swapBack fi κ₀ NewE bE a) := by
  cases a with
  | content f x =>
    obtain ⟨hfl, e, he, rfl⟩ := ha
    by_cases hf : f = fi
    · subst hf
      have hnx : ¬ NewE (e.1, 0) := fun h => hn ⟨rfl, h⟩
      rw [H.content_fi] at he
      obtain ⟨e₀, he₀, hb, -⟩ := H.marker e he hnx
      simp only [swapBack, ite_true, hnx, ite_false, hb]
      exact ⟨H.fi_lt, e₀, by rw [H.oldC]; exact he₀, rfl⟩
    · simp only [swapBack, hf, ite_false]
      exact ⟨by rw [← H.length]; exact hfl, e, by rw [← H.content_other hf]; exact he, rfl⟩
  | side κ c k =>
    have hκ : κ ≠ κ₀ := hn
    simp only [swapBack, hκ, ite_false]
    obtain ⟨p, d, hp, hc, hk, hij⟩ := ha
    rw [H.itemLen, H.pairs] at *
    exact ⟨p, d, (H.readout_old hκ).mp hp, hc, hk, hij⟩

theorem Record.SwapContent.wend_fwd {a : WPos} (ha : Record.WEnd Cat K s a) (hg : ¬ swapGone fi GoneC a) :
    Record.WEnd Cat K s' (swapFwd fi fE a) ∧ ¬ swapNew fi κ₀ NewE (swapFwd fi fE a) := by
  cases a with
  | content f y =>
    obtain ⟨hfl, e₀, he₀, rfl⟩ := ha
    by_cases hf : f = fi
    · subst hf
      rw [H.oldC] at he₀
      obtain ⟨e, he, hne, -, hfw⟩ := H.marker' e₀ he₀ (fun h => hg ⟨rfl, h⟩)
      simp only [swapFwd, ite_true, hfw]
      exact ⟨⟨by rw [H.length]; exact H.fi_lt, e, by rw [H.content_fi]; exact he, rfl⟩, fun h => hne h.2⟩
    · simp only [swapFwd, hf, ite_false]
      exact ⟨⟨by rw [H.length]; exact hfl, e₀, by rw [H.content_other hf]; exact he₀, rfl⟩, fun h => hf h.1⟩
  | side κ c k =>
    obtain ⟨p, d, hp, hc, hk, hij⟩ := ha
    have hκ : κ ≠ κ₀ := by rintro rfl; exact H.freshRead p d hp
    simp only [swapFwd]
    refine ⟨⟨p, d, (H.readouts κ p d).mpr (.inl hp), hc, by rw [H.itemLen]; exact hk, ?_⟩, hκ⟩
    rw [H.pairs]; exact hij

theorem Record.SwapContent.back_fwd_end {a : WPos} (ha : Record.WEnd Cat K s a) (hg : ¬ swapGone fi GoneC a) :
    swapBack fi κ₀ NewE bE (swapFwd fi fE a) = a := by
  cases a with
  | content f y =>
    obtain ⟨-, e₀, he₀, rfl⟩ := ha
    by_cases hf : f = fi
    · subst hf
      rw [H.oldC] at he₀
      obtain ⟨e, -, hne, hb, hfw⟩ := H.marker' e₀ he₀ (fun h => hg ⟨rfl, h⟩)
      simp only [swapFwd, ite_true, hfw, swapBack, hne, ite_false, hb]
    · simp only [swapFwd, hf, ite_false, swapBack]
  | side κ c k =>
    obtain ⟨p, d, hp, -⟩ := ha
    have hκ : κ ≠ κ₀ := by rintro rfl; exact H.freshRead p d hp
    simp only [swapFwd, swapBack, hκ, ite_false]

omit H in
theorem markers_pick_sw {c : CExpr P.R.signature} {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers c)
    (Q : ℕ × ℕ × (ℕ × Bool) → Prop) :
    (∃ e' ∈ markers c, (e.1, 0) = (e'.1, 0) ∧ Q e') ↔ Q e := by
  constructor
  · rintro ⟨e', he', h1, hq⟩
    have : e = e' := markers_eq_of_fst he he' (by simpa using h1)
    rw [this]; exact hq
  · intro hq; exact ⟨e, he, rfl, hq⟩

theorem Record.SwapContent.side_aux_iff {κ k : ℕ} (hκ : κ ≠ κ₀) :
    Record.WSideAux Cat s' κ k ↔ Record.WSideAux Cat s κ k := by
  unfold Record.WSideAux
  rw [H.itemLen, H.pairs, H.program]
  exact exists_congr fun p => exists_congr fun d => and_congr (H.readout_old hκ) Iff.rfl

theorem Record.SwapContent.side_start_iff {κ k : ℕ} (hκ : κ ≠ κ₀) :
    Record.WSideStart Cat s' κ k ↔ Record.WSideStart Cat s κ k := by
  unfold Record.WSideStart
  rw [H.itemLen, H.pairs, H.program]
  exact exists_congr fun p => exists_congr fun d => and_congr (H.readout_old hκ) Iff.rfl

/-- At an end away from the created runs, a property of the markers of `s'` that the marker field keeps is that of
the marker of `s` it goes back to. -/
theorem Record.SwapContent.end_marker_iff {a : WPos} (ha : Record.WEnd Cat K s' a) (hn : ¬ swapNew fi κ₀ NewE a)
    (Q : Record → ℕ × ℕ × (ℕ × Bool) → Prop)
    (hQ : ∀ e, Q s' e ↔ Q s e)
    (hQm : ∀ e ∈ markers E, ¬ NewE (e.1, 0) → ∀ e₀ ∈ markers C, Record.markerAux Cat K s e₀ = Record.markerAux Cat K s e →
      Record.runStarts Cat K s (legOfCode e₀.2.1).1 (legOfCode e₀.2.1).2.1 (legOfCode e₀.2.1).2.2 =
        Record.runStarts Cat K s (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 → (Q s e₀ ↔ Q s e)) :
    ((∃ f y, a = .content f y ∧ f < s'.faces.length ∧
        ∃ e ∈ markers (Record.nodeTagged Cat K s' (Record.faceContent s' f)), y = (e.1, 0) ∧ Q s' e) ↔
      (∃ f y, swapBack fi κ₀ NewE bE a = .content f y ∧ f < s.faces.length ∧
        ∃ e ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)), y = (e.1, 0) ∧ Q s e)) := by
  cases a with
  | content f x =>
    obtain ⟨hfl, e, he, rfl⟩ := ha
    by_cases hf : f = fi
    · subst hf
      have hnx : ¬ NewE (e.1, 0) := fun h => hn ⟨rfl, h⟩
      have heE : e ∈ markers E := by rw [← H.content_fi]; exact he
      obtain ⟨e₀, he₀, hb, -, -, hst, hax⟩ := H.marker e heE hnx
      simp only [swapBack, ite_true, hnx, ite_false, hb]
      constructor
      · rintro ⟨f', y, hfy, -, e', he', hy, hq⟩
        cases hfy
        have h1 := (markers_pick_sw he (Q s')).mp ⟨e', he', hy, hq⟩
        refine ⟨f, _, rfl, H.fi_lt, e₀, by rw [H.oldC]; exact he₀, rfl, ?_⟩
        exact (hQm e heE hnx e₀ he₀ hax hst).mpr ((hQ e).mp h1)
      · rintro ⟨f', y, hfy, -, e', he', hy, hq⟩
        cases hfy
        rw [H.oldC] at he'
        have h1 := (markers_pick_sw he₀ (Q s)).mp ⟨e', he', hy, hq⟩
        exact ⟨f, _, rfl, hfl, e, he, rfl, (hQ e).mpr ((hQm e heE hnx e₀ he₀ hax hst).mp h1)⟩
    · simp only [swapBack, hf, ite_false]
      have he' : e ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)) := by
        rw [← H.content_other hf]; exact he
      constructor
      · rintro ⟨f', y, hfy, -, e', he'', hy, hq⟩
        cases hfy
        have h1 := (markers_pick_sw he (Q s')).mp ⟨e', he'', hy, hq⟩
        exact ⟨f, _, rfl, by rw [← H.length]; exact hfl, e, he', rfl, (hQ e).mp h1⟩
      · rintro ⟨f', y, hfy, -, e', he'', hy, hq⟩
        cases hfy
        have h1 := (markers_pick_sw he' (Q s)).mp ⟨e', he'', hy, hq⟩
        exact ⟨f, _, rfl, hfl, e, he, rfl, (hQ e).mpr h1⟩
  | side κ c k =>
    have hκ : κ ≠ κ₀ := hn
    simp only [swapBack, hκ, ite_false]
    constructor
    · rintro ⟨_, _, h, -⟩; cases h
    · rintro ⟨_, _, h, -⟩; cases h

theorem Record.SwapContent.aux_iff {a : WPos} (ha : Record.WEnd Cat K s' a) (hn : ¬ swapNew fi κ₀ NewE a) :
    Record.AuxAt Cat K s' a ↔ Record.AuxAt Cat K s (swapBack fi κ₀ NewE bE a) := by
  have hm := H.end_marker_iff ha hn (fun r e => Record.markerAux Cat K r e = true)
    (fun e => by rw [markerAux_congr_sw H.program H.exprs])
    (fun e _ _ e₀ _ hax _ => by rw [hax])
  unfold Record.AuxAt
  refine or_congr ?_ ?_
  · exact hm
  · cases a with
    | content f x =>
      by_cases hf : f = fi
      · subst hf
        by_cases hnx : NewE x
        · exact absurd ⟨rfl, hnx⟩ hn
        simp [swapBack, hnx]
      · simp [swapBack, hf]
    | side κ c k =>
      have hκ : κ ≠ κ₀ := hn
      simp only [swapBack, hκ, ite_false]
      constructor
      · rintro ⟨κ', k', h, hs⟩; cases h; exact ⟨_, _, rfl, (H.side_aux_iff hκ).mp hs⟩
      · rintro ⟨κ', k', h, hs⟩; cases h; exact ⟨_, _, rfl, (H.side_aux_iff hκ).mpr hs⟩

theorem Record.SwapContent.start_iff {a : WPos} (ha : Record.WEnd Cat K s' a) (hn : ¬ swapNew fi κ₀ NewE a) :
    Record.StartAt Cat K s' a ↔ Record.StartAt Cat K s (swapBack fi κ₀ NewE bE a) := by
  have hm := H.end_marker_iff ha hn
    (fun r e => Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true)
    (fun e => by rw [runStarts_congr_sw H.program H.exprs])
    (fun e _ _ e₀ _ _ hst => by rw [hst])
  unfold Record.StartAt
  refine or_congr ?_ ?_
  · exact hm
  · cases a with
    | content f x =>
      by_cases hf : f = fi
      · subst hf
        by_cases hnx : NewE x
        · exact absurd ⟨rfl, hnx⟩ hn
        simp [swapBack, hnx]
      · simp [swapBack, hf]
    | side κ c k =>
      have hκ : κ ≠ κ₀ := hn
      simp only [swapBack, hκ, ite_false]
      constructor
      · rintro ⟨κ', k', h, hs⟩; cases h; exact ⟨_, _, rfl, (H.side_start_iff hκ).mp hs⟩
      · rintro ⟨κ', k', h, hs⟩; cases h; exact ⟨_, _, rfl, (H.side_start_iff hκ).mpr hs⟩


/-! ## The occurrences -/

theorem Record.SwapContent.wocc_old {q p : ℕ} {x : WPos} (h : Record.WOcc Cat K s' q p x)
    (hc : ∀ f y, x = .content f y → f ≠ fi) (hs : ∀ κ c k, x = .side κ c k → κ ≠ κ₀) :
    Record.WOcc Cat K s q p x := by
  cases x with
  | content f y =>
    have hf := hc f y rfl
    obtain ⟨hfl, ho⟩ := h
    refine ⟨by rw [← H.length]; exact hfl, ?_⟩
    rw [H.content_other hf, H.program] at ho
    exact ho
  | side κ c k =>
    have hκ := hs κ c k rfl
    obtain ⟨hp, h1, p', h2, kd, hkd, hk⟩ := h
    rw [H.itemLen] at hp hk
    rw [H.program, H.sideDual] at hkd
    refine ⟨hp, ?_, p', ?_, kd, hkd, hk⟩
    · rcases h1 with ⟨p'', hp'', hc'⟩ | ⟨p'', d, hp'', hc'⟩
      · exact .inl ⟨p'', (H.cross κ p'').mp hp'', hc'⟩
      · exact .inr ⟨p'', d, (H.readout_old hκ).mp hp'', hc'⟩
    · rcases h2 with h2 | ⟨d, h2⟩
      · exact .inl ((H.cross κ p').mp h2)
      · exact .inr ⟨d, (H.readout_old hκ).mp h2⟩

theorem Record.SwapContent.wocc_new_side {q p c k : ℕ} (h : Record.WOcc Cat K s' q p (.side κ₀ c k)) :
    ∃ kd, kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (Cat.flatAddr s.program pD, false) := by
  obtain ⟨-, h1, p', h2, kd, hkd, -⟩ := h
  have hc : c = 2 := by
    rcases h1 with ⟨p'', hp'', -⟩ | ⟨p'', d, -, hc'⟩
    · exact absurd ((H.cross κ₀ p'').mp hp'') (H.freshCross p'')
    · exact hc'
  have hp' : p' = pD := by
    rcases h2 with h2 | ⟨d, h2⟩
    · exact absurd ((H.cross κ₀ p').mp h2) (H.freshCross p')
    · rcases (H.readouts κ₀ p' d).mp h2 with h3 | h3
      · exact absurd h3 (H.freshRead p' d)
      · exact h3.2.1
  subst hc hp'
  have hd : Record.sideDual s' κ₀ 2 = false := by
    unfold Record.sideDual; cases (Record.crossingInvs s').lookup κ₀ <;> rfl
  rw [hd, H.program] at hkd
  exact ⟨kd, hkd⟩

omit H in
/-- A letter node of the program lies in the program. -/
theorem letter_lt_sw {ws : WordProgram} {q : ℕ} (h : ∃ c o, ws.getD q .empty = .letter c o) : q < ws.length := by
  by_contra hq
  obtain ⟨c, o, h⟩ := h
  rw [List.getD_eq_default _ _ (by omega)] at h
  cases h

/-! ## The transfer -/

/-- The old letter nodes: the letter nodes that are not new leaves. -/
def swapOld (ws : WordProgram) (NewLeaf : ℕ → Prop) (q : ℕ) : Prop :=
  (∃ c o, ws.getD q .empty = .letter c o) ∧ ¬ NewLeaf q

theorem Record.SwapContent.not_gone_back {x : WPos} (hn : ¬ swapNew fi κ₀ NewE x)
    (hl : ∀ y, x = .content fi y → RunLetter (Cat.plusProgram s.program) E y) :
    ¬ swapGone fi GoneC (swapBack fi κ₀ NewE bE x) := by
  cases x with
  | content f y =>
    by_cases hf : f = fi
    · subst hf
      have hny : ¬ NewE y := fun h => hn ⟨rfl, h⟩
      simp only [swapBack, ite_true, hny, ite_false]
      exact fun h => (H.letter y (hl y rfl) hny).2 h.2
    · simp only [swapBack, hf, ite_false]; exact fun h => hf h.1
  | side κ c k =>
    have hκ : κ ≠ κ₀ := hn
    simp only [swapBack, hκ, ite_false]; exact id

/-- **Away from the created runs, a letter lies on the run of an end exactly when the letters they go back to lie on
one run.** -/
theorem Record.SwapContent.linked_end_iff {x a : WPos} (hn : ¬ swapNew fi κ₀ NewE x)
    (hl : ∀ y, x = .content fi y → RunLetter (Cat.plusProgram s.program) E y)
    (ha : swapFwd fi fE (swapBack fi κ₀ NewE bE a) = a) :
    Record.WLinked Cat K s' x a ↔ Record.WLinked Cat K s (swapBack fi κ₀ NewE bE x) (swapBack fi κ₀ NewE bE a) := by
  constructor
  · exact H.linkBack x a
  · intro h
    have h1 := H.fwd_linked h (H.not_gone_back hn hl)
    rw [ha] at h1
    exact Relation.EqvGen.trans _ _ _ (H.fwd_back hn hl) h1

theorem Record.SwapContent.wletter_runLetter {x : WPos} (hx : Record.WLetter Cat K s' x) :
    ∀ y, x = .content fi y → RunLetter (Cat.plusProgram s.program) E y := by
  rintro y rfl
  have := hx.2
  rw [H.plusProgram, H.content_fi] at this
  exact this

/-- **A content replaced in its face, with a new readout leaf beside it, transfers the runs** (see the head of the
file). -/
theorem Record.SwapContent.runTransferN {NewLeaf : ℕ → Prop}
    (newArcs : ∀ x, Record.WLetter Cat K s' x → swapNew fi κ₀ NewE x → Record.TwoEnds Cat K s' x)
    (newStarts : ∀ x, Record.WLetter Cat K s' x → swapNew fi κ₀ NewE x →
      ((∃ f y, f < s'.faces.length ∧ Record.WAuxEnd Cat K s' f y ∧ Record.WLinked Cat K s' x (.content f y)) ∨
       (∃ κ k, Record.WSideAux Cat s' κ k ∧ Record.WLinked Cat K s' x (.side κ 2 k))) →
      ∃! a, ((∃ f y, a = .content f y ∧ f < s'.faces.length ∧ Record.WStart Cat K s' f y) ∨
             (∃ κ k, a = .side κ 2 k ∧ Record.WSideStart Cat s' κ k)) ∧ Record.WLinked Cat K s' x a)
    (codes : ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K s' (Record.faceContent s' f)) →
      e' ∈ markers (Record.nodeTagged Cat K s' (Record.faceContent s' f')) → f < s'.faces.length →
      f' < s'.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e')
    (chains : Record.WRibbonsChain Cat K s')
    (shared : ∀ q, Record.SharedLeaf K s' q ↔ Record.SharedLeaf K s q)
    (occOld : ∀ q p x, (∃ c o, s.program.getD q .empty = .letter c o) → ¬ NewLeaf q →
      OccLetter (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) p x →
      ¬ NewE x ∧ ∃ y, OccLetter (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) p y ∧
        ExprLinked (Cat.plusProgram s.program) C y (bE x))
    (occNew : ∀ q p x, NewLeaf q → OccLetter (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) p x → NewE x)
    (readOcc : ∀ q, (∃ c o, s.program.getD q .empty = .letter c o) → ¬ NewLeaf q →
      ∀ kd, kd ∉ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (Cat.flatAddr s.program pD, false))
    (newLeafOld : ∀ q, NewLeaf q → ∀ p x, ¬ Record.WOcc Cat K s q p x)
    (newLeafShared : ∀ q, NewLeaf q → ¬ Record.SharedLeaf K s' q)
    (newLeafWires : ∀ q q', NewLeaf q → NewLeaf q' → ∀ p p' x y, Record.WOcc Cat K s' q p x →
      Record.WOcc Cat K s' q' p' y → Record.WLinked Cat K s' x y → q = q' ∧ p = p') :
    Record.RunTransferN Cat K s s' (swapBack fi κ₀ NewE bE) (swapFwd fi fE) (swapNew fi κ₀ NewE)
      (swapGone fi GoneC) (swapOld s.program NewLeaf) NewLeaf := by
  -- the occurrences of an old node go back
  have leafOcc : ∀ q, swapOld s.program NewLeaf q → ∀ p x, Record.WOcc Cat K s' q p x →
      ¬ swapNew fi κ₀ NewE x ∧ ∃ y, Record.WOcc Cat K s q p y ∧
        Record.WLinked Cat K s y (swapBack fi κ₀ NewE bE x) := by
    intro q hq p x hx
    cases x with
    | content f y =>
      by_cases hf : f = fi
      · subst hf
        have ho := hx.2
        rw [H.plusProgram, H.content_fi, H.program] at ho
        obtain ⟨hny, y', hy', hl⟩ := occOld q p y hq.1 hq.2 ho
        refine ⟨fun h => hny h.2, .content f y', ⟨H.fi_lt, by rw [H.oldC]; exact hy'⟩, ?_⟩
        simp only [swapBack, ite_true, hny, ite_false]
        rw [← H.oldC] at hl
        exact linkedAt_wLinked Cat K H.fi_lt hl
      · refine ⟨fun h => hf h.1, _, H.wocc_old hx (fun f' y' he => by cases he; exact hf)
          (fun _ _ _ he => by cases he), ?_⟩
        simp only [swapBack, hf, ite_false]; exact Relation.EqvGen.refl _
    | side κ c k =>
      by_cases hκ : κ = κ₀
      · subst hκ
        obtain ⟨kd, hkd⟩ := H.wocc_new_side hx
        exact absurd hkd (readOcc q hq.1 hq.2 kd)
      · refine ⟨hκ, _, H.wocc_old hx (fun _ _ he => by cases he) (fun κ' _ _ he => by cases he; exact hκ), ?_⟩
        simp only [swapBack, hκ, ite_false]; exact Relation.EqvGen.refl _
  refine
    { newClosed := H.newClosed
      newArcs := newArcs
      newStarts := newStarts
      goneClosed := H.goneClosed
      letter := H.letter_back
      linkBack := H.linkBack
      linkEnd := fun x a hx hxn ha han hl =>
        (H.linked_end_iff hxn (H.wletter_runLetter hx) (H.end_fwd_back ha han)).mpr hl
      wend := fun a ha hg => H.wend_fwd ha hg
      wend' := fun a ha hn => H.wend_back ha hn
      fbEnd := fun a ha hg => H.back_fwd_end ha hg
      bfEnd := fun a ha hn => H.end_fwd_back ha hn
      aux := fun a ha hn => H.aux_iff ha hn
      start := fun a ha hn => H.start_iff ha hn
      codes := codes
      chains := chains
      oldLeaf := ?_
      newNoOcc := ?_
      oldLt := fun q _ hq => by rwa [H.program] at hq
      oldNode := fun q _ => by rw [H.program]
      shared := fun q _ => shared q
      leafOcc := fun q hq p x hx => (leafOcc q hq p x hx).2
      newOcc := fun q hq p x hx => (leafOcc q hq p x hx).1
      newLeafOcc := ?_
      newLeafNot := fun q hq => ⟨fun h => h.2 hq, newLeafShared q hq⟩
      newLeafWires := newLeafWires }
  · intro q hq
    rw [H.program] at hq
    by_cases hn : NewLeaf q
    · exact .inr (.inr (.inr hn))
    · exact .inl ⟨hq, hn⟩
  · intro q hq hsh
    obtain ⟨⟨c, o, hl, -⟩, -⟩ := hsh
    have := letter_lt_sw ⟨c, o, hl⟩
    rw [H.program] at this
    omega
  · intro q hq p x hx
    cases x with
    | content f y =>
      by_cases hf : f = fi
      · subst hf
        have ho := hx.2
        rw [H.plusProgram, H.content_fi, H.program] at ho
        exact ⟨rfl, occNew q p y hq ho⟩
      · exact absurd (H.wocc_old hx (fun f' y' he => by cases he; exact hf) (fun _ _ _ he => by cases he))
          (newLeafOld q hq p _)
    | side κ c k =>
      by_cases hκ : κ = κ₀
      · exact hκ
      · exact absurd (H.wocc_old hx (fun _ _ he => by cases he) (fun κ' _ _ he => by cases he; exact hκ))
          (newLeafOld q hq p _)

end Swap

end SymPlGH.Paper.Section14Record
