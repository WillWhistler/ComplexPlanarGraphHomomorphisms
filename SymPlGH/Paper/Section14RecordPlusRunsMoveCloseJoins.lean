module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseDiagram

/-!
# The joins of the diagram after the closing against the crossing `K₀` (proof of Lemma 14.8)

The old content of the face `f₀` is the last cup of the moved interval placed on an expansion (`CloseHyp.Shape`):
its target is the identities on the ports before the cup, the cup of the last piece, and the identities on the ports
after it, the closed letters being the dual half of the cup and the old interval. The joins of the new diagram go to
runs of the old one through `backW` (`join_back`), those of the old one to runs of the new one through `gW`
(`join_g`), every letter of the new diagram lies on the run of the image of its image (`linked_g_back`), and the ends
are kept (`backW_end`, `gW_end`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The letters of the closing -/

section CloseBack

variable (ws : WordProgram) (x : CExpr P.R.signature) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool))

theorem closeBack_A {j : ℕ} {u : ℕ × ℕ} (h : (tgtL (Cat.plusProgram ws) (Cat.idPorts ws A) (leafCount x))[j]? = some u) :
    Cat.closeBack ws x A y B u = (tgtL (Cat.plusProgram ws) x 0).getD j (0, 0) := by
  have hr := tgtL_idPorts_range Cat ws A (leafCount x) (List.mem_of_getElem? h)
  unfold PlusCatalogue.closeBack PlusCatalogue.closePos
  rw [if_neg (by omega), if_pos hr.2, idxOf_eq_of_getElem? (passPiece_idPorts Cat ws A (leafCount x)).nodup h]

theorem closeBack_B {t : ℕ} {u : ℕ × ℕ}
    (h : (tgtL (Cat.plusProgram ws) (Cat.idPorts ws B) (leafCount x + leafCount (Cat.idPorts ws A) + 1))[t]? = some u) :
    Cat.closeBack ws x A y B u =
      (tgtL (Cat.plusProgram ws) x 0).getD (Cat.pLen ws A + 2 * Cat.plen ws y + t) (0, 0) := by
  have hr := tgtL_idPorts_range Cat ws B _ (List.mem_of_getElem? h)
  unfold PlusCatalogue.closeBack PlusCatalogue.closePos
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    idxOf_eq_of_getElem? (passPiece_idPorts Cat ws B _).nodup h]

theorem closeBack_lt {u : ℕ × ℕ} (h : u.1 < leafCount x) : Cat.closeBack ws x A y B u = u := by
  unfold PlusCatalogue.closeBack; rw [if_pos h]

/-- The target of a closing: the identities around the pairing. -/
theorem tgtL_close :
    tgtL (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 =
      tgtL (Cat.plusProgram ws) (Cat.idPorts ws A) (leafCount x) ++
        tgtL (Cat.plusProgram ws) (Cat.idPorts ws B) (leafCount x + leafCount (Cat.idPorts ws A) + 1) := by
  unfold tgtL
  rw [PlusCatalogue.runTgt_capStep, PlusCatalogue.runTgt_capStepM, List.map_append]

theorem runTgt_close :
    runTgt (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 =
      runTgt (Cat.plusProgram ws) (Cat.idPorts ws A) (leafCount x) ++
        runTgt (Cat.plusProgram ws) (Cat.idPorts ws B) (leafCount x + leafCount (Cat.idPorts ws A) + 1) := by
  rw [PlusCatalogue.runTgt_capStep, PlusCatalogue.runTgt_capStepM]

/-- **A letter of the target of `x` before the closed letters** is joined to the letter at its place in the target of
the closing. -/
theorem join_close_A {j : ℕ} {u : ℕ × ℕ} {α : Bool}
    (hj : j < (runTgt (Cat.plusProgram ws) (Cat.idPorts ws A) (leafCount x)).length)
    (hu : (runTgt (Cat.plusProgram ws) x 0)[j]? = some (u, α)) :
    ∃ v β, (runTgt (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0)[j]? = some (v, β) ∧
      ∃ φ, RunJoins (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 u v φ := by
  obtain ⟨⟨v, β⟩, hv⟩ : ∃ vb, (runTgt (Cat.plusProgram ws) (Cat.idPorts ws A) (leafCount x))[j]? = some vb :=
    ⟨_, List.getElem?_eq_getElem hj⟩
  refine ⟨v, β, ?_, α != β, (PlusCatalogue.runJoins_capStep _ x A y B u v _).mpr (Or.inr ⟨j, α, β, hu, ?_, rfl⟩)⟩
  · rw [runTgt_close, List.getElem?_append_left hj]; exact hv
  · rw [PlusCatalogue.runSrc_capStepM, List.append_assoc, List.getElem?_append_left hj]; exact hv

/-- **A letter of the target of `x` after the closed letters** is joined to the letter at its place in the target of
the closing. -/
theorem join_close_B {t : ℕ} {u : ℕ × ℕ} {α : Bool}
    (ht : t < (runTgt (Cat.plusProgram ws) (Cat.idPorts ws B) (leafCount x + leafCount (Cat.idPorts ws A) + 1)).length)
    (hu : (runTgt (Cat.plusProgram ws) x 0)[(runTgt (Cat.plusProgram ws) (Cat.idPorts ws A) (leafCount x)).length +
      2 * (portWordAt (Cat.plusProgram ws) y).length + t]? = some (u, α)) :
    ∃ v β, (runTgt (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0)[
        (runTgt (Cat.plusProgram ws) (Cat.idPorts ws A) (leafCount x)).length + t]? = some (v, β) ∧
      ∃ φ, RunJoins (Cat.plusProgram ws) (.comp x (Cat.capStepM ws A y B)) 0 u v φ := by
  obtain ⟨⟨v, β⟩, hv⟩ : ∃ vb, (runTgt (Cat.plusProgram ws) (Cat.idPorts ws B)
      (leafCount x + leafCount (Cat.idPorts ws A) + 1))[t]? = some vb := ⟨_, List.getElem?_eq_getElem ht⟩
  refine ⟨v, β, ?_, α != β, (PlusCatalogue.runJoins_capStep _ x A y B u v _).mpr (Or.inr ⟨_, α, β, hu, ?_, rfl⟩)⟩
  · rw [runTgt_close, List.getElem?_append_right (by omega)]; simpa using hv
  · rw [PlusCatalogue.runSrc_capStepM, List.getElem?_append_right (by simp [lettersAt]; omega)]
    simp only [List.length_append, List.length_reverse, lettersAt, List.length_map, List.length_range]
    rw [show (runTgt (Cat.plusProgram ws) (Cat.idPorts ws A) (leafCount x)).length +
      2 * (portWordAt (Cat.plusProgram ws) y).length + t -
      ((runTgt (Cat.plusProgram ws) (Cat.idPorts ws A) (leafCount x)).length +
        ((portWordAt (Cat.plusProgram ws) y).length + (portWordAt (Cat.plusProgram ws) y).length)) = t by omega]
    exact hv

end CloseBack

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀)

/-- **The shape of the old content**: the cup of the last piece `pk` placed on an expansion `x'`, between the ports
`A'` (the ports before the closed letters but the last piece) and `M ++ B` (`B` the ports after the closed letters),
`M` and the dual half of the cup together as long as the two halves of the pairing. -/
def Shape (cc ee : List Item × List Item) : Prop :=
  ∃ (x' : CExpr P.R.signature) (A' M : List (ℕ × Bool)) (pk : ℕ),
    H.Xr = .comp x' (Cat.cupStepM H.r'.program A' (pk, false) (M ++ H.pB ee)) ∧
    H.pA cc = A' ++ [(pk, false)] ∧
    Cat.pLen H.r'.program M + Cat.plen H.r'.program (pk, false) = 2 * Cat.plen H.r'.program H.pY

theorem pLen_appendC (ws : WordProgram) (a b : List (ℕ × Bool)) :
    Cat.pLen ws (a ++ b) = Cat.pLen ws a + Cat.pLen ws b := by
  simp [PlusCatalogue.pLen]

variable {cc ee : List Item × List Item}

/-- The letters of the target of the old content: those before, at and after the closed letters. -/
theorem length_tgt (hS : H.Shape cc ee) :
    (tgtL (Cat.plusProgram H.r'.program) H.Xr 0).length = Cat.pLen H.r'.program (H.pA cc) + 2 * Cat.plen H.r'.program H.pY +
      Cat.pLen H.r'.program (H.pB ee) := by
  obtain ⟨x', A', M, pk, hX, hA, hM⟩ := hS
  rw [hX, hA]
  unfold tgtL
  simp only [runTgt, Nat.zero_add]
  rw [PlusCatalogue.runTgt_cupStepM]
  simp only [List.map_append, List.length_append, List.length_map]
  have e1 := length_tgtL_idPorts' Cat H.r'.program A' (leafCount x')
  have e2 := length_tgtL_idPorts' Cat H.r'.program (M ++ H.pB ee)
    (leafCount x' + leafCount (Cat.idPorts H.r'.program A') + 1)
  unfold tgtL at e1 e2
  rw [List.length_map] at e1 e2
  rw [e1, e2, List.length_reverse]
  simp only [pLen_appendC]
  simp only [lettersAt, List.length_map, List.length_range]
  have : Cat.pLen H.r'.program [(pk, false)] = Cat.plen H.r'.program (pk, false) := by
    simp [PlusCatalogue.pLen]
  rw [this]
  have hd : Cat.pLen H.r'.program (M ++ H.pB ee) = Cat.pLen H.r'.program M + Cat.pLen H.r'.program (H.pB ee) :=
    pLen_appendC _ _ _
  have hp1 : (portWordAt H.W' (pk, false)).length = Cat.plen H.r'.program (pk, false) := rfl
  have hp1' : (portWordAt (Cat.plusProgram H.r'.program) (pk, false)).length = Cat.plen H.r'.program (pk, false) := rfl
  have hp2 : (portWordAt (Cat.plusProgram H.r'.program) H.pY).length = Cat.plen H.r'.program H.pY := rfl
  omega

end Record.CloseHyp

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
  {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
include H

theorem ren₀ : ProgRename (Cat.plusProgram r₀.program) H.W' (extRen Cat r₁ H.r') := by
  have := H.ren; rw [H.stub.program] at this; exact this

theorem runTgt_Xr (o : ℕ) : runTgt (Cat.plusProgram H.r'.program) H.Xr o = runTgt (Cat.plusProgram r₀.program) (Record.nodeTagged Cat K r₀ top) o :=
  runTgt_progRename H.ren₀ _ o

theorem tgtL_Xr : tgtL (Cat.plusProgram H.r'.program) H.Xr 0 = tgtL (Cat.plusProgram r₀.program) (Record.nodeTagged Cat K r₀ top) 0 := by
  unfold tgtL; rw [H.runTgt_Xr]

theorem runJoins_Xr (o : ℕ) (x z : ℕ × ℕ) (φ : Bool) :
    RunJoins (Cat.plusProgram H.r'.program) H.Xr o x z φ ↔ RunJoins (Cat.plusProgram r₀.program) (Record.nodeTagged Cat K r₀ top) o x z φ :=
  runJoins_progRename H.ren₀ _ o x z φ

include C in
theorem tag₀ : Record.nodeTagged Cat K r₀ (Record.faceContent r₀ f₀) = Record.nodeTagged Cat K r₀ top := by
  rw [C.isTop]

include C in
theorem slots₀_near {k : ℕ} (hk : k < Record.itemLen Cat r₀ y) :
    (Record.readingSlots Cat r₀ f₀)[(slotsOf Cat r₀ I₁).length + k]? = some (K₀, 0, k) := by
  rw [H.slots₀ C, List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using hk)]
  simp [hk]

include C in
theorem slots₀_far {k : ℕ} (hk : k < Record.itemLen Cat r₀ y) :
    (Record.readingSlots Cat r₀ f₀)[(slotsOf Cat r₀ I₁).length + Record.itemLen Cat r₀ y + k]? =
      some (K₀, 1, k) := by
  rw [H.slots₀ C, List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega)]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map, List.length_range]
  rw [List.getElem?_append_left (by simp; omega)]
  simp [show (slotsOf Cat r₀ I₁).length + Record.itemLen Cat r₀ y + k - (slotsOf Cat r₀ I₁).length -
    Record.itemLen Cat r₀ y = k by omega, hk]

omit H in
theorem tgt_some {l : List ((ℕ × ℕ) × Bool)} {j : ℕ} {a : ℕ × ℕ} (h : (l.map Prod.fst)[j]? = some a) :
    ∃ β, l[j]? = some (a, β) := by
  rw [List.getElem?_map] at h
  cases hl : l[j]? with
  | none => rw [hl] at h; cases h
  | some vb => rw [hl] at h; simp at h; exact ⟨vb.2, by rw [← h]⟩

include C U in
/-- **Two letters of the old content on one run joined at the closed pairs lie on one run of the old diagram**: a
closed pair is joined through the near side, the crossing `K₀` and the far side. -/
theorem closeRel_lift (hRI : RunInv K H.r') {u v : ℕ × ℕ}
    (h : Relation.EqvGen (Cat.CloseRel H.r'.program H.Xr (H.pA cc) H.pY) u v) :
    Record.WLinked Cat K r₀ (.content f₀ u) (.content f₀ v) := by
  induction h with
  | rel a b hab =>
      rcases hab with ⟨φ, hj⟩ | ⟨k, hk, ha, hb⟩
      · refine Relation.EqvGen.rel _ _ ⟨rfl, C.ok, φ, ?_⟩
        rw [H.tag₀ C]; exact (H.runJoins_Xr 0 a b φ).mp hj
      · have hA := H.pLen_pA C U hRI
        have hm := H.plen_pY
        rw [hA] at ha
        rw [hA, hm] at hb
        rw [hm] at hk
        rw [H.tgtL_Xr] at ha hb
        obtain ⟨α, ha'⟩ := tgt_some ha
        obtain ⟨β, hb'⟩ := tgt_some hb
        have j1 : Record.WJoin Cat K r₀ (.content f₀ a) (.side K₀ 0 k) :=
          ⟨C.ok, _, α, by rw [H.tag₀ C]; exact ha', H.slots₀_near C hk⟩
        have j2 : Record.WJoin Cat K r₀ (.side K₀ 0 k) (.side K₀ 1 (Record.itemLen Cat r₀ y - 1 - k)) :=
          ⟨rfl, Or.inl ⟨y, H.stub.cross, rfl, rfl, hk, rfl⟩⟩
        have j3 : Record.WJoin Cat K r₀ (.content f₀ b) (.side K₀ 1 (Record.itemLen Cat r₀ y - 1 - k)) := by
          refine ⟨C.ok, _, β, by rw [H.tag₀ C]; exact hb', ?_⟩
          have := H.slots₀_far C (k := Record.itemLen Cat r₀ y - 1 - k) (by omega)
          rw [show (slotsOf Cat r₀ I₁).length + Record.itemLen Cat r₀ y + (Record.itemLen Cat r₀ y - 1 - k) =
            (slotsOf Cat r₀ I₁).length + 2 * Record.itemLen Cat r₀ y - 1 - k by omega] at this
          exact this
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ j1)
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ j2) (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ j3)))
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end Record.CloseHyp

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
  {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
  (hsome : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x)
  (hRI : RunInv K H.r') (hS : H.Shape cc ee)
include H C U hsome hRI hS

theorem tag' : Record.nodeTagged Cat K H.r' (Record.faceContent H.r' f₀) = .comp H.Xr (H.Qc cc ee) := by
  rw [H.content_f₀ C, H.tagged_top U hsome (H.top_lt C)]

omit hsome hS in
theorem lenA : (tgtL (Cat.plusProgram H.r'.program) (Cat.idPorts H.r'.program (H.pA cc)) (leafCount H.Xr)).length =
    (slotsOf Cat r₀ I₁).length := by
  rw [length_tgtL_idPorts', H.pLen_pA C U hRI]

omit hsome in
/-- A letter of the old content at a place of its target, with its flag. -/
theorem tgt_at {j : ℕ} (hj : j < Cat.pLen H.r'.program (H.pA cc) + 2 * Cat.plen H.r'.program H.pY +
      Cat.pLen H.r'.program (H.pB ee)) :
    ∃ β, (runTgt (Cat.plusProgram r₀.program) (Record.nodeTagged Cat K r₀ (Record.faceContent r₀ f₀)) 0)[j]? =
      some ((tgtL (Cat.plusProgram H.r'.program) H.Xr 0).getD j (0, 0), β) := by
  have hl := H.length_tgt hS
  have hv : (tgtL (Cat.plusProgram H.r'.program) H.Xr 0)[j]? =
      some ((tgtL (Cat.plusProgram H.r'.program) H.Xr 0).getD j (0, 0)) := by
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hj)]; exact List.getElem?_eq_getElem _
  rw [H.tgtL_Xr] at hv
  obtain ⟨β, hβ⟩ := tgt_some hv
  refine ⟨β, ?_⟩
  rw [H.tag₀ C, hβ, H.tgtL_Xr]

/-- **A join of the new diagram goes to a run of the old one.** -/
theorem join_back (a b : WPos) (h : Record.WJoin Cat K H.r' a b) :
    Record.WLinked Cat K r₀ (H.backW f₀ cc ee a) (H.backW f₀ cc ee b) := by
  cases a with
  | content f x =>
    cases b with
    | content f' z =>
      obtain ⟨rfl, hf, φ, hj⟩ := h
      rw [H.facesLenC] at hf
      by_cases hf0 : f = f₀
      · subst hf0
        simp only [backW, if_true]
        rw [H.tag' C U hsome hRI hS] at hj
        exact H.closeRel_lift C U hRI (close_join (H.length_tgt hS) ⟨φ, hj⟩)
      · simp only [backW, if_neg hf0]
        refine Relation.EqvGen.rel _ _ ⟨rfl, hf, φ, ?_⟩
        rw [H.tagged_old C hf hf0, runJoins_progRename H.ren₀] at hj
        exact hj
    | side κ c k =>
      obtain ⟨hf, j, β, ht, hs⟩ := h
      rw [H.facesLenC] at hf
      by_cases hf0 : f = f₀
      · subst hf0
        simp only [backW, if_true]
        rw [H.tag' C U hsome hRI hS] at ht
        rw [H.slots' C] at hs
        have htl : (tgtL (Cat.plusProgram H.r'.program) (.comp H.Xr (H.Qc cc ee)) 0)[j]? = some x := by
          unfold tgtL; rw [List.getElem?_map, ht]; rfl
        rw [tgtL_close] at htl
        have hlA := H.lenA C U hRI
        have hlB := length_tgtL_idPorts' Cat H.r'.program (H.pB ee)
          (leafCount H.Xr + leafCount (Cat.idPorts H.r'.program (H.pA cc)) + 1)
        have hjlen : j < (slotsOf Cat r₀ I₁ ++ slotsOf Cat r₀ I₂).length := by
          by_contra hc; rw [List.getElem?_eq_none (by omega)] at hs; cases hs
        by_cases hj : j < (slotsOf Cat r₀ I₁).length
        · rw [List.getElem?_append_left (by omega)] at htl
          rw [closeBack_A _ _ _ _ _ htl]
          rw [List.getElem?_append_left hj] at hs
          obtain ⟨β', hβ'⟩ := H.tgt_at C U hRI hS (j := j) (by rw [H.pLen_pA C U hRI]; omega)
          refine Relation.EqvGen.rel _ _ ⟨C.ok, j, β', hβ', ?_⟩
          rw [H.slots₀ C, List.append_assoc, List.append_assoc, List.getElem?_append_left hj]; exact hs
        · rw [List.getElem?_append_right (by omega)] at htl
          rw [closeBack_B _ _ _ _ _ htl]
          rw [List.getElem?_append_right (by omega)] at hs
          simp only [List.length_append] at hjlen
          have hB := H.pLen_pB C U hRI
          have hA := H.pLen_pA C U hRI
          obtain ⟨β', hβ'⟩ := H.tgt_at C U hRI hS
            (j := Cat.pLen H.r'.program (H.pA cc) + 2 * Cat.plen H.r'.program H.pY +
              (j - (tgtL (Cat.plusProgram H.r'.program) (Cat.idPorts H.r'.program (H.pA cc)) (leafCount H.Xr)).length))
            (by omega)
          refine Relation.EqvGen.rel _ _ ⟨C.ok, _, β', hβ', ?_⟩
          rw [H.slots₀ C, List.getElem?_append_right (by simp; rw [H.plen_pY] at *; omega)]
          simp only [List.length_append, List.length_map, List.length_range]
          rw [← hs, H.plen_pY, hA, hlA]
          congr 1
          omega
      · simp only [backW, if_neg hf0]
        refine Relation.EqvGen.rel _ _ ⟨hf, j, β, ?_, ?_⟩
        · rw [H.tagged_old C hf hf0, runTgt_progRename H.ren₀] at ht; exact ht
        · rw [H.slots_old C hf hf0] at hs; exact hs
  | side κ c k =>
    cases b with
    | content f' z => exact h.elim
    | side κ' c' k' =>
      obtain ⟨rfl, h⟩ := h
      simp only [backW]
      refine Relation.EqvGen.rel _ _ ⟨rfl, ?_⟩
      rcases h with ⟨p, hp, hc0, hc1, hk, hk'⟩ | ⟨p, d, hp, hc2, hc2', hpair⟩
      · rw [H.crossings'] at hp
        have hp₀ := (List.mem_filter.mp hp).1
        have hl := H.itemLen_eq (H.crossNode_lt hp₀)
        exact Or.inl ⟨p, hp₀, hc0, hc1, by rwa [hl] at hk, by rwa [hl] at hk'⟩
      · rw [H.readouts'] at hp
        rw [H.readoutPairs_eq d p (H.readNode_lt hp) 0] at hpair
        exact Or.inr ⟨p, d, hp, hc2, hc2', hpair⟩

end Record.CloseHyp

theorem slot_fresh {r : Record} {K₀ : ℕ} {l : List RItem} (hl : ∀ it ∈ l, stubTest K₀ it = false)
    {s : ℕ × ℕ × ℕ} (hs : s ∈ slotsOf Cat r l) (hk : s.1 = K₀) : s.2.1 = 2 := by
  unfold slotsOf at hs
  obtain ⟨it, hit, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hs
  have := hl it hit
  simp only at hk ⊢
  unfold stubTest at this
  rw [hk] at this
  simp only [decide_true, Bool.true_and] at this
  unfold RItem.sideCode
  cases h : it.side with
  | none => rfl
  | some b => rw [h] at this; simp at this

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
  {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
  (hsome : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x)
  (hRI : RunInv K H.r') (hS : H.Shape cc ee)
include H

/-- **A run of the content of a face is a run of the diagram.** -/
theorem linkedAt_lift {r : Record} {f : ℕ} (hf : f < r.faces.length) {u v : ℕ × ℕ}
    (h : LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0 u v) :
    Record.WLinked Cat K r (.content f u) (.content f v) := by
  induction h with
  | rel a b hab => obtain ⟨φ, hφ⟩ := hab; exact Relation.EqvGen.rel _ _ ⟨rfl, hf, φ, hφ⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

include C in
theorem gW_side_old {f : ℕ} (hf : f < r₀.faces.length) (hne : f ≠ f₀) {j κ c k : ℕ}
    (hs : (Record.readingSlots Cat r₀ f)[j]? = some (κ, c, k)) :
    H.gW f₀ cc (.side κ c k) = .side κ c k := by
  simp only [gW]
  rw [if_neg]
  rintro ⟨rfl, hc⟩
  rw [readingSlots_eq] at hs
  have hm := List.mem_of_getElem? hs
  have := slot_fresh (fun it hit => C.other f hne it (by unfold Record.faceReading at hit; simpa [List.mem_flatten] using hit))
    hm rfl
  simp at this; omega

include C U hsome hRI hS

/-- **A join of the old diagram goes to a run of the new one.** -/
theorem join_g (a b : WPos) (h : Record.WJoin Cat K r₀ a b) :
    Record.WLinked Cat K H.r' (H.gW f₀ cc a) (H.gW f₀ cc b) := by
  have hf₀' : f₀ < H.r'.faces.length := by rw [H.facesLenC]; exact C.ok
  cases a with
  | content f x =>
    cases b with
    | content f' z =>
      obtain ⟨rfl, hf, φ, hj⟩ := h
      simp only [gW]
      have hf' : f < H.r'.faces.length := by rw [H.facesLenC]; exact hf
      refine Relation.EqvGen.rel _ _ ⟨rfl, hf', ?_⟩
      by_cases hf0 : f = f₀
      · subst hf0
        rw [H.tag' C U hsome hRI hS]
        rw [H.tag₀ C, ← H.runJoins_Xr] at hj
        exact ⟨φ, Or.inl hj⟩
      · rw [H.tagged_old C hf hf0]
        exact ⟨φ, (runJoins_progRename H.ren₀ _ 0 x z φ).mpr hj⟩
    | side κ c k =>
      obtain ⟨hf, j, β, ht, hs⟩ := h
      have hf' : f < H.r'.faces.length := by rw [H.facesLenC]; exact hf
      by_cases hf0 : f = f₀
      · rw [hf0] at ht hs hf'
        rw [hf0]
        rw [H.tag₀ C, ← H.runTgt_Xr] at ht
        have hm := H.plen_pY
        have hA := H.pLen_pA C U hRI
        have hB := H.pLen_pB C U hRI
        have hl := H.length_tgt hS
        have hlA : (runTgt (Cat.plusProgram H.r'.program) (Cat.idPorts H.r'.program (H.pA cc)) (leafCount H.Xr)).length =
            (slotsOf Cat r₀ I₁).length := by
          have := H.lenA C U hRI; unfold tgtL at this; rwa [List.length_map] at this
        have hlB : (runTgt (Cat.plusProgram H.r'.program) (Cat.idPorts H.r'.program (H.pB ee))
            (leafCount H.Xr + leafCount (Cat.idPorts H.r'.program (H.pA cc)) + 1)).length = (slotsOf Cat r₀ I₂).length := by
          have := length_tgtL_idPorts' Cat H.r'.program (H.pB ee)
            (leafCount H.Xr + leafCount (Cat.idPorts H.r'.program (H.pA cc)) + 1)
          unfold tgtL at this; rw [List.length_map] at this; rw [this, hB]
        have hxv : (tgtL (Cat.plusProgram H.r'.program) H.Xr 0).getD j (0, 0) = x := by
          have : (tgtL (Cat.plusProgram H.r'.program) H.Xr 0)[j]? = some x := by
            unfold tgtL; rw [List.getElem?_map, ht]; rfl
          rw [List.getD_eq_getElem?_getD, this]; rfl
        rw [H.slots₀ C] at hs
        have hjl : j < (slotsOf Cat r₀ I₁).length + 2 * Record.itemLen Cat r₀ y + (slotsOf Cat r₀ I₂).length := by
          by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hs; cases hs
        have hfresh₁ : ∀ it ∈ I₁, stubTest K₀ it = false := fun it hit => C.fresh it (List.mem_append_left _ hit)
        have hfresh₂ : ∀ it ∈ I₂, stubTest K₀ it = false := fun it hit => C.fresh it (List.mem_append_right _ hit)
        have hgid : ∀ {l : List RItem}, (∀ it ∈ l, stubTest K₀ it = false) → ∀ {t : ℕ},
            (slotsOf Cat r₀ l)[t]? = some (κ, c, k) → H.gW f₀ cc (.side κ c k) = .side κ c k := by
          intro l hl t ht'
          simp only [gW]
          rw [if_neg]
          rintro ⟨rfl, hc⟩
          have := slot_fresh hl (List.mem_of_getElem? ht') rfl
          simp at this; omega
        by_cases h1 : j < (slotsOf Cat r₀ I₁).length
        · rw [List.append_assoc, List.append_assoc, List.getElem?_append_left h1] at hs
          rw [hgid hfresh₁ hs]
          show Record.WLinked Cat K H.r' (.content f₀ x) (.side κ c k)
          obtain ⟨v, β', hv, φ, hj⟩ := join_close_A H.r'.program H.Xr (H.pA cc) H.pY (H.pB ee) (by omega) ht
          refine Relation.EqvGen.trans _ (.content f₀ v) _
            (Relation.EqvGen.rel (WPos.content f₀ x) (WPos.content f₀ v) ⟨rfl, hf', φ, ?_⟩)
            (Relation.EqvGen.rel (WPos.content f₀ v) (WPos.side κ c k) ⟨hf', j, β', ?_, ?_⟩)
          · rw [H.tag' C U hsome hRI hS]; exact hj
          · rw [H.tag' C U hsome hRI hS]; exact hv
          · rw [H.slots' C, List.getElem?_append_left h1]; exact hs
        by_cases h2 : j < (slotsOf Cat r₀ I₁).length + Record.itemLen Cat r₀ y
        · rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left (by simp; omega)] at hs
          have hrng : (List.range (Record.itemLen Cat r₀ y))[j - (slotsOf Cat r₀ I₁).length]? =
              some (j - (slotsOf Cat r₀ I₁).length) := List.getElem?_range (by omega)
          rw [List.getElem?_map, hrng] at hs
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl, rfl⟩ := hs
          have hg : H.gW f₀ cc (.side K₀ 0 (j - (slotsOf Cat r₀ I₁).length)) = .content f₀ x := by
            simp only [gW, true_and, show (0 : ℕ) < 2 by omega, if_true]
            rw [← hxv, hA]; congr 2; omega
          rw [hg]; simp only [gW]; exact Relation.EqvGen.refl _
        by_cases h3 : j < (slotsOf Cat r₀ I₁).length + 2 * Record.itemLen Cat r₀ y
        · rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)] at hs
          simp only [List.length_map, List.length_range] at hs
          have hrng : (List.range (Record.itemLen Cat r₀ y))[j - (slotsOf Cat r₀ I₁).length - Record.itemLen Cat r₀ y]? =
              some (j - (slotsOf Cat r₀ I₁).length - Record.itemLen Cat r₀ y) := List.getElem?_range (by omega)
          rw [List.getElem?_map, hrng] at hs
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl, rfl⟩ := hs
          have hg : H.gW f₀ cc (.side K₀ 1 (j - (slotsOf Cat r₀ I₁).length - Record.itemLen Cat r₀ y)) =
              .content f₀ x := by
            simp only [gW, true_and, show (1 : ℕ) < 2 by omega, if_true, show (1 : ℕ) ≠ 0 by omega, if_false]
            rw [← hxv, hA, hm]; congr 2; omega
          rw [hg]; simp only [gW]; exact Relation.EqvGen.refl _
        · rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)] at hs
          simp only [List.length_map, List.length_range] at hs
          set t := j - (slotsOf Cat r₀ I₁).length - Record.itemLen Cat r₀ y - Record.itemLen Cat r₀ y with ht_def
          rw [hgid hfresh₂ hs]
          show Record.WLinked Cat K H.r' (.content f₀ x) (.side κ c k)
          have hjt : j = (runTgt (Cat.plusProgram H.r'.program) (Cat.idPorts H.r'.program (H.pA cc)) (leafCount H.Xr)).length +
              2 * (portWordAt (Cat.plusProgram H.r'.program) H.pY).length + t := by
            have : (portWordAt (Cat.plusProgram H.r'.program) H.pY).length = Record.itemLen Cat r₀ y := hm
            rw [hlA, this]; omega
          rw [hjt] at ht
          obtain ⟨v, β', hv, φ, hj⟩ := join_close_B H.r'.program H.Xr (H.pA cc) H.pY (H.pB ee) (t := t)
            (by rw [hlB]; omega) ht
          refine Relation.EqvGen.trans _ (.content f₀ v) _
            (Relation.EqvGen.rel (WPos.content f₀ x) (WPos.content f₀ v) ⟨rfl, hf', φ, ?_⟩)
            (Relation.EqvGen.rel (WPos.content f₀ v) (WPos.side κ c k)
              ⟨hf', (runTgt (Cat.plusProgram H.r'.program) (Cat.idPorts H.r'.program (H.pA cc)) (leafCount H.Xr)).length + t,
                β', ?_, ?_⟩)
          · rw [H.tag' C U hsome hRI hS]; exact hj
          · rw [H.tag' C U hsome hRI hS]; exact hv
          · rw [H.slots' C, List.getElem?_append_right (by omega), hlA]
            simpa using hs
      · rw [H.gW_side_old C hf hf0 hs]
        simp only [gW]
        refine Relation.EqvGen.rel _ _ ⟨hf', j, β, ?_, ?_⟩
        · rw [H.tagged_old C hf hf0, runTgt_progRename H.ren₀]; exact ht
        · rw [H.slots_old C hf hf0]; exact hs
  | side κ c k =>
    cases b with
    | content f' z => exact h.elim
    | side κ' c' k' =>
      obtain ⟨rfl, h⟩ := h
      rcases h with ⟨p, hp, hc0, hc1, hk, hk'⟩ | ⟨p, d, hp, hc2, hc2', hpair⟩
      · by_cases hκ : κ = K₀
        · subst hc0 hc1
          rw [hκ] at hp
          have hpy := H.stub.crossUniq p hp
          subst hpy
          have hm := H.plen_pY
          have hA := H.pLen_pA C U hRI
          have hl := H.length_tgt hS
          have hg1 : H.gW f₀ cc (.side κ 0 k) = .content f₀ ((tgtL (Cat.plusProgram H.r'.program) H.Xr 0).getD
              (Cat.pLen H.r'.program (H.pA cc) + k) (0, 0)) := by simp [gW, hκ]
          have hg2 : H.gW f₀ cc (.side κ 1 k') = .content f₀ ((tgtL (Cat.plusProgram H.r'.program) H.Xr 0).getD
              (Cat.pLen H.r'.program (H.pA cc) + (Cat.plen H.r'.program H.pY + k')) (0, 0)) := by simp [gW, hκ]
          rw [hg1, hg2]
          have hkm : k < Cat.plen H.r'.program H.pY := by rw [hm]; exact hk
          refine H.linkedAt_lift hf₀' ?_
          rw [H.tag' C U hsome hRI hS]
          refine close_rel (Relation.EqvGen.rel _ _ (Or.inr ⟨k, hkm, ?_, ?_⟩))
          · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem?_eq_getElem _
          · rw [List.getD_eq_getElem _ _ (by omega)]
            rw [show Cat.pLen H.r'.program (H.pA cc) + 2 * Cat.plen H.r'.program H.pY - 1 - k =
              Cat.pLen H.r'.program (H.pA cc) + (Cat.plen H.r'.program H.pY + k') by rw [hk', ← hm]; omega]
            exact List.getElem?_eq_getElem _
        · have hg1 : H.gW f₀ cc (.side κ c k) = .side κ c k := by simp [gW, hκ]
          have hg2 : H.gW f₀ cc (.side κ c' k') = .side κ c' k' := by simp [gW, hκ]
          rw [hg1, hg2]
          have hl := H.itemLen_eq (H.crossNode_lt hp)
          refine Relation.EqvGen.rel _ _ ⟨rfl, Or.inl ⟨p, ?_, hc0, hc1, by rw [hl]; exact hk, by rw [hl]; exact hk'⟩⟩
          rw [H.crossings']; exact List.mem_filter.mpr ⟨hp, by simpa using hκ⟩
      · have hκ : κ ≠ K₀ := fun e => H.stub.noRead p d (e ▸ hp)
        have hg1 : H.gW f₀ cc (.side κ c k) = .side κ c k := by simp [gW, hκ]
        have hg2 : H.gW f₀ cc (.side κ c' k') = .side κ c' k' := by simp [gW, hκ]
        rw [hg1, hg2]
        refine Relation.EqvGen.rel _ _ ⟨rfl, Or.inr ⟨p, d, by rw [H.readouts']; exact hp, hc2, hc2', ?_⟩⟩
        rw [H.readoutPairs_eq d p (H.readNode_lt hp) 0]; exact hpair

end Record.CloseHyp

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
  {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
  (hsome : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x)
  (hRI : RunInv K H.r') (hS : H.Shape cc ee)
include H

theorem Qc_noTable : ∀ e ∈ leavesFrom (H.Qc cc ee) 0, ∀ l s t, e.2 ≠ CExpr.table l s t := by
  intro e he l s t h
  rcases PlusCatalogue.leaves_capStepM (Cat := Cat) (ws := H.r'.program) (H.pA cc) H.pY (H.pB ee) 0 e he with
    ⟨w, hw⟩ | rfl
  · rw [hw] at h; cases h
  · cases h

theorem markers_close : markers (CExpr.comp H.Xr (H.Qc cc ee)) = markers H.Xr :=
  markers_comp0 _ _ (H.Qc_noTable)

include C U hsome hRI hS

/-- **Every letter of the new diagram lies on the run of the image of the letter it goes back to.** -/
theorem linked_g_back (x : WPos) (hx : Record.WLetter Cat K H.r' x) :
    Record.WLinked Cat K H.r' x (H.gW f₀ cc (H.backW f₀ cc ee x)) := by
  cases x with
  | content f z =>
    obtain ⟨hf, hz⟩ := hx
    by_cases hf0 : f = f₀
    · rw [hf0] at hf hz ⊢
      simp only [backW, if_true, gW]
      rw [H.tag' C U hsome hRI hS] at hz
      refine H.linkedAt_lift hf ?_
      rw [H.tag' C U hsome hRI hS]
      exact close_cover hz (H.length_tgt hS)
    · simp only [backW, if_neg hf0, gW]; exact Relation.EqvGen.refl _
  | side κ c k =>
    have hκ : κ ≠ K₀ := by
      rintro rfl
      rcases hx with ⟨p, hp, -⟩ | ⟨p, d, hp, -⟩
      · rw [H.crossings'] at hp; simp at hp
      · rw [H.readouts'] at hp; exact H.stub.noRead p d hp
    simp only [backW, gW, hκ, false_and, if_false]; exact Relation.EqvGen.refl _

omit hsome in
include hsome in
/-- **The ends of the new diagram go back to themselves.** -/
theorem backW_end {a : WPos} (ha : Record.WEnd Cat K H.r' a) : H.backW f₀ cc ee a = a := by
  cases a with
  | content f z =>
    obtain ⟨hf, e, he, rfl⟩ := ha
    by_cases hf0 : f = f₀
    · rw [hf0] at he ⊢
      simp only [backW, if_true]
      rw [H.tag' C U hsome hRI hS, H.markers_close] at he
      rw [closeBack_lt _ _ _ _ _ (by simpa using markers_lt he)]
    · simp only [backW, if_neg hf0]
  | side κ c k => rfl

omit C U hsome hRI hS in
theorem gW_readout {κ c k : ℕ} (h : ∃ p d, (κ, p, d) ∈ Record.readoutItems r₀) :
    H.gW f₀ cc (.side κ c k) = .side κ c k := by
  have hκ : κ ≠ K₀ := by
    rintro rfl; obtain ⟨p, d, hp⟩ := h; exact H.stub.noRead p d hp
  simp [gW, hκ]

omit C U hsome hRI hS in
theorem gW_end {a : WPos} (ha : Record.WEnd Cat K r₀ a) : H.gW f₀ cc a = a := by
  cases a with
  | content f z => rfl
  | side κ c k => obtain ⟨p, d, hp, -⟩ := ha; exact H.gW_readout ⟨p, d, hp⟩

omit C U hsome hRI hS in
theorem gW_end' {a : WPos} (ha : Record.WEnd Cat K H.r' a) : H.gW f₀ cc a = a := by
  cases a with
  | content f z => rfl
  | side κ c k => obtain ⟨p, d, hp, -⟩ := ha; rw [H.readouts'] at hp; exact H.gW_readout ⟨p, d, hp⟩

/-- **Two letters on one run of the new diagram go back to letters on one run of the old one.** -/
theorem linkBackC {a b : WPos} (h : Record.WLinked Cat K H.r' a b) :
    Record.WLinked Cat K r₀ (H.backW f₀ cc ee a) (H.backW f₀ cc ee b) := by
  induction h with
  | rel a b hab => exact H.join_back C U hsome hRI hS a b hab
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem linkG {a b : WPos} (h : Record.WLinked Cat K r₀ a b) :
    Record.WLinked Cat K H.r' (H.gW f₀ cc a) (H.gW f₀ cc b) := by
  induction h with
  | rel a b hab => exact H.join_g C U hsome hRI hS a b hab
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **A letter of the new diagram lies on the run of an end exactly when their images lie on one run of the old
diagram.** -/
theorem linkEnd {x a : WPos} (hx : Record.WLetter Cat K H.r' x) (ha : Record.WEnd Cat K H.r' a)
    (h : Record.WLinked Cat K r₀ (H.backW f₀ cc ee x) (H.backW f₀ cc ee a)) : Record.WLinked Cat K H.r' x a := by
  have h1 := H.linked_g_back C U hsome hRI hS x hx
  have h2 := H.linkG C U hsome hRI hS h
  rw [H.backW_end C U hsome hRI hS ha, H.gW_end' ha] at h2
  exact Relation.EqvGen.trans _ _ _ h1 h2

end Record.CloseHyp

end SymPlGH.Paper.Section14Record
