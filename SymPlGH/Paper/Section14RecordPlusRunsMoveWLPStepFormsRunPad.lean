module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFormsRunSame
public import SymPlGH.Paper.Section14RecordPlusRunsFormCompRuns
public import SymPlGH.Paper.Section14RecordPlusRunsSimForms

/-!
# A map applied to a box without legs (Lemma 14.11, (B5); Lemma 14.39, the stored forms)

A map `c` without source letters, applied to a box `U` without letters, markers and occurrences (the number `1`),
is the node `U ; c`, and `c` is its map. Every letter, join, marker and occurrence of `c` stands in the node at its
place moved past the leaves of `U`, and the node has no others: the runs of the map follow those of the node, with
no displacement letters (`formRunsX_padLeft`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Pad

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram} {U c : CExpr S}

/-- The joins of `U ; c`, for `U` without letters: those of `c` moved past the leaves of `U`. -/
theorem runJoins_padL (hU : ∀ x, ¬ LetterAt W U 0 x) {x y : ℕ × ℕ} {φ : Bool}
    (h : RunJoins W (.comp U c) 0 x y φ) :
    leafCount U ≤ x.1 ∧ leafCount U ≤ y.1 ∧ RunJoins W c 0 (unshiftL (leafCount U) x) (unshiftL (leafCount U) y) φ := by
  rcases h with h | h | ⟨k, a, b, hx, -, -⟩
  · exact absurd (joinsAt_fst_letter W U 0 ⟨φ, h⟩) (hU x)
  · rw [Nat.zero_add, runJoins_from_iff] at h
    exact h
  · exact absurd (runTgt_letter (ws := W) U 0 _ (List.mem_of_getElem? hx)) (hU x)

theorem runJoins_padL_of {x y : ℕ × ℕ} {φ : Bool} (h : RunJoins W c 0 x y φ) :
    RunJoins W (.comp U c) 0 (shiftL (leafCount U) x) (shiftL (leafCount U) y) φ := by
  refine Or.inr (Or.inl ?_)
  rw [Nat.zero_add, runJoins_offset (ws := W) c (leafCount U)]
  exact h

theorem blockLetter_unshiftB (Q o : ℕ) (B : OccBlock) (p : ℕ) :
    blockLetter W Q (unshiftB o B) p = unshiftL o (blockLetter W Q B p) := rfl

theorem blockLetter_shiftB' (Q o : ℕ) (B : OccBlock) (p : ℕ) :
    blockLetter W Q (shiftB o B) p = shiftL o (blockLetter W Q B p) := rfl

theorem occAt_padL_of {Q : ℕ} {B : OccBlock} (h : OccAt W c Q B) : OccAt W (.comp U c) Q (shiftB (leafCount U) B) := by
  refine (occAt_comp0 W U c Q _).mpr (Or.inr ⟨by simp [shiftB], ?_⟩)
  have e : ({ shiftB (leafCount U) B with leaf := (shiftB (leafCount U) B).leaf - leafCount U } : OccBlock) = B := by
    cases B; simp [shiftB]
  rw [e]; exact h

theorem occAt_padL {Q : ℕ} (hoU : ∀ β, ¬ OccAt W U Q β) {B : OccBlock} (h : OccAt W (.comp U c) Q B) :
    leafCount U ≤ B.leaf ∧ OccAt W c Q (unshiftB (leafCount U) B) := by
  rcases (occAt_comp0 W U c Q B).mp h with ⟨-, h⟩ | ⟨hl, h⟩
  · exact absurd h (hoU B)
  · exact ⟨hl, h⟩

end Pad

section Forms

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The runs of a map applied to a box without legs follow those of the node** (see the head of the file). -/
theorem formRunsX_padLeft {r : Record} {U c : CExpr P.R.signature}
    (hU : ∀ x, ¬ LetterAt (Cat.plusProgram r.program) U 0 x) (hmU : markers U = [])
    (hoU : ∀ q < r.program.length, ∀ β, 0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length →
      ¬ OccAt (Cat.plusProgram r.program) U (Cat.flatAddr r.program q) β)
    (hsrc : runSrc (Cat.plusProgram r.program) c 0 = [])
    (hpos : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q →
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length)
    (hsh : ∀ q, Record.SharedLeaf K r q → ∀ p x,
      ¬ OccLetter (Cat.plusProgram r.program) c (Cat.flatAddr r.program q) p x) :
    FormRunsX Cat K r c (.comp U c) (shiftL (leafCount U)) (unshiftL (leafCount U))
      (fun _ B => shiftB (leafCount U) B) (fun _ B => unshiftB (leafCount U) B) (fun _ => False) (fun _ => False) := by
  set W := Cat.plusProgram r.program with hW
  set l := leafCount U with hl
  have occ' : ∀ q, q < r.program.length → ¬ Record.SharedLeaf K r q → ∀ β,
      OccAt W (.comp U c) (Cat.flatAddr r.program q) β →
      l ≤ β.leaf ∧ OccAt W c (Cat.flatAddr r.program q) (unshiftB l β) :=
    fun q hq hs β h => occAt_padL (fun β' => hoU q hq β' (hpos q hq hs)) h
  refine ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun x ⟨b, hb⟩ => (by rw [hsrc] at hb; cases hb),
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h.elim, fun _ _ h => h.elim, ?letter, ?join, ?join',
    ?bf, ?tgt, ?tgtFwd, ?marker, ?marker', ?occ, fun q p x hq => hsh q hq p x, ?block, ?step, ?backFwd, ?tgtBlock⟩
  case letter =>
    intro x hx _
    refine ⟨(runLetter_comp0 W U c _).mpr (Or.inr ⟨by simp [shiftL, hl], ?_⟩), id⟩
    simpa [shiftL, hl] using hx
  case join =>
    intro a b φ h _
    obtain ⟨-, -, h⟩ := runJoins_padL hU h
    exact Relation.EqvGen.rel _ _ ⟨φ, h⟩
  case join' =>
    intro a b φ h _
    exact Relation.EqvGen.rel _ _ ⟨φ, runJoins_padL_of h⟩
  case bf =>
    intro x _ _
    rw [unshiftL_shiftL]
    exact Relation.EqvGen.refl _
  case tgt =>
    rw [runTgt_comp0, List.map_map]
    rfl
  case tgtFwd =>
    intro vb _
    exact unshiftL_shiftL _ _
  case marker =>
    intro e he _
    refine ⟨(e.1 + l, e.2), mem_markers_comp.mpr (Or.inr ⟨e, he, rfl⟩), rfl, ?_, rfl, rfl, rfl⟩
    simp only [unshiftL, Prod.mk.injEq, and_true]; omega
  case marker' =>
    intro e₀ he₀ _
    rcases mem_markers_comp.mp he₀ with h | ⟨e, he, rfl⟩
    · rw [hmU] at h; cases h
    · exact ⟨e, he, id, rfl, by simp only [unshiftL, Prod.mk.injEq, and_true]; omega⟩
  case occ =>
    intro q p x _ _ hx
    refine ⟨id, shiftL l x, ?_, Relation.EqvGen.refl _⟩
    obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff W c _ p x).mp hx
    exact (occLetter_iff W (.comp U c) _ p _).mpr ⟨hp, shiftB l B, occAt_padL_of hB, rfl⟩
  case block =>
    intro q _ _ B hB
    exact occAt_padL_of hB
  case backFwd =>
    intro q _ _ B _
    rw [unshiftB_shiftB]
    exact Relation.EqvGen.refl _
  case tgtBlock =>
    intro q hq hs B ks hB hks
    obtain ⟨hlB, hB'⟩ := occ' q hq hs B hB
    refine ⟨unshiftB l B, hB', fun p hp => ?_, Relation.EqvGen.refl _⟩
    obtain ⟨a, ha⟩ := hks p hp
    rw [runTgt_comp0, List.getElem?_map] at ha
    cases hv : (runTgt W c 0)[ks p]? with
    | none => rw [hv] at ha; cases ha
    | some vb =>
      rw [hv] at ha
      simp only [Option.map_some, Option.some.injEq, shiftLB, Prod.mk.injEq] at ha
      refine ⟨a, ?_⟩
      rw [blockLetter_unshiftB, ← ha.1, unshiftL_shiftL, ← ha.2]
  case step =>
    intro q hq hs B B' hB hB' hst
    obtain ⟨hlB, hB₀⟩ := occ' q hq hs B hB
    obtain ⟨hlB', hB₀'⟩ := occ' q hq hs B' hB'
    have hp0 := hpos q hq hs
    refine Relation.EqvGen.rel _ _ ⟨hB₀, hB₀', ?_⟩
    rcases hst with ⟨lb, s, t, hlv, e1, e2, e3, hj⟩ | ⟨T, Sr, hT, hk⟩
    · rcases (mem_leavesFrom_comp0 U c _).mp hlv with ⟨-, hlt⟩ | ⟨-, hlv'⟩
      · simp only at hlt; omega
      · refine Or.inl ⟨lb, s, t, hlv', by simp [unshiftB, e1], e2, e3, fun p hp => ?_⟩
        have h := hj p hp
        simp only [RunJoins] at h ⊢
        obtain ⟨j, hj', hx, hy, h5⟩ := h
        refine ⟨j, hj', ?_, ?_, h5⟩
        · rw [blockLetter_unshiftB, hx]; rfl
        · rw [blockLetter_unshiftB, hy]; rfl
    · rw [compPairs_comp0] at hT
      rcases List.mem_cons.mp hT with hT | hT
      · exfalso
        obtain ⟨k, hk1, -⟩ := hk 0 hp0
        rw [Prod.mk.injEq] at hT
        rw [hT.1, List.getElem?_map] at hk1
        cases hv : (runTgt W U 0)[k]? with
        | none => rw [hv] at hk1; cases hk1
        | some vb =>
          rw [hv] at hk1
          simp only [Option.map_some, Option.some.injEq] at hk1
          exact hU _ (hk1 ▸ runTgt_letter (ws := W) U 0 _ (List.mem_of_getElem? hv))
      rcases List.mem_append.mp hT with hT | hT
      · exfalso
        obtain ⟨k, hk1, -⟩ := hk 0 hp0
        have := (compPairs_bound W U 0 hT).1 _ (List.mem_of_getElem? hk1)
        simp only [blockLetter, Nat.zero_add] at this
        omega
      · rw [compPairs_offset W c] at hT
        obtain ⟨⟨T₀, Sr₀⟩, hT₀, he⟩ := List.mem_map.mp hT
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine Or.inr ⟨T₀, Sr₀, hT₀, fun p hp => ?_⟩
        obtain ⟨k, hk1, hk2⟩ := hk p hp
        rw [List.getElem?_map] at hk1 hk2
        refine ⟨k, ?_, ?_⟩
        · cases hv : T₀[k]? with
          | none => rw [hv] at hk1; cases hk1
          | some v =>
            rw [hv] at hk1
            simp only [Option.map_some, Option.some.injEq] at hk1
            rw [blockLetter_unshiftB, ← hk1, unshiftL_shiftL]
        · cases hv : Sr₀[k]? with
          | none => rw [hv] at hk2; cases hk2
          | some v =>
            rw [hv] at hk2
            simp only [Option.map_some, Option.some.injEq] at hk2
            rw [blockLetter_unshiftB, ← hk2, unshiftL_shiftL]

end Forms

end SymPlGH.Paper.Section14Record
