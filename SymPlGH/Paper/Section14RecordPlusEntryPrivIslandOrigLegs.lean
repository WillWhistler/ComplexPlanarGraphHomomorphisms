module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigKitTree

/-!
# The outputs of a tree that are outputs of occurrences (Section 14.10; proof of Lemma 14.23)

An output letter of the tree of a detached tree in `D⁺` whose origin is the output of an occurrence is written by an
identity leg of a listed readout (`LegOut`): the letter of the target of the tree there is the letter of that leg. The
relation passes through the equality tensors of a forest (`legOut_dup`, `legOut_pubForest`) and the crossing nodes
(`legOut_strip`), and holds at the readout leaves (`legOut_leaf`); so it holds at the tree of every covered detached
tree at the kit (`kit_legOut_tree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Legs

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc) (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- **The outputs of occurrences of a tree are written by identity legs**: when the links of its tables have their
shape, no output letter has an input letter as origin, and an output letter whose origin is the output of an
occurrence is the letter of an identity leaf of the tree. -/
def LegOut (F : CExpr R₀.signature) : Prop :=
  TablesShape X ws letterCup tabOrig tabSteps F → ∀ (o vb tb k : ℕ), k < (outLettersC X ws F).length →
    (∀ j, (outOrigins X ws letterCup tabOrig F vb tb).getD k .occOut ≠ .inp j) ∧
    ((outOrigins X ws letterCup tabOrig F vb tb).getD k .occOut = .occOut →
      ∃ (ol : ℕ) (q : ℕ × Bool), (ol, CExpr.identity q) ∈ leavesFrom F o ∧ (runTgt ws F o)[k]? = some ((ol, 0), false))

variable {X ws letterCup tabOrig tabSteps}

theorem getD_append_lt_P (A B : List PosSrc) {k : ℕ} (hk : k < A.length) : (A ++ B).getD k .occOut = A.getD k .occOut := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem getD_append_ge_P (A B : List PosSrc) {k : ℕ} (hk : A.length ≤ k) :
    (A ++ B).getD k .occOut = B.getD (k - A.length) .occOut := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hk]

theorem getD_map_P (F : PosSrc → PosSrc) (hF : F .occOut = .occOut) (l : List PosSrc) (k : ℕ) :
    (l.map F).getD k .occOut = F (l.getD k .occOut) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp [hF]

@[simp] theorem getD_map_through_P (A l : List PosSrc) (k : ℕ) :
    (l.map (PosSrc.through A)).getD k .occOut = PosSrc.through A (l.getD k .occOut) := getD_map_P _ rfl l k

@[simp] theorem getD_map_shiftInp_P (n : ℕ) (l : List PosSrc) (k : ℕ) :
    (l.map (PosSrc.shiftInp n)).getD k .occOut = PosSrc.shiftInp n (l.getD k .occOut) := getD_map_P _ rfl l k

theorem getD_inp_range_P (n k : ℕ) (hk : k < n) : ((List.range n).map PosSrc.inp).getD k .occOut = .inp k := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem through_ni_P (A : List PosSrc) {x : PosSrc} (h : ∀ j, x ≠ .inp j) : PosSrc.through A x = x := by
  cases x with
  | inp j => exact absurd rfl (h j)
  | _ => rfl

theorem shiftInp_ni_P (n : ℕ) {x : PosSrc} (h : ∀ j, x ≠ .inp j) : PosSrc.shiftInp n x = x := by
  cases x with
  | inp j => exact absurd rfl (h j)
  | _ => rfl

/-- **A node `dupC` before two trees side by side**, with only outputs of occurrences, keeps the relation. -/
theorem legOut_dup (dupC : CExpr R₀.signature)
    (hdupO : ∀ (vb tb : ℕ), ∀ x ∈ outOrigins X ws letterCup tabOrig dupC vb tb, x = .occOut)
    {A B : CExpr R₀.signature} (hA : LegOut X ws letterCup tabOrig tabSteps A)
    (hB : LegOut X ws letterCup tabOrig tabSteps B) :
    LegOut X ws letterCup tabOrig tabSteps (.comp dupC (.tensor A B)) := by
  intro hTS o vb tb k hk
  have hthr : ∀ j, PosSrc.through (outOrigins X ws letterCup tabOrig dupC vb tb) (.inp j) = .occOut := by
    intro j
    simp only [PosSrc.through, List.getD_eq_getElem?_getD]
    cases h : (outOrigins X ws letterCup tabOrig dupC vb tb)[j]? with
    | none => rfl
    | some x => exact hdupO vb tb x (List.mem_of_getElem? h)
  have lA := length_outOrigins_shape X ws letterCup tabOrig tabSteps A (vb + nVars dupC)
    (tb + nTurns X ws letterCup dupC) hTS.2.1
  have lrA := length_runTgt_out X ws A (o + leafCount dupC)
  simp only [outLettersC, List.length_append] at hk
  simp only [outOrigins, runTgt, leavesFrom]
  rw [getD_map_P _ rfl]
  by_cases hkA : k < (outLettersC X ws A).length
  · rw [getD_append_lt_P _ _ (by rw [lA]; exact hkA)]
    obtain ⟨h1, h2⟩ := hA hTS.2.1 (o + leafCount dupC) _ _ k hkA
    rw [through_ni_P _ h1]
    refine ⟨h1, fun h => ?_⟩
    obtain ⟨ol, q, hm, hr⟩ := h2 h
    refine ⟨ol, q, List.mem_append_right _ (List.mem_append_left _ hm), ?_⟩
    rw [List.getElem?_append_left (by rw [lrA]; exact hkA)]
    exact hr
  · rw [getD_append_ge_P _ _ (by rw [lA]; omega), getD_map_P _ rfl, lA]
    obtain ⟨h1, h2⟩ := hB hTS.2.2 (o + leafCount dupC + leafCount A) _ _ (k - (outLettersC X ws A).length) (by omega)
    rw [shiftInp_ni_P _ h1, through_ni_P _ h1]
    refine ⟨h1, fun h => ?_⟩
    obtain ⟨ol, q, hm, hr⟩ := h2 h
    refine ⟨ol, q, List.mem_append_right _ (List.mem_append_right _ hm), ?_⟩
    rw [List.getElem?_append_right (by rw [lrA]; omega), lrA]
    exact hr

/-- **Forests keep the relation.** -/
theorem legOut_pubForest (dupC : CExpr R₀.signature)
    (hdupO : ∀ (vb tb : ℕ), ∀ x ∈ outOrigins X ws letterCup tabOrig dupC vb tb, x = .occOut) :
    ∀ (F : CExpr R₀.signature) (Ls : List (CExpr R₀.signature)), LegOut X ws letterCup tabOrig tabSteps F →
      (∀ G ∈ Ls, LegOut X ws letterCup tabOrig tabSteps G) →
      LegOut X ws letterCup tabOrig tabSteps (pubForest dupC F Ls)
  | F, [], hF, _ => hF
  | F, G :: rest, hF, hL => legOut_dup dupC hdupO
      (legOut_pubForest dupC hdupO G rest (hL G List.mem_cons_self) fun G' h => hL G' (List.mem_cons_of_mem _ h)) hF

/-- **The crossing node keeps the relation**: the letters of `Y` and `Yᵛ` have turn slots as origins, the letters of
the tree keep theirs. -/
theorem legOut_strip {cj : CExpr R₀.signature} (CR : CExpr R₀.signature) (cA Y Yd : ℕ × Bool)
    (hYd : (portWordAt ws Yd).length = (portWordAt ws Y).length)
    (hCRo : ∀ (vb tb : ℕ), ∀ k < (portWordAt ws Y).length, ∃ i,
      (outOrigins X ws letterCup tabOrig CR vb tb).getD k .occOut = .turn i)
    (hCRl : (outLettersC X ws CR).length = (portWordAt ws Y).length + inLen ws cj)
    (hCRi : inLen ws CR = (portWordAt ws cA).length + (portWordAt ws Y).length)
    (h : LegOut X ws letterCup tabOrig tabSteps cj) :
    LegOut X ws letterCup tabOrig tabSteps
      (.comp (.tensor (.identity cA) (.cup Y)) (.comp (.tensor CR (.identity Yd))
        (.tensor (.identity Y) (.tensor cj (.identity Yd))))) := by
  intro hTS o vb tb k hk
  have lCR := fun vb' tb' => length_outOrigins_shape X ws letterCup tabOrig tabSteps CR vb' tb' hTS.2.1.1
  have lcj := fun vb' tb' => length_outOrigins_shape X ws letterCup tabOrig tabSteps cj vb' tb' hTS.2.2.2.1
  have lrcj := fun o' => length_runTgt_out X ws cj o'
  simp only [outLettersC, List.length_append, List.length_map] at hk
  simp only [outOrigins, runTgt, leavesFrom, getD_map_through_P]
  by_cases hkY : k < (portWordAt ws Y).length
  · rw [getD_append_lt_P _ _ (by simpa using hkY)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hkY, Option.map_some,
      Option.getD_some, PosSrc.through]
    rw [← List.getD_eq_getElem?_getD, getD_append_lt_P _ _ (by rw [lCR, hCRl]; omega)]
    obtain ⟨i, hi⟩ := hCRo _ _ k hkY
    rw [hi]
    refine ⟨fun j h => ?_, fun h => ?_⟩ <;> simp [PosSrc.through] at h
  rw [getD_append_ge_P _ _ (by simp; omega), getD_map_P _ rfl]
  simp only [List.length_map, List.length_range]
  by_cases hkC : k < (portWordAt ws Y).length + (outLettersC X ws cj).length
  · rw [getD_append_lt_P _ _ (by rw [lcj]; omega)]
    obtain ⟨h1, h2⟩ := h hTS.2.2.2.1 (o + leafCount (CExpr.tensor (S := R₀.signature) (.identity cA) (.cup Y)) +
      leafCount (CExpr.tensor CR (.identity Yd)) + leafCount (CExpr.identity (S := R₀.signature) Y)) _ _
      (k - (portWordAt ws Y).length) (by omega)
    rw [shiftInp_ni_P _ h1, through_ni_P _ h1, through_ni_P _ h1]
    refine ⟨h1, fun hh => ?_⟩
    obtain ⟨ol, q, hm, hr⟩ := h2 hh
    refine ⟨ol, q, ?_, ?_⟩
    · simp only [List.mem_append]
      exact Or.inr (Or.inr (Or.inr (Or.inl hm)))
    · rw [List.getElem?_append_right (by simp [lettersAt]; omega), List.getElem?_append_left (by
        simp only [lettersAt, List.length_map, List.length_range]; rw [lrcj]; omega)]
      simpa [lettersAt] using hr
  · have hj : k - (portWordAt ws Y).length - (outLettersC X ws cj).length < (portWordAt ws Yd).length := by omega
    rw [getD_append_ge_P _ _ (by rw [lcj]; omega), lcj, getD_map_shiftInp_P, getD_inp_range_P _ _ hj]
    simp only [PosSrc.shiftInp, PosSrc.through]
    rw [getD_append_ge_P _ _ (by rw [lCR, hCRl]; simp [inLen]; omega), getD_map_shiftInp_P, lCR, hCRl,
      getD_inp_range_P _ _ (by simp [inLen]; omega)]
    simp only [PosSrc.shiftInp]
    rw [getD_append_ge_P _ _ (by simp [hCRi, inLen]; omega), getD_map_shiftInp_P,
      List.length_map, List.length_range, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by simp [hCRi, inLen]; omega)]
    refine ⟨fun j h => ?_, fun h => ?_⟩ <;> simp [PosSrc.shiftInp] at h

/-- **The origins and the letters of a chain of legs**: a letter on a read leg has a variable as origin; a letter on an
identity leg has an input letter as origin and is the letter of that identity leaf. -/
theorem legChain_legOut (lg : ℕ → Letter → CExpr R₀.signature) (pE : ℕ × Bool) :
    ∀ (w : Word), (∀ o a', a' ∈ w → legPiece (lg o a') = true) →
      (∀ o a', a' ∈ w → (outLettersC X ws (lg o a')).length = 1) →
      ∀ (o vb tb o' k : ℕ), k < w.length →
      ((chainFlags (legChain lg (.identity pE) o w)).getD k false = true → ∃ i,
        (outOrigins X ws letterCup tabOrig (legChain lg (.identity pE) o w) vb tb).getD k .occOut = .var i) ∧
      ((chainFlags (legChain lg (.identity pE) o w)).getD k false = false →
        (∃ j, (outOrigins X ws letterCup tabOrig (legChain lg (.identity pE) o w) vb tb).getD k .occOut = .inp j) ∧
        ∃ q, (o' + k, CExpr.identity q) ∈ leavesFrom (legChain lg (.identity pE) o w) o' ∧
          (runTgt ws (legChain lg (.identity pE) o w) o')[k]? = some ((o' + k, 0), false))
  | [], _, _, _, _, _, _, _, hk => absurd hk (by simp)
  | a :: rest, hpiece, hlgL, o, vb, tb, o', k, hk => by
      have hl := hlgL o a List.mem_cons_self
      have hp := hpiece o a List.mem_cons_self
      have hlo : (outOrigins X ws letterCup tabOrig (lg o a) vb tb).length = 1 := by
        revert hl hp
        cases lg o a <;> simp [legPiece, outOrigins, outLettersC]
      have hlc : leafCount (lg o a) = 1 := by revert hp; cases lg o a <;> simp [legPiece, leafCount]
      have hrt : (runTgt ws (lg o a) o').length = 1 := by rw [length_runTgt_out X ws]; exact hl
      cases k with
      | zero =>
          simp only [legChain, outOrigins, chainFlags, List.getD_cons_zero, runTgt, leavesFrom, Nat.add_zero]
          rw [getD_append_lt_P _ _ (by rw [hlo]; omega), List.getElem?_append_left (by rw [hrt]; omega)]
          revert hl hp hlo hrt
          cases hc : lg o a with
          | read b =>
              intro _ _ _ _
              exact ⟨fun _ => ⟨vb, by simp [outOrigins]⟩, fun h => by simp [isReadLeg] at h⟩
          | select ls =>
              intro hl _ _ _
              simp only [outLettersC] at hl
              exact ⟨fun _ => ⟨vb + 0, by simp [outOrigins, List.getD_eq_getElem?_getD, hl]⟩,
                fun h => by simp [isReadLeg] at h⟩
          | identity q =>
              intro hl _ _ _
              simp only [outLettersC, List.length_map] at hl
              refine ⟨fun h => by simp [isReadLeg] at h, fun _ => ⟨⟨0, by simp [outOrigins, List.getD_eq_getElem?_getD,
                hl]⟩, q, by simp [leavesFrom], by simp [runTgt, lettersAt, hl]⟩⟩
          | _ => intro _ hp; simp [legPiece] at hp
      | succ k =>
          have ih := legChain_legOut lg pE rest (fun o a' h => hpiece o a' (List.mem_cons_of_mem _ h))
            (fun o a' h => hlgL o a' (List.mem_cons_of_mem _ h)) (o + 1) (vb + nVars (lg o a))
            (tb + nTurns X ws letterCup (lg o a)) (o' + 1) k (by simp at hk; omega)
          simp only [legChain, outOrigins, chainFlags, List.getD_cons_succ, runTgt, leavesFrom]
          rw [getD_append_ge_P _ _ (by rw [hlo]; omega), getD_map_shiftInp_P, hlo, show k + 1 - 1 = k by omega,
            List.getElem?_append_right (by rw [hrt]; omega), hrt, show k + 1 - 1 = k by omega, hlc]
          obtain ⟨ih1, ih2⟩ := ih
          refine ⟨fun h => ?_, fun h => ?_⟩
          · obtain ⟨i, hi⟩ := ih1 h
            exact ⟨i, by rw [hi]; rfl⟩
          · obtain ⟨⟨j, hj⟩, q, hm, hr⟩ := ih2 h
            refine ⟨⟨j + inLen ws (lg o a), by rw [hj]; rfl⟩, q, ?_, ?_⟩
            · rw [show o' + (k + 1) = o' + 1 + k by omega]; exact List.mem_append_right _ hm
            · rw [show o' + (k + 1) = o' + 1 + k by omega]; exact hr

/-- **A listed readout with no absorbed crossing keeps the relation**: a letter on an identity leg is an output of the
readout, the letter of that leg. -/
theorem legOut_leaf (lg : ℕ → Letter → CExpr R₀.signature) (Zw : Word) (kr : Fin R₀.signature.coupons)
    (pA pE : ℕ × Bool) (hpiece : ∀ o a', a' ∈ Zw → legPiece (lg o a') = true)
    (hlgL : ∀ o a', a' ∈ Zw → (outLettersC X ws (lg o a')).length = 1)
    (hoLC : (outLettersC X ws (legChain lg (.identity pE) 1 Zw)).length = Zw.length) :
    LegOut X ws letterCup tabOrig tabSteps (readoutLeafC pA pE kr lg Zw) := by
  intro _ o vb tb k hk
  have hkZ : k < Zw.length := by simp only [readoutLeafC, outLettersC] at hk; omega
  have hocc : ∀ j, PosSrc.through (List.replicate (R₀.signature.output kr).length .occOut) (.inp j) = .occOut := by
    intro j
    simp only [PosSrc.through, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  obtain ⟨h1, h2⟩ := legChain_legOut (X := X) (letterCup := letterCup) (tabOrig := tabOrig) lg pE Zw hpiece hlgL 1
    (vb + nVars (CExpr.tensor (S := R₀.signature) (.identity pA) (.identity pE)) + nVars (CExpr.occ (S := R₀.signature) kr))
    (tb + nTurns X ws letterCup (.tensor (.identity pA) (.identity pE)) + nTurns X ws letterCup (.occ kr))
    (o + leafCount (CExpr.tensor (S := R₀.signature) (.identity pA) (.identity pE)) +
      leafCount (CExpr.occ (S := R₀.signature) kr)) k hkZ
  simp only [readoutLeafC, outOrigins, runTgt, leavesFrom, getD_map_through_P]
  cases hf : (chainFlags (legChain lg (.identity pE) 1 Zw)).getD k false with
  | true =>
      obtain ⟨i, hi⟩ := h1 hf
      rw [hi]
      refine ⟨fun j h => ?_, fun h => ?_⟩ <;> simp [PosSrc.through] at h
  | false =>
      obtain ⟨⟨j, hj⟩, q, hm, hr⟩ := h2 hf
      rw [hj, hocc]
      refine ⟨fun j' h => ?_, fun _ => ?_⟩
      · simp [PosSrc.through] at h
      · exact ⟨_, q, by simp only [List.mem_append]; exact Or.inr (Or.inr hm), hr⟩

end Legs

end SymPlGH.Paper.Section14Record
