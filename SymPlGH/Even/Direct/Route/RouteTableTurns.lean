module

public import SymPlGH.Even.Direct.OwnerTurnEnds
public import SymPlGH.Even.Direct.EntryLinks
public import SymPlGH.Even.Direct.IslandConn

/-!
# The turn slots of the tables of the route lie on their output letters

Lemma 14.37: the read gate of a strip has its far and dual letters at the slots of the read cup of its far word; at a
leaf every letter is at the slot of its read cup, linked through the rail passage and its read cap; a transport has no
turn slot.

A compiled coupon without turn slots has its turn slots on its output letters vacuously (`tableTurnsAt_zero`). A table
whose origins are those of a read gate has every turn slot the origin of a far or a dual output letter
(`tableTurnsAt_readFold`); a leaf has every slot of the letter `j` linked by its steps to the slot of its read cup, the
origin of the output letter `j` (`tableTurnsAt_leaf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

section TableTurns

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (ws0 : WordProgram) (S : ℕ × ℕ → Prop)

/-- **A compiled coupon without turn slots has its turn slots on its output letters.** -/
theorem tableTurnsAt_zero {c : ℕ × ℕ × ℕ}
    (h0 : nTurns X ws letterCup (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) = 0) :
    TableTurnsAt NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps ws0 S c := by
  intro vb tb i hi
  omega

/-- The origin of a far letter of a read gate is its own turn slot. -/
theorem readFoldOrig_getD_far (m k : ℕ) {i : ℕ} (hi : i < m) : (readFoldOrig m k).getD i .occOut = .turn i := by
  unfold readFoldOrig
  rw [List.getD_append _ _ _ _ (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, hi]

/-- The origin of a dual letter of a read gate is the turn slot after the far ones. -/
theorem readFoldOrig_getD_dual (m k : ℕ) (j : ℕ) (hj : j < m) :
    (readFoldOrig m k).getD (m + k + j) .occOut = .turn (m + j) := by
  unfold readFoldOrig
  rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_map, List.length_range, List.length_replicate,
    show m + k + j - m - k = j by omega]
  simp [List.getD_eq_getElem?_getD, hj]

/-- **The turn slots of a read gate are the origins of its far and dual letters** (Lemma 14.37): a table node whose
origins are those of the read gate of `m` far letters beside an inner port of `k` letters, with `m + m` turn slots,
one letter per segment at its target, its far and dual letters of `S`. -/
theorem tableTurnsAt_readFold {c : ℕ × ℕ × ℕ} (hst : c.2.1 ≠ c.2.2) (m k : ℕ)
    (hce : couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2) = .table c.1 (ra c.2.1, false) (ra c.2.2, false))
    (hT : nTurns X ws letterCup (CExpr.table (S := R.signature) c.1 (ra c.2.1, false) (ra c.2.2, false)) = m + m)
    (horig : tabOrig c.1 (ra c.2.1, false) (ra c.2.2, false) = readFoldOrig m k)
    (hlen : (ws0.word c.2.2).length = m + (k + m))
    (hone : ∀ j < (ws0.word c.2.2).length, letPos ws ra segs (c.2.2, j) = j ∧ letLen ws ra segs (c.2.2, j) = 1)
    (hS : ∀ j < (ws0.word c.2.2).length, (j < m ∨ m + k ≤ j) → S (c.2.2, j)) :
    TableTurnsAt NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps ws0 S c := by
  intro vb tb i hi
  rw [hce, hT] at hi
  left
  have horg : ∀ j, endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon c.1 c.2.1 c.2.2) vb tb
      ((c.2.2, j), false) 0 = PosSrc.shiftTurn tb ((readFoldOrig m k).getD (letPos ws ra segs (c.2.2, j)) .occOut) := by
    intro j
    simp only [endOrig, hst.symm, ↓reduceIte, Nat.add_zero, hce]
    rw [outOrigins_table_getD, horig]
  by_cases him : i < m
  · have hj : i < (ws0.word c.2.2).length := by omega
    refine ⟨i, hj, hS i hj (Or.inl him), 0, by rw [(hone i hj).2]; omega, ?_⟩
    rw [horg, (hone i hj).1, readFoldOrig_getD_far m k him]
    exact .refl _
  · have hj : m + k + (i - m) < (ws0.word c.2.2).length := by omega
    refine ⟨m + k + (i - m), hj, hS _ hj (Or.inr (by omega)), 0, by rw [(hone _ hj).2]; omega, ?_⟩
    rw [horg, (hone _ hj).1, readFoldOrig_getD_dual m k (i - m) (by omega),
      show m + (i - m) = i by omega]
    exact .refl _

/-- **The turn slots of a leaf lie on the strands of its output letters** (Lemma 14.37): a table node whose origins and
links are those of a leaf of `m` letters, with `4 m` turn slots, one letter per segment at its target, all of `S`; every
slot of the letter `j` is linked through the slots of its read cup to the origin of the output letter `j`. -/
theorem tableTurnsAt_leaf {c : ℕ × ℕ × ℕ} (hst : c.2.1 ≠ c.2.2) (m : ℕ)
    (hce : couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2) = .table c.1 (ra c.2.1, false) (ra c.2.2, false))
    (hT : nTurns X ws letterCup (CExpr.table (S := R.signature) c.1 (ra c.2.1, false) (ra c.2.2, false)) = 4 * m)
    (horig : tabOrig c.1 (ra c.2.1, false) (ra c.2.2, false) = dlOrig m)
    (hsteps : tabSteps c.1 (ra c.2.1, false) (ra c.2.2, false) = dlSteps m)
    (hlen : (ws0.word c.2.2).length = m)
    (hone : ∀ j < (ws0.word c.2.2).length, letPos ws ra segs (c.2.2, j) = j ∧ letLen ws ra segs (c.2.2, j) = 1)
    (hS : ∀ j < (ws0.word c.2.2).length, S (c.2.2, j)) :
    TableTurnsAt NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps ws0 S c := by
  intro vb tb i hi
  rw [hce, hT] at hi
  left
  set j := i / 4 with hjdef
  have hjm : j < m := by omega
  have hj : j < (ws0.word c.2.2).length := by omega
  refine ⟨j, hj, hS j hj, 0, by rw [(hone j hj).2]; omega, ?_⟩
  have horg : endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon c.1 c.2.1 c.2.2) vb tb ((c.2.2, j), false) 0 =
      .turn (tb + 4 * j) := by
    simp only [endOrig, hst.symm, ↓reduceIte, Nat.add_zero, hce]
    rw [outOrigins_table_getD, horig, (hone j hj).1]
    simp [dlOrig, List.getD_eq_getElem?_getD, hjm, PosSrc.shiftTurn]
  rw [horg, hce]
  -- the links of the letter `j` inside the leaf
  have step : ∀ a b, a < 4 → b = a + 1 → b < 4 →
      ((PosSrc.turn (tb + (4 * j + a)), PosSrc.turn (tb + (4 * j + b))) ∈
        strandStepsF X ws letterCup carries tabOrig tabSteps []
          (CExpr.table (S := R.signature) c.1 (ra c.2.1, false) (ra c.2.2, false)) vb tb) := by
    intro a b ha hb hb4
    show _ ∈ (tabSteps c.1 (ra c.2.1, false) (ra c.2.2, false)).map fun p =>
      (PosSrc.shiftTurn tb p.1, PosSrc.shiftTurn tb p.2)
    rw [hsteps]
    refine List.mem_map.mpr ⟨(PosSrc.turn (4 * j + a), PosSrc.turn (4 * j + b)), ?_, rfl⟩
    simp only [dlSteps, List.mem_flatMap, List.mem_range]
    refine ⟨j, hjm, ?_⟩
    subst hb
    have ha3 : a < 3 := by omega
    interval_cases a <;> simp
  have link : ∀ a, a < 3 → Relation.EqvGen (fun p q => (p, q) ∈ strandStepsF X ws letterCup carries tabOrig tabSteps []
        (CExpr.table (S := R.signature) c.1 (ra c.2.1, false) (ra c.2.2, false)) vb tb ∧
        (p.IsTV ∨ p = .turn (tb + i) ∨ p = .turn (tb + 4 * j)) ∧
        (q.IsTV ∨ q = .turn (tb + i) ∨ q = .turn (tb + 4 * j)))
      (PosSrc.turn (tb + (4 * j + a))) (PosSrc.turn (tb + (4 * j + (a + 1)))) := fun a ha =>
    .rel _ _ ⟨step a (a + 1) (by omega) rfl (by omega), Or.inl trivial, Or.inl trivial⟩
  have key : ∀ r < 4, Relation.EqvGen (fun p q => (p, q) ∈ strandStepsF X ws letterCup carries tabOrig tabSteps []
        (CExpr.table (S := R.signature) c.1 (ra c.2.1, false) (ra c.2.2, false)) vb tb ∧
        (p.IsTV ∨ p = .turn (tb + i) ∨ p = .turn (tb + 4 * j)) ∧
        (q.IsTV ∨ q = .turn (tb + i) ∨ q = .turn (tb + 4 * j)))
      (PosSrc.turn (tb + (4 * j + r))) (PosSrc.turn (tb + 4 * j)) := by
    intro r hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with h | h | h | h <;> subst h
    · rw [Nat.add_zero]
      exact .refl _
    · exact .symm _ _ (by simpa using link 0 (by omega))
    · exact .symm _ _ (.trans _ _ _ (by simpa using link 0 (by omega)) (link 1 (by omega)))
    · exact .symm _ _ (.trans _ _ _ (by simpa using link 0 (by omega))
        (.trans _ _ _ (link 1 (by omega)) (link 2 (by omega))))
  have h := key (i % 4) (Nat.mod_lt _ (by omega))
  rwa [show tb + (4 * j + i % 4) = tb + i by omega] at h

end TableTurns

end SymPlGH.Record.Direct
