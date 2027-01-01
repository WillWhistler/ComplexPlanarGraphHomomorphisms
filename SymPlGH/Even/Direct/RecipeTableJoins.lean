module

public import SymPlGH.Even.Direct.RecipeEndLinks
public import SymPlGH.Even.Direct.EntryLinks
public import SymPlGH.Even.Direct.Table.TableFlowTransport

/-!
# The tables of the route realize their joins

Lemmas 14.7 and 14.34 (the transports; a strand is a path of one letter
through the continuations, its position unchanged through them), Lemma 14.37 (the transports carry no positions),
Lemma 14.37 (the leaves and the strips of the island cores).

A table continues some of its output letters: an input letter, or across a bend another output letter. In the
compiled table the two ends of such a join have origins joined through turn slots and text variables (`TableJoinAt`).

* A leaf of the left rail takes every letter of its word through the slots of its read cup, the rail passage and its
  read cap to the letter after the rail at its input (`dlOrig`, `dlSteps`), so it realizes its joins
  (`tableJoinAt_leaf`).
* A strip of an island core bends every far letter through the slots of its read cup onto its dual (`readFoldOrig`,
  `readFoldSteps`; `tableJoinAt_strip`).
* A transport continues every travelling letter into the same letter one place later; once its compiled coupon gives
  the continued output the continued input as origin (`transport_out`), the two ends of every join have one origin
  (`tableJoinAt_transport`), and the continued outputs keep their origins in every context
  (`couponOutOK_transport`).
* A transport table satisfies its links with the new current at its turn slot and every travelling letter at the input
  it continues as origins (`tableAgree_transport`): the travelling letters keep their positions
  (`flowC_transport`), and the new current is read at a slot of its letter (`slot_lt_of_compat_transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Paths

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)

/-- A path through turn slots and text variables read backwards. -/
theorem EndPath.symm {c : CExpr R.signature} {vb tb : ℕ} {a b : PosSrc}
    (h : EndPath ws X letterCup carries tabOrig tabSteps free c vb tb a b) :
    EndPath ws X letterCup carries tabOrig tabSteps free c vb tb b a := by
  have key : ∀ x y, Relation.EqvGen (fun p q => (p, q) ∈ strandStepsF X ws letterCup carries tabOrig tabSteps free c
      vb tb ∧ (p.IsTV ∨ p = a ∨ p = b) ∧ (q.IsTV ∨ q = a ∨ q = b)) x y →
      Relation.EqvGen (fun p q => (p, q) ∈ strandStepsF X ws letterCup carries tabOrig tabSteps free c
        vb tb ∧ (p.IsTV ∨ p = b ∨ p = a) ∧ (q.IsTV ∨ q = b ∨ q = a)) x y := by
    intro x y hxy
    induction hxy with
    | rel p q hpq =>
        obtain ⟨h1, h2, h3⟩ := hpq
        exact .rel _ _ ⟨h1, by rcases h2 with h2 | h2 | h2 <;> simp [h2], by rcases h3 with h3 | h3 | h3 <;> simp [h3]⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  exact Relation.EqvGen.symm _ _ (key a b h)

end Paths

section Leaves

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)
  (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A leaf of the left rail realizes its joins** (Lemma 14.37): the leaf from `Aᵛ Z A` to `Z` continues the letter
`j + 1` of its source into the letter `j` of its target; compiled as a table whose output letter `p` has the slot of
its read cup as origin and whose links take it through the slots of its passage to the input letter `p + 1`, its source
segments those of its target between two rail segments of one letter. -/
theorem tableJoinAt_leaf {l s t : ℕ} (hst : s ≠ t) {sa sb : ℕ × Bool × Bool × ℕ}
    (hce : couponExpr NT ws l (ra s) (ra t) = .table l (ra s, false) (ra t, false))
    (horig : tabOrig l (ra s, false) (ra t, false) = dlOrig (ws.word (ra t)).length)
    (hsteps : tabSteps l (ra s, false) (ra t, false) = dlSteps (ws.word (ra t)).length)
    (hsrc : ∀ j < (ws0.word t).length, tsrc l (ws0.word s).length (ws0.word t).length j = some (j + 1))
    (hn : (ws0.word s).length = (ws0.word t).length + 2)
    (hsegs : segs (ra s) = sa :: (segs (ra t) ++ [sb])) (hsa : segWidth ws sa = 1)
    (hlenT : (segs (ra t)).length = (ws0.word t).length)
    (hNt : ((segs (ra t)).map (segWidth ws)).sum = (ws.word (ra t)).length) (S : ℕ × ℕ → Prop) :
    TableJoinAt NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 listOne tsrc S (l, s, t) := by
  intro vb tb ⟨x, b⟩ ⟨y, b'⟩ h _
  obtain ⟨φ, hJ, he'⟩ := Expr.joinPartner_joins ws0 listOne tsrc _ h
  simp only at hJ he'
  have hflip : (b == b') = φ := by rw [he']; cases b <;> cases φ <;> rfl
  -- the letter `j` of the target and the letter `j + 1` of the source
  have core : ∀ j < (ws0.word t).length,
      letLen ws ra segs (s, j + 1) = letLen ws ra segs (t, j) ∧
        letPos ws ra segs (s, j + 1) = letPos ws ra segs (t, j) + 1 := by
    intro j hj
    have hjt : j < (segs (ra t)).length := by rw [hlenT]; exact hj
    refine ⟨?_, ?_⟩
    · simp only [letLen, hsegs, List.getD_cons_succ, List.getD_append _ _ _ _ hjt]
    · simp only [letPos, hsegs, List.take_succ_cons, List.map_cons, List.sum_cons, hsa,
        List.take_append_of_le_length hjt.le]
      omega
  have path : ∀ j < (ws0.word t).length, ∀ (c c' : Bool), ∀ k < letLen ws ra segs (t, j),
      EndPath ws X letterCup carries tabOrig tabSteps free (couponExpr NT ws l (ra s) (ra t)) vb tb
        (endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon l s t) vb tb ((t, j), c) k)
        (endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon l s t) vb tb ((s, j + 1), c') k) := by
    intro j hj c c' k hk
    have hle := letPos_add_letLen_le ws ra segs (t, j) (by simp only; rw [hlenT]; exact hj)
    simp only at hle
    obtain ⟨-, hpos⟩ := core j hj
    set p := letPos ws ra segs (t, j) + k with hp
    have hpN : p < (ws.word (ra t)).length := by omega
    have ho : endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon l s t) vb tb ((t, j), c) k =
        .turn (tb + 4 * p) := by
      have hts : t ≠ s := fun h => hst h.symm
      simp only [endOrig, hts, ↓reduceIte, hce, outOrigins, horig, dlOrig]
      rw [getD_map_occOut _ rfl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hpN]
      rfl
    have hi : endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon l s t) vb tb ((s, j + 1), c') k =
        .inp (p + 1) := by
      simp only [endOrig, ↓reduceIte, hpos]
      congr 1
      omega
    rw [ho, hi, hce]
    have mem : ∀ q ∈ [(PosSrc.turn (4 * p), PosSrc.turn (4 * p + 1)),
        (PosSrc.turn (4 * p + 1), PosSrc.turn (4 * p + 2)),
        (PosSrc.turn (4 * p + 2), PosSrc.turn (4 * p + 3)), (PosSrc.turn (4 * p + 3), PosSrc.inp (p + 1))],
        (PosSrc.shiftTurn tb q.1, PosSrc.shiftTurn tb q.2) ∈
          strandStepsF X ws letterCup carries tabOrig tabSteps free (.table l (ra s, false) (ra t, false)) vb tb := by
      intro q hq
      simp only [strandStepsF, hsteps, dlSteps, List.mem_map, List.mem_flatMap, List.mem_range]
      exact ⟨q, ⟨p, hpN, hq⟩, rfl⟩
    have l1 := mem (PosSrc.turn (4 * p), PosSrc.turn (4 * p + 1)) (by simp)
    have l2 := mem (PosSrc.turn (4 * p + 1), PosSrc.turn (4 * p + 2)) (by simp)
    have l3 := mem (PosSrc.turn (4 * p + 2), PosSrc.turn (4 * p + 3)) (by simp)
    have l4 := mem (PosSrc.turn (4 * p + 3), PosSrc.inp (p + 1)) (by simp)
    simp only [PosSrc.shiftTurn] at l1 l2 l3 l4
    exact .trans _ _ _ (.rel _ _ ⟨l1, by simp, by simp [PosSrc.IsTV]⟩) (.trans _ _ _
      (.rel _ _ ⟨l2, by simp [PosSrc.IsTV], by simp [PosSrc.IsTV]⟩) (.trans _ _ _
        (.rel _ _ ⟨l3, by simp [PosSrc.IsTV], by simp [PosSrc.IsTV]⟩)
        (.rel _ _ ⟨l4, by simp [PosSrc.IsTV], by simp⟩)))
  rcases hJ with hJ | hJ
  · obtain ⟨-, j, i, hj, -, hsrc', hx, hcase⟩ := hJ
    rw [hsrc j hj, Option.some.injEq] at hsrc'
    subst hsrc' hx
    have hin : j + 1 < (ws0.word s).length := by omega
    simp only [hin, ↓reduceIte] at hcase
    obtain ⟨rfl, rfl⟩ := hcase
    refine ⟨(core j hj).1, fun k hk => ?_⟩
    rw [hflip, flipOff_false]
    exact path j hj b b' k hk
  · obtain ⟨-, j, i, hj, -, hsrc', hx, hcase⟩ := hJ
    rw [hsrc j hj, Option.some.injEq] at hsrc'
    subst hsrc' hx
    have hin : j + 1 < (ws0.word s).length := by omega
    simp only [hin, ↓reduceIte] at hcase
    obtain ⟨rfl, rfl⟩ := hcase
    refine ⟨(core j hj).1.symm, fun k hk => ?_⟩
    rw [hflip, flipOff_false]
    rw [(core j hj).1] at hk
    exact EndPath.symm X ws letterCup carries tabOrig tabSteps free (path j hj b' b k hk)

end Leaves

section Strips

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)
  (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- The run of a far letter of a strip: the run of its segment. -/
theorem strip_far {t : ℕ} {segsY legS : List (ℕ × Bool × Bool × ℕ)}
    (hsegs : segs (ra t) = segsY ++ (legS ++ dualSegs segsY)) {j : ℕ} (hj : j < segsY.length) :
    letLen ws ra segs (t, j) = segWidth ws (segsY.getD j (0, false, false, 0)) ∧
      letPos ws ra segs (t, j) = ((segsY.take j).map (segWidth ws)).sum := by
  refine ⟨?_, ?_⟩
  · simp only [letLen, hsegs, List.getD_append _ _ _ _ hj]
  · simp only [letPos, hsegs, List.take_append_of_le_length hj.le]

/-- The run of the dual of a far letter of a strip: the run of its segment, after the far word, the leg and the duals of
the far letters after it. -/
theorem strip_dual {t : ℕ} {segsY legS : List (ℕ × Bool × Bool × ℕ)}
    (hsegs : segs (ra t) = segsY ++ (legS ++ dualSegs segsY)) (hleg : legS.length = 3) {j : ℕ}
    (hj : j < segsY.length) :
    letLen ws ra segs (t, 2 * segsY.length + 2 - j) = segWidth ws (segsY.getD j (0, false, false, 0)) ∧
      letPos ws ra segs (t, 2 * segsY.length + 2 - j) + ((segsY.take (j + 1)).map (segWidth ws)).sum =
        (segsY.map (segWidth ws)).sum + (legS.map (segWidth ws)).sum + (segsY.map (segWidth ws)).sum := by
  have hq : 2 * segsY.length + 2 - j = segsY.length + legS.length + (segsY.length - 1 - j) := by omega
  have hw : (dualSegs segsY).map (segWidth ws) = (segsY.map (segWidth ws)).reverse := by
    simp only [dualSegs, List.map_reverse, List.map_map]
    rfl
  refine ⟨?_, ?_⟩
  · have e1 : letLen ws ra segs (t, 2 * segsY.length + 2 - j) =
        ((dualSegs segsY).map (segWidth ws)).getD (segsY.length - 1 - j) (segWidth ws (0, false, false, 0)) := by
      simp only [letLen, hsegs, hq]
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
        show segsY.length + legS.length + (segsY.length - 1 - j) - segsY.length - legS.length =
          segsY.length - 1 - j by omega, List.getD_map]
    rw [e1, hw, List.getD_eq_getElem?_getD, List.getElem?_reverse (by simp; omega), List.length_map,
      show segsY.length - 1 - (segsY.length - 1 - j) = j by omega, List.getElem?_map,
      List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj]
    rfl
  · have e2 : letPos ws ra segs (t, 2 * segsY.length + 2 - j) = (segsY.map (segWidth ws)).sum +
        (legS.map (segWidth ws)).sum + ((segsY.map (segWidth ws)).drop (j + 1)).sum := by
      simp only [letPos]
      rw [hsegs, hq, List.take_append, List.take_of_length_le (by omega), List.take_append,
        List.take_of_length_le (show legS.length ≤ segsY.length + legS.length + (segsY.length - 1 - j) -
          segsY.length by omega)]
      simp only [List.map_append, List.sum_append]
      rw [show segsY.length + legS.length + (segsY.length - 1 - j) - segsY.length - legS.length =
          segsY.length - 1 - j by omega, List.map_take, hw, List.take_reverse, List.sum_reverse, List.length_map,
        show segsY.length - (segsY.length - 1 - j) = j + 1 by omega, Nat.add_assoc]
    have h1 := List.sum_take_add_sum_drop (segsY.map (segWidth ws)) (j + 1)
    rw [e2, ← List.map_take] at *
    omega

/-- **A strip of an island core realizes its joins** (Lemma 14.37): the strip from its leg to `Y L Yᵛ` bends every far
letter onto its dual; compiled as a table whose far and dual letters have their slots as origins and whose links are
the bends of the far letters onto their duals, its target segments the far segments, three leg segments and the duals
of the far segments, it realizes the joins of the letters off its leg. -/
theorem tableJoinAt_strip {l s t : ℕ} (hst : s ≠ t) {segsY legS : List (ℕ × Bool × Bool × ℕ)}
    (hce : couponExpr NT ws l (ra s) (ra t) = .table l (ra s, false) (ra t, false))
    (horig : tabOrig l (ra s, false) (ra t, false) =
      readFoldOrig (segsY.map (segWidth ws)).sum (legS.map (segWidth ws)).sum)
    (hsteps : tabSteps l (ra s, false) (ra t, false) = readFoldSteps (segsY.map (segWidth ws)).sum)
    (hsrc : ∀ j, tsrc l (ws0.word s).length (ws0.word t).length j =
      slLetterSrc (ws0.word s).length (ws0.word t).length j)
    (hn : (ws0.word s).length = 3) (hm : (ws0.word t).length = 2 * segsY.length + 3)
    (hsegs : segs (ra t) = segsY ++ (legS ++ dualSegs segsY)) (hleg : legS.length = 3)
    (S : ℕ × ℕ → Prop) (hS : ∀ y, S y → y.1 = t ∧ (y.2 < segsY.length ∨ segsY.length + 3 ≤ y.2)) :
    TableJoinAt NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 listOne tsrc S (l, s, t) := by
  intro vb tb ⟨x, b⟩ ⟨y, b'⟩ h hSx
  obtain ⟨φ, hJ, he'⟩ := Expr.joinPartner_joins ws0 listOne tsrc _ h
  simp only at hJ he' hSx
  have hflip : (b == b') = φ := by rw [he']; cases b <;> cases φ <;> rfl
  have hts : t ≠ s := fun h => hst h.symm
  have hfar : ∀ j < segsY.length, letPos ws ra segs (t, j) = ((segsY.map (segWidth ws)).take j).sum := by
    intro j hj
    rw [(strip_far ws ra segs hsegs hj).2, List.map_take]
  have hdual : ∀ j < segsY.length, letPos ws ra segs (t, 2 * segsY.length + 2 - j) +
      ((segsY.map (segWidth ws)).take (j + 1)).sum =
        (segsY.map (segWidth ws)).sum + (legS.map (segWidth ws)).sum + (segsY.map (segWidth ws)).sum := by
    intro j hj
    rw [← (strip_dual ws ra segs hsegs hleg hj).2, List.map_take]
  have hsum := fun j => List.sum_take_add_sum_drop (segsY.map (segWidth ws)) j
  have hsucc : ∀ j < segsY.length, ((segsY.map (segWidth ws)).take (j + 1)).sum =
      ((segsY.map (segWidth ws)).take j).sum + segWidth ws (segsY.getD j (0, false, false, 0)) := fun j hj => by
    rw [List.sum_take_succ _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj, List.getElem_map]
  set k := segsY.length with hk
  set M := (segsY.map (segWidth ws)).sum with hM
  set I := (legS.map (segWidth ws)).sum with hI
  -- the bend of the far letter `j` onto its dual
  have pair : ∀ j < k, ∀ (c c' : Bool), ∀ κ < segWidth ws (segsY.getD j (0, false, false, 0)),
      EndPath ws X letterCup carries tabOrig tabSteps free (couponExpr NT ws l (ra s) (ra t)) vb tb
        (endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon l s t) vb tb ((t, j), c) κ)
        (endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon l s t) vb tb ((t, 2 * k + 2 - j), c')
          (segWidth ws (segsY.getD j (0, false, false, 0)) - 1 - κ)) := by
    intro j hj c c' κ hκ
    have e1 := hfar j hj
    have e2 := hdual j hj
    have e3 := hsum (j + 1)
    have e4 := hsucc j hj
    have hpM : letPos ws ra segs (t, j) + κ < M := by omega
    have ho : endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon l s t) vb tb ((t, j), c) κ =
        .turn (tb + (letPos ws ra segs (t, j) + κ)) := by
      simp only [endOrig, hts, ↓reduceIte, hce, outOrigins, horig]
      rw [getD_map_occOut _ rfl]
      rcases readFoldOrig_getD M I (letPos ws ra segs (t, j) + κ) with h' | ⟨-, h'⟩ | ⟨h1', -, -⟩
      · exfalso
        unfold readFoldOrig at h'
        rw [List.getD_append _ _ _ _ (by simp only [List.length_map, List.length_range]; exact hpM)] at h'
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hpM, Option.map_some,
          Option.getD_some, reduceCtorEq] at h'
      · rw [h']
        rfl
      · omega
    have hd : endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon l s t) vb tb ((t, 2 * k + 2 - j), c')
        (segWidth ws (segsY.getD j (0, false, false, 0)) - 1 - κ) =
          .turn (tb + (M + M - 1 - (letPos ws ra segs (t, j) + κ))) := by
      simp only [endOrig, hts, ↓reduceIte, hce, outOrigins, horig]
      rw [getD_map_occOut _ rfl]
      have hlo : M + I ≤
          letPos ws ra segs (t, 2 * k + 2 - j) + (segWidth ws (segsY.getD j (0, false, false, 0)) - 1 - κ) := by
        omega
      have hhi : letPos ws ra segs (t, 2 * k + 2 - j) + (segWidth ws (segsY.getD j (0, false, false, 0)) - 1 - κ) <
          M + I + M := by
        omega
      rcases readFoldOrig_getD M I (letPos ws ra segs (t, 2 * k + 2 - j) +
          (segWidth ws (segsY.getD j (0, false, false, 0)) - 1 - κ)) with h' | ⟨h1', -⟩ | ⟨-, -, h'⟩
      · exfalso
        unfold readFoldOrig at h'
        have l1 : ((List.range M).map PosSrc.turn).length = M := by simp
        have l2 : (List.replicate I PosSrc.occOut).length = I := by simp
        rw [List.getD_append_right _ _ _ _ (by omega), l1, List.getD_append_right _ _ _ _ (by omega), l2,
          List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; omega)] at h'
        simp at h'
      · omega
      · rw [h']
        simp only [PosSrc.shiftTurn, PosSrc.turn.injEq]
        omega
    rw [ho, hd, hce]
    refine .rel _ _ ⟨?_, by simp [PosSrc.IsTV], by simp [PosSrc.IsTV]⟩
    simp only [strandStepsF, hsteps, readFoldSteps, List.mem_map, List.mem_range]
    exact ⟨_, ⟨letPos ws ra segs (t, j) + κ, hpM, rfl⟩, rfl⟩
  have wfar : ∀ j < k, letLen ws ra segs (t, j) = segWidth ws (segsY.getD j (0, false, false, 0)) :=
    fun j hj => (strip_far ws ra segs hsegs hj).1
  have wdual : ∀ j < k, letLen ws ra segs (t, 2 * k + 2 - j) = segWidth ws (segsY.getD j (0, false, false, 0)) :=
    fun j hj => (strip_dual ws ra segs hsegs hleg hj).1
  have hmk : (2 * k + 3 - 3) / 2 = k := by omega
  rcases hJ with hJ | hJ
  · obtain ⟨-, j, i, hj, -, hsrc', hx, hcase⟩ := hJ
    subst hx
    obtain ⟨-, hjS⟩ := hS _ hSx
    simp only at hjS
    rw [hsrc j, hn, hm, slLetterSrc, hmk] at hsrc'
    rw [hn] at hcase
    rcases hjS with hjk | hjk
    · simp only [hjk, ↓reduceIte, Option.some.injEq] at hsrc'
      subst hsrc'
      simp only [show ¬ (3 + (2 * k + 3 - 1 - j) < 3) by omega, ↓reduceIte] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      rw [show 3 + (2 * k + 3 - 1 - j) - 3 = 2 * k + 2 - j by omega]
      refine ⟨by rw [wfar j hjk, wdual j hjk], fun κ hκ => ?_⟩
      rw [hflip, wfar j hjk]
      rw [wfar j hjk] at hκ
      exact pair j hjk b b' κ hκ
    · rw [hm] at hj
      simp only [show ¬ j < k by omega, show ¬ j < k + 3 by omega, hj, ↓reduceIte, Option.some.injEq] at hsrc'
      subst hsrc'
      simp only [show ¬ (3 + (2 * k + 3 - 1 - j) < 3) by omega, ↓reduceIte] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      have hj'' : 2 * k + 2 - j < k := by omega
      have e2 : 2 * k + 2 - (2 * k + 2 - j) = j := by omega
      rw [show 3 + (2 * k + 3 - 1 - j) - 3 = 2 * k + 2 - j by omega]
      have wj : letLen ws ra segs (t, j) = segWidth ws (segsY.getD (2 * k + 2 - j) (0, false, false, 0)) := by
        rw [← wdual _ hj'', e2]
      refine ⟨by rw [wfar _ hj'', wj], fun κ hκ => ?_⟩
      rw [hflip, wj]
      rw [wj] at hκ
      have := pair _ hj'' b' b (segWidth ws (segsY.getD (2 * k + 2 - j) (0, false, false, 0)) - 1 - κ) (by omega)
      rw [e2, show segWidth ws (segsY.getD (2 * k + 2 - j) (0, false, false, 0)) - 1 -
        (segWidth ws (segsY.getD (2 * k + 2 - j) (0, false, false, 0)) - 1 - κ) = κ by omega] at this
      exact EndPath.symm X ws letterCup carries tabOrig tabSteps free this
  · obtain ⟨-, j, i, hj, -, hsrc', hy, hcase⟩ := hJ
    subst hy
    rw [hsrc j, hn, hm, slLetterSrc, hmk] at hsrc'
    rw [hn] at hcase
    by_cases hi3 : i < 3
    · simp only [hi3, ↓reduceIte] at hcase
      obtain ⟨rfl, -⟩ := hcase
      exact absurd (hS _ hSx).1 hst
    · simp only [hi3, ↓reduceIte] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      rw [hm] at hj
      by_cases hjk : j < k
      · simp only [hjk, ↓reduceIte, Option.some.injEq] at hsrc'
        subst hsrc'
        rw [show 3 + (2 * k + 3 - 1 - j) - 3 = 2 * k + 2 - j by omega]
        refine ⟨by rw [wfar j hjk, wdual j hjk], fun κ hκ => ?_⟩
        rw [hflip, wdual j hjk]
        rw [wdual j hjk] at hκ
        have := pair j hjk b' b (segWidth ws (segsY.getD j (0, false, false, 0)) - 1 - κ) (by omega)
        rw [show segWidth ws (segsY.getD j (0, false, false, 0)) - 1 -
          (segWidth ws (segsY.getD j (0, false, false, 0)) - 1 - κ) = κ by omega] at this
        exact EndPath.symm X ws letterCup carries tabOrig tabSteps free this
      · by_cases hjk3 : j < k + 3
        · simp only [hjk, hjk3, ↓reduceIte, Option.some.injEq] at hsrc'
          omega
        · simp only [hjk, hjk3, hj, ↓reduceIte, Option.some.injEq] at hsrc'
          subst hsrc'
          have hj'' : 2 * k + 2 - j < k := by omega
          have e2 : 2 * k + 2 - (2 * k + 2 - j) = j := by omega
          rw [show 3 + (2 * k + 3 - 1 - j) - 3 = 2 * k + 2 - j by omega]
          have wj : letLen ws ra segs (t, j) = segWidth ws (segsY.getD (2 * k + 2 - j) (0, false, false, 0)) := by
            rw [← wdual _ hj'', e2]
          refine ⟨by rw [wfar _ hj'', wj], fun κ hκ => ?_⟩
          rw [hflip, wfar _ hj'']
          rw [wfar _ hj''] at hκ
          have := pair _ hj'' b b' κ hκ
          rw [e2] at this
          exact this

/-- **A transport realizes its joins** (Lemmas 14.7 and 14.34): the transport from `X M` to `N′ X` continues the letter
`j` of its source into the letter `j + 1` of its target; when its compiled coupon gives every continued output letter
the input letter it continues as origin, the two ends of every join have one origin. -/
theorem tableJoinAt_transport {l s t : ℕ} (hst : s ≠ t)
    (hsrc : ∀ j, tsrc l (ws0.word s).length (ws0.word t).length j = if j = 0 then none else some (j - 1))
    (hlen : (ws0.word s).length = (ws0.word t).length)
    (hw : ∀ j, 0 < j → j < (ws0.word t).length → letLen ws ra segs (s, j - 1) = letLen ws ra segs (t, j))
    (hout : ∀ vb tb j, 0 < j → j < (ws0.word t).length → ∀ κ < letLen ws ra segs (t, j),
      (outOrigins X ws letterCup tabOrig (couponExpr NT ws l (ra s) (ra t)) vb tb).getD
        (letPos ws ra segs (t, j) + κ) .occOut = .inp (letPos ws ra segs (s, j - 1) + κ))
    (S : ℕ × ℕ → Prop) :
    TableJoinAt NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 listOne tsrc S (l, s, t) := by
  intro vb tb ⟨x, b⟩ ⟨y, b'⟩ h _
  obtain ⟨φ, hJ, he'⟩ := Expr.joinPartner_joins ws0 listOne tsrc _ h
  simp only at hJ he'
  have hflip : (b == b') = φ := by rw [he']; cases b <;> cases φ <;> rfl
  have hts : t ≠ s := fun h => hst h.symm
  have same : ∀ j, 0 < j → j < (ws0.word t).length → ∀ (c c' : Bool), ∀ κ < letLen ws ra segs (t, j),
      endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon l s t) vb tb ((t, j), c) κ =
        endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon l s t) vb tb ((s, j - 1), c') κ := by
    intro j hj0 hj c c' κ hκ
    simp only [endOrig, hts, ↓reduceIte]
    exact hout vb tb j hj0 hj κ hκ
  rcases hJ with hJ | hJ
  · obtain ⟨-, j, i, hj, -, hsrc', hx, hcase⟩ := hJ
    subst hx
    rw [hsrc j] at hsrc'
    by_cases hj0 : j = 0
    · simp [hj0] at hsrc'
    · simp only [hj0, ↓reduceIte, Option.some.injEq] at hsrc'
      subst hsrc'
      simp only [show j - 1 < (ws0.word s).length by omega, ↓reduceIte] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      refine ⟨hw j (by omega) hj, fun κ hκ => ?_⟩
      rw [hflip, flipOff_false, same j (by omega) hj b b' κ hκ]
      exact .refl _
  · obtain ⟨-, j, i, hj, -, hsrc', hy, hcase⟩ := hJ
    subst hy
    rw [hsrc j] at hsrc'
    by_cases hj0 : j = 0
    · simp [hj0] at hsrc'
    · simp only [hj0, ↓reduceIte, Option.some.injEq] at hsrc'
      subst hsrc'
      simp only [show j - 1 < (ws0.word s).length by omega, ↓reduceIte] at hcase
      obtain ⟨rfl, rfl⟩ := hcase
      refine ⟨(hw j (by omega) hj).symm, fun κ hκ => ?_⟩
      rw [hflip, flipOff_false, ← same j (by omega) hj b' b κ (by rw [← hw j (by omega) hj]; exact hκ)]
      exact .refl _

/-- **The continued outputs of the table of a transport have the continued inputs as origins** (Lemma 14.34): the table,
or the table followed by readers keeping every output but the first, with the new current at a turn slot and the
travelling letters at their inputs as origins. -/
theorem transport_tableOut {e : CExpr R.signature} {l a b n : ℕ}
    (horig : tabOrig l (a, false) (b, false) = .turn 0 :: (List.range n).map .inp)
    (hce : e = .table l (a, false) (b, false) ∨
      ∃ r, e = .comp (.table l (a, false) (b, false)) r ∧
        ∀ vb tb q, 0 < q → q ≤ n → (outOrigins X ws letterCup tabOrig r vb tb).getD q .occOut = .inp q) :
    ∀ vb tb q, q < n → (outOrigins X ws letterCup tabOrig e vb tb).getD (q + 1) .occOut = .inp q := by
  intro vb tb q hlt
  have htab : ∀ vb' tb', (outOrigins X ws letterCup tabOrig (.table l (a, false) (b, false)) vb' tb').getD
      (q + 1) .occOut = .inp q := by
    intro vb' tb'
    simp only [outOrigins, horig, List.map_cons, List.getD_cons_succ]
    rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
    simp [PosSrc.shiftTurn]
  rcases hce with hce | ⟨r, hce, hr⟩
  · rw [hce]
    exact htab vb tb
  · rw [hce]
    have hmap : ∀ (l0 inner : List PosSrc) (i : ℕ), (l0.map (PosSrc.through inner)).getD i .occOut =
        PosSrc.through inner (l0.getD i .occOut) := fun l0 inner i =>
      List.getD_map (l := l0) (d := PosSrc.occOut) (n := i) (PosSrc.through inner)
    simp only [outOrigins]
    rw [hmap, hr _ _ (q + 1) (by omega) (by omega)]
    exact htab vb tb

/-- **The continued outputs of a transport have the continued inputs as origins** (Lemma 14.34): when the compiled
coupon gives the output `q + 1` the input `q` as origin for `q < n`, and every letter `j > 0` of the target lies one
compiled letter after the letter `j - 1` of the source. -/
theorem transport_out {l s t n : ℕ}
    (hce : ∀ vb tb q, q < n →
      (outOrigins X ws letterCup tabOrig (couponExpr NT ws l (ra s) (ra t)) vb tb).getD (q + 1) .occOut = .inp q)
    (hpos : ∀ j, 0 < j → j < (ws0.word t).length → ∀ κ < letLen ws ra segs (t, j),
      letPos ws ra segs (t, j) + κ = letPos ws ra segs (s, j - 1) + κ + 1 ∧ letPos ws ra segs (s, j - 1) + κ < n) :
    ∀ vb tb j, 0 < j → j < (ws0.word t).length → ∀ κ < letLen ws ra segs (t, j),
      (outOrigins X ws letterCup tabOrig (couponExpr NT ws l (ra s) (ra t)) vb tb).getD
        (letPos ws ra segs (t, j) + κ) .occOut = .inp (letPos ws ra segs (s, j - 1) + κ) := by
  intro vb tb j hj0 hj κ hκ
  obtain ⟨he, hlt⟩ := hpos j hj0 hj κ hκ
  rw [he]
  exact hce vb tb _ hlt

/-- **The continued outputs of a transport keep their origins in every context** (Lemma 14.34): the letter `j > 0` of
the target has, at every offset, the input letter `j - 1` of the source as origin, the letter the transport continues
into it. -/
theorem couponOutOK_transport {l s t n : ℕ} (hl : listOne l = true)
    (hsrc : ∀ j, tsrc l (ws0.word s).length (ws0.word t).length j = if j = 0 then none else some (j - 1))
    (hlen : (ws0.word s).length = (ws0.word t).length)
    (hw : ∀ j, 0 < j → j < (ws0.word t).length → letLen ws ra segs (s, j - 1) = letLen ws ra segs (t, j))
    (hce : ∀ vb tb q, q < n →
      (outOrigins X ws letterCup tabOrig (couponExpr NT ws l (ra s) (ra t)) vb tb).getD (q + 1) .occOut = .inp q)
    (hpos : ∀ j, 0 < j → j < (ws0.word t).length → ∀ κ < letLen ws ra segs (t, j),
      letPos ws ra segs (t, j) + κ = letPos ws ra segs (s, j - 1) + κ + 1 ∧ letPos ws ra segs (s, j - 1) + κ < n)
    {j : ℕ} (hj0 : 0 < j) (hj : j < (ws0.word t).length) {k : ℕ} (hk : k < letLen ws ra segs (t, j)) (vb tb : ℕ) :
    CouponOutOK NT ws ra segs X letterCup tabOrig ws0 listOne tsrc (l, s, t) (t, j) k vb tb := by
  refine Or.inr ⟨j - 1, k, (show j - 1 < (ws0.word s).length by omega), ⟨hl, j, j - 1, hj,
    (show j - 1 < (ws0.word s).length + (ws0.word t).length by omega), by rw [hsrc j]; simp [show j ≠ 0 by omega], rfl,
    ?_⟩, by rw [hw j hj0 hj]; exact hk,
    transport_out NT ws ra segs X letterCup tabOrig ws0 hce hpos vb tb j hj0 hj k hk⟩
  simp [show j - 1 < (ws0.word s).length by omega]

end Strips

/-! ## The links of a transport table -/

section TransportTable

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ} {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x]}

/-- A selected word of the letters of a word followed by one letter is a selected word of the word followed by a
selected letter. -/
theorem SelWord.split_last {σ : SelWord R} {A : List (Fin R.letters)} {a : Fin R.letters}
    (h : SelWord.letters σ = A ++ [a]) : ∃ sx m, σ = sx ++ [m] ∧ SelWord.letters sx = A ∧ m.1 = a := by
  have hne : σ ≠ [] := by
    intro h0
    rw [h0] at h
    simp at h
  refine ⟨σ.dropLast, σ.getLast hne, (List.dropLast_append_getLast hne).symm, ?_, ?_⟩
  · simp only [SelWord.letters, List.map_dropLast] at h ⊢
    rw [h, List.dropLast_concat]
  · have := congrArg (fun l : List (Fin R.letters) => l.getLast?) h
    simp only [SelWord.letters, List.getLast?_map, List.getLast?_eq_some_getLast hne, Option.map_some,
      List.getLast?_concat, Option.some.injEq] at this
    exact this

end TransportTable

end SymPlGH.Record.Direct
