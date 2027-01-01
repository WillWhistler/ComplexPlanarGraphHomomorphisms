module

public import SymPlGH.Even.Direct.Cut.CutGraphFlowIn
public import SymPlGH.Even.Direct.Elim.ElimOwnerLifts

/-!
# The oracle values of an owner read the values of the cut graph

Lemmas 14.23 and 14.34 (the two halves of a strip agree in reverse order),
Lemma 14.22 (the strip and the leaf read letter by letter).

At every word node of an owner recipe the oracle value selects the letters the read items of the word node read off the
values (`turnsRead`): a transport its first target letter; a strip its far word under the members of its letters, then
the dual of the far word under the members of the dual half, which are those of the far word reversed; a leaf every
target letter at its four slots; another table its literal readers; a read cup its word under the members of its
creator, then the dual half under the same members reversed; a read cap off the rails its two halves under the members
arriving there, the values of its source ends. The members arriving at the arms of the recipe are the values of their
source ends brought back by the multipliers (`FlowIn`), and the values of the ends are those of `w`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Leaf

variable {L : ExactFieldPresentation} {R : RecordDatum L} (P : DecoProgram) {G : Type} [Group G] (dv : ℕ → G)
  (leaf : ℕ → G) (w : CEnd → CutValG G) (ev : AccTerm → G)

/-- The read items of a leaf: every letter of its target at its four slots. -/
def leafItems (a : ℕ) (b : Bool) (js : List ℕ) : List (ReadItem R) :=
  js.flatMap fun j => [.letter (.own (a, j) b) false .one, .letter (.own (a, j) b) true .one,
    .letter (.own (a, j) b) true .one, .letter (.own (a, j) b) false .one]

/-- **A leaf reads every letter of its target at its four slots.** -/
theorem slots_leafTableVal (a : ℕ) (b : Bool) : ∀ (j0 : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm),
    l.length = ms.length →
    (∀ j (h : j < l.length), decoWordAt P l[j].1 l[j].2.1 =
      [((w (.own (a, j0 + j) b)).1, (w (.own (a, j0 + j) b)).2.1, [])]) →
    (∀ j (h : j < ms.length), ev ms[j] = (w (.own (a, j0 + j) b)).2.2) →
    DecoSel.slots P dv ((leafTableVal (R := R) l ms).map ev) =
      (leafItems a b (List.range' j0 l.length)).flatMap (readSlot leaf w)
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, hl, _, _ => absurd hl (by simp)
  | _, _ :: _, [], hl, _, _ => absurd hl (by simp)
  | j0, s :: l, m :: ms, hl, hlet, hm => by
      have ih := slots_leafTableVal a b (j0 + 1) l ms (by simpa using hl)
        (fun j h => by
          have := hlet (j + 1) (by simp; omega)
          rw [List.getElem_cons_succ, show j0 + (j + 1) = j0 + 1 + j by omega] at this
          exact this)
        (fun j h => by
          have := hm (j + 1) (by simp; omega)
          rw [List.getElem_cons_succ, show j0 + (j + 1) = j0 + 1 + j by omega] at this
          exact this)
      have h0 := hlet 0 (by simp)
      have hm0 := hm 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at h0 hm0
      have hds : decoWordAt P s.1 (!s.2.1) =
          [DecoLetter.dual ((w (.own (a, j0) b)).1, (w (.own (a, j0) b)).2.1, [])] := by
        have hd : decoWordAt P s.1 (!s.2.1) = (decoWordAt P s.1 s.2.1).reverse.map DecoLetter.dual := by
          cases h : s.2.1 <;> simp [decoWordAt, List.map_reverse, List.map_map, Function.comp_def, DecoLetter.dual]
        rw [hd, h0]
        rfl
      have hsegs : leafSegs (s :: l) = [s, (s.1, !s.2.1, !s.2.2.1, s.2.2.2), (s.1, !s.2.1, !s.2.2.1, s.2.2.2), s] ++
          leafSegs l := by simp [leafSegs, dualSegs]
      have hmems : leafMems (m :: ms) = [m, m, m, m] ++ leafMems ms := by simp [leafMems]
      have hitems : leafItems (R := R) a b (j0 :: List.range' (j0 + 1) l.length) =
          ([.letter (.own (a, j0) b) false .one, .letter (.own (a, j0) b) true .one,
            .letter (.own (a, j0) b) true .one, .letter (.own (a, j0) b) false .one] : List (ReadItem R)) ++
            leafItems (R := R) a b (List.range' (j0 + 1) l.length) := by simp [leafItems]
      unfold leafTableVal at ih ⊢
      rw [hsegs, hmems, slots_segSel_append P dv _ _ _ _ ev rfl, ih, List.length_cons, List.range'_succ, hitems,
        List.flatMap_append]
      congr 1
      simp [slots_segSel, h0, hds, hm0, readSlot, decoSlot, AccTerm.eval, DecoLetter.dual, dualLetter]

end Leaf

/-! ## The ends at the source of a cap -/

/-- The source ends of a cap, read at an index, are the ends of its word and of the dual. -/
alias srcEnds_cap_getD := SymPlGH.Record.Direct.srcEnds_cap_getD

/-! ## The word nodes of a recipe -/

section Turns

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G) (w : CEnd → CutValG G) (v : MacroVertex)
  (mem : ℕ × Bool × Bool × ℕ → AccTerm) (cw cv : ℕ → List AccTerm) (val : (ℕ × ℕ) × Bool → AccTerm)
  (leaf' fr' : ℕ → G) (addrs : List ℕ) (trips : List (ℕ × ℕ × ℕ))

/-- **An oracle value reads its items off the values**: its slots, at every value of the decorations, are those of
its items. -/
def TurnRead (t : ℕ × DecoSel R AccTerm) (it : ℕ × List (ReadItem R)) : Prop :=
  t.1 = it.1 ∧ ∀ dv : ℕ → G,
    DecoSel.slots (Dd.prog p) dv (t.2.map (AccTerm.eval leaf' fr')) = it.2.flatMap (readSlot leaf w)

/-- **The letters of the words of a recipe and the values at their ends are those of `w`.** -/
structure WordVals : Prop where
  letters : ∀ a ∈ addrs, ∀ j (h : j < (Dd.segsAt p (Dd.raOf p a)).length) (b : Bool),
    decoWordAt (Dd.prog p) ((Dd.segsAt p (Dd.raOf p a))[j]).1 ((Dd.segsAt p (Dd.raOf p a))[j]).2.1 =
      [((w (.own (a, j) b)).1, (w (.own (a, j) b)).2.1, [])]
  vals : ∀ a ∈ addrs, ∀ j < (Dd.segsAt p (Dd.raOf p a)).length, ∀ b : Bool,
    (val ((a, j), b)).eval leaf' fr' = (w (.own (a, j) b)).2.2

/-- **The strips and the transports of a recipe**: at a strip the far word, the source and the dual of the far word,
the members of the dual half those of the far word reversed; at a transport a nonempty target. -/
structure TableVals : Prop where
  strips : ∀ c ∈ trips, NT.listOne c.1 = true → c.1 ≠ transportLabel → (∃ b, coreOf c.1 = some (.sl b)) →
    2 * (((Dd.segsAt p (Dd.raOf p c.2.2)).length - (Dd.segsAt p (Dd.raOf p c.2.1)).length) / 2) +
        (Dd.segsAt p (Dd.raOf p c.2.1)).length = (Dd.segsAt p (Dd.raOf p c.2.2)).length ∧
      ∀ k < ((Dd.segsAt p (Dd.raOf p c.2.2)).length - (Dd.segsAt p (Dd.raOf p c.2.1)).length) / 2,
        (mem ((Dd.segsAt p (Dd.raOf p c.2.2)).getD
            (((Dd.segsAt p (Dd.raOf p c.2.2)).length - (Dd.segsAt p (Dd.raOf p c.2.1)).length) / 2 +
              (Dd.segsAt p (Dd.raOf p c.2.1)).length + k) (0, false, false, 0))).eval leaf' fr' =
          (mem ((Dd.segsAt p (Dd.raOf p c.2.2)).getD
            (((Dd.segsAt p (Dd.raOf p c.2.2)).length - (Dd.segsAt p (Dd.raOf p c.2.1)).length) / 2 - 1 - k)
              (0, false, false, 0))).eval leaf' fr'
  transports : ∀ c ∈ trips, NT.listOne c.1 = true → c.1 = transportLabel → Dd.segsAt p (Dd.raOf p c.2.2) ≠ []

end Turns

end CutGraph

end SymPlGH.Record.Direct
