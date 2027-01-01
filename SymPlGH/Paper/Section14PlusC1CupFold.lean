module

public import SymPlGH.Paper.Section14PlusC1CupNode
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyPlane

/-!
# The table of the rows of the cups (Lemma 14.36)

The rows of all nodes at the leaf zero are written node after node: one step (`cupTabStepP`) appends the rows printed by
the program of the next node (`cupNodeP`), read from the table of the earlier nodes. The fold over the nodes with their
marks (`cupFoldP`), capped by `C · (s + 1) ^ e`, prints at every kept node standing in `D⁺` its rows at the leaf zero
(`cupFold_used`), where every state fits the cap and the data programs are right at the kept nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run
  boundedFold boundedFold_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
  (bodyP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB)
  (tracesP : Program (I × ℕ) (Option (List (List Step × ℕ))) (prodBitEncoding eI NB)
    (optionBitEncoding (listBitEncoding traceBits)))
  (mcompP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (rotItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (rotPathP : Program (I × ℕ) (Option (List Step)) (prodBitEncoding eI NB) (optionBitEncoding stepsBits))
  (portLeafP : Program (I × (ℕ × ℕ)) ℕ (prodBitEncoding eI (prodBitEncoding NB NB)) NB)
  (placePortP : Program (I × ℕ) (Option ℕ) (prodBitEncoding eI NB) (optionBitEncoding NB))
  (cupLenP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB)
  (closeP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)

/-- **One step of the fold**: the rows of the next node appended. -/
def cupTabStepP : Program (KJ I) (List KK) (kjB eI) (listBitEncoding kkB) :=
  appP kTabP (singleProgram (cupNodeP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP))

/-- **The fold over the nodes**, capped by `C · (s + 1) ^ e`. -/
def cupFoldP (C e : ℕ) : Program (List (KElem I)) (List KK) (listBitEncoding (kelemB eI)) (listBitEncoding kkB) :=
  (boundedFold (listBitEncoding kkB) (kelemB eI)
    (cupTabStepP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP) [] C e).comp
    ((constant (listBitEncoding (kelemB eI)) (listBitEncoding kkB) []).fanout (Program.identity _))

/-- The states of the fold: the prefix of the table after `k` nodes. -/
def cupState (x : I) (mk : ℕ → Bool) (k : ℕ) : List KK :=
  (((keyElems (recP.run x) mk).take k).map fun y => (y, x)).foldl
    (fun s y => (cupTabStepP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP).run
      (s, y)) []

theorem cupState_succ (x : I) (mk : ℕ → Bool) (k : ℕ) (hk : k < (recP.run x).exprs.length) :
    cupState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP x mk (k + 1) =
      cupState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP x mk k ++
        [(cupNodeP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP).run
          (cupState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP x mk k,
            ((mk k, (k, (recP.run x).exprs.getD k (.cup 0))), x))] := by
  have ht : (keyElems (recP.run x) mk).take (k + 1) =
      (keyElems (recP.run x) mk).take k ++ [(mk k, (k, (recP.run x).exprs.getD k (.cup 0)))] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [keyElems]; omega)]
    simp [keyElems]
  simp only [cupState]
  rw [ht, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
  simp only [cupTabStepP, appP_run, singleProgram_run, kTabP, projectFirst_run]

theorem cupState_length (x : I) (mk : ℕ → Bool) :
    ∀ k ≤ (recP.run x).exprs.length, (cupState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
      cupLenP closeP x mk k).length = k := by
  intro k hk
  induction k with
  | zero => simp [cupState]
  | succ k ih =>
      rw [cupState_succ recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP x mk k
        (by omega), List.length_append, List.length_singleton, ih (by omega)]

/-- The prefixes of the table are prefixes of one another. -/
theorem cupState_get (x : I) (mk : ℕ → Bool) : ∀ k ≤ (recP.run x).exprs.length, ∀ j < k,
    (cupState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP x mk k).getD j
        ([], []) =
      (cupState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP x mk (j + 1)).getD
        j ([], []) := by
  intro k hk
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
      intro j hj
      rcases Nat.lt_or_ge j k with hjk | hjk
      · rw [cupState_succ recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP x mk k
          (by omega), List.getD_append _ _ _ _ (by
            rw [cupState_length recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP x
              mk k (by omega)]; exact hjk)]
        exact ih (by omega) j hjk
      · have : j = k := by omega
        subst this
        rfl

set_option maxHeartbeats 800000 in
/-- **At every kept node standing in `D⁺` the table holds its rows at the leaf zero.** -/
theorem cupState_used (x : I) (hinv : RunInv K (recP.run x)) (hshape : ExprsTgtShape (recP.run x).exprs)
    (hcupW : ∀ (i p : ℕ), ((recP.run x).exprs[i]? = some (ENode.cup p) ∨
      ∃ a n, (recP.run x).exprs[i]? = some (ENode.placeCup p a n)) → p < (recP.run x).program.length)
    (hdata : ∀ j, j < (recP.run x).exprs.length → keyMark (recP.run x) j = true →
      CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP j x
        ((recP.run x).exprs.getD j (.cup 0))) :
    ∀ j, j < (recP.run x).exprs.length → keyMark (recP.run x) j = true → (∃ o, WrapNodeAt Cat K (recP.run x) j o) →
      (cupState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP x
        (keyMark (recP.run x)) (j + 1)).getD j ([], []) =
        cupKK (Record.cupRows Cat K (recP.run x) leg cands j 0) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj hm ⟨o, hw⟩
  have hE : (recP.run x).exprs[j]? = some ((recP.run x).exprs.getD j (.cup 0)) := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem?_eq_getElem hj
  have hlen := cupState_length recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP x
    (keyMark (recP.run x)) j (by omega)
  rw [cupState_succ recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP x _ j hj,
    List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self, List.getD_cons_zero, hm]
  refine cupNodeP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
    closeP _ j x hE ?_ (hdata j hj hm) ?_ ?_
  · intro a k h
    exact hshape.noBend a k (h ▸ List.mem_of_getElem? hE)
  · intro a p hch
    obtain ⟨haj, hwa⟩ := Record.childAt Cat K (recP.run x) hw hE hch
    have hma : keyMark (recP.run x) a = true :=
      keyMark_child (recP.run x) hinv j a hj hm (WrapChild.mem_refs hch)
    unfold CTabOK
    rw [if_pos haj, cupState_get recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP x
      _ j (by omega) a haj]
    exact ih a haj (by omega) hma ⟨_, hwa⟩
  · intro p a n he da hda c hc
    have hch : WrapChild ((recP.run x).exprs.getD j (.cup 0)) a [Step.compL] := by rw [he]; exact .placeCup
    obtain ⟨haj, hwa⟩ := Record.childAt Cat K (recP.run x) hw hE hch
    rw [if_pos haj] at hc
    have hda' : (Record.partsAt' Cat leg cands K (recP.run x) a).disc = some da := by
      simpa [Record.envParts', haj] using hda
    have hsnd := (Record.cupRows_sound Cat K (recP.run x) leg cands hcupW hshape a _ hwa).1 da hda'
    have hsh := Record.cupRows_add Cat K (recP.run x) leg cands a (Record.childOff Cat K (recP.run x) j [Step.compL] o) 0
    simp only [Nat.add_zero] at hsh
    rw [hsh] at hsnd
    obtain ⟨l, X, s, -, hL, -⟩ := hsnd (c.1, c.2.1, _ + c.2.2.1, c.2.2.2) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    exact ⟨l, s, hL⟩

/-- **Where every state fits the cap, the fold prints the table.** -/
theorem cupFoldP_run (x : I) (mk : ℕ → Bool) (C e : ℕ)
    (hbound : ∀ k ≤ (recP.run x).exprs.length,
      (listBitEncoding kkB).size (cupState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP
        cupLenP closeP x mk k) ≤
        C * ((prodBitEncoding (listBitEncoding kkB) (listBitEncoding (kelemB eI))).size
          ([], (keyElems (recP.run x) mk).map fun y => (y, x)) + 1) ^ e) :
    (cupFoldP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP C e).run
        ((keyElems (recP.run x) mk).map fun y => (y, x)) =
      cupState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP x mk
        (recP.run x).exprs.length := by
  have hlen : (keyElems (recP.run x) mk).length = (recP.run x).exprs.length := by simp [keyElems]
  simp only [cupFoldP, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
  rw [boundedFold_run]
  · simp only [cupState]
    rw [← hlen, List.take_length]
  · intro consumed remaining h
    have hk : consumed = ((keyElems (recP.run x) mk).take consumed.length).map fun y => (y, x) := by
      have h2 := congrArg (List.take consumed.length) h
      rw [List.take_left, ← List.map_take] at h2
      exact h2.symm
    have hle : consumed.length ≤ (recP.run x).exprs.length := by
      have := congrArg List.length h; simp at this; omega
    rw [SymPlGH.Complexity.TM2ThreadedListFold.stateAfter, hk]
    exact hbound _ hle

end SymPlGH.Paper.Section14Composite
