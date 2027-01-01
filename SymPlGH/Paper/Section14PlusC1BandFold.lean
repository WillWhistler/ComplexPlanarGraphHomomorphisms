module

public import SymPlGH.Paper.Section14PlusC1BandNodePlace
public import SymPlGH.Paper.Section14PlusC1CupFold

/-!
# The rows of the cups of the bends and of the wraps by one band of all nodes, as a fold (Lemma 14.36)

The fold over the nodes (`bandFoldP`, capped by `C · (s + 1) ^ e`) appends the keys of the rows of each node
(`bandNodeP`); at every kept node standing in `D⁺` the table holds its rows at the leaf zero (`bandState_used`), where
the data programs are right, and where every state fits the cap the fold prints the table (`bandFoldP_run`).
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
  (startsP : Program (I × ℕ) (List ℕ) (prodBitEncoding eI NB) LNB)

/-- **One step of the fold**: the rows of the next node appended. -/
def bandTabStepP : Program (KJ I) (List KK) (kjB eI) (listBitEncoding kkB) :=
  appP kTabP (singleProgram (bandNodeP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP))

/-- **The fold over the nodes**, capped by `C · (s + 1) ^ e`. -/
def bandFoldP (C e : ℕ) : Program (List (KElem I)) (List KK) (listBitEncoding (kelemB eI)) (listBitEncoding kkB) :=
  (boundedFold (listBitEncoding kkB) (kelemB eI)
    (bandTabStepP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP) [] C e).comp
    ((constant (listBitEncoding (kelemB eI)) (listBitEncoding kkB) []).fanout (Program.identity _))

/-- The states of the fold: the prefix of the table after `k` nodes. -/
def bandState (x : I) (mk : ℕ → Bool) (k : ℕ) : List KK :=
  (((keyElems (recP.run x) mk).take k).map fun y => (y, x)).foldl
    (fun s y => (bandTabStepP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP).run (s, y)) []

theorem bandState_succ (x : I) (mk : ℕ → Bool) (k : ℕ) (hk : k < (recP.run x).exprs.length) :
    bandState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP x mk (k + 1) =
      bandState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP x mk k ++
        [(bandNodeP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP).run
          (bandState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP x mk k,
            ((mk k, (k, (recP.run x).exprs.getD k (.cup 0))), x))] := by
  have ht : (keyElems (recP.run x) mk).take (k + 1) =
      (keyElems (recP.run x) mk).take k ++ [(mk k, (k, (recP.run x).exprs.getD k (.cup 0)))] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [keyElems]; omega)]
    simp [keyElems]
  simp only [bandState]
  rw [ht, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
  simp only [bandTabStepP, appP_run, singleProgram_run, kTabP, projectFirst_run]

theorem bandState_length (x : I) (mk : ℕ → Bool) :
    ∀ k ≤ (recP.run x).exprs.length,
      (bandState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP x mk k).length = k := by
  intro k hk
  induction k with
  | zero => simp [bandState]
  | succ k ih =>
      rw [bandState_succ recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP x mk k
        (by omega), List.length_append, List.length_singleton, ih (by omega)]

/-- The prefixes of the table are prefixes of one another. -/
theorem bandState_get (x : I) (mk : ℕ → Bool) : ∀ k ≤ (recP.run x).exprs.length, ∀ j < k,
    (bandState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP x mk k).getD j ([], []) =
      (bandState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP x mk (j + 1)).getD j
        ([], []) := by
  intro k hk
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
      intro j hj
      rcases Nat.lt_or_ge j k with hjk | hjk
      · rw [bandState_succ recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP x mk k
          (by omega), List.getD_append _ _ _ _ (by
            rw [bandState_length recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP x
              mk k (by omega)]; exact hjk)]
        exact ih (by omega) j hjk
      · have : j = k := by omega
        subst this
        rfl

set_option maxHeartbeats 1600000 in
/-- **At every kept node standing in `D⁺` the table holds its rows at the leaf zero.** -/
theorem bandState_used (x : I) (hinv : RunInv K (recP.run x)) (hshape : ExprsTgtShape (recP.run x).exprs)
    (hcupW : ∀ (i p : ℕ), ((recP.run x).exprs[i]? = some (ENode.cup p) ∨
      ∃ a n, (recP.run x).exprs[i]? = some (ENode.placeCup p a n)) → p < (recP.run x).program.length)
    (hB : Backward (recP.run x).program) (hwt : (recP.run x).WellTyped K) (hlin : (recP.run x).ExprsLinear)
    (hdata : ∀ j, j < (recP.run x).exprs.length → keyMark (recP.run x) j = true →
      BandData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP
        startsP j x ((recP.run x).exprs.getD j (.cup 0))) :
    ∀ j, j < (recP.run x).exprs.length → keyMark (recP.run x) j = true → (∃ o, WrapNodeAt Cat K (recP.run x) j o) →
      (bandState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP x
        (keyMark (recP.run x)) (j + 1)).getD j ([], []) =
        bandKK (Record.bandRows Cat K (recP.run x) leg cands j 0) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj hm ⟨o, hw⟩
  have hE : (recP.run x).exprs[j]? = some ((recP.run x).exprs.getD j (.cup 0)) := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem?_eq_getElem hj
  have hlen := bandState_length recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP x
    (keyMark (recP.run x)) j (by omega)
  rw [bandState_succ recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP x _ j hj,
    List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self, List.getD_cons_zero, hm]
  refine bandNodeP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
    closeP startsP _ j x hE ?_ (hdata j hj hm) ?_ ?_
  · intro a k h
    exact hshape.noBend a k (h ▸ List.mem_of_getElem? hE)
  · intro a p hch
    obtain ⟨haj, hwa⟩ := Record.childAt Cat K (recP.run x) hw hE hch
    have hma : keyMark (recP.run x) a = true :=
      keyMark_child (recP.run x) hinv j a hj hm (WrapChild.mem_refs hch)
    unfold BTabOK
    rw [if_pos haj, bandState_get recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP x
      _ j (by omega) a haj]
    exact ih a haj (by omega) hma ⟨_, hwa⟩
  · intro p a n he da hda c hc
    have hch : WrapChild ((recP.run x).exprs.getD j (.cup 0)) a [Step.compL] := by rw [he]; exact .placeCup
    obtain ⟨haj, hwa⟩ := Record.childAt Cat K (recP.run x) hw hE hch
    rw [if_pos haj] at hc
    have hda' : (Record.partsAt' Cat leg cands K (recP.run x) a).disc = some da := by
      simpa [Record.envParts', haj] using hda
    have hsnd := (Record.bandRows_sound Cat K (recP.run x) leg cands hcupW hshape hB hwt hlin a _ hwa).1 da hda'
    have hsh := Record.bandRows_add Cat K (recP.run x) leg cands a (Record.childOff Cat K (recP.run x) j [Step.compL] o) 0
    simp only [Nat.add_zero] at hsh
    rw [hsh] at hsnd
    obtain ⟨S, hS, -⟩ := hsnd (c.1, c.2.1, _ + c.2.2.1, c.2.2.2) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    exact ⟨S, hS⟩

/-- **Where every state fits the cap, the fold prints the table.** -/
theorem bandFoldP_run (x : I) (mk : ℕ → Bool) (C e : ℕ)
    (hbound : ∀ k ≤ (recP.run x).exprs.length,
      (listBitEncoding kkB).size (bandState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP
        startsP x mk k) ≤
        C * ((prodBitEncoding (listBitEncoding kkB) (listBitEncoding (kelemB eI))).size
          ([], (keyElems (recP.run x) mk).map fun y => (y, x)) + 1) ^ e) :
    (bandFoldP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP C e).run
        ((keyElems (recP.run x) mk).map fun y => (y, x)) =
      bandState recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP closeP startsP x mk
        (recP.run x).exprs.length := by
  have hlen : (keyElems (recP.run x) mk).length = (recP.run x).exprs.length := by simp [keyElems]
  simp only [bandFoldP, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
  rw [boundedFold_run]
  · simp only [bandState]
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
