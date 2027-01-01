module

public import SymPlGH.Paper.Section14PlusC1CapNode
public import SymPlGH.Paper.Section14PlusC1CapSound
public import SymPlGH.Paper.Section14PlusC1CupFold

/-!
# The table of the rows of the parts of the pairings (Lemma 14.36)

The rows of all nodes at the leaf zero are written node after node: one step (`capTabStepP`) appends the rows printed
by the program of the next node (`capNodeP`), read from the table of the earlier nodes. The fold over the nodes with
their marks (`capFoldP`), capped by `C · (s + 1) ^ e`, prints at every kept node standing in `D⁺` its rows at the leaf
zero (`capState_used`), where every state fits the cap and the data programs are right at the kept nodes.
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
  (rmItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (CP : Cat.Programs)

/-- **One step of the fold**: the rows of the next node appended. -/
def capTabStepP : Program (KJ I) (List KK) (kjB eI) (listBitEncoding kkB) :=
  appP kTabP (singleProgram (capNodeP Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP))

/-- **The fold over the nodes**, capped by `C · (s + 1) ^ e`. -/
def capFoldP (C e : ℕ) : Program (List (KElem I)) (List KK) (listBitEncoding (kelemB eI)) (listBitEncoding kkB) :=
  (boundedFold (listBitEncoding kkB) (kelemB eI)
    (capTabStepP Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP) [] C e).comp
    ((constant (listBitEncoding (kelemB eI)) (listBitEncoding kkB) []).fanout (Program.identity _))

/-- The states of the fold: the prefix of the table after `k` nodes. -/
def capState (x : I) (mk : ℕ → Bool) (k : ℕ) : List KK :=
  (((keyElems (recP.run x) mk).take k).map fun y => (y, x)).foldl
    (fun s y => (capTabStepP Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP).run (s, y)) []

theorem capState_succ (x : I) (mk : ℕ → Bool) (k : ℕ) (hk : k < (recP.run x).exprs.length) :
    capState Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP x mk (k + 1) =
      capState Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP x mk k ++
        [(capNodeP Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP).run
          (capState Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP x mk k,
            ((mk k, (k, (recP.run x).exprs.getD k (.cup 0))), x))] := by
  have ht : (keyElems (recP.run x) mk).take (k + 1) =
      (keyElems (recP.run x) mk).take k ++ [(mk k, (k, (recP.run x).exprs.getD k (.cup 0)))] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [keyElems]; omega)]
    simp [keyElems]
  simp only [capState]
  rw [ht, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
  simp only [capTabStepP, appP_run, singleProgram_run, kTabP, projectFirst_run]

theorem capState_length (x : I) (mk : ℕ → Bool) :
    ∀ k ≤ (recP.run x).exprs.length,
      (capState Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP x mk k).length = k := by
  intro k hk
  induction k with
  | zero => simp [capState]
  | succ k ih =>
      rw [capState_succ Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP x mk k (by omega),
        List.length_append, List.length_singleton, ih (by omega)]

/-- The prefixes of the table are prefixes of one another. -/
theorem capState_get (x : I) (mk : ℕ → Bool) : ∀ k ≤ (recP.run x).exprs.length, ∀ j < k,
    (capState Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP x mk k).getD j ([], []) =
      (capState Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP x mk (j + 1)).getD
        j ([], []) := by
  intro k hk
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
      intro j hj
      rcases Nat.lt_or_ge j k with hjk | hjk
      · rw [capState_succ Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP x mk k
          (by omega), List.getD_append _ _ _ _ (by
            rw [capState_length Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP x
              mk k (by omega)]; exact hjk)]
        exact ih (by omega) j hjk
      · have : j = k := by omega
        subst this
        rfl

set_option maxHeartbeats 800000 in
/-- **At every kept node standing in `D⁺` the table holds its rows at the leaf zero.** -/
theorem capState_used (x : I) (hinv : RunInv K (recP.run x)) (hshape : ExprsTgtShape (recP.run x).exprs)
    (hcloseW : ∀ (i a n p : ℕ), (recP.run x).exprs[i]? = some (ENode.close a n p) → p < (recP.run x).program.length)
    (hwt : (recP.run x).WellTyped K) (hlin : (recP.run x).ExprsLinear)
    (hdata : ∀ j, j < (recP.run x).exprs.length → keyMark (recP.run x) j = true →
      CupData Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP j x
        ((recP.run x).exprs.getD j (.cup 0)))
    (hdata' : ∀ j, j < (recP.run x).exprs.length → keyMark (recP.run x) j = true →
      CapData Cat K recP offP rmItemsP j x ((recP.run x).exprs.getD j (.cup 0))) :
    ∀ j, j < (recP.run x).exprs.length → keyMark (recP.run x) j = true → (∃ o, WrapNodeAt Cat K (recP.run x) j o) →
      (capState Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP x
        (keyMark (recP.run x)) (j + 1)).getD j ([], []) =
        capKK (Record.capRows Cat K (recP.run x) leg cands j 0) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj hm ⟨o, hw⟩
  have hE : (recP.run x).exprs[j]? = some ((recP.run x).exprs.getD j (.cup 0)) := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem?_eq_getElem hj
  have hlen := capState_length Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP x
    (keyMark (recP.run x)) j (by omega)
  rw [capState_succ Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP x _ j hj,
    List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self, List.getD_cons_zero, hm]
  refine capNodeP_run Cat K leg cands recP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP
    closeP rmItemsP CP _ j x hE (hdata j hj hm) (hdata' j hj hm) ?_ ?_
  · intro a p hch
    obtain ⟨haj, hwa⟩ := Record.childAt Cat K (recP.run x) hw hE hch
    have hma : keyMark (recP.run x) a = true :=
      keyMark_child (recP.run x) hinv j a hj hm (WrapChild.mem_refs hch)
    unfold CapTabOK
    rw [ite_eq_left haj, capState_get Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP x
      _ j (by omega) a haj]
    exact ih a haj (by omega) hma ⟨_, hwa⟩
  · intro p a n he da hda c hc
    have hch : WrapChild ((recP.run x).exprs.getD j (.cup 0)) a [Step.compL] := by rw [he]; exact .placeCup
    obtain ⟨haj, hwa⟩ := Record.childAt Cat K (recP.run x) hw hE hch
    rw [ite_eq_left haj] at hc
    have hda' : (Record.partsAt' Cat leg cands K (recP.run x) a).disc = some da := by
      simpa [Record.envParts', haj] using hda
    have hsnd := (Record.capRows_sound Cat K (recP.run x) leg cands hcloseW hshape hwt hlin a _ hwa).1 da hda'
    have hsh := Record.capRows_add Cat K (recP.run x) leg cands a
      (Record.childOff Cat K (recP.run x) j [Step.compL] o) 0
    simp only [Nat.add_zero] at hsh
    rw [hsh] at hsnd
    obtain ⟨pp, hS, -⟩ := hsnd (c.1, _ + c.2.1, c.2.2) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    exact ⟨pp, hS⟩

/-- **Where every state fits the cap, the fold prints the table.** -/
theorem capFoldP_run (x : I) (mk : ℕ → Bool) (C e : ℕ)
    (hbound : ∀ k ≤ (recP.run x).exprs.length,
      (listBitEncoding kkB).size (capState Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP
        x mk k) ≤
        C * ((prodBitEncoding (listBitEncoding kkB) (listBitEncoding (kelemB eI))).size
          ([], (keyElems (recP.run x) mk).map fun y => (y, x)) + 1) ^ e) :
    (capFoldP Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP C e).run
        ((keyElems (recP.run x) mk).map fun y => (y, x)) =
      capState Cat recP offP bodyP tracesP mcompP rotItemsP rotPathP closeP rmItemsP CP x mk
        (recP.run x).exprs.length := by
  have hlen : (keyElems (recP.run x) mk).length = (recP.run x).exprs.length := by simp [keyElems]
  simp only [capFoldP, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
  rw [boundedFold_run]
  · simp only [capState]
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
