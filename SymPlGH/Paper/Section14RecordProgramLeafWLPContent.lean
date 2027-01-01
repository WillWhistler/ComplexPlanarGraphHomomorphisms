module

public import SymPlGH.Paper.Section14RecordProgramLeafWLPSteps

/-!
# The emission and the content of the face beyond of the unshaded doubled leaf by machines (Lemma 14.11)

Machines for the parts of the move at an unshaded doubled leaf read on the record and the dart: the faces and forms
it reads, the cleared tree of the hub, the hanging trees of the leaf, the emission of the kit (`leafEmission`, from
machines of the fixed scalar of an exposed wire and of the listed decoder) and the content of the face beyond
(`wlpContent`). They compute these parts on records of the shape of the run.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run memP memP_run takeP takeP_run dropP dropP_run idxOfProgram idxOfProgram_run
  revProgram revProgram_run flattenProgram flattenProgram_run lookupDP lookupDP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  subP subP_run notP notP_run isNatProgram isNatProgram_run)
open LeafOp (slRP slDP slRP_run slDP_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem find?_getD_filter {α : Type} (l : List α) (p : α → Bool) (d : α) :
    (l.find? p).getD d = if (l.filter p).length = 0 then d else (l.filter p).getD 0 d := by
  rw [← List.head?_filter]
  generalize l.filter p = L
  cases L <;> rfl

section Faces

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData)

/-- **The face of a record that contains a dart** (`Record.faceWith`). -/
def faceWithP (i : Program I ℕ eI NB) : Program I (List ℕ × List (List RItem) × ℕ) eI faceBits :=
  let hits := flatMapWithProgram (facesP r) (ifProgram (memP (inProgram i) (faceDartsP (entProgram faceBits))) (singleProgram (entProgram faceBits))
    (constant _ (listBitEncoding faceBits) []))
  getDP (natProgram 0) hits ([], [], 0)

theorem faceWithP_run (i : Program I ℕ eI NB) (j : I) : (faceWithP r i).run j = (r.run j).faceWith (i.run j) := by
  have hf : (flatMapWithProgram (facesP r) (ifProgram (memP (inProgram i) (faceDartsP (entProgram faceBits))) (singleProgram (entProgram faceBits))
      (constant _ (listBitEncoding faceBits) []))).run j = (r.run j).faces.filter fun f => decide (i.run j ∈ f.1) := by
    simp only [flatMapWithProgram_run, facesP_run, ifProgram_run, memP_run, inProgram_run, faceDartsP_run, entProgram_run, singleProgram_run,
      constant_run]
    exact M2Close.flatMap_ite_eq_filter_gen _ _
  rw [Record.faceWith, find?_getD_filter]
  simp only [faceWithP, getDP_run, natProgram_run, hf]
  split_ifs with h
  · rw [List.length_eq_zero_iff] at h; rw [h]; rfl
  · rfl

/-- **The stored form of a node**, the node itself with the map `0` when none is stored. -/
def formOrP (n : Program I ℕ eI NB) : Program I BVForm eI bvformBits :=
  let hits := flatMapWithProgram (formsP r) (ifProgram (eqP (fNodeP (entProgram bvformBits)) (inProgram n)) (singleProgram (entProgram bvformBits))
    (constant _ (listBitEncoding bvformBits) []))
  ifProgram (isNatProgram (lengthProgram hits) 0) (bvformP n (constant _ optNB none) (constant _ optNB none) (natProgram 0))
    (getDP (natProgram 0) hits ⟨0, none, none, 0⟩)

theorem formOrP_run (n : Program I ℕ eI NB) (j : I) :
    (formOrP r n).run j = ((r.run j).forms.find? fun h => decide (h.node = n.run j)).getD ⟨n.run j, none, none, 0⟩ := by
  have hf : (flatMapWithProgram (formsP r) (ifProgram (eqP (fNodeP (entProgram bvformBits)) (inProgram n)) (singleProgram (entProgram bvformBits))
      (constant _ (listBitEncoding bvformBits) []))).run j =
      (r.run j).forms.filter fun h => decide (h.node = n.run j) := by
    simp only [flatMapWithProgram_run, ifProgram_run, eqP_run, fNodeP_run, entProgram_run, inProgram_run, singleProgram_run, constant_run,
      formsP_run]
    exact M2Close.flatMap_ite_eq_filter_gen _ _
  rw [find?_getD_filter, ← hf]
  simp only [formOrP, ifProgram_run, isNatProgram_run, lengthProgram_run, bvformP_run, constant_run, getDP_run, natProgram_run,
    decide_eq_true_eq]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_getElem _ _ (Nat.pos_of_ne_zero h), List.getD_eq_getElem _ _ (Nat.pos_of_ne_zero h)]

end Faces

theorem freshKey_eq_keyBound (r : Record) : r.freshKey = r.keyBound := rfl

theorem wlpJuxtStep_eq (ops : KitFormOps K Kt letters bank Gen) (s : Record) (f₁ f₂ : BVForm) :
    wlpJuxtStep ops s f₁ f₂ = slJuxtStep ops f₂ (s, f₁) := rfl

theorem wlItemsLetters_eq (ws : WordProgram) (rd : List RItem) : itemsLetters ws rd = sbItemsLen ws rd := rfl

/-- The encoding of a string `U`. -/
abbrev optEntryBits : BitEncoding (Option (ℕ × ℕ × Bool)) := optionBitEncoding chainEntryBits

/-- The encoding of the cleared tree of the hub on its tokens. -/
abbrev hubBits : BitEncoding (Option (Option (ℕ × ℕ × Bool) × ℕ × (ℕ × List ℕ))) :=
  optionBitEncoding (prodBitEncoding optEntryBits (prodBitEncoding NB (prodBitEncoding NB LNB)))

section Hub

variable {J : Type} {eJ : BitEncoding J}

/-- **The cleared tree of the hub on its tokens** (`hubSplitCode`), by a machine. -/
def hubSplitP (c : Program J (List ℕ) eJ LNB) : Program J (Option (Option (ℕ × ℕ × Bool) × ℕ × (ℕ × List ℕ))) eJ
    hubBits :=
  let g (k d : ℕ) : Program J ℕ eJ NB := getDP (natProgram k) c d
  let and2 (x y : Program J Bool eJ BB) : Program J Bool eJ BB := ifProgram x y (constant _ BB false)
  let ent (a b e : Program J ℕ eJ NB) : Program J (Option (ℕ × ℕ × Bool)) eJ optEntryBits :=
    (optionSome chainEntryBits).comp (a.fanout (b.fanout (eqP e (natProgram 1))))
  let mk (U : Program J (Option (ℕ × ℕ × Bool)) eJ optEntryBits) (cz n : Program J ℕ eJ NB)
      (rest : Program J (List ℕ) eJ LNB) :=
    (optionSome _).comp (U.fanout (cz.fanout (n.fanout rest)))
  ifProgram (and2 (eqP (g 0 9) (natProgram 0)) (and2 (SymPlGH.Evaluation.Odd.Record.EvenProg.leP (natProgram 1) (g 1 0))
      (and2 (eqP (g 2 9) (natProgram 1)) (eqP (g 6 9) (natProgram 3)))))
    (mk (ent (g 3 0) (g 4 0) (g 5 0)) (g 7 0) (subP (g 1 0) (natProgram 1)) (dropP (natProgram 8) c))
    (ifProgram (and2 (eqP (g 0 9) (natProgram 0)) (and2 (SymPlGH.Evaluation.Odd.Record.EvenProg.leP (natProgram 1) (g 1 0))
        (eqP (g 2 9) (natProgram 3))))
      (mk (constant _ _ none) (g 3 0) (subP (g 1 0) (natProgram 1)) (dropP (natProgram 4) c))
      (ifProgram (and2 (eqP (g 0 9) (natProgram 1)) (and2 (eqP (g 4 9) (natProgram 3)) (eqP (lengthProgram c) (natProgram 6))))
        (mk (ent (g 1 0) (g 2 0) (g 3 0)) (g 5 0) (natProgram 0) (constant _ LNB []))
        (ifProgram (and2 (eqP (g 0 9) (natProgram 3)) (eqP (lengthProgram c) (natProgram 2)))
          (mk (constant _ _ none) (g 1 0) (natProgram 0) (constant _ LNB []))
          (constant _ _ none))))

theorem hubSplitP_run (c : Program J (List ℕ) eJ LNB) (j : J) : (hubSplitP c).run j = hubSplitCode (c.run j) := by
  simp only [hubSplitP, ifProgram_run, eqP_run, getDP_run, natProgram_run, SymPlGH.Evaluation.Odd.Record.EvenProg.leP_run,
    constant_run, Program.comp_run, Function.comp_apply, optionSome_run, Program.fanout_run, subP_run, dropP_run,
    lengthProgram_run, hubSplitCode]
  by_cases h1 : (c.run j).getD 0 9 = 0 <;> by_cases h2 : 1 ≤ (c.run j).getD 1 0 <;>
    by_cases h3 : (c.run j).getD 2 9 = 1 <;> by_cases h4 : (c.run j).getD 6 9 = 3 <;>
    by_cases h5 : (c.run j).getD 2 9 = 3 <;> by_cases h6 : (c.run j).getD 4 9 = 3 <;>
    simp [h1, h2, h3, h4, h5, h6]

end Hub

namespace WlpOp

variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
  (cTP : Program ℕ ℕ NB NB) (dTP : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB)

/-- The second mate `P_x` of the hub. -/
def R₂ : Program MoveIn ℕ moveInBits NB := RP (graphP slRP) (LP (graphP slRP) slDP)
/-- The tree of a vertex at its root dart (`Record.vertexTreeAt`). -/
def treeAtDart (i : Program MoveIn ℕ moveInBits NB) : Program MoveIn RTree moveInBits rtreeBits :=
  lookupDP i (vertexTreesP slRP) (constant _ rtreeBits (.equality .nil))
/-- The cleared tree of the hub on its tokens. -/
def split : Program MoveIn (Option (Option (ℕ × ℕ × Bool) × ℕ × (ℕ × List ℕ))) moveInBits hubBits :=
  hubSplitP (rtreeCodeP (treeAtDart R₂))
/-- The string `U` (`Record.leafU`). -/
def U : Program MoveIn (Option (ℕ × ℕ × Bool)) moveInBits optEntryBits :=
  ifProgram ((optionIsSome _).comp split)
    ((projectFirst optEntryBits _).comp ((optionGetD _ (none, 0, (0, []))).comp split)) (constant _ _ none)

/-- The hanging trees of the leaf (`Record.leafInterval`). -/
def interval : Program MoveIn (List (Bool × RTree)) moveInBits (listBitEncoding hangBits) :=
  appP (stretchOfP slRP (RP (graphP slRP) slDP))
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP ((shoreAtP slRP slDP).fanout (treeAtDart slDP))
      (stretchOfP slRP (LP (graphP slRP) slDP)))
/-- The items of the hanging trees of the leaf. -/
def wlIntervalItems : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) :=
  flatMapWithProgram interval (ritemsP.comp (hgTreeP (entProgram hangBits)))

/-- The near side of `U` (`leafNear`). -/
def nearU : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) :=
  let u := (optionGetD chainEntryBits (0, 0, false)).comp U
  ifProgram ((optionIsSome _).comp U) (singleProgram (ritemP (chFstP u) (constant _ _ (some false)) (chNodeP u)))
    (constant _ _ [])

/-- The items flagged. -/
def wlFl (l : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits)) :
    Program MoveIn (List (ℕ × Bool)) moveInBits itemsBits := mapWithProgram l (itemFlagP (inProgram (crossAllP slRP)) (entProgram ritemBits))

/-- The face of the bigon. -/
def bigonFace : Program MoveIn (List ℕ × List (List RItem) × ℕ) moveInBits faceBits := faceWithP slRP slDP
/-- The stored form of the content of the bigon. -/
def bigonFormP' : Program MoveIn BVForm moveInBits bvformBits := formOrP slRP (faceContentP bigonFace)

/-- The number of the side of an item: none, near or far. -/
def sideCodeP {I : Type} {eI : BitEncoding I} (x : Program I RItem eI ritemBits) : Program I ℕ eI NB :=
  ifProgram ((optionIsSome BB).comp (itSideP x)) (ifProgram ((optionGetD BB false).comp (itSideP x)) (natProgram 2) (natProgram 1)) (natProgram 0)

/-- Two items are the same. -/
def sameItemP {I : Type} {eI : BitEncoding I} (x y : Program I RItem eI ritemBits) : Program I Bool eI BB :=
  ifProgram (eqP (itKeyP x) (itKeyP y)) (ifProgram (eqP (itNodeP x) (itNodeP y)) (eqP (sideCodeP x) (sideCodeP y))
    (constant _ BB false)) (constant _ BB false)

theorem sameItemP_run {I : Type} {eI : BitEncoding I} (x y : Program I RItem eI ritemBits) (j : I) :
    (sameItemP x y).run j = Record.sameItem (x.run j) (y.run j) := by
  simp only [sameItemP, sideCodeP, ifProgram_run, eqP_run, itKeyP_run, itNodeP_run, Program.comp_run, Function.comp_apply,
    optionIsSome_run, itSideP_run, optionGetD_run, natProgram_run, constant_run, Record.sameItem]
  by_cases hk : (x.run j).key = (y.run j).key <;> by_cases hn : (x.run j).node = (y.run j).node <;>
    rcases hx : (x.run j).side with _ | _ | _ <;> rcases hy : (y.run j).side with _ | _ | _ <;> simp [hk, hn]

end WlpOp

end SymPlGH.Paper.Section14Record
