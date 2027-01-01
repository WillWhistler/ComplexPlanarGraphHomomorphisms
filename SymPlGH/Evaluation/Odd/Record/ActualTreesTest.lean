module

public import SymPlGH.Evaluation.Odd.Record.PhaseTargetAssembly
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVPrime
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# The test of the actual trees on the tree inputs of the record

Lemma 15.24 (the tree states of the record, bounded tensor trees; a term that vanishes at an
inner step has no distributed tree).

The tree input of a gated shaped input carries the two physical trees `u` and `v′` when the tree and the cup tree
are both actual, and two zero trees otherwise (`RecordDatum.rawTreesV`). The root of a physical tree has one child:
an inner node or a slot of the distributed tree (`RecordDatum.physRootOf`), or the first node of the zero tree, a
blank join or a blank end (`RecordDatum.zeroRoot`). So the type of the second node of the preorder of `u` decides
whether both trees are actual, and at the zero trees the coefficient is zero (`RecordDatum.coefficient_zero`).

* `RecordDatum.pBlank`: the node types of the zero tree.
* `RecordDatum.actualTreesTest_recordTreeEncodingV`: **the test of the actual trees at the tree format of the
  record** (`TreeEncoding.ActualTreesTest`): the blank flag of the second code of the preorder of `u`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Phase (PhysTreeInput physTreeInputBits PTree physTreeCoefficient)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The node types of the zero tree**: the blank join, the blank end and the blank letters. -/
def pBlank : PNode R → Bool
  | .blankJoin => true
  | .blankEnd => true
  | .blankLetter _ => true
  | _ => false

/-- The first node of a physical tree is not blank. -/
theorem pBlank_physOf_head (s : Bool) (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))) :
    ∃ p cs, R.physOf s T ts = .node p cs ∧ R.pBlank p = false := by
  cases T with
  | leaf => exact ⟨_, _, rfl, rfl⟩
  | node ν cs => exact ⟨_, _, rfl, rfl⟩

/-- The first node of the zero tree is blank. -/
theorem pBlank_zeroTree_head (w : List (Fin R.letters)) :
    ∃ p cs, R.zeroTree w = .node p cs ∧ R.pBlank p = true := by
  cases w with
  | nil => exact ⟨_, _, rfl, rfl⟩
  | cons a w => exact ⟨_, _, rfl, rfl⟩

omit R in
/-- The second node of the preorder of a tree whose root has one child is the first node of the child. -/
theorem preorder_map_getElem_one {N N' : Type} (g : N → N') (r : N) (c : PTree N) (p : N) (cs : List (PTree N))
    (hc : c = .node p cs) :
    (PTree.preorder (PTree.map g (.node r [c])))[1]? = some (g p) := by
  subst hc
  simp [PTree.map, PTree.mapL, PTree.preorder, PTree.preorderL]

/-- **The test of the actual trees at the tree format of the record** (Section 15): the blank flag of the
second node of the preorder of the tree `u` is `false` exactly when the tree and the cup tree are both actual, and
at the zero trees the coefficient of the tree input is zero. -/
theorem actualTreesTest_recordTreeEncodingV (P : PhaseRecipe R laws) {d : ℕ} (pc : R.Perms → Fin d)
    (hpc : Function.Injective pc) (act : R.Perms → Fin R.letters → ℕ → ℕ) :
    (R.recordTreeEncodingV laws P pc hpc act).ActualTreesTest := by
  classical
  let C := R.physCodes pc hpc
  let NB := finBitEncoding C.nodes
  let blank : Program (Fin C.nodes) Bool NB boolBitEncoding :=
    fixedFiniteValueTableProgram NB boolBitEncoding (List.finRange C.nodes) (fun k => R.pBlank (C.dec k)) false
  let rest := prodBitEncoding (listBitEncoding NB) (Overlap.rawProductPairBits P.sites P.spinors.size)
  let test : Program (PhysTreeInput (F := (R.recordTreeEncodingV laws P pc hpc act).frame)
      (R.recordTreeEncodingV laws P pc hpc act).T P.spinors.size) Bool
      (physTreeInputBits (F := (R.recordTreeEncodingV laws P pc hpc act).frame)
        (R.recordTreeEncodingV laws P pc hpc act).T P.spinors.size) boolBitEncoding :=
    (selectFramedListGetD boolBitEncoding false).comp
      ((constant _ natBitEncoding 1).fanout ((mapFramedList blank).comp (projectFirst (listBitEncoding NB) rest)))
  have hblank : ∀ p, blank.run (C.enc p) = R.pBlank p := by
    intro p
    simp [blank, C.dec_enc]
  refine ⟨test, fun x _ _ => ?_⟩
  have hrun : test.run ((R.recordTreeEncodingV laws P pc hpc act).raw x) =
      ((PTree.preorder (PTree.map C.enc (R.rawTreesV laws act x).1)).map blank.run)[1]?.getD false := by
    change (selectFramedListGetD boolBitEncoding false).run
      (1, (mapFramedList blank).run (PTree.preorder (PTree.map C.enc (R.rawTreesV laws act x).1))) = _
    rw [selectFramedListGetD_run, mapFramedList_run]
  have hcoef : (R.rawTreesV laws act x).1 = R.zeroRoot false x.word →
      physTreeCoefficient (F := (R.recordTreeEncodingV laws P pc hpc act).frame)
        (R.recordTreeEncodingV laws P pc hpc act).T P.conj' (R.recordTreeEncodingV laws P pc hpc act).reading
        ((R.recordTreeEncodingV laws P pc hpc act).raw x) = 0 := by
    intro h1
    change physTreeCoefficient (F := ⟨R.physSites, R.physRoot, P.sites, R.physLetter ∘ P.siteLetter⟩)
      (R.physAlphabet laws C P.L' (R.treeRing laws P)) P.conj' (R.recordTreeEncodingV laws P pc hpc act).reading
      (PTree.preorder (PTree.map C.enc (R.rawTreesV laws act x).1),
        PTree.preorder (PTree.map C.enc (R.rawTreesV laws act x).2), P.overlapInput x) = 0
    rw [h1, R.coefficient_zero laws]
  rw [hrun]
  have hzero : (R.rawTreesV laws act x).1 = R.zeroRoot false x.word →
      ((PTree.preorder (PTree.map C.enc (R.rawTreesV laws act x).1)).map blank.run)[1]?.getD false = true := by
    intro h1
    obtain ⟨p, cs, hz, hb⟩ := R.pBlank_zeroTree_head x.word
    rw [h1, zeroRoot, List.getElem?_map, preorder_map_getElem_one C.enc _ _ p cs hz]
    simp only [Option.map_some, Option.getD_some, hblank, hb]
  cases hA : R.treeOf laws x.tree x.treeLabels with
  | none =>
    have h1 : (R.rawTreesV laws act x).1 = R.zeroRoot false x.word := by simp only [rawTreesV, hA]
    rw [hzero h1]
    exact ⟨fun h => Bool.noConfusion h, fun _ => hcoef h1⟩
  | some A =>
    cases hB : R.cupTreeOf laws x.caps x.capLabels with
    | none =>
      have h1 : (R.rawTreesV laws act x).1 = R.zeroRoot false x.word := by simp only [rawTreesV, hA, hB]
      rw [hzero h1]
      exact ⟨fun h => Bool.noConfusion h, fun _ => hcoef h1⟩
    | some B =>
      obtain ⟨p, cs, hp, hb⟩ := R.pBlank_physOf_head false A.1 A.2
      have h1 : (R.rawTreesV laws act x).1 = R.physRootOf false A.1 A.2 := by simp only [rawTreesV, hA, hB]
      rw [h1, physRootOf, List.getElem?_map, preorder_map_getElem_one C.enc _ _ p cs hp]
      simp only [Option.map_some, Option.getD_some, hblank, hb]
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => Bool.noConfusion h⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
