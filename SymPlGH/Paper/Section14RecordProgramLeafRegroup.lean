module

public import SymPlGH.Paper.Section14RecordProgramLeafRot
public import SymPlGH.Paper.Section14RecordProgramFormsEmit

/-!
# The regrouping of the box of a closed tree by a machine (proof of Lemma 14.23)

The nodes of the duals of a list of nodes with passages (`slRegroupNodes`) are, entry by entry, the node itself or
the next node written after the earlier duals (`slRegroupNodes_fst`, `slRegroupNodes_snd`); the identity on their
strings (`slIdents`) is the identities followed by the tensors, innermost first (`slIdents_eq`). So the regrouping
of a box (`slRegroup`) and its nodes for the first entries (`slRegroupV`) are machines (`slRegroupP`, `slRegroupVP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run eqP eqP_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run takeP takeP_run filterWithProgram filterWithProgram_run
  revProgram revProgram_run dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  subP subP_run isNatProgram isNatProgram_run notP notP_run)

/-! ## Closed forms -/

theorem rg_mapIdx_pair_cons {α : Type} (a : α) (l : List α) :
    ((a :: l).mapIdx fun k t => (k, t)) = (0, a) :: (l.mapIdx fun k t => (k, t)).map fun p => (p.1 + 1, p.2) := by
  rw [List.mapIdx_cons]
  congr 1
  apply List.ext_getElem (by simp); intro n h₁ h₂; simp

theorem slRegroupNodes_snd : ∀ (ws : WordProgram) (cs : List (ℕ × Bool)),
    (slRegroupNodes ws cs).2 = ws ++ (cs.filter fun y => !y.2).map fun y => .dual y.1
  | _, [] => by simp [slRegroupNodes]
  | ws, x :: xs => by
    rw [slRegroupNodes, slRegroupNodes_snd _ xs]
    cases h : x.2 <;> simp [slNearNode, h]

theorem slRegroupNodes_fst : ∀ (ws : WordProgram) (cs : List (ℕ × Bool)),
    (slRegroupNodes ws cs).1 = (cs.mapIdx fun k x => (k, x)).map fun p =>
      if p.2.2 then p.2.1 else ws.length + ((cs.take p.1).filter fun y => !y.2).length
  | _, [] => rfl
  | ws, x :: xs => by
    rw [slRegroupNodes]; dsimp only; rw [slRegroupNodes_fst _ xs, rg_mapIdx_pair_cons, List.map_cons, List.map_map]
    cases h : x.2
    · simp only [slNearNode, h, Bool.false_eq_true, if_false, List.take_zero, List.filter_nil, List.length_nil,
        Nat.add_zero, List.length_append, List.length_singleton]
      congr 1; congr 1; funext p
      simp [List.take_succ_cons, h]
      split_ifs <;> ring
    · simp only [slNearNode, h, if_true]
      congr 1; congr 1; funext p
      simp [List.take_succ_cons, List.filter_cons, h]

/-- The tensors of the identities on `n` nodes, innermost first, from the address `g`. -/
def slTensors (g n : ℕ) : List ENode :=
  ((List.range (n - 1)).reverse).map fun i => .mtensor (g + i) (g + 2 * n - 3 - i)

theorem slIdents_eq : ∀ (g : ℕ) (qs : List ℕ), slIdents g qs = qs.map ENode.ident ++ slTensors g qs.length
  | _, [] => rfl
  | g, [q] => by simp [slIdents, slTensors]
  | g, q :: q' :: qs => by
    rw [slIdents, slIdents_eq (g + 1) (q' :: qs)]
    have hl : ((q' :: qs).map ENode.ident ++ slTensors (g + 1) (q' :: qs).length).length = 2 * qs.length + 1 := by
      simp [slTensors]; omega
    rw [hl]
    simp only [List.map_cons, List.length_cons, List.cons_append, List.append_assoc, List.cons.injEq, true_and]
    congr 1
    unfold slTensors
    rw [show qs.length + 1 + 1 - 1 = qs.length + 1 by omega, show qs.length + 1 - 1 = qs.length by omega,
      List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_reverse, List.map_reverse, List.map_map]
    simp only [List.map_cons, List.map_nil]
    congr 1
    · congr 1
      apply List.map_congr_left; intro i hi
      simp only [Function.comp_apply]
      congr 1 <;> omega

theorem slIdents_length (g : ℕ) (qs : List ℕ) : (slIdents g qs).length = qs.length + (qs.length - 1) := by
  simp [slIdents_eq, slTensors]

/-! ## Machines -/

section Machines

variable {J : Type} {eJ : BitEncoding J}

/-- **The nodes of the duals of a list of nodes with passages** (`slRegroupNodes`, first part). -/
def rgNodesP (ws : Program J WordProgram eJ programBits) (cs : Program J (List (ℕ × Bool)) eJ itemsBits) :
    Program J (List ℕ) eJ LNB :=
  let e : Program ((ℕ × (ℕ × Bool)) × J) (ℕ × (ℕ × Bool)) (prodBitEncoding (prodBitEncoding NB strItemBits) eJ)
    (prodBitEncoding NB strItemBits) := entProgram _
  let x := (projectSecond NB strItemBits).comp e
  mapWithProgram (enumProgram cs) (ifProgram ((projectSecond NB BB).comp x) ((projectFirst NB BB).comp x)
    (addP (lengthProgram (inProgram ws)) (lengthProgram (filterWithProgram (takeP ((projectFirst NB strItemBits).comp e) (inProgram cs))
      (notP ((projectSecond NB BB).comp (entProgram strItemBits)))))))

theorem rgNodesP_run (ws : Program J WordProgram eJ programBits) (cs : Program J (List (ℕ × Bool)) eJ itemsBits)
    (j : J) : (rgNodesP ws cs).run j = (slRegroupNodes (ws.run j) (cs.run j)).1 := by
  rw [slRegroupNodes_fst]
  simp only [rgNodesP, mapWithProgram_run, enumProgram_run]
  congr 1; funext p
  simp only [ifProgram_run, Program.comp_run, Function.comp_apply, projectSecond_run, projectFirst_run, entProgram_run, addP_run,
    lengthProgram_run, inProgram_run, filterWithProgram_run, takeP_run, notP_run]

/-- **The program with the duals written** (`slRegroupNodes`, second part). -/
def rgProgP (ws : Program J WordProgram eJ programBits) (cs : Program J (List (ℕ × Bool)) eJ itemsBits) :
    Program J WordProgram eJ programBits :=
  appP ws (flatMapWithProgram cs (ifProgram ((projectSecond NB BB).comp (entProgram strItemBits)) (constant _ _ [])
    (singleProgram (dualNodeP ((projectFirst NB BB).comp (entProgram strItemBits))))))

theorem rgProgP_run (ws : Program J WordProgram eJ programBits) (cs : Program J (List (ℕ × Bool)) eJ itemsBits)
    (j : J) : (rgProgP ws cs).run j = (slRegroupNodes (ws.run j) (cs.run j)).2 := by
  rw [slRegroupNodes_snd]
  simp only [rgProgP, appP_run, flatMapWithProgram_run]
  congr 1
  induction cs.run j with
  | nil => rfl
  | cons y l ih =>
    rw [List.flatMap_cons, ih]
    cases h : y.2 <;> simp [h]

/-- **The identity on the strings of a list of nodes** from `g` (`slIdents`). -/
def rgIdentsP (g : Program J ℕ eJ NB) (qs : Program J (List ℕ) eJ LNB) : Program J (List ENode) eJ (listBitEncoding enodeBits) :=
  appP (mapWithProgram qs (identP (entProgram NB)))
    (mapWithProgram (revProgram (indicesP (dropP (natProgram 1) qs))) (mtensorP (addP (inProgram g) (entProgram NB))
      (subP (subP (addP (inProgram g) (addP (lengthProgram (inProgram qs)) (lengthProgram (inProgram qs)))) (natProgram 3)) (entProgram NB))))

theorem rgIdentsP_run (g : Program J ℕ eJ NB) (qs : Program J (List ℕ) eJ LNB) (j : J) :
    (rgIdentsP g qs).run j = slIdents (g.run j) (qs.run j) := by
  rw [slIdents_eq]
  simp only [rgIdentsP, appP_run, mapWithProgram_run, identP_run, entProgram_run, revProgram_run, indicesP_run, dropP_run, natProgram_run,
    List.length_drop, slTensors]
  congr 1
  apply List.map_congr_left; intro i _
  simp only [mtensorP_run, addP_run, inProgram_run, entProgram_run, subP_run, natProgram_run, lengthProgram_run]
  congr 1; omega

/-- **The regrouping of a box** along a list of entries (`slRegroup`). -/
def slRegroupP (cs : Program J (List (ℕ × Bool)) eJ itemsBits) (rf : Program J (Record × BVForm) eJ rfBits) :
    Program J (Record × BVForm) eJ rfBits :=
  let r := (projectFirst recordData bvformBits).comp rf
  let f := (projectSecond recordData bvformBits).comp rf
  let qs := rgNodesP (programP r) cs
  let g := lengthProgram (exprsP r)
  let n₁ := addP (lengthProgram cs) (subP (lengthProgram cs) (natProgram 1))
  ifProgram (isNatProgram (lengthProgram cs) 0) rf
    ((pushP (withProgramP r (rgProgP (programP r) cs))
      (appP (appP (rgIdentsP g qs) (rgIdentsP (addP g n₁) qs))
        (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (mcompP (fMapP f) (subP (addP g n₁) (natProgram 1)))
          (singleProgram (mcompP (fNodeP f) (subP (addP (addP g n₁) n₁) (natProgram 1))))))).fanout
      (bvformP (addP (addP (addP g n₁) n₁) (natProgram 1)) (fRightP f) (fLeftP f) (addP (addP g n₁) n₁)))

theorem slRegroupP_run (cs : Program J (List (ℕ × Bool)) eJ itemsBits) (rf : Program J (Record × BVForm) eJ rfBits)
    (j : J) : (slRegroupP cs rf).run j = slRegroup (cs.run j) (rf.run j) := by
  unfold slRegroup
  by_cases h : cs.run j = []
  · simp [slRegroupP, h]
  · have hl : (cs.run j).length ≠ 0 := by simpa using h
    have hn : ((slRegroupNodes (rf.run j).1.program (cs.run j)).1).length = (cs.run j).length := by
      rw [slRegroupNodes_fst]; simp
    simp only [slRegroupP, ifProgram_run, isNatProgram_run, lengthProgram_run, hl, decide_false, Bool.false_eq_true, if_false, h,
      Program.fanout_run, pushP_run, withProgramP_run, rgProgP_run, programP_run, Program.comp_run,
      Function.comp_apply, projectFirst_run, appP_run, rgIdentsP_run, rgNodesP_run, addP_run, exprsP_run,
      subP_run, natProgram_run, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, mcompP_run, fMapP_run, singleProgram_run, fNodeP_run, projectSecond_run,
      bvformP_run, fRightP_run, fLeftP_run, slIdents_length, hn]

/-- **The nodes of the regrouped box for the first `k` entries** (`slRegroupV`). -/
def slRegroupVP (ws : Program J WordProgram eJ programBits) (cs : Program J (List (ℕ × Bool)) eJ itemsBits)
    (k : Program J ℕ eJ NB) : Program J (List (ℕ × Bool)) eJ itemsBits :=
  mapWithProgram (takeP k (revProgram (rgNodesP ws cs))) ((entProgram NB).fanout (constant _ BB true))

theorem slRegroupVP_run (ws : Program J WordProgram eJ programBits) (cs : Program J (List (ℕ × Bool)) eJ itemsBits)
    (k : Program J ℕ eJ NB) (j : J) :
    (slRegroupVP ws cs k).run j = slRegroupV (ws.run j) (cs.run j) (k.run j) := by
  simp [slRegroupVP, slRegroupV, rgNodesP_run]

end Machines

end SymPlGH.Paper.Section14Record
