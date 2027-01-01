module

public import SymPlGH.Paper.Section14RecordProgramOpsRerootRun
public import SymPlGH.Paper.Section14RecordMoveShaded

/-!
# The keys on the path to a corner leaf by a machine (proof of Lemma 14.23)

The keys of the crossings on the path from the root of a tree to its corner leaf `k` (`RTree.sbPathKeys`) are a fold
of the tree (`pkTree`): each node gives whether the leaf `k` lies below it and the keys on the path to it; an
equality tensor takes the first further leg holding the leaf. The fold keeps its bounds (`pkGood`): the keys are keys
of the tree, at most as many as the steps. So its machine (`pathKeysP`) computes the keys on every input
(`pathKeysP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run idxOfProgram idxOfProgram_run eqP eqP_run mapWithProgram
  mapWithProgram_run entProgram entProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run ltP ltP_run)

/-- A value of the fold of the path: whether the leaf lies below, and the keys on the path to it. -/
abbrev PkV := Bool × List ℕ

/-- The rule at an equality tensor: the first further leg holding the leaf. -/
def pkEqF (vs : List PkV) : PkV :=
  if vs.findIdx (fun v => v.1) < vs.length then (true, (vs.getD (vs.findIdx fun v => v.1) (false, [])).2)
  else (false, [])

/-- The rule at a crossing. -/
def pkCrossF (key : ℕ) (v : PkV) : PkV := if v.1 then (true, key :: v.2) else (false, [])

mutual
/-- **The fold of the path to the corner leaf `k`.** -/
def pkTree (k : ℕ) : RTree → PkV
  | .equality cs => pkEqF (pkForest k cs)
  | .crossing key _ _ c => pkCrossF key (pkTree k c)
  | .readout _ _ _ _ => (false, [])
  | .corner c => (decide (c = k), [])

/-- The folds of the further legs. -/
def pkForest (k : ℕ) : RForest → List PkV
  | .nil => []
  | .cons t rest => pkTree k t :: pkForest k rest
end

theorem pkEqF_cons_true (v : PkV) (vs : List PkV) (h : v.1 = true) : pkEqF (v :: vs) = (true, v.2) := by
  simp [pkEqF, List.findIdx_cons, h]

theorem pkEqF_cons_false (v : PkV) (vs : List PkV) (h : v.1 = false) : pkEqF (v :: vs) = pkEqF vs := by
  have e : (v :: vs).findIdx (fun v => v.1) = vs.findIdx (fun v => v.1) + 1 := by
    simp [List.findIdx_cons, h]
  unfold pkEqF
  rw [e]
  simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getD_cons_succ]

mutual
/-- **The fold of the path is the keys on the path.** -/
theorem pkTree_eq (k : ℕ) : ∀ t : RTree, pkTree k t = (decide (k ∈ t.cornerNames), t.sbPathKeys k)
  | .equality cs => by
      rw [pkTree, pkForest_eq k cs]
      rfl
  | .crossing key p inv c => by
      rw [pkTree, pkTree_eq k c]
      by_cases h : k ∈ c.cornerNames <;> simp [pkCrossF, h, RTree.sbPathKeys, RTree.cornerNames]
  | .readout key m p d => by simp [pkTree, RTree.sbPathKeys, RTree.cornerNames]
  | .corner c => by
      simp only [pkTree, RTree.sbPathKeys, RTree.cornerNames, List.mem_singleton]
      by_cases h : c = k
      · subst h; simp
      · simp [h, show ¬ k = c from fun e => h e.symm]

theorem pkForest_eq (k : ℕ) : ∀ cs : RForest, pkEqF (pkForest k cs) = (decide (k ∈ cs.cornerNames), cs.sbPathKeys k)
  | .nil => by simp [pkForest, pkEqF, RForest.cornerNames, RForest.sbPathKeys]
  | .cons t rest => by
      rw [pkForest, pkTree_eq k t]
      by_cases h : k ∈ t.cornerNames
      · rw [pkEqF_cons_true _ _ (by simp [h])]
        simp [RForest.cornerNames, RForest.sbPathKeys, h]
      · rw [pkEqF_cons_false _ _ (by simp [h]), pkForest_eq k rest]
        simp [RForest.cornerNames, RForest.sbPathKeys, h]
end

/-! ## The machines of the rules -/

/-- The encoding of a value of the fold of the path. -/
abbrev pkVBits : BitEncoding PkV := prodBitEncoding BB LNB

/-- The machine of the rule at an equality tensor. -/
def pkEqP : Program (List PkV × ℕ) (PkV × ℕ) (prodBitEncoding (listBitEncoding pkVBits) NB)
    (prodBitEncoding pkVBits NB) :=
  let e := prodBitEncoding (listBitEncoding pkVBits) NB
  let vs : Program _ (List PkV) e (listBitEncoding pkVBits) := projectFirst _ NB
  let j : Program _ ℕ e NB := idxOfProgram (natProgram 1) (mapWithProgram vs (ifProgram ((projectFirst BB LNB).comp (entProgram pkVBits))
    (natProgram 1) (natProgram 0)))
  (ifProgram (ltP j (lengthProgram vs))
    ((constant _ BB true).fanout ((projectSecond BB LNB).comp (getDP j vs (false, []))))
    (constant _ pkVBits (false, []))).fanout (projectSecond _ NB)

theorem pkEqP_run (vs : List PkV) (s : ℕ) : pkEqP.run (vs, s) = (pkEqF vs, s) := by
  have hj : (vs.map fun v => if v.1 then 1 else 0).idxOf 1 = vs.findIdx fun v => v.1 :=
    (findIdx_eq_idxOf_ones _ vs).symm
  simp only [pkEqP, Program.fanout_run, ifProgram_run, ltP_run, idxOfProgram_run, natProgram_run, mapWithProgram_run, entProgram_run,
    lengthProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, constant_run, getDP_run]
  have hm : (vs.map fun v : PkV => if v.1 = true then 1 else 0) = vs.map fun v => if v.1 then 1 else 0 := rfl
  rw [hm, hj]
  unfold pkEqF
  split_ifs <;> simp_all

/-- The machine of the rule at a crossing. -/
def pkCrossP : Program ((ℕ × ℕ × Bool) × PkV × ℕ) (PkV × ℕ)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) (prodBitEncoding pkVBits NB))
    (prodBitEncoding pkVBits NB) :=
  let e := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) (prodBitEncoding pkVBits NB)
  let key : Program _ ℕ e NB := (projectFirst NB _).comp (projectFirst _ _)
  let v : Program _ PkV e pkVBits := (projectFirst pkVBits NB).comp (projectSecond _ _)
  (ifProgram ((projectFirst BB LNB).comp v)
    ((constant _ BB true).fanout (SymPlGH.Evaluation.Odd.Record.EvenProg.consP key ((projectSecond BB LNB).comp v)))
    (constant _ pkVBits (false, []))).fanout ((projectSecond pkVBits NB).comp (projectSecond _ _))

theorem pkCrossP_run (f : ℕ × ℕ × Bool) (v : PkV) (s : ℕ) : pkCrossP.run (f, v, s) = (pkCrossF f.1 v, s) := by
  obtain ⟨h, l⟩ := v
  cases h <;> simp [pkCrossP, pkCrossF]

/-- The machine of the rule at a readout leaf. -/
def pkReadoutP : Program ((ℕ × ℕ × ℕ × ℕ) × ℕ) (PkV × ℕ)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) NB)
    (prodBitEncoding pkVBits NB) :=
  (constant _ pkVBits (false, [])).fanout (projectSecond _ NB)

/-- The machine of the rule at a corner leaf. -/
def pkCornerP : Program (ℕ × ℕ) (PkV × ℕ) (prodBitEncoding NB NB) (prodBitEncoding pkVBits NB) :=
  ((eqP (projectFirst NB NB) (projectSecond NB NB)).fanout (constant _ LNB [])).fanout (projectSecond NB NB)

/-- **The fold of the path**, with its machines; the name of the leaf is the threaded state. -/
def pkAlg : FoldAlg PkV ℕ pkVBits NB where
  v₀ := (false, [])
  eqP := pkEqP
  crossProgram := pkCrossP
  readoutP := pkReadoutP
  cornerP := pkCornerP

mutual
theorem pkAlg_tree (k : ℕ) : ∀ t : RTree, pkAlg.tree t k = (pkTree k t, k)
  | .equality cs => by
      rw [FoldAlg.tree, pkAlg_forest k cs]
      show pkEqP.run _ = _
      rw [pkEqP_run]; rfl
  | .crossing key p inv c => by
      rw [FoldAlg.tree, pkAlg_tree k c]
      show pkCrossP.run _ = _
      rw [pkCrossP_run]; rfl
  | .readout key m p d => by simp [FoldAlg.tree, pkAlg, pkReadoutP, pkTree]
  | .corner c => by
      simp only [FoldAlg.tree, pkAlg, pkCornerP, pkTree, Program.fanout_run, eqP_run, projectFirst_run,
        projectSecond_run, constant_run]
      congr 2

theorem pkAlg_forest (k : ℕ) : ∀ cs : RForest, pkAlg.forest cs k = (pkForest k cs, k)
  | .nil => rfl
  | .cons t rest => by
      simp only [FoldAlg.forest, pkAlg_tree k t, pkAlg_forest k rest, pkForest]
end

/-! ## The bounds -/

/-- **The fold of the path keeps its bounds**: its keys are keys of the tree. -/
theorem pkGood (M k : ℕ) :
    pkAlg.FoldGood M (fun _ v => ∀ y ∈ v.2, y ≤ M) (fun _ s => s = k) (fun v => v.2.length) 1 where
  monoV := fun _ _ h => h
  monoS := fun _ _ h => h
  v₀ := fun _ => by simp [pkAlg]
  eq := by
    intro n vs s hv hs
    subst hs
    refine ⟨?_, by show (pkEqP.run _).2 = _; rw [pkEqP_run]⟩
    show ∀ y ∈ (pkEqP.run (vs, s)).1.2, y ≤ M
    rw [pkEqP_run]
    unfold pkEqF
    split_ifs with hj
    · intro y hy
      have hm : vs.getD (vs.findIdx fun v => v.1) (false, []) ∈ vs := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      exact hv _ hm y hy
    · simp
  cross := by
    intro n f v s hf1 _ hv hs
    subst hs
    refine ⟨?_, by show (pkCrossP.run _).2 = _; rw [pkCrossP_run]⟩
    show ∀ y ∈ (pkCrossP.run (f, v, s)).1.2, y ≤ M
    rw [pkCrossP_run]
    unfold pkCrossF
    split_ifs
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hf1
      · exact hv y hy
    · simp
  readout := by
    intro n f s _ _ _ _ hs
    subst hs
    exact ⟨by simp [pkAlg, pkReadoutP], by simp [pkAlg, pkReadoutP]⟩
  corner := by
    intro n c s _ hs
    subst hs
    exact ⟨by simp [pkAlg, pkCornerP], by simp [pkAlg, pkCornerP]⟩
  μv₀ := by simp [pkAlg]
  μeq := by
    intro n vs s _ _
    show (pkEqP.run (vs, s)).1.2.length ≤ _
    rw [pkEqP_run]
    unfold pkEqF
    split_ifs with hj
    · have hm : (vs.getD (vs.findIdx fun v => v.1) (false, [])) ∈ vs := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun v : PkV => v.2.length) hm)
      simp only at this ⊢
      omega
    · simp
  μcross := by
    intro n f v s _ _
    show (pkCrossP.run (f, v, s)).1.2.length ≤ _
    rw [pkCrossP_run]
    unfold pkCrossF
    split_ifs <;> simp
  μreadout := by intro f s; simp [pkAlg, pkReadoutP]
  μcorner := by intro x s; simp [pkAlg, pkCornerP]

/-- The bound of the bits of a value or state of the fold of the path. -/
def pkB (Y : ℕ) : ℕ := 2 * 1 + 1 + 2 * (Y * (Y + 1) + 1) + Y

theorem pk_budget_poly (Y : ℕ) (hY : 1 ≤ Y) :
    2 * (2 * (Y * (Y + 1) + 1)) + 1 +
      (2 * (2 * (Y * (16 * (Y + 1) + 2 * (Y * (pkB Y + 1) + 1) + 8 + 1) + 1)) + 1 +
        (2 * (pkB Y + 1) + 1 + pkB Y)) ≤ 10 ^ 6 * Y ^ 4 := by
  have h1 : 1 ≤ Y ^ 4 := Nat.one_le_pow _ _ hY
  have h2 : Y ≤ Y ^ 4 := by simpa using Nat.pow_le_pow_right hY (show 1 ≤ 4 by omega)
  have h3 : Y ^ 2 ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by omega)
  have h4 : Y ^ 3 ≤ Y ^ 4 := Nat.pow_le_pow_right hY (by omega)
  unfold pkB
  ring_nf
  omega

/-- **The machine of the fold of the path.** -/
def pkTreeP : Program (RTree × ℕ) (PkV × ℕ) (FoldAlg.foldTreeInBits NB) (prodBitEncoding pkVBits NB) :=
  pkAlg.treeP 0 (10 ^ 14) 4

theorem pkTreeP_run (t : RTree) (k : ℕ) : pkTreeP.run (t, k) = (pkTree k t, k) := by
  set sz := (FoldAlg.foldTreeInBits NB).size (t, k) with hsz
  set M := t.code.foldr max 0 + 1 with hM
  set Y := 100 * (sz + 1) with hY
  have hsz' : sz = 2 * LNB.size t.code + 1 + NB.size k := by
    simp only [hsz, FoldAlg.foldTreeInBits, prodBitEncoding_size]; rfl
  have hL : t.code.length ≤ LNB.size t.code := length_le_listBitEncodingSize natBitEncoding t.code
  have hm : Nat.size (t.code.foldr max 0) ≤ sz := by
    rcases foldr_max_mem t.code with h | h
    · rw [h]; simp
    · have := elementSize_le_listBitEncodingSize natBitEncoding h
      rw [natBitEncoding_size_eq_natSize] at this
      change Nat.size _ ≤ LNB.size t.code at this
      omega
  have hMs : Nat.size M ≤ sz + 1 := by
    show Nat.size (t.code.foldr max 0 + 1) ≤ sz + 1
    have := natSize_add_le (t.code.foldr max 0) 1
    have : Nat.size 1 = 1 := by decide
    omega
  have hrun := pkAlg.treeP_run 0 (10 ^ 14) 4 t k M (pkB Y) (pkGood M k) rfl (by omega)
    (fun y hy => (le_foldr_max_nat hy).trans (by omega))
    (fun n hn v hv hμ => by
      have hlen : v.2.length ≤ Y := by omega
      have hz := lnb_size_le_bits (l := v.2) (Z := Y) fun y h => (Nat.size_le_size (hv y h)).trans (by omega)
      have : v.2.length * (Y + 1) ≤ Y * (Y + 1) := Nat.mul_le_mul_right _ hlen
      simp only [pkVBits, prodBitEncoding_size, boolBitEncoding_size, pkB]
      omega)
    (fun n hn s' hs' => by
      rw [hs']
      show NB.size k ≤ pkB Y
      unfold pkB; omega)
    (by
      have hb4 := pk_budget_poly Y (by omega)
      have hst : FoldAlg.foldStateBound M t.code.length (pkB Y) ≤
          2 * (2 * (Y * (Y + 1) + 1)) + 1 +
            (2 * (2 * (Y * (16 * (Y + 1) + 2 * (Y * (pkB Y + 1) + 1) + 8 + 1) + 1)) + 1 +
              (2 * (pkB Y + 1) + 1 + pkB Y)) := by
        unfold FoldAlg.foldStateBound
        have hl : t.code.length ≤ Y := by omega
        have hs : Nat.size M ≤ Y := by omega
        gcongr
      have e : 10 ^ 6 * Y ^ 4 = 10 ^ 14 * (sz + 1) ^ 4 := by rw [hY]; ring
      rw [← hsz]
      omega)
  rw [pkTreeP, hrun, pkAlg_tree]

/-- **The machine of the keys on the path to a corner leaf.** -/
def pathKeysP : Program (RTree × ℕ) (List ℕ) (FoldAlg.foldTreeInBits NB) LNB :=
  (projectSecond BB LNB).comp ((projectFirst pkVBits NB).comp pkTreeP)

theorem pathKeysP_run (t : RTree) (k : ℕ) : pathKeysP.run (t, k) = t.sbPathKeys k := by
  simp only [pathKeysP, Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run, pkTreeP_run,
    pkTree_eq]

end SymPlGH.Paper.Section14Record
