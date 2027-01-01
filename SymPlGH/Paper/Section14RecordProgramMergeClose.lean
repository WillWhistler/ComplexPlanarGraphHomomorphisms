module

public import SymPlGH.Paper.Section14RecordProgramMergeContent

/-!
# The merge with the dead root closed, by a machine (proof of Theorem 14.10, `The diagram`)

The leaves of a tree are counted by a list read off it (`mcLeavesP`); the dead root crossing is closed in the merged face
(`rootCloseOpP`); `mergeCloseRootP` computes `Record.mergeCloseRoot` on every record of the shape of the run
(`mergeCloseRootP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run eqP eqP_run filterWithProgram filterWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  notP notP_run subP subP_run ltP ltP_run isNatProgram isNatProgram_run)

/-! ## Leaves -/

/-- The rules of the leaves of a tree: one entry for each leaf. -/
def leavesRules : ListRules ℕ NB where
  pre := constant _ _ []
  suf := constant _ _ []
  readout := constant _ _ [0]
  corner := constant _ _ [0]
  cX := 1
  pre_len := fun _ => by simp
  suf_len := fun _ => by simp
  readout_len := fun _ => by simp
  corner_len := fun _ => by simp
  pre_size := fun M f _ _ x hx => by simp at hx
  suf_size := fun M f _ _ x hx => by simp at hx
  readout_size := fun M f _ _ _ _ x hx => by simp at hx; subst hx; simp [natBitEncoding_size_eq_natSize]
  corner_size := fun M c _ x hx => by simp at hx; subst hx; simp [natBitEncoding_size_eq_natSize]

mutual
theorem leavesRules_tree : ∀ t : RTree, (leavesRules.ltree t).length = t.leaves
  | .equality cs => by rw [ListRules.ltree, leavesRules_forest cs]; rfl
  | .crossing key p inv c => by rw [ListRules.ltree, List.length_append, List.length_append, leavesRules_tree c];
                                 simp [leavesRules, RTree.leaves]
  | .readout key k p d => by simp [ListRules.ltree, leavesRules, RTree.leaves]
  | .corner c => by simp [ListRules.ltree, leavesRules, RTree.leaves]

theorem leavesRules_forest : ∀ cs : RForest, (leavesRules.lforest cs).length = cs.leaves
  | .nil => rfl
  | .cons t rest => by
    rw [ListRules.lforest, List.length_append, leavesRules_tree t, leavesRules_forest rest]; rfl
end

/-- **The leaves of a tree.** -/
def mcLeavesP {J : Type} {eJ : BitEncoding J} (t : Program J RTree eJ rtreeBits) : Program J ℕ eJ NB :=
  lengthProgram (leavesRules.ltreeP.comp t)

@[simp] theorem mcLeavesP_run {J : Type} {eJ : BitEncoding J} (t : Program J RTree eJ rtreeBits) (j : J) :
    (mcLeavesP t).run j = (t.run j).leaves := by
  simp [mcLeavesP, Program.comp_run, ListRules.ltreeP_run, leavesRules_tree]

/-! ## The dead root -/

section Close

variable {J : Type} {eJ : BitEncoding J}

/-- **The dead root crossing closed** (`Record.rootCloseOp`). -/
def rootCloseOpP (r : Program J Record eJ recordData) (fi pos v : Program J ℕ eJ NB)
    (ρ : Program J (ℕ × ℕ × Bool) eJ chainEntryBits) : Program J Record eJ recordData :=
  let key := (projectFirst NB _).comp ρ
  let p := (projectFirst NB BB).comp ((projectSecond NB _).comp ρ)
  let inv := (projectSecond NB BB).comp ((projectSecond NB _).comp ρ)
  let r₁ := closeStepFP.comp (r.fanout (fi.fanout (pos.fanout (p.fanout (notP inv)))))
  let fc : Program ((List ℕ × List (List RItem) × ℕ) × J) (List ℕ × List (List RItem) × ℕ)
    (prodBitEncoding faceBits eJ) faceBits := entProgram _
  let vt : Program ((ℕ × RTree) × J) (ℕ × RTree) (prodBitEncoding vtreeBits eJ) vtreeBits := entProgram _
  recordP (graphP r₁)
    (mapWithProgram (vertexTreesP r₁) (ifProgram (eqP ((projectFirst NB rtreeBits).comp vt) (inProgram v))
      (((projectFirst NB rtreeBits).comp vt).fanout (constant _ rtreeBits (.equality .nil))) vt))
    (stretchesP r₁)
    (mapWithProgram (facesP r₁) ((faceDartsP fc).fanout (Program.fanout (mapWithProgram (faceEntriesP fc)
        (filterWithProgram (entProgram (listBitEncoding ritemBits)) (notP (eqP (itKeyP (entProgram ritemBits)) (inProgram (inProgram (inProgram key)))))))
      (faceContentP fc))))
    (programP r₁) (exprsP r₁) (formsP r₁) (qP r₁)

theorem rootCloseOpP_run (r : Program J Record eJ recordData) (fi pos v : Program J ℕ eJ NB)
    (ρ : Program J (ℕ × ℕ × Bool) eJ chainEntryBits) (j : J) :
    (rootCloseOpP r fi pos v ρ).run j = (r.run j).rootCloseOp (fi.run j) (pos.run j) (v.run j) (ρ.run j) := by
  unfold Record.rootCloseOp
  simp only [rootCloseOpP, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run, facesP_run, programP_run,
    exprsP_run, formsP_run, qProgram_run, Program.comp_run, Function.comp_apply, Program.fanout_run, closeStepFP_run,
    projectFirst_run, projectSecond_run, notP_run, mgClose_eq_sbClose, mapWithProgram_run]
  congr 1
  · apply List.map_congr_left; intro w _
    simp only [ifProgram_run, eqP_run, Program.comp_run, Function.comp_apply, projectFirst_run, entProgram_run, inProgram_run,
      Program.fanout_run, constant_run]
    by_cases hw : w.1 = v.run j <;> simp [hw]
  · apply List.map_congr_left; intro f _
    simp only [Program.fanout_run, faceDartsP_run, entProgram_run, mapWithProgram_run, faceEntriesP_run, faceContentP_run,
      filterWithProgram_run, notP_run, eqP_run, itKeyP_run, inProgram_run, Program.comp_run, Function.comp_apply,
      projectFirst_run]
    congr 2

end Close

/-! ## The merge with the dead root closed -/

section Root

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale)
variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (i : Program I ℕ eI NB)
  (vis : Program I Bool eI BB)

/-- The face of the merged content after the disk is removed. -/
def mgFaceAfterP : Program I ℕ eI NB :=
  ifProgram (ltP (faceIdxP r i) (faceIdxP r (mgKzP r i))) (subP (faceIdxP r (mgKzP r i)) (natProgram 1)) (faceIdxP r (mgKzP r i))

/-- **The merge with the dead root closed** (`Record.mergeCloseRoot`). -/
def mergeCloseRootP : Program I Record eI recordData :=
  let ρ := (optionGetD chainEntryBits (0, 0, false)).comp (mgRootP r i vis)
  let key := (projectFirst NB _).comp ρ
  let p := (projectFirst NB BB).comp ((projectSecond NB _).comp ρ)
  ifProgram (mtAndP ((optionIsSome _).comp (mgRootP r i vis))
      (isNatProgram (mcLeavesP (dropAtP (constant _ BB true) (mbCnameP r (mgKzP r i)) (mgTreeXP r i))) 0))
    (rootCloseOpP (mergeOpP M r i vis) (mgFaceAfterP r i) (pairsLenP (programP r) (mgPairsP r (mgUP r i)))
      (ubRankP r i (mgKzP r i))
      (key.fanout (p.fanout ((projectSecond NB BB).comp (itemPairP r (ritemP key (constant _ _ (some true)) p))))))
    (mergeOpP M r i vis)

theorem mergeCloseRootP_run (j : I) (h : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (mergeCloseRootP M r i vis).run j = (r.run j).mergeCloseRoot ops (i.run j) (vis.run j) := by
  simp only [mergeCloseRootP, ifProgram_run, mtAndP_run, Program.comp_run, optionIsSome_run,
    mgRootP_run, isNatProgram_run, mcLeavesP_run, dropAtP_run, constant_run, mbCnameP_run, mgKzP_run r i j h,
    mgTreeXP_run]
  rcases e : (r.run j).mgRoot (i.run j) (vis.run j) with _ | ρ
  · rw [Record.mergeCloseRoot_live _ _ _ _ (fun ρ hρ => by rw [e] at hρ; cases hρ)]
    simp [mergeOpP_run M r i vis j h]
  · by_cases hd : (((r.run j).mgTreeX (i.run j)).dropAt true ((r.run j).mgKzN (i.run j))).leaves = 0
    · rw [Record.mergeCloseRoot_dead _ _ _ _ e hd]
      have hd' : (((r.run j).mgTreeX (i.run j)).dropAt true ((r.run j).graph.cornerNames.getD
          ((r.run j).graph.mgKz (i.run j)) 0)).leaves = 0 := hd
      simp only [Option.isSome_some, Bool.true_and, hd', decide_true, if_true]
      rw [rootCloseOpP_run]
      simp only [mergeOpP_run M r i vis j h, mgFaceAfterP, ifProgram_run, ltP_run, faceIdxP_run, mgKzP_run r i j h,
        subP_run, natProgram_run, pairsLenP_run, programP_run, mgPairsP_run, mgUP_run r i j h, ubRankP_run,
        Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
        optionGetD_run, mgRootP_run, e, Option.getD_some, itemPairP_run, ritemP_run, constant_run]
      congr 1
      split_ifs <;> simp_all
    · rw [Record.mergeCloseRoot_live _ _ _ _ (fun ρ' hρ => by rw [e] at hρ; cases hρ; exact hd)]
      have hd' : ¬ (((r.run j).mgTreeX (i.run j)).dropAt true ((r.run j).graph.cornerNames.getD
          ((r.run j).graph.mgKz (i.run j)) 0)).leaves = 0 := hd
      simp only [Option.isSome_some, Bool.true_and, hd', decide_false, Bool.false_eq_true, ite_false]
      rw [mergeOpP_run M r i vis j h]

end Root

end SymPlGH.Paper.Section14Record
