module

public import SymPlGH.Paper.Section14RecordProgramLeafRot
public import SymPlGH.Paper.Section14RecordProgramOpsListFold
public import SymPlGH.Paper.Section14RecordProgramShadedStrings

/-!
# The contour of a tree without its stubs by a machine (proof of Lemma 14.23)

The contour of a tree with its crossings over trees without leaves removed (`RTree.clearStubs`) is a fold of the
tree (`csAlg`): with each subtree its contour after the removal and its number of leaves; a crossing over a subtree
without leaves gives nothing. `csContourP` computes it on every tree (`csContourP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run flatMapWithProgram
  flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run isNatProgram isNatProgram_run notP notP_run)

/-- A value of the fold: the contour and the number of leaves. -/
abbrev CsV := List (ℕ × Bool) × ℕ
abbrev csVBits : BitEncoding CsV := prodBitEncoding itemsBits NB

/-- **The fold of the contour without stubs.** -/
def csAlg : FoldAlg CsV ℕ csVBits NB where
  v₀ := ([], 0)
  eqP := ((flatMapWithProgram (projectFirst (listBitEncoding csVBits) NB)
      ((projectFirst itemsBits NB).comp (entProgram csVBits))).fanout
    (naturalListSum.comp (mapWithProgram (projectFirst (listBitEncoding csVBits) NB)
      ((projectSecond itemsBits NB).comp (entProgram csVBits))))).fanout (projectSecond _ NB)
  crossProgram :=
    let f : Program ((ℕ × ℕ × Bool) × CsV × ℕ) (ℕ × ℕ × Bool) _ _ := projectFirst _ _
    let v : Program ((ℕ × ℕ × Bool) × CsV × ℕ) CsV _ csVBits := (projectFirst csVBits NB).comp (projectSecond _ _)
    let p := (projectFirst NB BB).comp ((projectSecond NB _).comp f)
    let inv := (projectSecond NB BB).comp ((projectSecond NB _).comp f)
    (ifProgram (isNatProgram ((projectSecond itemsBits NB).comp v) 0) (constant _ csVBits ([], 0))
      ((SymPlGH.Evaluation.Odd.Record.EvenProg.consP (p.fanout (notP inv)) (appP ((projectFirst itemsBits NB).comp v) (singleProgram (p.fanout inv)))).fanout
        ((projectSecond itemsBits NB).comp v))).fanout ((projectSecond csVBits NB).comp (projectSecond _ _))
  readoutP :=
    ((singleProgram (((projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
      (projectFirst _ NB)))).fanout (constant _ BB false))).fanout (natProgram 1)).fanout (projectSecond _ NB)
  cornerP := (constant _ csVBits ([], 1)).fanout (projectSecond NB NB)

theorem RForest.clearStubs_contour : ∀ cs : RForest,
    cs.clearStubs.contour = (cs.trees.map fun t => t.clearStubs.contour).flatten
  | .nil => rfl
  | .cons t rest => by simp [RForest.clearStubs, RForest.contour, RForest.trees, RForest.clearStubs_contour rest]

theorem RForest.leaves_trees : ∀ cs : RForest, cs.leaves = (cs.trees.map RTree.leaves).sum
  | .nil => rfl
  | .cons t rest => by simp [RForest.leaves, RForest.trees, RForest.leaves_trees rest]

mutual
theorem csAlg_tree : ∀ (t : RTree) (s : ℕ), csAlg.tree t s = ((t.clearStubs.contour, t.leaves), s)
  | .equality cs, s => by
    rw [FoldAlg.tree, csAlg_forest cs s]
    simp only [csAlg, Program.fanout_run, flatMapWithProgram_run, Program.comp_run, Function.comp_apply,
      projectFirst_run, entProgram_run, naturalListSum_run, mapWithProgram_run, projectSecond_run]
    simp [RTree.clearStubs, RTree.contour, RForest.clearStubs_contour, RTree.leaves, RForest.leaves_trees,
      List.flatMap_map, List.flatMap_def, List.map_map, Function.comp_def]
  | .crossing key p inv c, s => by
    rw [FoldAlg.tree, csAlg_tree c s]
    simp only [csAlg, Program.fanout_run, ifProgram_run, isNatProgram_run, Program.comp_run, Function.comp_apply,
      projectSecond_run, projectFirst_run, constant_run, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, notP_run, appP_run, singleProgram_run]
    by_cases h : c.leaves = 0 <;> simp [h, RTree.clearStubs, RTree.contour, RTree.leaves, RForest.contour]
  | .readout key k p d, s => by simp [FoldAlg.tree, csAlg, RTree.clearStubs, RTree.contour, RTree.leaves]
  | .corner c, s => by simp [FoldAlg.tree, csAlg, RTree.clearStubs, RTree.contour, RTree.leaves]

theorem csAlg_forest : ∀ (cs : RForest) (s : ℕ),
    csAlg.forest cs s = (cs.trees.map fun t => (t.clearStubs.contour, t.leaves), s)
  | .nil, s => rfl
  | .cons t rest, s => by
    simp only [FoldAlg.forest, csAlg_tree t s, csAlg_forest rest s, RForest.trees, List.map_cons]
end

/-! ## The machine -/

/-- The bound of the entries of a value. -/
def CsQV (M : ℕ) (_ : ℕ) (v : CsV) : Prop := ∀ x ∈ v.1, x.1 ≤ M

/-- The measure of a value: its contour and its leaves. -/
def csμ (v : CsV) : ℕ := v.1.length + v.2

theorem csGood (M : ℕ) : csAlg.FoldGood M (CsQV M) (fun _ s => s = 0) csμ 2 where
  monoV := fun _ _ h => h
  monoS := fun _ _ h => h
  v₀ := fun _ x hx => by simp [csAlg] at hx
  eq := by
    intro n vs s hv hs
    refine ⟨fun x hx => ?_, by simpa [csAlg] using hs⟩
    simp only [csAlg, Program.fanout_run, flatMapWithProgram_run, Program.comp_run, Function.comp_apply,
      projectFirst_run, entProgram_run, List.mem_flatMap] at hx
    obtain ⟨v, hv', hx⟩ := hx
    exact hv v hv' x hx
  cross := by
    intro n f v s hf1 hf2 hv hs
    refine ⟨fun x hx => ?_, by simpa [csAlg] using hs⟩
    simp only [csAlg, Program.fanout_run, ifProgram_run, isNatProgram_run, Program.comp_run, Function.comp_apply,
      projectSecond_run, projectFirst_run, constant_run, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, notP_run, appP_run, singleProgram_run] at hx
    split_ifs at hx
    · simp at hx
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact hf2
      · exact hv x hx
      · exact hf2
  readout := by
    intro n f s h1 h2 h3 h4 hs
    refine ⟨fun x hx => ?_, by simpa [csAlg] using hs⟩
    simp [csAlg] at hx; subst hx; simpa using h3
  corner := by
    intro n x s _ hs
    exact ⟨fun y hy => by simp [csAlg] at hy, by simpa [csAlg] using hs⟩
  μv₀ := by simp [csAlg, csμ]
  μeq := by
    intro n vs s _ _
    simp only [csAlg, csμ, Program.fanout_run, flatMapWithProgram_run, Program.comp_run, Function.comp_apply,
      projectFirst_run, entProgram_run, naturalListSum_run, mapWithProgram_run, projectSecond_run, List.length_flatMap]
    have : ∀ l : List CsV, (l.map fun v => v.1.length).sum + (l.map fun v => v.2).sum =
        (l.map csμ).sum := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.sum_cons, csμ] at ih ⊢; omega
    have := this vs
    omega
  μcross := by
    intro n f v s _ _
    simp only [csAlg, csμ, Program.fanout_run, ifProgram_run, isNatProgram_run, Program.comp_run, Function.comp_apply,
      projectSecond_run, projectFirst_run, constant_run, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, notP_run, appP_run, singleProgram_run]
    split_ifs <;> simp <;> omega
  μreadout := by intro f s; simp [csAlg, csμ]
  μcorner := by intro x s; simp [csAlg, csμ]

/-- The bound of the bits of a value of the fold. -/
def csB (W : ℕ) : ℕ := 2 * (2 * (W * (2 * W + 4 + 1) + 1)) + 1 + W

theorem cs_budget_poly (W : ℕ) (hW : 1 ≤ W) :
    2 * (2 * (W * (W + 1) + 1)) + 1 +
      (2 * (2 * (W * (16 * (W + 1) + 2 * (W * (csB W + 1) + 1) + 8 + 1) + 1)) + 1 +
        (2 * (csB W + 1) + 1 + csB W)) ≤ 10 ^ 6 * W ^ 4 := by
  have h1 : 1 ≤ W ^ 4 := Nat.one_le_pow _ _ hW
  have h2 : W ≤ W ^ 4 := by simpa using Nat.pow_le_pow_right hW (show 1 ≤ 4 by omega)
  have h3 : W ^ 2 ≤ W ^ 4 := Nat.pow_le_pow_right hW (by omega)
  have h4 : W ^ 3 ≤ W ^ 4 := Nat.pow_le_pow_right hW (by omega)
  unfold csB
  ring_nf
  omega

/-- The budget of the machine of the contour without stubs. -/
def csA : ℕ := 10 ^ 6 * 200 ^ 4

/-- **The machine of the contour of a tree without its stubs.** -/
def csContourP : Program RTree (List (ℕ × Bool)) rtreeBits itemsBits :=
  (projectFirst itemsBits NB).comp ((projectFirst csVBits NB).comp
    ((csAlg.treeP 0 csA 4).comp ((Program.identity rtreeBits).fanout (constant _ NB 0))))

theorem strItem_size_le {W : ℕ} (x : ℕ × Bool) (h : Nat.size x.1 ≤ W) : strItemBits.size x ≤ 2 * W + 4 := by
  obtain ⟨p, b⟩ := x
  simp only [strItemBits, prodBitEncoding_size, natBitEncoding_size_eq_natSize]
  have : BB.size b ≤ 3 := by cases b <;> decide
  simp only at h
  omega

/-- **The machine computes the contour of every tree without its stubs.** -/
theorem csContourP_run (t : RTree) : csContourP.run t = t.clearStubs.contour := by
  set sz := (FoldAlg.foldTreeInBits NB).size (t, 0) with hsz
  set M := t.code.foldr max 0 + 1 with hM
  set W := 200 * (sz + 1) with hW
  have hsz' : sz = 2 * LNB.size t.code + 1 + NB.size 0 := by
    simp only [hsz, FoldAlg.foldTreeInBits, prodBitEncoding_size]; rfl
  have h0 : NB.size 0 = 0 := by rw [natBitEncoding_size_eq_natSize]; rfl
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
  have hrun := csAlg.treeP_run 0 csA 4 t 0 M (csB W) (csGood M) rfl (by omega)
    (fun y hy => (le_foldr_max_nat hy).trans (by omega))
    (fun n hn v hv hμ => by
      obtain ⟨l, k⟩ := v
      simp only [csμ] at hμ
      have hl : l.length ≤ W := by omega
      have hent := listBitEncoding_size_le strItemBits l (2 * W + 4) fun x hx =>
        strItem_size_le x ((Nat.size_le_size (hv x hx)).trans (by omega))
      have hk : NB.size k ≤ W := by
        rw [natBitEncoding_size_eq_natSize]; exact (natSize_le_self_nat k).trans (by omega)
      have : l.length * (2 * W + 4 + 1) ≤ W * (2 * W + 4 + 1) := Nat.mul_le_mul_right _ hl
      simp only [csVBits, prodBitEncoding_size]
      change 2 * (listBitEncoding strItemBits).size l + 1 + NB.size k ≤ _
      unfold csB; omega)
    (fun n hn s' hs' => by subst hs'; rw [h0]; exact Nat.zero_le _)
    (by
      have hb := cs_budget_poly W (by omega)
      have hst : FoldAlg.foldStateBound M t.code.length (csB W) ≤
          2 * (2 * (W * (W + 1) + 1)) + 1 +
            (2 * (2 * (W * (16 * (W + 1) + 2 * (W * (csB W + 1) + 1) + 8 + 1) + 1)) + 1 +
              (2 * (csB W + 1) + 1 + csB W)) := by
        unfold FoldAlg.foldStateBound
        have hl : t.code.length ≤ W := by omega
        have hs : Nat.size M ≤ W := by omega
        gcongr
      have e : 10 ^ 6 * W ^ 4 = csA * (sz + 1) ^ 4 := by rw [hW]; unfold csA; ring
      rw [← hsz]
      omega)
  have e : csContourP.run t = (csAlg.tree t 0).1.1 := by
    simp only [csContourP, Program.comp_run, Function.comp_apply, Program.fanout_run, Program.identity_run,
      constant_run, hrun]
    rfl
  rw [e, csAlg_tree]

end SymPlGH.Paper.Section14Record
