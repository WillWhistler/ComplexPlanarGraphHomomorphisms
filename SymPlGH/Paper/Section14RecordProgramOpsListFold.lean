module

public import SymPlGH.Paper.Section14RecordProgramOpsNormRun

/-!
# Lists read off a tree by machines (proof of Lemma 14.23)

Many lists of a tree of a record are read off it node by node: its keys (`RTree.keys`), its items (`RTree.ritems`),
the pieces of its contour (`RTree.pieces`). Such a list (`ListRules.ltree`) is the concatenation of the lists of the
further legs at an equality tensor, a list of at most one entry before and after the list of the child at a
crossing, and a list of at most one entry at a leaf, each entry of bits linear in the bits of the numbers of the node.
`ListRules.ltreeP` computes it on every tree (`ListRules.ltreeP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CoreProg (flattenProgram flattenProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

/-- **The rules of a list read off a tree**: at a crossing a list before and a list after that of its child, at a
leaf a list, each of at most one entry, of bits at most `cX (bits + 1)` for numbers of at most `bits` bits. -/
structure ListRules (X : Type) (eX : BitEncoding X) where
  pre : Program (ℕ × ℕ × Bool) (List X) (prodBitEncoding NB (prodBitEncoding NB BB)) (listBitEncoding eX)
  suf : Program (ℕ × ℕ × Bool) (List X) (prodBitEncoding NB (prodBitEncoding NB BB)) (listBitEncoding eX)
  readout : Program (ℕ × ℕ × ℕ × ℕ) (List X) (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB)))
    (listBitEncoding eX)
  corner : Program ℕ (List X) NB (listBitEncoding eX)
  cX : ℕ
  pre_len : ∀ f, (pre.run f).length ≤ 1
  suf_len : ∀ f, (suf.run f).length ≤ 1
  readout_len : ∀ f, (readout.run f).length ≤ 1
  corner_len : ∀ c, (corner.run c).length ≤ 1
  pre_size : ∀ M f, f.1 ≤ M → f.2.1 ≤ M → ∀ x ∈ pre.run f, eX.size x ≤ cX * (Nat.size M + 1)
  suf_size : ∀ M f, f.1 ≤ M → f.2.1 ≤ M → ∀ x ∈ suf.run f, eX.size x ≤ cX * (Nat.size M + 1)
  readout_size : ∀ M (f : ℕ × ℕ × ℕ × ℕ), f.1 ≤ M → f.2.1 ≤ M → f.2.2.1 ≤ M → f.2.2.2 ≤ M →
    ∀ x ∈ readout.run f, eX.size x ≤ cX * (Nat.size M + 1)
  corner_size : ∀ M c, c ≤ M → ∀ x ∈ corner.run c, eX.size x ≤ cX * (Nat.size M + 1)

namespace ListRules

variable {X : Type} {eX : BitEncoding X} (R : ListRules X eX)

mutual
/-- **The list read off a tree.** -/
def ltree : RTree → List X
  | .equality cs => lforest cs
  | .crossing key p inv c => R.pre.run (key, p, inv) ++ ltree c ++ R.suf.run (key, p, inv)
  | .readout key k p d => R.readout.run (key, k, p, d)
  | .corner c => R.corner.run c

/-- The lists read off the trees of a forest, concatenated. -/
def lforest : RForest → List X
  | .nil => []
  | .cons t rest => ltree t ++ lforest rest
end

/-- The fold of the list read off a tree (the threaded state is unused). -/
def lalg : FoldAlg (List X) ℕ (listBitEncoding eX) NB where
  v₀ := []
  eqP := (flattenProgram (projectFirst (listBitEncoding (listBitEncoding eX)) NB)).fanout (projectSecond _ NB)
  crossProgram := (appP (appP (R.pre.comp (projectFirst _ _))
      ((projectFirst (listBitEncoding eX) NB).comp (projectSecond _ _)))
    (R.suf.comp (projectFirst _ _))).fanout ((projectSecond (listBitEncoding eX) NB).comp (projectSecond _ _))
  readoutP := (R.readout.comp (projectFirst _ NB)).fanout (projectSecond _ NB)
  cornerP := (R.corner.comp (projectFirst NB NB)).fanout (projectSecond NB NB)

mutual
theorem alg_tree : ∀ (t : RTree) (s : ℕ), R.lalg.tree t s = (R.ltree t, s)
  | .equality cs, s => by
      rw [FoldAlg.tree, alg_forest cs s]
      simp [lalg, ltree, forest_flatten]
  | .crossing key p inv c, s => by
      rw [FoldAlg.tree, alg_tree c s]
      simp [lalg, ltree]
  | .readout key k p d, s => by simp [FoldAlg.tree, lalg, ltree]
  | .corner c, s => by simp [FoldAlg.tree, lalg, ltree]

theorem alg_forest : ∀ (cs : RForest) (s : ℕ),
    R.lalg.forest cs s = ((cs.trees.map R.ltree), s)
  | .nil, s => rfl
  | .cons t rest, s => by
      simp only [FoldAlg.forest, alg_tree t s, alg_forest rest s, RForest.trees, List.map_cons]

theorem forest_flatten : ∀ cs : RForest, (cs.trees.map R.ltree).flatten = R.lforest cs
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, lforest, forest_flatten rest]
end

/-- The bound of an entry for numbers at most `M`. -/
def QV (M : ℕ) (_ : ℕ) (v : List X) : Prop := ∀ x ∈ v, eX.size x ≤ R.cX * (Nat.size M + 1)

theorem good (M : ℕ) : R.lalg.FoldGood M (R.QV M) (fun _ s => s = 0) List.length 2 where
  monoV := fun _ _ h => h
  monoS := fun _ _ h => h
  v₀ := fun _ x hx => by simp [lalg] at hx
  eq := by
    intro n vs s hv hs
    refine ⟨fun x hx => ?_, by simpa [lalg] using hs⟩
    simp only [lalg, Program.fanout_run, flattenProgram_run, Program.comp_run, Function.comp_apply, projectFirst_run,
      List.mem_flatten] at hx
    obtain ⟨l, hl, hx⟩ := hx
    exact hv l hl x hx
  cross := by
    intro n f v s hf1 hf2 hv hs
    refine ⟨fun x hx => ?_, by simpa [lalg] using hs⟩
    simp only [lalg, Program.fanout_run, appP_run, Program.comp_run, Function.comp_apply, projectFirst_run,
      projectSecond_run, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact R.pre_size M f hf1 hf2 x hx
    · exact hv x hx
    · exact R.suf_size M f hf1 hf2 x hx
  readout := by
    intro n f s h1 h2 h3 h4 hs
    exact ⟨fun x hx => R.readout_size M f h1 h2 h3 h4 x (by simpa [lalg] using hx), by simpa [lalg] using hs⟩
  corner := by
    intro n c s h1 hs
    exact ⟨fun x hx => R.corner_size M c h1 x (by simpa [lalg] using hx), by simpa [lalg] using hs⟩
  μv₀ := by simp [lalg]
  μeq := by
    intro n vs s _ _
    simp [lalg, List.length_flatten]
  μcross := by
    intro n f v s _ _
    have := R.pre_len f; have := R.suf_len f
    simp [lalg]; omega
  μreadout := by intro f s; have := R.readout_len f; simp [lalg]; omega
  μcorner := by intro c s; have := R.corner_len c; simp [lalg]; omega

/-- The bound of the bits of a list read off a tree, from the bound `W` of its length and of the bits of its
entries. -/
def listB (W : ℕ) : ℕ := 2 * (12 * W * (W + 1) + 1)

theorem list_budget_poly (W : ℕ) (hW : 1 ≤ W) :
    2 * (2 * (W * (W + 1) + 1)) + 1 +
      (2 * (2 * (W * (16 * (W + 1) + 2 * (W * (listB W + 1) + 1) + 8 + 1) + 1)) + 1 +
        (2 * (listB W + 1) + 1 + listB W)) ≤ 10 ^ 6 * W ^ 4 := by
  have h1 : 1 ≤ W ^ 4 := Nat.one_le_pow _ _ hW
  have h2 : W ≤ W ^ 4 := by simpa using Nat.pow_le_pow_right hW (show 1 ≤ 4 by omega)
  have h3 : W ^ 2 ≤ W ^ 4 := Nat.pow_le_pow_right hW (by omega)
  have h4 : W ^ 3 ≤ W ^ 4 := Nat.pow_le_pow_right hW (by omega)
  unfold listB
  ring_nf
  omega

/-- The budget of the machine of a list read off a tree. -/
def budgetA : ℕ := 10 ^ 6 * (200 * (R.cX + 1)) ^ 4

/-- **The machine of a list read off a tree.** -/
def ltreeP : Program RTree (List X) rtreeBits (listBitEncoding eX) :=
  (projectFirst (listBitEncoding eX) NB).comp
    ((R.lalg.treeP 0 R.budgetA 4).comp ((Program.identity rtreeBits).fanout (constant _ NB 0)))

/-- **The machine computes the list read off a tree**, on every tree. -/
theorem ltreeP_run (t : RTree) : R.ltreeP.run t = R.ltree t := by
  set sz := (FoldAlg.foldTreeInBits NB).size (t, 0) with hsz
  set M := t.code.foldr max 0 + 1 with hM
  set W := 200 * (R.cX + 1) * (sz + 1) with hW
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
  have hcX : R.cX * (Nat.size M + 1) ≤ W := by
    have : R.cX * (Nat.size M + 1) ≤ (R.cX + 1) * (sz + 2) := Nat.mul_le_mul (by omega) (by omega)
    have : (R.cX + 1) * (sz + 2) ≤ 200 * (R.cX + 1) * (sz + 1) := by nlinarith
    omega
  have hLW : t.code.length ≤ W := by
    have : sz + 1 ≤ 200 * (R.cX + 1) * (sz + 1) := by nlinarith
    omega
  have hMW : Nat.size M ≤ W := by
    have : sz + 2 ≤ 200 * (R.cX + 1) * (sz + 1) := by nlinarith
    omega
  have hrun := R.lalg.treeP_run 0 R.budgetA 4 t 0 M (listB W) (R.good M) rfl (by omega)
    (fun y hy => (le_foldr_max_nat hy).trans (by omega))
    (fun n hn v hv hμ => by
      have := listBitEncoding_size_le eX v _ hv
      have hl : v.length * (R.cX * (Nat.size M + 1) + 1) ≤ (12 * W) * (W + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      unfold listB; omega)
    (fun n hn s' hs' => by subst hs'; rw [h0]; exact Nat.zero_le _)
    (by
      have hb := list_budget_poly W (by nlinarith)
      have hst : FoldAlg.foldStateBound M t.code.length (listB W) ≤
          2 * (2 * (W * (W + 1) + 1)) + 1 +
            (2 * (2 * (W * (16 * (W + 1) + 2 * (W * (listB W + 1) + 1) + 8 + 1) + 1)) + 1 +
              (2 * (listB W + 1) + 1 + listB W)) := by
        unfold FoldAlg.foldStateBound
        gcongr
      have e : 10 ^ 6 * W ^ 4 = R.budgetA * (sz + 1) ^ 4 := by rw [hW]; unfold budgetA; ring
      rw [← hsz]
      omega)
  have e : R.ltreeP.run t = (R.lalg.tree t 0).1 := by
    simp only [ltreeP, Program.comp_run, Function.comp_apply, Program.fanout_run, Program.identity_run,
      constant_run, hrun]
    rfl
  rw [e, alg_tree]

end ListRules

end SymPlGH.Paper.Section14Record
