module

public import SymPlGH.Paper.Section14PlusDiscFamilyExtractProgram

/-!
# The entries of the pruned family of a symbolic disc, as a program (Lemma 14.36)

The pass over the tokens of a symbolic disc is a fold whose state grows by at most a fixed multiple of its element
(`extractP`); on the tokens of a symbolic disc, with the tables of the nodes of the program of the expansion whose
letters all pass the readout test (`allTabF`, `allTabD`), it lists the raw entries of the pruned family of the disc in
reverse order (`extractP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner

variable {P : PlusData}

variable (P) in
/-- **The pass over the tokens**, as a program on its elements. -/
def extractP : Program (List (MElem P)) (MState P) (listBitEncoding (melemBits P)) (mstateBits P) :=
  (linFold (mstateBits P) (melemBits P) mStepP 116 82 (fun s x => by rw [mStepP_run]; exact mStepE_size s x)).comp
    ((constant _ (mstateBits P) ([], [(0, [], false)])).fanout (Program.identity _))

/-- The elements of the pass over a list of tokens, with the two tables. -/
def mElems (toks : List (DTok P)) (tf td : List Bool) : List (MElem P) := toks.map fun t => (t, toks, tf, td)

/-- The table of the nodes of a program whose letters all pass `Q`. -/
def allTabF (W : WordProgram) (Q : Letter → Bool) : List Bool := (List.range W.length).map fun q => (W.word q).all Q

/-- The table of the nodes of a program whose dual letters all pass `Q`. -/
def allTabD (W : WordProgram) (Q : Letter → Bool) : List Bool :=
  (List.range W.length).map fun q => (WordNode.dualWord (W.word q)).all Q

theorem word_eq_nil_of_ge {W : WordProgram} {q : ℕ} (hq : W.length ≤ q) : W.word q = [] := by
  simp only [WordProgram.word]; rw [List.getD_eq_default]; rw [WordProgram.reads_length]; exact hq

/-- **The readout test from the tables is the test on the spelled string.** -/
theorem leafOfT_allTab (Cat : PlusCatalogue P) (ws : WordProgram) (Q : Letter → Bool) (Y : List SItem) :
    leafOfT (allTabF (Cat.plusProgram ws) Q) (allTabD (Cat.plusProgram ws) Q) Y = !(spellW Cat ws Y).all Q := by
  unfold leafOfT
  congr 1
  simp only [spellW, List.all_flatMap]
  refine List.all_congr rfl ?_
  intro q
  obtain ⟨i, b⟩ := q
  by_cases hi : i < (Cat.plusProgram ws).length
  · cases b <;> simp [allTabF, allTabD, spellItem, portWordAt, List.getD_eq_getElem?_getD, hi]
  · have h0 := word_eq_nil_of_ge (Nat.le_of_not_lt hi)
    cases b <;> simp [allTabF, allTabD, spellItem, portWordAt, List.getD_eq_getElem?_getD, hi, h0,
      WordNode.dualWord]

theorem foldl_mStepE (toks : List (DTok P)) (tf td : List Bool) (s : MState P) :
    (mElems toks tf td).foldl (fun s x => mStepE s x) s = toks.foldl (mStep (leafOfT tf td) (4 * toks.length)) s := by
  unfold mElems
  rw [List.foldl_map]
  congr 1
  funext s t
  exact mStepN_eq _ _ s t

/-- **The program lists the raw entries of the pruned family of a symbolic disc**, the last first, from its tokens and
the tables of the readout test `Q`. -/
theorem extractP_run (Cat : PlusCatalogue P) (ws : WordProgram) (Q : Letter → Bool) (Δ : SDisc P) :
    ((extractP P).run (mElems (Disc.stoks Cat ws Δ) (allTabF (Cat.plusProgram ws) Q)
      (allTabD (Cat.plusProgram ws) Q))).1 =
      ((discPrunedFamily (sReadCapLeaf Cat ws (fun a => Q a = true)) Δ).map fun e => rEntry e.1 e.2).reverse := by
  simp only [extractP, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run, linFold_run]
  simp only [mStepP_run]
  rw [foldl_mStepE]
  have hleaf : ∀ (d : SDisc P) L Y R pp, sReadCapLeaf Cat ws (fun a => Q a = true) (.pairing d L Y R pp) =
      leafOfT (allTabF (Cat.plusProgram ws) Q) (allTabD (Cat.plusProgram ws) Q) Y := by
    intro d L Y R pp
    rw [leafOfT_allTab]
    simp [sReadCapLeaf]
  rw [mFold_disc hleaf Δ [] [] false [] (by simp)]
  simp [famR]

end SymPlGH.Paper.Section14Record
