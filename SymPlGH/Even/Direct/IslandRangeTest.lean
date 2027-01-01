module

public import SymPlGH.Even.Direct.IslandGramTree
public import SymPlGH.Even.Direct.IslandGram

/-!
# The range test of an island on the Gram matrix of the tree

See Section 14. The Gram matrix computed on the tree
(`RootTree.gram`) is the Gram matrix of the reader of the island state (`RootTree.gram_reader`). So the range test of
a vacuum, the comparison `B^* B G = G` with the chart `B` of its current (`RootTree.rangeTest`), holds exactly when the
individual range of the island state lies in the current (`RootTree.rangeTest_iff`, by the range test on a ray of the
Gram matrix, `IslandGram.range_iff_ray`). The first vacuum of the bank of the shore passing the test
(`RootTree.chooseVacuum`) exists when the candidates of the island exist (`ReplayTable.IslandCandidates`), and its current
contains the individual range (`RootTree.chooseVacuum_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators Matrix

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **The Gram matrix computed on the tree is the Gram matrix of the reader of the island state** (Lemma 14.22). -/
theorem RootTree.gram_reader {t : RootTree} {word : ℕ → Word} (good : t.Good T word) :
    t.gram T word = IslandGram.reader T t.shore (t.portWord word) (t.state T word) *
      (IslandGram.reader T t.shore (t.portWord word) (t.state T word))ᴴ := by
  rw [RootTree.gram_eq good]
  ext r r'
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,IslandGram.reader]
  rw [sumOver_eq_sum_wordAssign]

variable [DecidableEq K] {X : T.FoldedExtraction}

/-- **The range test of a vacuum on the Gram matrix of the tree** (Lemma 14.22): the chart `B` of
the current of the vacuum
`ω` fixes the Gram matrix, `B^* B G = G`. -/
def RootTree.rangeTest (t : RootTree) (I : T.IslandCompletion X t.shore) (word : ℕ → Word) (ω : ℕ) : Bool :=
  decide ((IslandGram.readChart T X t.shore I.chart ω)ᴴ * IslandGram.readChart T X t.shore I.chart ω * t.gram T word =
    t.gram T word)

/-- **The range test decides the range condition** (Lemmas 14.20 and 14.22): in a field with a star-compatible embedding
into `ℂ`, the test of the vacuum `ω` passes exactly when the individual range of the island state lies in the current of
`ω`. -/
theorem RootTree.rangeTest_iff (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a)) {t : RootTree}
    (I : T.IslandCompletion X t.shore) {word : ℕ → Word} (good : t.Good T word) (ω : ℕ) :
    t.rangeTest I word ω = true ↔
      IslandRangeConj T X t.shore I.chart ω (t.portWord word) (t.state T word) := by
  rw [IslandGram.range_iff_ray T X t.shore I.chart ω (t.portWord word) (t.state T word) ι hι (t.gram T word)
    ⟨1,one_ne_zero,by rw [one_smul,RootTree.gram_reader good]⟩]
  simp [RootTree.rangeTest]

/-- **The vacuum chosen for a root tree** (Section 42): the first vacuum of the bank of its shore passing the range test
on the Gram matrix of the tree. -/
def RootTree.chooseVacuum (t : RootTree) (I : T.IslandCompletion X t.shore) (word : ℕ → Word) : Option ℕ :=
  (T.vacua t.shore).find? fun ω => t.rangeTest I word ω

/-- **The chosen vacuum exists and its current contains the individual range of the island state**
(Lemma 14.22), when the
candidates of the island exist. -/
theorem RootTree.chooseVacuum_spec (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a)) {t : RootTree}
    (I : T.IslandCompletion X t.shore) (cand : T.IslandCandidates X t.shore I) {word : ℕ → Word}
    (good : t.Good T word) :
    ∃ ω, t.chooseVacuum I word = some ω ∧ ω ∈ T.vacua t.shore ∧
      IslandRangeConj T X t.shore I.chart ω (t.portWord word) (t.state T word) := by
  obtain ⟨ω₀,hω₀,range₀⟩ := cand word t rfl good
  have some : (t.chooseVacuum I word).isSome := by
    unfold RootTree.chooseVacuum
    rw [List.find?_isSome]
    exact ⟨ω₀,hω₀,(t.rangeTest_iff ι hι I good ω₀).mpr range₀⟩
  obtain ⟨ω,hω⟩ := Option.isSome_iff_exists.mp some
  refine ⟨ω,hω,List.mem_of_find?_eq_some hω,(t.rangeTest_iff ι hι I good ω).mp ?_⟩
  exact List.find?_some hω

end SymPlGH.Record.Direct
