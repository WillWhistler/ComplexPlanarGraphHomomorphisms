module

public import SymPlGH.Decision.Even.WordRead
public import SymPlGH.Decision.Even.TreesMarked

@[expose] public section

attribute [local simp] Function.swap

/-!
# End readings from marked trees and generated regions

See Section 42.

The intervals of a tree carry the decompositions of the interval calculation (`MTree.Db`, `MTree.Da`,
`PieceTree.dec`). A region map read in tree coordinates through an enumeration `e : Y ≃ Fin (osz W)`
of a word `W` of the word spaces (`RegionRead`), and decomposition columns that are readings of
generated maps from the names (`ColumnsGenerated`), satisfy the block tests at the unit
(`single_blockTest_reindex`, `pair_blockTest_reindex`). Hence:

* `endReading_oneTree`: a marked tree with its two intervals closed by generated region maps is an
  end reading of the joint frame;
* `endReading_twoTrees`: two one-mark trees joined by one generated region map are an end reading.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open scoped Kronecker

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C} (r : FlatCat d)

/-- The columns of a decomposition of `Y` are, through the enumeration `e` of the assignments of the
word `W`, readings of generated maps from the names. -/
def ColumnsGenerated (G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y))
    {Y : Type} [Fintype Y] [DecidableEq Y] (Δ : Decomposition (K := ℂ) (NameCol r R D) Y)
    (W : Word (Λ ⊕ κ)) (e : Y ≃ Fin (r.osz (real (gl R D) W))) : Prop :=
  ∀ b, ∃ c : real (gl R D) (wordOf (Δ.name b)) ⟶ real (gl R D) W, Generated d G c ∧
    ∀ y x, Δ.col b y x = matOf r c (e y) x

/-- Generated columns of a decomposition stay generated after reindexing its rows. -/
theorem columnsGenerated_reindex {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
    {Y : Type} [Fintype Y] [DecidableEq Y] {Δ : Decomposition (K := ℂ) (NameCol r R D) Y}
    {W : Word (Λ ⊕ κ)} {e : Y ≃ Fin (r.osz (real (gl R D) W))} (h : ColumnsGenerated r G Δ W e) :
    ∀ b, ∃ c : real (gl R D) (wordOf ((Δ.reindexRows e.symm).name b)) ⟶ real (gl R D) W,
      Generated d G c ∧ matOf r c = (Δ.reindexRows e.symm).col b := by
  intro b
  obtain ⟨c, hc, hv⟩ := h b
  refine ⟨c, hc, ?_⟩
  ext i x
  show matOf r c i x = Δ.col b (e.symm i) x
  have := hv (e.symm i) x
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

section Names

variable {K : Type} [Field K] {ι : Type} {Hc : ι → Type} [∀ i, Fintype (Hc i)] [∀ i, DecidableEq (Hc i)]
  {A : PieceAlphabet K Hc} (N : NameData (K := K) Hc) {mk : A.Kind}

mutual
/-- Every name of the interval decomposition of a tree is name zero or a name of a `d_{ij}`. -/
theorem PieceTree.dec_name : ∀ {l : Option A.Kind} (t : PieceTree A l) (b : (t.dec N).β),
    (t.dec N).name b = N.zero ∨ ∃ i j e, (t.dec N).name b = (N.dec i j).name e
  | _, .node _ f, b => PieceFill.dec_name f b
/-- Every name of the interval decomposition of a fill is name zero or a name of a `d_{ij}`. -/
theorem PieceFill.dec_name : ∀ {s : List (A.Kind ⊕ A.Old)} (f : PieceFill A s) (b : (f.dec N).β),
    (f.dec N).name b = N.zero ∨ ∃ i j e, (f.dec N).name b = (N.dec i j).name e
  | _, .nil, _ => Or.inl rfl
  | _, .old _ _, q => Or.inr ⟨_, _, q.2, rfl⟩
  | _, .child _ _, q => Or.inr ⟨_, _, q.2, rfl⟩
end

mutual
/-- Every name of the decomposition before the mark is name zero or a name of a `d_{ij}`. -/
theorem MTree.Db_name : ∀ {l : Option A.Kind} (t : MTree A mk l) (b : (t.Db N).β),
    (t.Db N).name b = N.zero ∨ ∃ i j e, (t.Db N).name b = (N.dec i j).name e
  | _, .node _ f, b => MFill.Db_name f b
/-- Every name of the second decomposition of a marked fill is zero or a name of a pair
    decomposition. -/
theorem MFill.Db_name : ∀ {s : List (A.Kind ⊕ A.Old)} (f : MFill A mk s) (b : (f.Db N).β),
    (f.Db N).name b = N.zero ∨ ∃ i j e, (f.Db N).name b = (N.dec i j).name e
  | _, .mark _, _ => Or.inl rfl
  | _, .old _ _, q => Or.inr ⟨_, _, q.2, rfl⟩
  | _, .childU _ _, q => Or.inr ⟨_, _, q.2, rfl⟩
  | _, .childM t _, b => MTree.Db_name t b
end

mutual
/-- Every name of the decomposition after the mark is name zero or a name of a `d_{ij}`. -/
theorem MTree.Da_name : ∀ {l : Option A.Kind} (t : MTree A mk l) (b : (t.Da N).β),
    (t.Da N).name b = N.zero ∨ ∃ i j e, (t.Da N).name b = (N.dec i j).name e
  | _, .node _ f, b => MFill.Da_name f b
/-- Every name of the first decomposition of a marked fill is zero or a name of a pair
    decomposition. -/
theorem MFill.Da_name : ∀ {s : List (A.Kind ⊕ A.Old)} (f : MFill A mk s) (b : (f.Da N).β),
    (f.Da N).name b = N.zero ∨ ∃ i j e, (f.Da N).name b = (N.dec i j).name e
  | _, .mark rest, b => PieceFill.dec_name N rest b
  | _, .old _ rest, b => MFill.Da_name rest b
  | _, .childU _ rest, b => MFill.Da_name rest b
  | _, .childM _ _, q => Or.inr ⟨_, _, q.2, rfl⟩
end

end Names

variable {r}
variable (h : EvenFlat r R D) (𝒮 : SymmetricSpaces D d) (bs : RemainderMaps κ Λ R D)
  (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D) (hP : P.Unitary d) (hE : E.Isometric d)
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- **The block test at the unit for one interval, in tree coordinates.** -/
theorem single_blockTest_reindex
    (hfam : ∀ {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}, Generated d G f →
      f ∈ Hfam 𝒮 bs P E X Y)
    (hb : ∀ k : κ, IsEmpty (bs.idx (some k) none))
    {nm : κ → Prop}
    (hE0 : ∀ k : κ, nm k → ∀ p ∈ encodings P E (wordOf (Λ := Λ) (some k)), p.1 ≠ none)
    {Y : Type} [Fintype Y] [DecidableEq Y] (Δ : Decomposition (K := ℂ) (NameCol r R D) Y)
    (hΔ : ∀ b k, Δ.name b = some k → nm k)
    {W : Word (Λ ⊕ κ)} (e : Y ≃ Fin (r.osz (real (gl R D) W))) (hc : ColumnsGenerated r G Δ W e)
    (g : Matrix Unit Y ℂ) (g' : real (gl R D) W ⟶ real (gl R D) .empty) (hg' : Generated d G g')
    (hg : ∀ y, g () y = singleForm r h g' () (e y)) :
    ∀ b, Δ.name b ≠ (wordNames r h P E hP hE).zero → g * Δ.col b = 0 := by
  intro b hne
  have key := single_blockTest r h 𝒮 bs P E hP hE hfam hb hE0 (Δ.reindexRows e.symm) hΔ
    (columnsGenerated_reindex r hc) hg' b hne
  ext u x
  refine Eq.trans ?_ (congrFun (congrFun key u) x)
  show ∑ j, g u j * Δ.col b j x = ∑ i, singleForm r h g' u i * Δ.col b (e.symm i) x
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hg y, Equiv.symm_apply_apply]

/-- **The block test at the unit for two intervals, in tree coordinates.** -/
theorem pair_blockTest_reindex
    (hfam : ∀ {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}, Generated d G f →
      f ∈ Hfam 𝒮 bs P E X Y)
    (hb : ∀ k : κ, IsEmpty (bs.idx (some k) none))
    {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (Δ₁ : Decomposition (K := ℂ) (NameCol r R D) Y₁) (Δ₂ : Decomposition (K := ℂ) (NameCol r R D) Y₂)
    {W₁ W₂ : Word (Λ ⊕ κ)} (e₁ : Y₁ ≃ Fin (r.osz (real (gl R D) W₁)))
    (e₂ : Y₂ ≃ Fin (r.osz (real (gl R D) W₂)))
    (hc₁ : ColumnsGenerated r G Δ₁ W₁ e₁) (hc₂ : ColumnsGenerated r G Δ₂ W₂ e₂)
    (g : Matrix Y₁ Y₂ ℂ) (g' : real (gl R D) (.tensor W₁ W₂) ⟶ real (gl R D) .empty)
    (hg' : Generated d G g') (hg : ∀ y₁ y₂, g y₁ y₂ = pairForm r h g' (e₁ y₁) (e₂ y₂)) :
    ∀ b c, ∀ f, ((wordNames r h P E hP hE).dec (Δ₁.name b) (Δ₂.name c)).name f ≠
        (wordNames r h P E hP hE).zero → ∀ x,
      ∑ p, ((Δ₁.col b)ᵀ * g * Δ₂.col c) p.1 p.2 * ((wordNames r h P E hP hE).dec _ _).col f p x = 0 := by
  intro b c f hne x
  have key := pair_blockTest r h 𝒮 bs P E hP hE hfam hb (Δ₁.reindexRows e₁.symm) (Δ₂.reindexRows e₂.symm)
    (columnsGenerated_reindex r hc₁) (columnsGenerated_reindex r hc₂) hg' b c f hne x
  rw [← key]
  refine Finset.sum_congr rfl fun p _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [← e₂.sum_comp]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  swap
  · show Δ₂.col c y₂ p.2 = Δ₂.col c (e₂.symm (e₂ y₂)) p.2
    rw [Equiv.symm_apply_apply]
  rw [← e₁.sum_comp]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [hg]
  simp [Decomposition.reindexRows]

/-- The names of a decomposition whose names are name zero or names of the `d_{ij}` of the word spaces
are names, when every block target is a name. -/
theorem wordNames_name {nm : κ → Prop} (htg : ∀ i l, ∀ x ∈ E.blocks i l, ∀ k, x.1 = some k → nm k)
    {Y : Type} [Fintype Y] [DecidableEq Y] {Δ : Decomposition (K := ℂ) (NameCol r R D) Y}
    (hΔ : ∀ b, Δ.name b = (wordNames r h P E hP hE).zero ∨
      ∃ i j e, Δ.name b = ((wordNames r h P E hP hE).dec i j).name e) :
    ∀ b k, Δ.name b = some k → nm k := by
  intro b k hk
  rcases hΔ b with h0 | ⟨i, j, e, he⟩
  · rw [hk] at h0; exact absurd h0 (by simp [wordNames])
  · rw [hk] at he
    exact encodings_name P E htg _ _ (List.get_mem _ _) k he.symm

section Trees

variable (hfam : ∀ {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}, Generated d G f →
      f ∈ Hfam 𝒮 bs P E X Y)
  (hb : ∀ k : κ, IsEmpty (bs.idx (some k) none))
  {A : PieceAlphabet ℂ (NameCol r R D)} (Tt : ∀ π, Matrix (A.PO (A.parent π)) (A.SigCol (A.sig π)) ℂ)
  {mk : A.Kind}

include 𝒮 bs hfam hb

/-- **One marked tree closed by two generated region maps is an end reading** (Theorem 42.1: a tree
joining two boundary arcs leaves two regions, one on each interval, and a map from one interval to
the unit uses only name zero). -/
theorem endReading_oneTree {nm : κ → Prop}
    (htg : ∀ i l, ∀ x ∈ E.blocks i l, ∀ k, x.1 = some k → nm k)
    (hE0 : ∀ k : κ, nm k → ∀ p ∈ encodings P E (wordOf (Λ := Λ) (some k)), p.1 ≠ none)
    (t : MTree A mk (some mk))
    {W₁ W₂ : Word (Λ ⊕ κ)} (e₁ : t.Yb ≃ Fin (r.osz (real (gl R D) W₁)))
    (e₂ : t.Ya ≃ Fin (r.osz (real (gl R D) W₂)))
    (hc₁ : ColumnsGenerated r G (t.Db (wordNames r h P E hP hE)) W₁ e₁)
    (hc₂ : ColumnsGenerated r G (t.Da (wordNames r h P E hP hE)) W₂ e₂)
    (g₁ : Matrix Unit t.Yb ℂ) (g₂ : Matrix Unit t.Ya ℂ)
    (g₁' : real (gl R D) W₁ ⟶ real (gl R D) .empty) (g₂' : real (gl R D) W₂ ⟶ real (gl R D) .empty)
    (hg₁' : Generated d G g₁') (hg₂' : Generated d G g₂')
    (hg₁ : ∀ y, g₁ () y = singleForm r h g₁' () (e₁ y)) (hg₂ : ∀ y, g₂ () y = singleForm r h g₂' () (e₂ y)) :
    EndReading (wordNames r h P E hP hE) (jointFrame mk) (jointRules mk Tt (wordNames r h P E hP hE))
      (Matrix.of fun m m' => (((1 : Matrix (A.P mk) (A.P mk) ℂ) ⊗ₖ g₁) * t.twoMark Tt *
        ((1 : Matrix (A.P mk) (A.P mk) ℂ) ⊗ₖ g₂)ᵀ) (m, ()) (m', ())) :=
  EndReading.oneTree (t.Db (wordNames r h P E hP hE)) (t.Da (wordNames r h P E hP hE)) (t.twoMark Tt) g₁ g₂
    (MTree.twoMark_mem_reqRR Tt (wordNames r h P E hP hE) t)
    (single_blockTest_reindex h 𝒮 bs P E hP hE hfam hb hE0 _ (wordNames_name h P E hP hE htg
      (MTree.Db_name _ t)) e₁ hc₁ g₁ g₁' hg₁' hg₁)
    (single_blockTest_reindex h 𝒮 bs P E hP hE hfam hb hE0 _ (wordNames_name h P E hP hE htg
      (MTree.Da_name _ t)) e₂ hc₂ g₂ g₂' hg₂' hg₂)

/-- **Two one-mark trees joined by one generated region map are an end reading** (Theorem 42.1: two
trees reaching one boundary arc each leave a single region with the two intervals, and a map from two
intervals is a combination of the indicated `d^*` after decomposition, by the block test at the
unit). -/
theorem endReading_twoTrees (t₁ t₂ : PieceTree A (some mk))
    {W₁ W₂ : Word (Λ ⊕ κ)} (e₁ : t₁.Y ≃ Fin (r.osz (real (gl R D) W₁)))
    (e₂ : t₂.Y ≃ Fin (r.osz (real (gl R D) W₂)))
    (hc₁ : ColumnsGenerated r G (t₁.dec (wordNames r h P E hP hE)) W₁ e₁)
    (hc₂ : ColumnsGenerated r G (t₂.dec (wordNames r h P E hP hE)) W₂ e₂)
    (g : Matrix t₁.Y t₂.Y ℂ) (g' : real (gl R D) (.tensor W₁ W₂) ⟶ real (gl R D) .empty)
    (hg' : Generated d G g') (hg : ∀ y₁ y₂, g y₁ y₂ = pairForm r h g' (e₁ y₁) (e₂ y₂)) :
    EndReading (wordNames r h P E hP hE) (jointFrame mk) (jointRules mk Tt (wordNames r h P E hP hE))
      ((t₁.state Tt : Matrix (A.P mk) t₁.Y ℂ) * g * (t₂.state Tt : Matrix (A.P mk) t₂.Y ℂ)ᵀ) :=
  EndReading.twoTrees (t₁.dec (wordNames r h P E hP hE)) (t₂.dec (wordNames r h P E hP hE))
    (t₁.state Tt) (t₂.state Tt) g
    (tree_mem_reqR Tt (wordNames r h P E hP hE) t₁) (tree_mem_reqR Tt (wordNames r h P E hP hE) t₂)
    (pair_blockTest_reindex h 𝒮 bs P E hP hE hfam hb _ _ e₁ e₂ hc₁ hc₂ g g' hg' hg)

end Trees

end SymPlGH.Decision.Even
