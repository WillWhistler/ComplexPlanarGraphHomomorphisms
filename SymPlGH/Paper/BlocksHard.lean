module

public import SymPlGH.Paper.Blocks
public import SymPlGH.Paper.NormalForm.Basic

/-!
# A block of none of the three kinds is `#P`-hard

A block of the support has one of three kinds when it is an isolated colour,
or the matrix on it has a nonbipartite normal form, or it splits into two
sides with zero entries inside each side and the rectangular matrix between
the sides has a bipartite normal form (`BlockHasForm`). The kinds of Theorem A's
criterion are these three kinds with a Hadamard part of finite type
(`blockHasForm_of_blockCriterion`).

A block of none of the three kinds is `#P`-hard, and then so is the matrix
(`isTuringHard_block_of_not_blockHasForm`, `isTuringHard_of_not_blockHasForm`).
The proof reads the support shape of the block: a block that is neither a
single colour, nor zero-free, nor a complete bipartite pattern is hard by
support rigidity; a single colour with zero entry is an isolated colour; a
zero-free block and a complete bipartite block without a normal form are hard
by the hardness of blocks with no normal form (`NoNormalFormIsHard`,
`NoBipartiteNormalFormIsHard`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.GHStatement PlanarCounting.Statement PlanarHom.RootedRestriction

variable {K : Type} [Field K]

/-- **The three kinds of a block** `C` of the support of `M`: an isolated colour;
a block on which `M` has a nonbipartite normal form; or a block with two sides,
zero entries inside each side, on which the rectangular matrix between the
sides has a bipartite normal form. -/
def BlockHasForm {X : Type} (M : X → X → K) (C : Set X) : Prop :=
  IsIsolatedColour M C ∨
    HasNormalForm (fun x y : C => M x y) ∨
    ∃ side : C → Bool, (∀ x y : C, side x = side y → M x y = 0) ∧
      HasBipartiteNormalForm
        (fun (x : {x : C // side x = false}) (y : {y : C // side y = true}) => M x y)

/-- A block that meets the condition of Theorem A has one of the three kinds. -/
theorem blockHasForm_of_blockCriterion {X : Type} {M : X → X → K} {C : Set X}
    (h : BlockCriterion M C) : BlockHasForm M C := by
  rcases h with h | ⟨F, _⟩ | ⟨side, hside, F, _⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨F⟩)
  · exact Or.inr (Or.inr ⟨side, hside, ⟨F⟩⟩)

/-- A normal form of the matrix read through a bijection of the colours gives a normal form of the
matrix. -/
theorem hasNormalForm_of_reindex {X Y : Type} {A : X → X → K} (e : Y ≃ X)
    (h : HasNormalForm (fun i j : Y => A (e i) (e j))) : HasNormalForm A := by
  obtain ⟨F⟩ := h
  have hA : (fun x x' => A (e (e.symm x)) (e (e.symm x'))) = A := by
    funext x x'
    simp
  exact hA ▸ ⟨F.reindex e.symm⟩

/-- A bipartite normal form of the rectangular matrix read through bijections of the rows and of
the columns gives a bipartite normal form of the matrix. -/
theorem hasBipartiteNormalForm_of_reindex {L R L' R' : Type} {B : L → R → K} (eL : L' ≃ L)
    (eR : R' ≃ R) (h : HasBipartiteNormalForm (fun i j => B (eL i) (eR j))) :
    HasBipartiteNormalForm B := by
  obtain ⟨F⟩ := h
  have hB : (fun x y => B (eL (eL.symm x)) (eR (eR.symm y))) = B := by
    funext x y
    simp
  exact hB ▸ ⟨F.reindex eL.symm eR.symm⟩

/-- **Zero-free blocks with no normal form are `#P`-hard**: for every
presentation on at least one colour whose matrix has no zero entry, if the
matrix over the algebraic numbers has no nonbipartite normal form, the problem
is `#P`-hard. -/
def NoNormalFormIsHard : Prop :=
  ∀ (n : ℕ) (Q : Presentation n), 0 < n → (∀ i j, Q.interaction.table i j ≠ 0) →
    ¬ HasNormalForm Q.denotation.table → IsTuringHard Q

/-- **Complete bipartite blocks with no bipartite normal form are `#P`-hard**:
for every presentation whose entries vanish exactly inside the two sides of a
splitting of the colours into two nonempty sides, if the rectangular matrix
between the sides over the algebraic numbers has no bipartite normal form,
the problem is `#P`-hard. -/
def NoBipartiteNormalFormIsHard : Prop :=
  ∀ (n : ℕ) (Q : Presentation n) (side : Fin n → Bool), Function.Surjective side →
    (∀ i j, Q.interaction.table i j = 0 ↔ side i = side j) →
    ¬ HasBipartiteNormalForm
        (fun (i : {i : Fin n // side i = false}) (j : {j : Fin n // side j = true}) =>
          Q.denotation.table i j) →
      IsTuringHard Q

variable {q : ℕ}

/-- The colours of a support block are joined, inside the block, by paths of
nonzero entries. -/
theorem supportBlock_reachable (P : Presentation q) (c : SupportComponent P) (u : c.supp)
    (i : Fin (Fintype.card (SubsetColour q (supportBlockFinset P c)))) :
    (colorSupport (P.restrictToFinset (supportBlockFinset P c)).interaction.table
      (P.restrictToFinset (supportBlockFinset P c)).interaction.symmetric).Reachable
      ((supportBlockIndexEquiv P c).symm u) i := by
  let Q := P.restrictToFinset (supportBlockFinset P c)
  let eC := supportBlockIndexEquiv P c
  let f : c.toSimpleGraph →g colorSupport Q.interaction.table Q.interaction.symmetric :=
    { toFun := fun u => eC.symm u
      map_rel' := by
        intro u v huv
        have huv' : u.val ≠ v.val ∧ P.interaction.table u.val v.val ≠ 0 := huv
        refine ⟨fun heq => huv'.1 (congrArg Subtype.val (eC.symm.injective heq)), ?_⟩
        change P.interaction.table (eC (eC.symm u)).val (eC (eC.symm v)).val ≠ 0
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact huv'.2 }
  have hr := (c.connected_toSimpleGraph.preconnected u (eC i)).map f
  have hfi : f (eC i) = i := eC.symm_apply_apply i
  rw [hfi] at hr
  exact hr

/-- **A support block of none of the three kinds is `#P`-hard**, in the
library's indexing of the block by a support component. -/
theorem isTuringHard_supportBlock_of_not_blockHasForm (hO : NoNormalFormIsHard)
    (hB : NoBipartiteNormalFormIsHard) (P : Presentation q) (c : SupportComponent P)
    (h : ¬ BlockHasForm P.denotation.table c.supp) :
    IsTuringHard (P.restrictToFinset (supportBlockFinset P c)) := by
  classical
  let Q := P.restrictToFinset (supportBlockFinset P c)
  let eC := supportBlockIndexEquiv P c
  let G := colorSupport Q.interaction.table Q.interaction.symmetric
  obtain ⟨x0, hx0⟩ := c.nonempty_supp
  let i0 := eC.symm ⟨x0, hx0⟩
  let c0 := G.connectedComponentMk i0
  have inC0 : ∀ i, i ∈ c0.supp := fun i =>
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2
      (SimpleGraph.ConnectedComponent.eq.2 (supportBlock_reachable P c ⟨x0, hx0⟩ i).symm)
  let lift : Fin (Fintype.card (SubsetColour q (supportBlockFinset P c))) → c0.supp :=
    fun i => ⟨i, inC0 i⟩
  by_cases bad : ∃ d : SupportComponent Q,
      ¬ BasicSupportShape (fun i j : d.supp => Q.interaction.table i.val j.val)
  · exact supportRigidity_isTuringHard_of_nonbasic Q bad
  have basic : BasicSupportShape (fun i j : c0.supp => Q.interaction.table i.val j.val) := by
    by_contra hb
    exact bad ⟨c0, hb⟩
  rcases basic with ⟨_, nonzero⟩ | ⟨side, onto, hside⟩ | ⟨_, single, zero⟩
  · -- a zero-free block
    refine hO _ Q i0.pos (fun i j => nonzero (lift i) (lift j)) fun hF => h (Or.inr (Or.inl ?_))
    exact hasNormalForm_of_reindex (A := fun a b : c.supp => P.denotation.table a b) eC hF
  · -- a complete bipartite block
    let sideF : Fin (Fintype.card (SubsetColour q (supportBlockFinset P c))) → Bool :=
      fun i => side (lift i)
    have ontoF : Function.Surjective sideF := fun b => (onto b).elim fun d hd => ⟨d.val, hd⟩
    have hsideF : ∀ i j, Q.interaction.table i j = 0 ↔ sideF i = sideF j := fun i j =>
      hside (lift i) (lift j)
    let sideC : c.supp → Bool := fun a => sideF (eC.symm a)
    have zeroInside : ∀ a b : c.supp, sideC a = sideC b → P.denotation.table a b = 0 := by
      intro a b hab
      have hz := (hsideF (eC.symm a) (eC.symm b)).2 hab
      change P.interaction.table (eC (eC.symm a)).val (eC (eC.symm b)).val = 0 at hz
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hz
      change P.field.intoQbar (P.interaction.table a b) = 0
      rw [hz, map_zero]
    let eL : {i // sideF i = false} ≃ {a : c.supp // sideC a = false} :=
      Equiv.subtypeEquiv eC fun i => by
        change sideF i = false ↔ sideF (eC.symm (eC i)) = false
        rw [Equiv.symm_apply_apply]
    let eR : {i // sideF i = true} ≃ {a : c.supp // sideC a = true} :=
      Equiv.subtypeEquiv eC fun i => by
        change sideF i = true ↔ sideF (eC.symm (eC i)) = true
        rw [Equiv.symm_apply_apply]
    refine hB _ Q sideF ontoF hsideF fun hF => h (Or.inr (Or.inr ⟨sideC, zeroInside, ?_⟩))
    exact hasBipartiteNormalForm_of_reindex
      (B := fun (a : {a : c.supp // sideC a = false}) (b : {b : c.supp // sideC b = true}) =>
        P.denotation.table a b) eL eR hF
  · -- a single colour with zero entry: an isolated colour
    refine absurd (Or.inl ⟨x0, ?_, ?_⟩) h
    · ext y
      constructor
      · intro hy
        have hi : eC.symm ⟨y, hy⟩ = i0 :=
          congrArg Subtype.val (single.elim (lift (eC.symm ⟨y, hy⟩)) (lift i0))
        have := congrArg Subtype.val (eC.symm.injective hi)
        exact this
      · intro hy
        rw [Set.mem_singleton_iff.1 hy]
        exact hx0
    · have hz := zero (lift i0) (lift i0)
      change P.interaction.table (eC i0).val (eC i0).val = 0 at hz
      rw [Equiv.apply_symm_apply] at hz
      change P.field.intoQbar (P.interaction.table x0 x0) = 0
      rw [hz, map_zero]

/-- **A block of none of the three kinds is `#P`-hard.** If the block of the
support of `M` containing `x` is not an isolated colour and has neither a
nonbipartite normal form nor a bipartite normal form between two sides with
zero entries inside each side, the problem of the block is `#P`-hard. -/
theorem isTuringHard_block_of_not_blockHasForm (hO : NoNormalFormIsHard)
    (hB : NoBipartiteNormalFormIsHard) (P : Presentation q) (x : Fin q)
    (h : ¬ BlockHasForm P.denotation.table (supportBlock P.denotation.table x)) :
    IsTuringHard (blockPresentation P x) := by
  rw [supportBlock_denotation_eq_supp] at h
  rw [blockPresentation, blockColours_eq_supportBlockFinset]
  exact isTuringHard_supportBlock_of_not_blockHasForm hO hB P _ h

/-- **If some block is of none of the three kinds, `M` is `#P`-hard.** -/
theorem isTuringHard_of_not_blockHasForm (hO : NoNormalFormIsHard)
    (hB : NoBipartiteNormalFormIsHard) (P : Presentation q) (x : Fin q)
    (h : ¬ BlockHasForm P.denotation.table (supportBlock P.denotation.table x)) :
    IsTuringHard P :=
  isTuringHard_of_block P x (isTuringHard_block_of_not_blockHasForm hO hB P x h)

end SymPlGH.Paper
