module

public import SymPlGH.Decision.Spaces.Graded.GChecks

/-!
# Inputs and bridges of the graded word test

Section 44 (the embeddings of the input objects into sums of mixed words are used, checking
the projections and the specified maps; a partition of `1_K` into nonzero orthogonal central
projections `e_i` is supplied, grouped into components, with a chosen `o` in each; without letters between groups the
checks separate by group; for each `i` bimodules `D_i` from `i` to `o` and `D'_i` from `o` to `i` are given, ..., and
a bimodule isometry `a_i : e_i K → D_i D'_i`).

`GradedInputs`: for each input letter `Z` of the corner a presented object `A_Z`, a valid string `v_Z` (the
string of its label) and an isometry up to a positive scalar `e_Z : Z → A_Z v_Z`, with admissible range
projection.

`Bridges`: a finite partition of the unit into the projections `e_i = a_i a_i^*`, orthogonal and summing to one,
the chosen index of the component of each index, and the bridges `D_i`, `D'_i` and `a_i : 1 → D_i D'_i` with the
supports of the bridges. The decomposition of words into paths and the recovery (`GCut`) use only these; a letter
of the original problem may join two indices of one component (Section 44: they are joined by the nonzero corners of
`W, W^∨`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

variable (G) in
/-- **The input letters of the corner** (Section 44): each input object `Z` embedded by an isometry up to a
positive scalar into a presented object of `T` followed by a valid string, with admissible range projection. -/
structure GradedInputs (gc : GradedChecks (d := d) G) where
  /-- The input letters. -/
  ι : Type
  /-- Their objects. -/
  Z : ι → C
  /-- The presented objects `A_Z`. -/
  A : ι → PObj (genWordCat d G)
  /-- The strings of the labels. -/
  v : ι → List (GLetter gc.Φ.n)
  v_valid : ∀ z, gc.Φ.Valid (v z)
  /-- The embeddings `e_Z : Z → A_Z v_Z`. -/
  e : ∀ z, Z z ⟶ (A z).X ⊗ (strS gc.ltr (v z)).V
  /-- Their scalars. -/
  c : ι → ℝ
  c_pos : ∀ z, 0 < c z
  e_iso : ∀ z, e z ≫ d.adjoint (e z) = (c z : ℂ) • 𝟙 _
  /-- "Checking the projections": the range projection is admissible. -/
  proj : ∀ z, (strS gc.ltr (v z)).Adm (A := A z) (B := A z) (d.adjoint (e z) ≫ e z)

variable (d) in
/-- **The bridges to one corner per component** (Section 44), for the original problem with letters
`gl R D : Λ ⊕ κ → C`: the chosen index of the component of each index, the bridges `D_i`, `D'_i` and the
isometries `a_i : 1 → D_i D'_i`, whose range projections `e_i = a_i a_i^*` of the unit are orthogonal and sum to
one; `D_i` has left support `i` and `D'_i` right support `i`. The projections need not act equally on the two
sides of a letter: a letter may join two indices of one component. -/
structure Bridges (R : κ → C) (D : Λ → C) where
  /-- The indices of the partition of the unit. -/
  I : Type
  fin : Fintype I
  /-- The chosen index `o` of the component of each index. -/
  o : I → I
  o_o : ∀ i, o (o i) = o i
  /-- The bridges `D_i : i → o` and `D'_i : o → i`. -/
  Db : I → C
  Db' : I → C
  /-- The isometries `a_i : e_i K → D_i D'_i`; `e_i := a_i a_i^*`. -/
  a : ∀ i, 𝟙_ C ⟶ Db i ⊗ Db' i
  e_orth : ∀ i j, i ≠ j → (a i ≫ d.adjoint (a i)) ≫ (a j ≫ d.adjoint (a j)) = 0
  e_sum : (∑ i ∈ @Finset.univ I fin, a i ≫ d.adjoint (a i)) = 𝟙 (𝟙_ C)
  /-- `D_i` has left support `i`. -/
  Db_left : ∀ i, (λ_ (Db i)).inv ≫ (a i ≫ d.adjoint (a i)) ▷ Db i ≫ (λ_ (Db i)).hom = 𝟙 (Db i)
  /-- `D'_i` has right support `i`. -/
  Db'_right : ∀ i, (ρ_ (Db' i)).inv ≫ Db' i ◁ (a i ≫ d.adjoint (a i)) ≫ (ρ_ (Db' i)).hom = 𝟙 (Db' i)

end SymPlGH.Decision.Spaces.Graded
