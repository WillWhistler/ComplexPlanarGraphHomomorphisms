module

public import SymPlGH.Evaluation.Ordinary.Palette.StandardCups
public import SymPlGH.Evaluation.Ordinary.FermionicTensor
public import SymPlGH.Core.Matrix.MatrixUnitaries

/-!
# Standard cups moved by maps on their legs, and nested standard cups

Lemma 17.16 and Theorem 17.23.

Generated maps are composed with `spanComp`, `spanTensor` and `spanAdj` from the identities `spanId`, the left unitors
`spanUnitL` and the associators `spanAssoc`. In a regular fibre, a cup `ω` followed by maps `f ⊗ g` on its two legs
(`cupTensorComp`) has the vector of `ω` moved by the relative tensor product of the blocks of `f` and `g`
(`cupVec_tensor_comp`), so its component at `(l, m)` is `F(f)_(l,m) C F(g)_(m,l)ᵀ` (`cupComp_tensor_comp`). Hence a
standard cup compressed by isometries whose range projections it intertwines, `(f f* ⊗ 1) ω = (1 ⊗ g g*) ω`, is
standard (`CupStandard.compress`); in particular a standard cup moved by unitaries on its legs is standard
(`CupStandard.unitary_comp`).

The nested cup of two cups (`cupNest`) inserts the second between the legs of the first, through the inverse left
unitor and two associators. On pure tensors its vector follows from the naturality, the associativity and the unit
constraint of the tensor structure (`map_nestLeg_mulVec`, `map_reassoc_mulVec`, `cupNest_column`), and its component at
`(l, m)` is the block diagonal, over the middle label `k`, of the Kronecker products of the components of the two cups
at `(l, k)` and `(k, m)`, carried by the tensor structures of the two legs (`cupComp_cupNest`). So nested standard cups
are standard (`CupStandard.cupNest`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker BigOperators

variable {L : Type} {F : Alphabet L}

/-- The identity of a word, as a generated map. -/
abbrev spanId (X : Word L) : F.homSpan X X := ⟨1, F.one_mem X⟩

/-- The composite of two generated maps, the first one first. -/
abbrev spanComp {X Y Z : Word L} (f : F.homSpan X Y) (g : F.homSpan Y Z) : F.homSpan X Z :=
  ⟨g.1 * f.1, F.comp_mem f.2 g.2⟩

/-- The adjoint of a generated map. -/
abbrev spanAdj {X Y : Word L} (f : F.homSpan X Y) : F.homSpan Y X := ⟨f.1ᴴ, F.adjoint_mem f.2⟩

/-- The tensor product of two generated maps. -/
abbrev spanTensor {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') :
    F.homSpan (.tensor X Y) (.tensor X' Y') :=
  ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩

/-- The left unitor of a word, as a generated map. -/
abbrev spanUnitL (X : Word L) : F.homSpan (.tensor .empty X) X :=
  ⟨ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit), F.read_mem (.unitL X)⟩

/-- The associator of three words, as a generated map. -/
abbrev spanAssoc (X Y Z : Word L) : F.homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)) :=
  ⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)), F.read_mem (.assoc X Y Z)⟩

section Moves

variable {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- **A cup followed by maps on its legs.** -/
abbrev cupTensorComp {X Y X' Y' : Word L} (ω : F.homSpan .empty (.tensor X Y)) (f : F.homSpan X X')
    (g : F.homSpan Y Y') : F.homSpan .empty (.tensor X' Y') :=
  spanComp ω (spanTensor f g)

/-- **The vector of a cup followed by maps on its legs** is the vector of the cup moved by the relative tensor product
of the blocks of the maps. -/
theorem cupVec_tensor_comp {X Y X' Y' : Word L} (ω : F.homSpan .empty (.tensor X Y)) (f : F.homSpan X X')
    (g : F.homSpan Y Y') (l : Lab) :
    cupVec R (cupTensorComp ω f g) l =
      regRelKron R (fun a b => R.map f a b) (fun a b => R.map g a b) l l *ᵥ cupVec R ω l := by
  have hm : R.map (cupTensorComp ω f g) l l = R.map (spanTensor f g) l l * R.map ω l l :=
    R.map_comp ω (spanTensor f g) l l
  rw [cupVec, hm, ← Matrix.mulVec_mulVec, map_mulVec_unitPt, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, RegularFibre.J_natural_matrix, ← Matrix.mul_assoc, (R.j_unitary X' Y' l l).1, Matrix.one_mul]

/-- **The component of a cup followed by maps on its legs** at `(l, m)` is `F(f)_(l,m) C F(g)_(m,l)ᵀ`. -/
theorem cupComp_tensor_comp {X Y X' Y' : Word L} (ω : F.homSpan .empty (.tensor X Y)) (f : F.homSpan X X')
    (g : F.homSpan Y Y') (l m : Lab) :
    cupComp R (cupTensorComp ω f g) l m = R.map f l m * cupComp R ω l m * (R.map g m l)ᵀ := by
  ext i' j'
  rw [cupComp_apply, cupVec_tensor_comp, regRelKron, blockDiagonal'_mulVec_apply]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.mul_apply, transpose_apply,
    cupComp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The blocks of an isometry are isometries. -/
theorem map_isometry {X Y : Word L} (f : F.homSpan X Y) (hf : f.1ᴴ * f.1 = 1) (a b : Lab) :
    (R.map f a b)ᴴ * R.map f a b = 1 := by
  have h := R.map_comp f ⟨f.1ᴴ, F.adjoint_mem f.2⟩ a b
  rw [R.map_adjoint] at h
  rw [← h, ← R.map_one X a b]
  exact congrArg (fun z => R.map z a b) (Subtype.ext hf)

/-- The blocks of the range projection of a map are the range projections of its blocks. -/
theorem map_range {X Y : Word L} (f : F.homSpan X Y) (a b : Lab) :
    R.map ⟨f.1 * f.1ᴴ, F.comp_mem (F.adjoint_mem f.2) f.2⟩ a b = R.map f a b * (R.map f a b)ᴴ := by
  rw [R.map_comp ⟨f.1ᴴ, F.adjoint_mem f.2⟩ f a b, R.map_adjoint]

variable {R}

/-- **A standard cup compressed by isometries whose range projections it intertwines is standard** Lemma 17.16;
Theorem 17.23: if `f`, `g` are isometries onto the legs of a standard cup `ω` and `(f f* ⊗ 1) ω = (1 ⊗ g g*) ω`, then
`(f* ⊗ g*) ω` is standard. -/
theorem CupStandard.compress {X Y X' Y' : Word L} {ω : F.homSpan .empty (.tensor X Y)} (h : CupStandard R ω)
    (f : F.homSpan X' X) (g : F.homSpan Y' Y) (hf : f.1ᴴ * f.1 = 1) (hg : g.1ᴴ * g.1 = 1)
    (hint : cupTensorComp ω ⟨f.1 * f.1ᴴ, F.comp_mem (F.adjoint_mem f.2) f.2⟩ ⟨1, F.one_mem Y⟩ =
      cupTensorComp ω ⟨1, F.one_mem X⟩ ⟨g.1 * g.1ᴴ, F.comp_mem (F.adjoint_mem g.2) g.2⟩) :
    CupStandard R (cupTensorComp ω ⟨f.1ᴴ, F.adjoint_mem f.2⟩ ⟨g.1ᴴ, F.adjoint_mem g.2⟩) := by
  intro l m
  have hc := cupComp_tensor_comp R ω ⟨f.1ᴴ, F.adjoint_mem f.2⟩ ⟨g.1ᴴ, F.adjoint_mem g.2⟩ l m
  rw [R.map_adjoint, R.map_adjoint] at hc
  have hi : R.map f l m * (R.map f l m)ᴴ * cupComp R ω l m = cupComp R ω l m * (R.map g m l * (R.map g m l)ᴴ)ᵀ := by
    have h0 := congrArg (fun z => cupComp R z l m) hint
    rw [cupComp_tensor_comp, cupComp_tensor_comp, map_range, map_range, R.map_one, R.map_one, transpose_one,
      Matrix.mul_one, Matrix.one_mul] at h0
    exact h0
  have hU := map_isometry R f hf l m
  have hV := map_isometry R g hg m l
  set U := R.map f l m
  set V := R.map g m l
  set C := cupComp R ω l m
  obtain ⟨h1, h2⟩ := h l m
  rw [hc]
  have eT : ((Vᴴ)ᵀ)ᴴ = Vᵀ := by
    ext i j
    simp only [conjTranspose_apply, transpose_apply, star_star]
  constructor
  · calc Uᴴ * C * (Vᴴ)ᵀ * (Uᴴ * C * (Vᴴ)ᵀ)ᴴ = Uᴴ * C * ((Vᴴ)ᵀ * Vᵀ) * Cᴴ * U := by
          rw [conjTranspose_mul, conjTranspose_mul, eT, conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = Uᴴ * (C * (V * Vᴴ)ᵀ) * Cᴴ * U := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (U * Uᴴ * C) * Cᴴ * U := by rw [← hi]
      _ = (Uᴴ * U) * Uᴴ * (C * Cᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, h1, Matrix.one_mul, Matrix.mul_one, hU]
  · have hVT : Vᵀ * (Vᴴ)ᵀ = 1 := by rw [← transpose_mul, hV, transpose_one]
    calc (Uᴴ * C * (Vᴴ)ᵀ)ᴴ * (Uᴴ * C * (Vᴴ)ᵀ) = Vᵀ * Cᴴ * (U * Uᴴ * C) * (Vᴴ)ᵀ := by
          rw [conjTranspose_mul, conjTranspose_mul, eT, conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = Vᵀ * (Cᴴ * C) * (V * Vᴴ)ᵀ * (Vᴴ)ᵀ := by rw [hi]; simp only [Matrix.mul_assoc]
      _ = (Vᵀ * (Vᴴ)ᵀ) * (Vᵀ * (Vᴴ)ᵀ) := by
          rw [h2, Matrix.mul_one, transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVT, Matrix.one_mul]

/-- **A standard cup moved by unitaries on its legs is standard.** -/
theorem CupStandard.unitary_comp {X Y X' Y' : Word L} {ω : F.homSpan .empty (.tensor X Y)} (h : CupStandard R ω)
    (f : F.homSpan X X') (g : F.homSpan Y Y') (hf : f.1ᴴ * f.1 = 1) (hf' : f.1 * f.1ᴴ = 1) (hg : g.1ᴴ * g.1 = 1)
    (hg' : g.1 * g.1ᴴ = 1) : CupStandard R (cupTensorComp ω f g) := by
  have e : cupTensorComp ω f g =
      cupTensorComp ω ⟨(⟨f.1ᴴ, F.adjoint_mem f.2⟩ : F.homSpan X' X).1ᴴ, F.adjoint_mem (F.adjoint_mem f.2)⟩
        ⟨(⟨g.1ᴴ, F.adjoint_mem g.2⟩ : F.homSpan Y' Y).1ᴴ, F.adjoint_mem (F.adjoint_mem g.2)⟩ :=
    Subtype.ext (by simp only [conjTranspose_conjTranspose])
  rw [e]
  refine h.compress ⟨f.1ᴴ, F.adjoint_mem f.2⟩ ⟨g.1ᴴ, F.adjoint_mem g.2⟩ ?_ ?_ ?_
  · simpa only [conjTranspose_conjTranspose] using hf'
  · simpa only [conjTranspose_conjTranspose] using hg'
  · refine Subtype.ext ?_
    simp only [conjTranspose_conjTranspose, hf, hg]

end Moves

/-! ## Nested cups -/

section Nest

/-- **The nested cup** of two cups (Lemma 17.16, on tensor words by composing the pairings): the second cup
inserted between the legs of the first, with the legs `X ⊗ X'` and `Y' ⊗ Y`. -/
def cupNest {X Y X' Y' : Word L} (ω₁ : F.homSpan .empty (.tensor X Y)) (ω₂ : F.homSpan .empty (.tensor X' Y')) :
    F.homSpan .empty (.tensor (.tensor X X') (.tensor Y' Y)) :=
  spanComp (spanComp ω₁ (spanTensor (spanId X) (spanComp (spanAdj (spanUnitL Y)) (spanTensor ω₂ (spanId Y)))))
    (spanComp (spanTensor (spanId X) (spanAssoc X' Y' Y)) (spanAdj (spanAssoc X X' (.tensor Y' Y))))

/-- A vector is the sum of its coordinates on the standard basis. -/
private theorem eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) : v = ∑ s, v s • Pi.single s 1 := by
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A relative tensor vector at its own middle label. -/
theorem relTensorVec_apply_same {J₀ : Type} [DecidableEq J₀] {I₁ I₂ : J₀ → Type} (b : J₀) (x : I₁ b → ℂ)
    (y : I₂ b → ℂ) (i : I₁ b) (j : I₂ b) : relTensorVec b x y ⟨b, (i, j)⟩ = x i * y j := by
  simp only [relTensorVec]
  exact dite_eq_left trivial

/-- A relative tensor vector vanishes at the other middle labels. -/
theorem relTensorVec_apply_ne {J₀ : Type} [DecidableEq J₀] {I₁ I₂ : J₀ → Type} {b b' : J₀} (x : I₁ b → ℂ)
    (y : I₂ b → ℂ) (h : b' ≠ b) (i : I₁ b') (j : I₂ b') : relTensorVec b x y ⟨b', (i, j)⟩ = 0 := by
  simp only [relTensorVec]
  exact dite_eq_right h

variable {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- The inverse left unitor on a fibre vector is the tensor structure on the unit point and the vector. -/
theorem map_unitLInv_mulVec (Y : Word L) (k l : Lab) (y : R.Idx Y k l → ℂ) :
    R.map (spanAdj (spanUnitL Y)) k l *ᵥ y = R.J .empty Y k l *ᵥ relTensorVec k (Pi.single (R.unitPt k) 1) y := by
  have h := R.J_unitL Y k l y
  have hiso := map_isometry R (spanUnitL Y) (ofEquiv_adj_mul _) k l
  conv_lhs => rw [← h]
  rw [R.map_adjoint (spanUnitL Y), Matrix.mulVec_mulVec, hiso, Matrix.one_mulVec]

/-- **The inner leg of a nested cup** on a fibre vector: the vector beside the read inner cup. -/
theorem map_nestLeg_mulVec {X' Y' Y : Word L} (ω₂ : F.homSpan .empty (.tensor X' Y')) (k l : Lab)
    (y : R.Idx Y k l → ℂ) :
    R.map (spanComp (spanAdj (spanUnitL Y)) (spanTensor ω₂ (spanId Y))) k l *ᵥ y =
      R.J (.tensor X' Y') Y k l *ᵥ relTensorVec k (R.J X' Y' k k *ᵥ cupVec R ω₂ k) y := by
  rw [R.map_comp, ← Matrix.mulVec_mulVec, map_unitLInv_mulVec, R.j_natural, map_mulVec_unitPt, R.map_one,
    Matrix.one_mulVec]

/-- **The reassociation of a nested cup** on pure tensors: `x ⊗ ((x' ⊗ y') ⊗ y) ↦ (x ⊗ x') ⊗ (y' ⊗ y)`. -/
theorem map_reassoc_mulVec {X X' Y' Y : Word L} (l k m : Lab) (x : R.Idx X l k → ℂ) (x' : R.Idx X' k m → ℂ)
    (y' : R.Idx Y' m k → ℂ) (y : R.Idx Y k l → ℂ) :
    R.map (spanComp (spanTensor (spanId X) (spanAssoc X' Y' Y)) (spanAdj (spanAssoc X X' (.tensor Y' Y)))) l l *ᵥ
        (R.J X (.tensor (.tensor X' Y') Y) l l *ᵥ relTensorVec k x
          (R.J (.tensor X' Y') Y k l *ᵥ relTensorVec k (R.J X' Y' k k *ᵥ relTensorVec m x' y') y)) =
      R.J (.tensor X X') (.tensor Y' Y) l l *ᵥ relTensorVec m (R.J X X' l m *ᵥ relTensorVec k x x')
        (R.J Y' Y m l *ᵥ relTensorVec k y' y) := by
  have hA := R.J_assoc X' Y' Y k m k l x' y' y
  have hB := R.J_assoc X X' (.tensor Y' Y) l k m l x x' (R.J Y' Y m l *ᵥ relTensorVec k y' y)
  have hiso := map_isometry R (spanAssoc X X' (.tensor Y' Y)) (ofEquiv_adj_mul _) l l
  rw [R.map_comp, ← Matrix.mulVec_mulVec, R.j_natural, R.map_one, Matrix.one_mulVec, hA, ← hB,
    R.map_adjoint (spanAssoc X X' (.tensor Y' Y)), Matrix.mulVec_mulVec, hiso, Matrix.one_mulVec]

/-- **A column of the nested cup**: the image of the pure tensor `e_i ⊗ e_j` of the first cup's legs. -/
theorem cupNest_column {X Y X' Y' : Word L} (ω₂ : F.homSpan .empty (.tensor X' Y')) (l k : Lab) (i : R.Idx X l k)
    (j : R.Idx Y k l) :
    (R.J (.tensor X X') (.tensor Y' Y) l l)ᴴ *ᵥ
        (R.map (spanComp (spanTensor (spanId X) (spanAssoc X' Y' Y)) (spanAdj (spanAssoc X X' (.tensor Y' Y)))) l l *ᵥ
          (R.map (spanTensor (spanId X) (spanComp (spanAdj (spanUnitL Y)) (spanTensor ω₂ (spanId Y)))) l l *ᵥ
            (R.J X Y l l *ᵥ Pi.single (⟨k, (i, j)⟩ : Σ b, R.Idx X l b × R.Idx Y b l) 1))) =
      ∑ s : (Σ m, R.Idx X' k m × R.Idx Y' m k), cupVec R ω₂ k s •
        relTensorVec s.1 (R.J X X' l s.1 *ᵥ relTensorVec k (Pi.single i 1) (Pi.single s.2.1 1))
          (R.J Y' Y s.1 l *ᵥ relTensorVec k (Pi.single s.2.2 1) (Pi.single j 1)) := by
  rw [← regRelTensorVec_single R k i j, R.j_natural, R.map_one, Matrix.one_mulVec, map_nestLeg_mulVec]
  conv_lhs => rw [eq_sum_single (cupVec R ω₂ k)]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, RegularFermionFibre.relTensorVec_sum_left,
    RegularFermionFibre.relTensorVec_smul_left, RegularFermionFibre.relTensorVec_sum_right,
    RegularFermionFibre.relTensorVec_smul_right]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← regRelTensorVec_single R s.1 s.2.1 s.2.2]
  congr 1
  rw [map_reassoc_mulVec, Matrix.mulVec_mulVec, (R.j_unitary _ _ l l).1, Matrix.one_mulVec]

/-- **The vector of a nested cup**, entry by entry: the products of the components of the two cups, carried by the
tensor structures of the two legs. -/
theorem cupVec_cupNest_apply {X Y X' Y' : Word L} (ω₁ : F.homSpan .empty (.tensor X Y))
    (ω₂ : F.homSpan .empty (.tensor X' Y')) (l m : Lab) (p : R.Idx (.tensor X X') l m) (q : R.Idx (.tensor Y' Y) m l) :
    cupVec R (cupNest ω₁ ω₂) l ⟨m, (p, q)⟩ =
      ∑ k, ∑ i : R.Idx X l k, ∑ j : R.Idx Y k l, ∑ i' : R.Idx X' k m, ∑ j' : R.Idx Y' m k,
        cupComp R ω₁ l k i j * cupComp R ω₂ k m i' j' * R.J X X' l m p ⟨k, (i, i')⟩ *
          R.J Y' Y m l q ⟨k, (j', j)⟩ := by
  have hmap : R.map (cupNest ω₁ ω₂) l l =
      R.map (spanComp (spanTensor (spanId X) (spanAssoc X' Y' Y)) (spanAdj (spanAssoc X X' (.tensor Y' Y)))) l l *
        (R.map (spanTensor (spanId X) (spanComp (spanAdj (spanUnitL Y)) (spanTensor ω₂ (spanId Y)))) l l *
          R.map ω₁ l l) := by
    rw [cupNest, R.map_comp]
    exact congrArg (_ * ·) (R.map_comp _ _ l l)
  rw [cupVec, hmap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, map_mulVec_unitPt, eq_sum_single (cupVec R ω₁ l)]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [cupNest_column]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.mul_sum, Finset.sum_eq_single m]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [relTensorVec_apply_same, regRelTensorVec_single, regRelTensorVec_single, mulVec_single_one,
      mulVec_single_one, col_apply, col_apply, cupComp_apply, cupComp_apply]
    ring
  · intro m' _ hm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ => ?_)
    rw [relTensorVec_apply_ne _ _ (Ne.symm hm), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ m) h

/-- **The component of a nested cup** at `(l, m)`: the block diagonal, over the middle label `k`, of the Kronecker
products of the components of the two cups at `(l, k)` and `(k, m)`, carried by the tensor structures of the legs. -/
theorem cupComp_cupNest {X Y X' Y' : Word L} (ω₁ : F.homSpan .empty (.tensor X Y))
    (ω₂ : F.homSpan .empty (.tensor X' Y')) (l m : Lab) :
    cupComp R (cupNest ω₁ ω₂) l m =
      R.J X X' l m * blockDiagonal' (fun k => (cupComp R ω₁ l k ⊗ₖ cupComp R ω₂ k m).submatrix id Prod.swap) *
        (R.J Y' Y m l)ᵀ := by
  ext p q
  rw [cupComp_apply, cupVec_cupNest_apply, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_eq_single k]
  · rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [blockDiagonal'_apply_eq, submatrix_apply, kroneckerMap_apply]
    simp only [id, Prod.swap]
    ring
  · intro k' _ hk
    refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun j _ => ?_
    rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hk), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ k) h

variable {R}

/-- A Kronecker product of unitaries, with the columns swapped, is unitary. -/
theorem kronecker_swap_unitary {α β γ δ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] (A : Matrix α γ ℂ) (B : Matrix β δ ℂ)
    (hA : A * Aᴴ = 1 ∧ Aᴴ * A = 1) (hB : B * Bᴴ = 1 ∧ Bᴴ * B = 1) :
    (A ⊗ₖ B).submatrix id Prod.swap * ((A ⊗ₖ B).submatrix id Prod.swap)ᴴ = 1 ∧
      ((A ⊗ₖ B).submatrix id Prod.swap)ᴴ * (A ⊗ₖ B).submatrix id Prod.swap = 1 := by
  have e : (Prod.swap : δ × γ → γ × δ) = ⇑(Equiv.prodComm δ γ) := rfl
  rw [e, conjTranspose_submatrix]
  constructor
  · rw [← submatrix_mul (A ⊗ₖ B) (A ⊗ₖ B)ᴴ id (Equiv.prodComm δ γ) id (Equiv.prodComm δ γ).bijective,
      conjTranspose_kronecker, ← mul_kronecker_mul, hA.1, hB.1, one_kronecker_one, submatrix_id_id]
  · rw [← submatrix_mul (A ⊗ₖ B)ᴴ (A ⊗ₖ B) (Equiv.prodComm δ γ) id (Equiv.prodComm δ γ) Function.bijective_id,
      conjTranspose_kronecker, ← mul_kronecker_mul, hA.2, hB.2, one_kronecker_one, submatrix_one_equiv]

/-- **Nested standard cups are standard** (Lemma 17.16): the
components of the nested cup are block diagonal Kronecker products of unitaries, carried by the unitary tensor
structures of the legs. -/
theorem CupStandard.cupNest {X Y X' Y' : Word L} {ω₁ : F.homSpan .empty (.tensor X Y)}
    {ω₂ : F.homSpan .empty (.tensor X' Y')} (h₁ : CupStandard R ω₁) (h₂ : CupStandard R ω₂) :
    CupStandard R (cupNest ω₁ ω₂) := by
  intro l m
  rw [cupComp_cupNest]
  obtain ⟨hB2, hB1⟩ := blockDiagonal'_unitary _
    (fun k => (kronecker_swap_unitary (cupComp R ω₁ l k) (cupComp R ω₂ k m) (h₁ l k) (h₂ k m)).2)
    (fun k => (kronecker_swap_unitary (cupComp R ω₁ l k) (cupComp R ω₂ k m) (h₁ l k) (h₂ k m)).1)
  set B := blockDiagonal' (fun k => (cupComp R ω₁ l k ⊗ₖ cupComp R ω₂ k m).submatrix id Prod.swap)
  obtain ⟨hJ1, hJ1'⟩ := R.j_unitary X X' l m
  obtain ⟨hJ2, hJ2'⟩ := R.j_unitary Y' Y m l
  have hT1 : (R.J Y' Y m l)ᵀ * ((R.J Y' Y m l)ᵀ)ᴴ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, hJ2, transpose_one]
  have hT2 : ((R.J Y' Y m l)ᵀ)ᴴ * (R.J Y' Y m l)ᵀ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, hJ2', transpose_one]
  constructor
  · rw [conjTranspose_mul, conjTranspose_mul]
    calc R.J X X' l m * B * (R.J Y' Y m l)ᵀ * (((R.J Y' Y m l)ᵀ)ᴴ * (Bᴴ * (R.J X X' l m)ᴴ)) =
        R.J X X' l m * (B * ((R.J Y' Y m l)ᵀ * ((R.J Y' Y m l)ᵀ)ᴴ) * Bᴴ) * (R.J X X' l m)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hT1, Matrix.mul_one, hB1, Matrix.mul_one, hJ1']
  · rw [conjTranspose_mul, conjTranspose_mul]
    calc ((R.J Y' Y m l)ᵀ)ᴴ * (Bᴴ * (R.J X X' l m)ᴴ) * (R.J X X' l m * B * (R.J Y' Y m l)ᵀ) =
        ((R.J Y' Y m l)ᵀ)ᴴ * (Bᴴ * ((R.J X X' l m)ᴴ * R.J X X' l m) * B) * (R.J Y' Y m l)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hJ1, Matrix.mul_one, hB2, Matrix.mul_one, hT2]

end Nest

end SymPlGH.Evaluation.Ordinary
