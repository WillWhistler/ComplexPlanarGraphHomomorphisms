module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXAdjacent

/-!
# The components of the controlled projector of an odd strand

Theorem 17.23. The actions on an odd strand are linear in the state, and the right actions of
a resolution of the unit by orthogonal self-conjugate idempotent states are orthogonal self-adjoint idempotents
resolving the read projection (`splitActX_blocks_comp`, `splitActX_blocks_adjoint`, `sum_splitActX_blocks`).

The left actions of such a resolution are orthogonal self-adjoint idempotents resolving the read projection as well
(`leftActX_blocks_comp`, `leftActX_blocks_adjoint`, `sum_leftActX_blocks`), commuting with the right actions.

When the pinned grade readers of the strand are a multiple `a` of self-adjoint orthogonal idempotents resolving the
identity, the total grade reader pinned at `k` is `c a²` times the compression of the products of the grade factors
over the pairs of grades adding to `k` (`pinned_readX_eq_gradePairs`), and the readers resolve `c a²` times the read
projection (`sum_pinned_readX`). The components (`compX`: the total grade reader at `k` followed by the adjoints of the
left action of the block `i` and of the right action of the block `j`, normalized by `(c a²)⁻¹`; Theorem 17.23)
resolve the read projection (`sum_compX`), are absorbed by it on both sides (`compX_projR`), are of the form `V
V†` and are absorbed by the two actions of the blocks of their tag when the total grade reader commutes with
those actions (`compX_psd`, `compX_absorb`), commute with every map commuting with the total grade reader and
the two actions of the blocks (`compX_comm`), and have the label support of their tag (`compX_labelSupport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-! ## The actions are linear in the state -/

/-- The split action of zero is zero. -/
theorem splitActX_zero (o : Bool) : splitActX P words R o 0 = 0 := by
  unfold splitActX
  rw [MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]

/-- The split action is homogeneous. -/
theorem splitActX_smul (o : Bool) (r : ℂ) (x : 𝟙_ Q ⟶ R.w αA) :
    splitActX P words R o (r • x) = r • splitActX P words R o x := by
  unfold splitActX
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

/-- The split action is additive over finite sums. -/
theorem splitActX_sum (o : Bool) {ι' : Type} (s : Finset ι') (x : ι' → (𝟙_ Q ⟶ R.w αA)) :
    splitActX P words R o (∑ i ∈ s, x i) = ∑ i ∈ s, splitActX P words R o (x i) := by
  unfold splitActX
  rw [whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]

/-- The left action of zero is zero. -/
theorem leftActX_zero (o : Bool) : leftActX P words R o 0 = 0 := by
  unfold leftActX
  rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]

/-- The left action is homogeneous. -/
theorem leftActX_smul (o : Bool) (r : ℂ) (x : 𝟙_ Q ⟶ R.w αA) :
    leftActX P words R o (r • x) = r • leftActX P words R o x := by
  unfold leftActX
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- The left action is additive over finite sums. -/
theorem leftActX_sum (o : Bool) {ι' : Type} (s : Finset ι') (x : ι' → (𝟙_ Q ⟶ R.w αA)) :
    leftActX P words R o (∑ i ∈ s, x i) = ∑ i ∈ s, leftActX P words R o (x i) := by
  unfold leftActX
  rw [sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]

/-! ## The right actions of a resolution of the unit by orthogonal idempotent states -/

variable {m : ℕ} (z : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))

/-- **The right actions of orthogonal idempotent states are orthogonal idempotents.** -/
theorem splitActX_blocks_comp (hmul : ∀ i j, prodStates P words R (z i) (z j) = if i = j then z i else 0)
    (o : Bool) (i j : Fin m) :
    splitActX P words R o (z i) ≫ splitActX P words R o (z j) = if i = j then splitActX P words R o (z i) else 0 := by
  rw [splitActX_comp, hmul]
  split_ifs
  · rfl
  · exact splitActX_zero P words R o

/-- **The right actions of self-conjugate states are self-adjoint.** -/
theorem splitActX_blocks_adjoint (hstar : ∀ i, starStateR P words R (z i) = z i) (o : Bool) (i : Fin m) :
    d.adjoint (splitActX P words R o (z i)) = splitActX P words R o (z i) := by
  rw [splitActX_adjoint, hstar]

/-- **The right actions of a resolution of the unit resolve the read projection.** -/
theorem sum_splitActX_blocks (hsum : ∑ i, z i = unitReadA P words R) (o : Bool) :
    ∑ i, splitActX P words R o (z i) = pairOpenR P words R o ≫ pairCloseR P words R o := by
  rw [← splitActX_sum, hsum, splitActX_unit]

/-! ## The total grade reader through the grade factors of the strand -/

/-- The tensor product of scalar multiples of morphisms is the product scalar times their tensor
    product. -/
theorem smul_tensorHom_smul {X Y X' Y' : Q} (r r' : ℂ) (f : X ⟶ Y) (g : X' ⟶ Y') :
    (r • f) ⊗ₘ (r' • g) = (r * r') • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, ← MonoidalCategory.tensorHom_def]

variable {D : ℕ}

/-- **The tensor products of the grade factors of the strand over the pairs of grades adding to `k`.** -/
def gradePairs (gr : Fin D → (R.w αA ⟶ R.w αA)) (add : Fin D → Fin D → Fin D) (k : Fin D) :
    R.w αA ⊗ R.w αA ⟶ R.w αA ⊗ R.w αA :=
  ∑ gh ∈ Finset.univ.filter (fun gh : Fin D × Fin D => add gh.1 gh.2 = k), gr gh.1 ⊗ₘ gr gh.2

/-- **The products of grade factors resolving the identity resolve the identity of the pair.** -/
theorem sum_gradePairs {gr : Fin D → (R.w αA ⟶ R.w αA)} (htotal : ∑ g, gr g = 𝟙 _) (add : Fin D → Fin D → Fin D) :
    ∑ k, gradePairs P words R gr add k = 𝟙 _ := by
  unfold gradePairs
  rw [Finset.sum_fiberwise Finset.univ (fun gh : Fin D × Fin D => add gh.1 gh.2) (fun gh => gr gh.1 ⊗ₘ gr gh.2),
    Fintype.sum_prod_type]
  simp_rw [← tensor_sum]
  rw [← sum_tensor, htotal, MonoidalCategory.id_tensorHom_id]

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] (O : OpenedPoints d (R.w (Word.letter (none : PLetter L.period))) D)

/-- **The total grade reader pinned at a tag through the grade factors of the strand**, when the pinned grade readers of
the strand are multiples of the grade factors. -/
theorem pinned_readX_eq_gradePairs (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ}
    (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) {a : ℂ}
    {gr : Fin D → (R.w αA ⟶ R.w αA)} (hpin : ∀ g, R.pinned O (stateReadA P words) g = a • gr g) (o : Bool) (k : Fin D) :
    R.pinned O (stateReadX P words o) k =
      (c * a ^ 2) • (pairOpenR P words R o ≫ gradePairs P words R gr add k ≫ pairCloseR P words R o) := by
  rw [stateReadX_pinned_routed P words R O o hpass hc hadd k, gradePairs]
  simp only [hpin, smul_tensorHom_smul, ← Finset.smul_sum, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [← pow_two]

/-- **The total grade readers resolve a multiple of the read projection.** -/
theorem sum_pinned_readX (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ} (hc : c ≠ 0)
    {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) {a : ℂ} {gr : Fin D → (R.w αA ⟶ R.w αA)}
    (hpin : ∀ g, R.pinned O (stateReadA P words) g = a • gr g) (htotal : ∑ g, gr g = 𝟙 _) (o : Bool) :
    ∑ k, R.pinned O (stateReadX P words o) k = (c * a ^ 2) • (pairOpenR P words R o ≫ pairCloseR P words R o) := by
  rw [Finset.sum_congr rfl fun k _ => pinned_readX_eq_gradePairs P words R O hpass hc hadd hpin o k,
    ← Finset.smul_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp, sum_gradePairs P words R htotal,
    Category.id_comp]

/-- The read projection absorbs the total grade reader on the left. -/
theorem projR_pinned_readX (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ} (hc : c ≠ 0)
    {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) (o : Bool) (k : Fin D) :
    (pairOpenR P words R o ≫ pairCloseR P words R o) ≫ R.pinned O (stateReadX P words o) k =
      R.pinned O (stateReadX P words o) k := by
  rw [stateReadX_pinned_routed P words R O o hpass hc hadd k, Linear.comp_smul, Category.assoc,
    reassoc_of% (pairOpenR_idem P words R o)]

/-! ## The left actions of the blocks -/

/-- **The left actions of orthogonal idempotent states are orthogonal idempotents.** -/
theorem leftActX_blocks_comp (hmul : ∀ i j, prodStates P words R (z i) (z j) = if i = j then z i else 0)
    (o : Bool) (i j : Fin m) :
    leftActX P words R o (z i) ≫ leftActX P words R o (z j) = if i = j then leftActX P words R o (z i) else 0 := by
  rw [leftActX_comp, hmul]
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Ne.symm h, leftActX_zero]

/-- **The left actions of self-conjugate states are self-adjoint.** -/
theorem leftActX_blocks_adjoint (hstarL : ∀ i, starState P words R (z i) = z i) (o : Bool) (i : Fin m) :
    d.adjoint (leftActX P words R o (z i)) = leftActX P words R o (z i) := by
  rw [leftActX_adjoint, hstarL]

/-- **The left actions of a resolution of the unit resolve the read projection.** -/
theorem sum_leftActX_blocks (hsum : ∑ i, z i = unitReadA P words R) (o : Bool) :
    ∑ i, leftActX P words R o (z i) = pairOpenR P words R o ≫ pairCloseR P words R o := by
  rw [← leftActX_sum, hsum, leftActX_unit]

/-- The right action of a block absorbs the read projection. -/
theorem splitActX_block_projR (hmul : ∀ i j, prodStates P words R (z i) (z j) = if i = j then z i else 0)
    (hsum : ∑ i, z i = unitReadA P words R) (o : Bool) (i : Fin m) :
    splitActX P words R o (z i) ≫ (pairOpenR P words R o ≫ pairCloseR P words R o) = splitActX P words R o (z i) := by
  rw [← sum_splitActX_blocks P words R z hsum o, Preadditive.comp_sum]
  simp only [splitActX_blocks_comp P words R z hmul o i, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-! ## The components -/

/-- **The components of the controlled projector of an odd strand** at the product points (Theorem 17.23): the total
grade reader at `k`, then the adjoint of the left action
of the state `i` and the adjoint of the right action of the state `j` through the split, normalized. -/
def compX (c a : ℂ) (o : Bool) (k : Fin D) (i j : Fin m) :
    R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))) :=
  (c * a ^ 2)⁻¹ • (R.pinned O (stateReadX P words o) k ≫ d.adjoint (leftActX P words R o (z i)) ≫
    d.adjoint (splitActX P words R o (z j)))

/-- The components of the controlled projector of an odd strand are given by the explicit formula
    in the matrix units of the strand. -/
theorem compX_eq (hstarL : ∀ i, starState P words R (z i) = z i) (hstar : ∀ i, starStateR P words R (z i) = z i)
    (c a : ℂ) (o : Bool) (k : Fin D) (i j : Fin m) :
    compX P words R z O c a o k i j =
      (c * a ^ 2)⁻¹ • (R.pinned O (stateReadX P words o) k ≫ leftActX P words R o (z i) ≫
        splitActX P words R o (z j)) := by
  unfold compX
  rw [leftActX_blocks_adjoint P words R z hstarL, splitActX_blocks_adjoint P words R z hstar]

/-- **The components resolve the read projection.** -/
theorem sum_compX (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ} (hc : c ≠ 0)
    {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w αA ⟶ R.w αA)} (hpin : ∀ g, R.pinned O (stateReadA P words) g = a • gr g)
    (htotal : ∑ g, gr g = 𝟙 _) (hstarL : ∀ i, starState P words R (z i) = z i)
    (hstar : ∀ i, starStateR P words R (z i) = z i) (hsum : ∑ i, z i = unitReadA P words R) (o : Bool) :
    ∑ k, ∑ i, ∑ j, compX P words R z O c a o k i j = pairOpenR P words R o ≫ pairCloseR P words R o := by
  have hk : ∀ k, ∑ i, ∑ j, compX P words R z O c a o k i j =
      (c * a ^ 2)⁻¹ • (R.pinned O (stateReadX P words o) k ≫
        (pairOpenR P words R o ≫ pairCloseR P words R o) ≫ (pairOpenR P words R o ≫ pairCloseR P words R o)) := by
    intro k
    simp only [compX_eq P words R z O hstarL hstar, ← Finset.smul_sum, ← Preadditive.comp_sum]
    rw [sum_splitActX_blocks P words R z hsum o, ← Preadditive.sum_comp, sum_leftActX_blocks P words R z hsum o]
  rw [Finset.sum_congr rfl fun k _ => hk k, ← Finset.smul_sum, ← Preadditive.sum_comp,
    sum_pinned_readX P words R O hpass hc hadd hpin htotal o, Linear.smul_comp, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero hc (pow_ne_zero 2 ha)), one_smul]
  simp only [Category.assoc, reassoc_of% (pairOpenR_idem P words R o)]

/-- **The read projection absorbs the components on both sides.** -/
theorem compX_projR (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ} (hc : c ≠ 0)
    {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add)
    (hmul : ∀ i j, prodStates P words R (z i) (z j) = if i = j then z i else 0)
    (hstarL : ∀ i, starState P words R (z i) = z i) (hstar : ∀ i, starStateR P words R (z i) = z i)
    (hsum : ∑ i, z i = unitReadA P words R) (a : ℂ) (o : Bool) (k : Fin D) (i j : Fin m) :
    compX P words R z O c a o k i j ≫ (pairOpenR P words R o ≫ pairCloseR P words R o) =
        compX P words R z O c a o k i j ∧
      (pairOpenR P words R o ≫ pairCloseR P words R o) ≫ compX P words R z O c a o k i j =
        compX P words R z O c a o k i j := by
  rw [compX_eq P words R z O hstarL hstar]
  refine ⟨?_, ?_⟩
  · rw [Linear.smul_comp]
    simp only [Category.assoc]
    rw [splitActX_block_projR P words R z hmul hsum o j]
  · rw [Linear.comp_smul, ← Category.assoc, projR_pinned_readX P words R O hpass hc hadd o k]

/-- The adjoint of a tensor product of maps is the tensor product of the adjoints. -/
theorem adjoint_tensorHom_monoidal {X Y X' Y' : Q} (f : X ⟶ Y) (g : X' ⟶ Y') :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft]
  exact (tensorHom_def' _ _).symm

/-- **The products of self-adjoint grade factors are self-adjoint.** -/
theorem gradePairs_adjoint {gr : Fin D → (R.w αA ⟶ R.w αA)} (hadj : ∀ g, d.adjoint (gr g) = gr g)
    (add : Fin D → Fin D → Fin D) (k : Fin D) :
    d.adjoint (gradePairs P words R gr add k) = gradePairs P words R gr add k := by
  unfold gradePairs
  rw [map_sum]
  exact Finset.sum_congr rfl fun gh _ => by rw [adjoint_tensorHom_monoidal, hadj, hadj]

/-- **The products of orthogonal idempotent grade factors are idempotent.** -/
theorem gradePairs_idem {gr : Fin D → (R.w αA ⟶ R.w αA)} (hgr : ∀ g g', gr g ≫ gr g' = if g = g' then gr g else 0)
    (add : Fin D → Fin D → Fin D) (k : Fin D) :
    gradePairs P words R gr add k ≫ gradePairs P words R gr add k = gradePairs P words R gr add k := by
  unfold gradePairs
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun gh hgh => ?_
  rw [Preadditive.comp_sum]
  have e : ∀ gh' : Fin D × Fin D, (gr gh.1 ⊗ₘ gr gh.2) ≫ (gr gh'.1 ⊗ₘ gr gh'.2) =
      if gh = gh' then gr gh.1 ⊗ₘ gr gh.2 else 0 := by
    intro gh'
    rw [tensorHom_comp_tensorHom, hgr, hgr]
    obtain ⟨g, h⟩ := gh
    obtain ⟨g', h'⟩ := gh'
    by_cases e1 : g = g' <;> by_cases e2 : h = h' <;>
      simp [e1, e2, MonoidalPreadditive.tensor_zero, MonoidalPreadditive.zero_tensor]
  simp only [e, Finset.sum_ite_eq, hgh, ↓reduceIte]

/-- **The components are positive**: when the total grade reader commutes with the left action of the block `i` and
the right action of the block `j`, and the pinned grade readers of the strand are multiples of self-adjoint orthogonal
idempotents, the component is `V ≫ V†`. -/
theorem compX_psd (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ} (hc : c ≠ 0)
    {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) {a : ℂ} (ha : a ≠ 0)
    {gr : Fin D → (R.w αA ⟶ R.w αA)} (hpin : ∀ g, R.pinned O (stateReadA P words) g = a • gr g)
    (hgr : ∀ g g', gr g ≫ gr g' = if g = g' then gr g else 0) (hadj : ∀ g, d.adjoint (gr g) = gr g)
    (hmul : ∀ i j, prodStates P words R (z i) (z j) = if i = j then z i else 0)
    (hstarL : ∀ i, starState P words R (z i) = z i) (hstar : ∀ i, starStateR P words R (z i) = z i) (o : Bool)
    (k : Fin D) (i j : Fin m)
    (hL3 : R.pinned O (stateReadX P words o) k ≫ leftActX P words R o (z i) =
      leftActX P words R o (z i) ≫ R.pinned O (stateReadX P words o) k)
    (hS3 : R.pinned O (stateReadX P words o) k ≫ splitActX P words R o (z j) =
      splitActX P words R o (z j) ≫ R.pinned O (stateReadX P words o) k) :
    compX P words R z O c a o k i j =
      (leftActX P words R o (z i) ≫ splitActX P words R o (z j) ≫ pairOpenR P words R o ≫
          gradePairs P words R gr add k) ≫
        d.adjoint (leftActX P words R o (z i) ≫ splitActX P words R o (z j) ≫ pairOpenR P words R o ≫
          gradePairs P words R gr add k) := by
  set Lz := leftActX P words R o (z i)
  set Sz := splitActX P words R o (z j)
  set T := pairOpenR P words R o ≫ gradePairs P words R gr add k ≫ pairCloseR P words R o
  have hca : (c * a ^ 2) ≠ 0 := mul_ne_zero hc (pow_ne_zero 2 ha)
  have hP : R.pinned O (stateReadX P words o) k = (c * a ^ 2) • T :=
    pinned_readX_eq_gradePairs P words R O hpass hc hadd hpin o k
  have hTL : T ≫ Lz = Lz ≫ T := by
    have h := hL3
    rw [hP, Linear.smul_comp, Linear.comp_smul] at h
    exact smul_right_injective _ hca h
  have hTS : T ≫ Sz = Sz ≫ T := by
    have h := hS3
    rw [hP, Linear.smul_comp, Linear.comp_smul] at h
    exact smul_right_injective _ hca h
  have hLL : Lz ≫ Lz = Lz := by
    rw [leftActX_blocks_comp P words R z hmul o i i, ite_eq_left_of_eq_true _ _ (eq_self i)]
  have hSS : Sz ≫ Sz = Sz := by
    rw [splitActX_blocks_comp P words R z hmul o j j, ite_eq_left_of_eq_true _ _ (eq_self j)]
  have hLS : Lz ≫ Sz = Sz ≫ Lz := leftActX_comm_splitActX P words R o (z i) (z j)
  have rhs : (Lz ≫ Sz ≫ pairOpenR P words R o ≫ gradePairs P words R gr add k) ≫
      d.adjoint (Lz ≫ Sz ≫ pairOpenR P words R o ≫ gradePairs P words R gr add k) = Lz ≫ Sz ≫ T ≫ Sz ≫ Lz := by
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_comp, gradePairs_adjoint P words R hadj, ← pairCloseR_eq_adjoint,
      splitActX_blocks_adjoint P words R z hstar, leftActX_blocks_adjoint P words R z hstarL]
    simp only [T, Category.assoc]
    rw [reassoc_of% (gradePairs_idem P words R hgr add k)]
  rw [rhs, compX_eq P words R z O hstarL hstar, hP, Linear.smul_comp, smul_smul, inv_mul_cancel₀ hca, one_smul]
  rw [reassoc_of% hTL, hTS]
  symm
  rw [reassoc_of% hTS, reassoc_of% hSS, hTL, ← reassoc_of% hLS, reassoc_of% hLL]

/-- **The components commute with every map commuting with the total grade reader and with the left and the right
action of the blocks.** -/
theorem compX_comm (hstarL : ∀ i, starState P words R (z i) = z i) (hstar : ∀ i, starStateR P words R (z i) = z i)
    (c a : ℂ) (o : Bool) (k : Fin D) (i j : Fin m)
    (f : R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))))
    (hE : R.pinned O (stateReadX P words o) k ≫ f = f ≫ R.pinned O (stateReadX P words o) k)
    (hzL : leftActX P words R o (z i) ≫ f = f ≫ leftActX P words R o (z i))
    (hzS : splitActX P words R o (z j) ≫ f = f ≫ splitActX P words R o (z j)) :
    compX P words R z O c a o k i j ≫ f = f ≫ compX P words R z O c a o k i j := by
  rw [compX_eq P words R z O hstarL hstar, Linear.smul_comp, Linear.comp_smul]
  congr 1
  simp only [Category.assoc]
  rw [hzS, reassoc_of% hzL, reassoc_of% hE]

/-- **The left and the right action of the blocks of its tag absorb a component** on both sides (Theorem 17.23), when
the total grade reader commutes with them. -/
theorem compX_absorb (hmul : ∀ i j, prodStates P words R (z i) (z j) = if i = j then z i else 0)
    (hstarL : ∀ i, starState P words R (z i) = z i) (hstar : ∀ i, starStateR P words R (z i) = z i)
    (c a : ℂ) (o : Bool) (k : Fin D) (i j : Fin m)
    (hL3 : R.pinned O (stateReadX P words o) k ≫ leftActX P words R o (z i) =
      leftActX P words R o (z i) ≫ R.pinned O (stateReadX P words o) k)
    (hS3 : R.pinned O (stateReadX P words o) k ≫ splitActX P words R o (z j) =
      splitActX P words R o (z j) ≫ R.pinned O (stateReadX P words o) k) :
    (leftActX P words R o (z i) ≫ splitActX P words R o (z j)) ≫ compX P words R z O c a o k i j =
        compX P words R z O c a o k i j ∧
      compX P words R z O c a o k i j ≫ (leftActX P words R o (z i) ≫ splitActX P words R o (z j)) =
        compX P words R z O c a o k i j := by
  have hLL : leftActX P words R o (z i) ≫ leftActX P words R o (z i) = leftActX P words R o (z i) := by
    rw [leftActX_blocks_comp P words R z hmul o i i, ite_eq_left_of_eq_true _ _ (eq_self i)]
  have hSS : splitActX P words R o (z j) ≫ splitActX P words R o (z j) = splitActX P words R o (z j) := by
    rw [splitActX_blocks_comp P words R z hmul o j j, ite_eq_left_of_eq_true _ _ (eq_self j)]
  have hLS := leftActX_comm_splitActX P words R o (z i) (z j)
  rw [compX_eq P words R z O hstarL hstar]
  refine ⟨?_, ?_⟩
  · rw [Linear.comp_smul]
    congr 1
    simp only [Category.assoc]
    rw [← reassoc_of% hS3, ← reassoc_of% hL3, ← reassoc_of% hLS, reassoc_of% hLL, hSS]
  · rw [Linear.smul_comp]
    congr 1
    simp only [Category.assoc]
    rw [← reassoc_of% hLS, reassoc_of% hLL, hSS]

/-! ## The label support of the components -/

section Support

variable {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels d Lab)

/-- Label support passes to multiples. -/
theorem labelSupport_smul {X : Q} {f : X ⟶ X} {σ : Lab → Lab} (hf : Pl.LabelSupport f σ) (r : ℂ) :
    Pl.LabelSupport (r • f) σ := by
  have h := PointedLabels.LabelSupport.conj Pl hf (r • 𝟙 X) (𝟙 X)
  rwa [Category.comp_id, Linear.smul_comp, Category.id_comp] at h

/-- **The total grade reader pinned at a tag has the label support of the tag**, when the pinned grade readers of the
strand have the supports of their tags and the supports compose along the group law (Theorem 17.23: the action of the
total grade on `X` composes the actions of both factors). -/
theorem pinned_readX_labelSupport (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ}
    (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) {σ : Fin D → Lab → Lab}
    (hσ : ∀ g h, σ (add g h) = σ h ∘ σ g) (hA : ∀ t, Pl.LabelSupport (R.pinned O (stateReadA P words) t) (σ t))
    (o : Bool) (k : Fin D) :
    Pl.LabelSupport (R.pinned O (stateReadX P words o) k) (σ k) := by
  rw [stateReadX_pinned_routed P words R O o hpass hc hadd k]
  refine labelSupport_smul Pl (PointedLabels.LabelSupport.conj Pl (PointedLabels.LabelSupport.sum Pl _
    fun gh hgh => ?_) _ _) c
  have hk : add gh.1 gh.2 = k := (Finset.mem_filter.mp hgh).2
  rw [← hk, hσ]
  exact PointedLabels.LabelSupport.tensor Pl (hA gh.1) (hA gh.2)

/-- **The components have the label support of their tag.** -/
theorem compX_labelSupport (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ}
    (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) {σ : Fin D → Lab → Lab}
    (hσ : ∀ g h, σ (add g h) = σ h ∘ σ g) (hA : ∀ t, Pl.LabelSupport (R.pinned O (stateReadA P words) t) (σ t))
    (a : ℂ) (o : Bool) (k : Fin D) (i j : Fin m) :
    Pl.LabelSupport (compX P words R z O c a o k i j) (σ k) := by
  have h := PointedLabels.LabelSupport.conj Pl (pinned_readX_labelSupport P words R O Pl hpass hc hadd hσ hA o k)
    (𝟙 _) (d.adjoint (leftActX P words R o (z i)) ≫ d.adjoint (splitActX P words R o (z j)))
  rw [Category.id_comp] at h
  exact labelSupport_smul Pl h _

end Support

end SymPlGH.Evaluation.Ordinary.Palette
