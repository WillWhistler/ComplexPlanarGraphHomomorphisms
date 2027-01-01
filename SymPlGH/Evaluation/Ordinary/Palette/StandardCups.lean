module

public import SymPlGH.Evaluation.Ordinary.FermionicFibre
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

/-!
# Standard native cups in the regular fibre

Lemma 17.16 (the native duality of `V` decomposes along the simple summands into solutions of the conjugate
equations, each of norm one, so in the regular weak fibre `F(X)_(a,b) = Hom(a, X ⊗ b)` the native right trace at
a right simple `b` of a projection `E` on `V` is `rank F(E)_(*,b)`), Theorem 17.23 (the pair of mutually dual
fibre bases is identified by the standard pairing).

A map `ω : 1 → X ⊗ Y` read in a regular fibre at the outer label `l` is a vector of the relative tensor product of
the fibres of `X` and `Y` over the middle labels; its **component** at the middle label `m` (`cupComp`) is a matrix
from the fibre of `Y` at `(m, l)` to that of `X` at `(l, m)`. The cup is **standard** (`CupStandard`) when every
component is unitary: the cup pairs an orthonormal basis of each fibre of `Y` with an orthonormal basis of the
matching fibre of `X`, with weight one.

For a standard cup:

* the closure of a family of blocks `E` on the second factor at the label `l` is the sum of the traces of the blocks
  over the left labels (`CupStandard.rightClosure`); for a generated map `E` this is the native right trace,
  `ω^*(1 ⊗ E)ω = ∑_m tr F(E)_(m,l)` at `l` (`CupStandard.rightTrace`), the rank of `F(E)` at the right label `l` for
  a projection `E`; and the same on the first factor (`CupStandard.left_closure`, `CupStandard.left_trace`);
* the squared norm of the component at `(x₀, b)` is the dimension of the fibre of `Y` at `(b, x₀)`
  (`CupStandard.weight`).

A labelled super fibre has an underlying regular fibre (`LabelledSuperFibre.toRegular`), so the statements apply to
the fibres read by the record theorem.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker BigOperators

section Labelled

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}

/-- **The regular fibre underlying a labelled super fibre**: its coordinates, the reading of the generated maps, the
tensor structure and the unit points, forgetting the parity and the palette structure. -/
def LabelledSuperFibre.toRegular (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) :
    RegularFibre F J₀ where
  Idx := Φ.Idx
  idxFintype := Φ.idxFintype
  idxDecEq := Φ.idxDecEq
  map f := Φ.map f
  J := Φ.J
  map_add := Φ.map_add
  map_smul := Φ.map_smul
  faithful := Φ.faithful
  map_one := Φ.map_one
  map_comp := Φ.map_comp
  map_adjoint := Φ.map_adjoint
  j_unitary := Φ.j_unitary
  j_natural := Φ.j_natural
  J_assoc := Φ.J_assoc
  unitPt := Φ.unitPt
  J_unitL := Φ.J_unitL
  J_unitR := Φ.J_unitR
  unit_dim := Φ.unit_dim
  closed := Φ.closed

end Labelled

section Blocks

variable {κ : Type} [Fintype κ] [DecidableEq κ] {α β : κ → Type} [∀ k, Fintype (β k)]

/-- A block-diagonal matrix acts on a vector block by block. -/
theorem blockDiagonal'_mulVec_apply (M : ∀ k, Matrix (α k) (β k) ℂ) (w : (Σ k, β k) → ℂ) (p : Σ k, α k) :
    (blockDiagonal' M *ᵥ w) p = (M p.1 *ᵥ fun q => w ⟨p.1, q⟩) p.2 := by
  obtain ⟨k, i⟩ := p
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · simp only [blockDiagonal'_apply_eq]
  · intro k' _ hk
    exact Finset.sum_eq_zero fun j _ => by rw [blockDiagonal'_apply_ne M i j (Ne.symm hk), zero_mul]
  · simp

/-- The quadratic form of a block-diagonal matrix is the sum of the quadratic forms of its blocks. -/
theorem star_dotProduct_blockDiagonal'_mulVec (M : ∀ k, Matrix (β k) (β k) ℂ) (w : (Σ k, β k) → ℂ) :
    star w ⬝ᵥ (blockDiagonal' M *ᵥ w) =
      ∑ k, star (fun q => w ⟨k, q⟩) ⬝ᵥ (M k *ᵥ fun q => w ⟨k, q⟩) := by
  simp only [dotProduct, Fintype.sum_sigma, blockDiagonal'_mulVec_apply, Pi.star_apply]

end Blocks

section Pairing

variable {γ δ : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

/-- `1 ⊗ E` on the vector of a matrix `W` multiplies `W` by the transpose of `E` on the right. -/
theorem one_kronecker_mulVec_apply (W : Matrix γ δ ℂ) (E : Matrix δ δ ℂ) (i : γ) (j : δ) :
    (((1 : Matrix γ γ ℂ) ⊗ₖ E) *ᵥ fun q : γ × δ => W q.1 q.2) (i, j) = ∑ j', E j j' * W i j' := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]
  rw [Finset.sum_eq_single i]
  · simp only [one_apply_eq, one_mul]
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j' _ => by rw [one_apply_ne (Ne.symm hi'), zero_mul, zero_mul]
  · simp

/-- `E ⊗ 1` on the vector of a matrix `W` multiplies `W` by `E` on the left. -/
theorem kronecker_one_mulVec_apply (W : Matrix γ δ ℂ) (E : Matrix γ γ ℂ) (i : γ) (j : δ) :
    ((E ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ fun q : γ × δ => W q.1 q.2) (i, j) = ∑ i', E i i' * W i' j := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_eq_single j]
  · simp only [one_apply_eq, mul_one]
  · intro j' _ hj'
    rw [one_apply_ne (Ne.symm hj'), mul_zero, zero_mul]
  · simp

/-- **The quadratic form of `1 ⊗ E` on the vector of a matrix `W`** is `∑ E_jj' (Wᴴ W)_jj'`. -/
theorem star_dotProduct_one_kronecker_mulVec (W : Matrix γ δ ℂ) (E : Matrix δ δ ℂ) :
    star (fun q : γ × δ => W q.1 q.2) ⬝ᵥ (((1 : Matrix γ γ ℂ) ⊗ₖ E) *ᵥ fun q => W q.1 q.2) =
      ∑ j, ∑ j', E j j' * (Wᴴ * W) j j' := by
  calc _ = ∑ i, ∑ j, star (W i j) * ∑ j', E j j' * W i j' := by
          simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, one_kronecker_mulVec_apply]
    _ = ∑ i, ∑ j, ∑ j', E j j' * (star (W i j) * W i j') := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j' _ => by ring
    _ = ∑ j, ∑ i, ∑ j', E j j' * (star (W i j) * W i j') := Finset.sum_comm
    _ = ∑ j, ∑ j', ∑ i, E j j' * (star (W i j) * W i j') :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
          rfl

/-- **The quadratic form of `E ⊗ 1` on the vector of a matrix `W`** is `∑ E_ii' (W Wᴴ)_i'i`. -/
theorem star_dotProduct_kronecker_one_mulVec (W : Matrix γ δ ℂ) (E : Matrix γ γ ℂ) :
    star (fun q : γ × δ => W q.1 q.2) ⬝ᵥ ((E ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ fun q => W q.1 q.2) =
      ∑ i, ∑ i', E i i' * (W * Wᴴ) i' i := by
  calc _ = ∑ i, ∑ j, star (W i j) * ∑ i', E i i' * W i' j := by
          simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, kronecker_one_mulVec_apply]
    _ = ∑ i, ∑ j, ∑ i', E i i' * (W i' j * star (W i j)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i' _ => by ring
    _ = ∑ i, ∑ i', ∑ j, E i i' * (W i' j * star (W i j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
          rfl

/-- The trace of a matrix against the identity. -/
theorem sum_sum_mul_one (E : Matrix δ δ ℂ) : ∑ j, ∑ j', E j j' * (1 : Matrix δ δ ℂ) j j' = E.trace := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [one_apply_eq, mul_one, diag_apply]
  · intro j' _ hj'
    rw [one_apply_ne (Ne.symm hj'), mul_zero]
  · simp

/-- The trace of a matrix against the identity, transposed indices. -/
theorem sum_sum_mul_one' (E : Matrix γ γ ℂ) : ∑ i, ∑ i', E i i' * (1 : Matrix γ γ ℂ) i' i = E.trace := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [one_apply_eq, mul_one, diag_apply]
  · intro i' _ hi'
    rw [one_apply_ne hi', mul_zero]
  · simp

end Pairing

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- **The relative tensor product of two families of blocks** at the outer labels `a, c`: block diagonal over the
middle label, the Kronecker product on each block. -/
def regRelKron {X Y X' Y' : Word L} (A : ∀ a b, Matrix (R.Idx X' a b) (R.Idx X a b) ℂ)
    (B : ∀ a b, Matrix (R.Idx Y' a b) (R.Idx Y a b) ℂ) (a c : Lab) :
    Matrix (Σ b, R.Idx X' a b × R.Idx Y' b c) (Σ b, R.Idx X a b × R.Idx Y b c) ℂ :=
  blockDiagonal' fun b => A a b ⊗ₖ B b c

/-- The relative tensor product of two basis vectors is a basis vector. -/
theorem regRelTensorVec_single {X Y : Word L} {a c : Lab} (b : Lab) (i : R.Idx X a b) (j : R.Idx Y b c) :
    relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y m c) b
      (Pi.single i 1) (Pi.single j 1) = Pi.single (⟨b, (i, j)⟩ : Σ m, R.Idx X a m × R.Idx Y m c) 1 := by
  funext ⟨b', i', j'⟩
  by_cases h : b' = b
  · subst h
    simp only [relTensorVec, ↓reduceDIte]
    by_cases hi : i' = i
    · by_cases hj : j' = j
      · subst hi hj
        simp
      · simp [Pi.single_apply, hj]
    · simp [Pi.single_apply, hi]
  · simp only [relTensorVec, h, ↓reduceDIte]
    have h' : ¬ (⟨b', (i', j')⟩ : Σ m, R.Idx X a m × R.Idx Y m c) = ⟨b, (i, j)⟩ :=
      fun e => h (Sigma.mk.inj_iff.mp e).1
    rw [Pi.single_apply]
    simp only [h', ↓reduceIte]

/-- The relative tensor product of two families of blocks on a basis vector. -/
theorem regRelKron_mulVec_single {X Y X' Y' : Word L} (A : ∀ a b, Matrix (R.Idx X' a b) (R.Idx X a b) ℂ)
    (B : ∀ a b, Matrix (R.Idx Y' a b) (R.Idx Y a b) ℂ) {a c : Lab} (b : Lab) (i : R.Idx X a b)
    (j : R.Idx Y b c) :
    regRelKron R A B a c *ᵥ Pi.single (⟨b, (i, j)⟩ : Σ m, R.Idx X a m × R.Idx Y m c) 1 =
      relTensorVec (I₁ := fun m => R.Idx X' a m) (I₂ := fun m => R.Idx Y' m c) b
        (A a b *ᵥ Pi.single i 1) (B b c *ᵥ Pi.single j 1) := by
  funext ⟨b', i', j'⟩
  rw [mulVec_single_one]
  by_cases h : b' = b
  · subst h
    simp [regRelKron, relTensorVec, blockDiagonal'_apply_eq, Matrix.kroneckerMap_apply]
  · simp [regRelKron, relTensorVec, blockDiagonal'_apply_ne _ _ _ h, h]

/-- **Naturality of the tensor structure as a matrix identity**: `F(f ⊗ g) J = J (F(f) ⊗_{k^Lab} F(g))`. -/
theorem RegularFibre.J_natural_matrix {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') (a c : Lab) :
    R.map ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩ a c * R.J X Y a c =
      R.J X' Y' a c * regRelKron R (fun a b => R.map f a b) (fun a b => R.map g a b) a c := by
  ext p q
  obtain ⟨b, i, j⟩ := q
  have e := congrFun (R.j_natural f g a c b (Pi.single i 1) (Pi.single j 1)) p
  rw [regRelTensorVec_single, ← regRelKron_mulVec_single R (fun a b => R.map f a b) (fun a b => R.map g a b),
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mulVec_single_one, mulVec_single_one] at e
  exact e

/-! ## The components of a cup -/

/-- **The vector of a cup at the outer label `l`** in the relative tensor product over the middle labels: the
fibre of `ω` at `(l, l)` applied to the unit point, read back through the tensor structure. -/
def cupVec {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (l : Lab) : (Σ m, R.Idx X l m × R.Idx Y m l) → ℂ :=
  (R.J X Y l l)ᴴ *ᵥ (R.map ω l l *ᵥ Pi.single (R.unitPt l) 1)

/-- **The component of a cup at the outer label `l` and the middle label `m`**: a matrix from the fibre of `Y` at
`(m, l)` to the fibre of `X` at `(l, m)`. -/
def cupComp {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (l m : Lab) :
    Matrix (R.Idx X l m) (R.Idx Y m l) ℂ :=
  fun i j => ((R.J X Y l l)ᴴ *ᵥ (R.map ω l l *ᵥ Pi.single (R.unitPt l) 1)) ⟨m, (i, j)⟩

/-- **The native cup is standard** Lemma 17.16: at every outer label `l` and middle label `m` its component is
unitary, pairing orthonormal bases of the two fibres with weight one. -/
def CupStandard {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) : Prop :=
  ∀ l m, cupComp R ω l m * (cupComp R ω l m)ᴴ = 1 ∧ (cupComp R ω l m)ᴴ * cupComp R ω l m = 1

variable {R}

/-- The components of a cup between labels `l` and `m` are the entries of its cup vector. -/
theorem cupComp_apply {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (l m : Lab) (i : R.Idx X l m)
    (j : R.Idx Y m l) : cupComp R ω l m i j = cupVec R ω l ⟨m, (i, j)⟩ := rfl

/-- The fibre of a cup at the unit point is the tensor structure applied to its vector. -/
theorem map_mulVec_unitPt {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (l : Lab) :
    R.map ω l l *ᵥ Pi.single (R.unitPt l) 1 = R.J X Y l l *ᵥ cupVec R ω l := by
  rw [cupVec, Matrix.mulVec_mulVec, (R.j_unitary X Y l l).2, Matrix.one_mulVec]

/-- The unit fibre at a label has the unit point only. -/
theorem unitPt_eq (l : Lab) (u : R.Idx .empty l l) : u = R.unitPt l := by
  have h : Fintype.card (R.Idx .empty l l) = 1 := by rw [R.unit_dim]; simp
  exact Fintype.card_le_one_iff.mp h.le u (R.unitPt l)

/-- A matrix on the unit fibre at a label is its entry at the unit point times the identity. -/
theorem eq_smul_one_of_unit (l : Lab) (M : Matrix (R.Idx .empty l l) (R.Idx .empty l l) ℂ) :
    M = M (R.unitPt l) (R.unitPt l) • 1 := by
  ext u v
  rw [unitPt_eq l u, unitPt_eq l v]
  simp

/-- **The closure of a cup against an endomorphism of the tensor word**, read at the unit point: the quadratic
form of the fibre of the endomorphism on the fibre vector of the cup. -/
theorem closure_entry {X Y : Word L} (ω : F.homSpan .empty (.tensor X Y)) (T : F.homSpan (.tensor X Y) (.tensor X Y))
    (l : Lab) :
    R.map ⟨(ω.1)ᴴ * (T.1 * ω.1), F.comp_mem (F.comp_mem ω.2 T.2) (F.adjoint_mem ω.2)⟩ l l (R.unitPt l) (R.unitPt l) =
      star (cupVec R ω l) ⬝ᵥ (((R.J X Y l l)ᴴ * R.map T l l * R.J X Y l l) *ᵥ cupVec R ω l) := by
  have hc : R.map ⟨(ω.1)ᴴ * (T.1 * ω.1), F.comp_mem (F.comp_mem ω.2 T.2) (F.adjoint_mem ω.2)⟩ l l =
      (R.map ω l l)ᴴ * (R.map T l l * R.map ω l l) := by
    rw [← R.map_adjoint ω, ← R.map_comp ω T]
    exact R.map_comp ⟨T.1 * ω.1, F.comp_mem ω.2 T.2⟩ ⟨(ω.1)ᴴ, F.adjoint_mem ω.2⟩ l l
  rw [hc]
  have key : ((R.map ω l l)ᴴ * (R.map T l l * R.map ω l l)) (R.unitPt l) (R.unitPt l) =
      star (R.map ω l l *ᵥ Pi.single (R.unitPt l) 1) ⬝ᵥ
        (R.map T l l *ᵥ (R.map ω l l *ᵥ Pi.single (R.unitPt l) 1)) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [key, map_mulVec_unitPt, Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc]

/-- The fibre of `1 ⊗ E` conjugated by the tensor structure is the relative tensor product of the blocks. -/
theorem J_conj_one_tensor {X Y : Word L} (E : F.homSpan Y Y) (a c : Lab) :
    (R.J X Y a c)ᴴ * R.map ⟨(1 : Mat F.dim X X) ⊗ₖ E.1, F.tensor_mem (F.one_mem X) E.2⟩ a c * R.J X Y a c =
      regRelKron R (fun _ _ => 1) (fun a b => R.map E a b) a c := by
  have h := R.J_natural_matrix ⟨1, F.one_mem X⟩ E a c
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, (R.j_unitary X Y a c).1, Matrix.one_mul]
  simp only [R.map_one]

/-- The fibre of `E ⊗ 1` conjugated by the tensor structure is the relative tensor product of the blocks. -/
theorem J_conj_tensor_one {X Y : Word L} (E : F.homSpan X X) (a c : Lab) :
    (R.J X Y a c)ᴴ * R.map ⟨E.1 ⊗ₖ (1 : Mat F.dim Y Y), F.tensor_mem E.2 (F.one_mem Y)⟩ a c * R.J X Y a c =
      regRelKron R (fun a b => R.map E a b) (fun _ _ => 1) a c := by
  have h := R.J_natural_matrix E ⟨1, F.one_mem Y⟩ a c
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, (R.j_unitary X Y a c).1, Matrix.one_mul]
  simp only [R.map_one]

/-! ## Closures of a standard cup -/

variable {X Y : Word L} {ω : F.homSpan .empty (.tensor X Y)}

/-- **The right closure of a standard cup is the fibre trace** Lemma 17.16: for any family `E` of blocks on the
fibres of `Y`, the quadratic form of `1 ⊗ E` on the vector of the cup at `l` is the sum over the left labels `m` of
the traces of `E` at `(m, l)`. -/
theorem CupStandard.rightClosure (h : CupStandard R ω) (E : ∀ a b, Matrix (R.Idx Y a b) (R.Idx Y a b) ℂ) (l : Lab) :
    star (cupVec R ω l) ⬝ᵥ (regRelKron R (fun _ _ => 1) E l l *ᵥ cupVec R ω l) = ∑ m, (E m l).trace := by
  rw [regRelKron, star_dotProduct_blockDiagonal'_mulVec]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e := star_dotProduct_one_kronecker_mulVec (cupComp R ω l m) (E m l)
  rw [(h l m).2, sum_sum_mul_one] at e
  exact e

/-- **The left closure of a standard cup is the fibre trace**: for any family `E` of blocks on the fibres of `X`, the
quadratic form of `E ⊗ 1` on the vector of the cup at `l` is the sum over the right labels `m` of the traces of `E`
at `(l, m)`. -/
theorem CupStandard.left_closure (h : CupStandard R ω) (E : ∀ a b, Matrix (R.Idx X a b) (R.Idx X a b) ℂ) (l : Lab) :
    star (cupVec R ω l) ⬝ᵥ (regRelKron R E (fun _ _ => 1) l l *ᵥ cupVec R ω l) = ∑ m, (E l m).trace := by
  rw [regRelKron, star_dotProduct_blockDiagonal'_mulVec]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e := star_dotProduct_kronecker_one_mulVec (cupComp R ω l m) (E l m)
  rw [(h l m).1, sum_sum_mul_one'] at e
  exact e

/-- **The native right trace of a standard cup** Lemma 17.16: for a generated map `E` on `Y`, the closed map
`ω^*(1 ⊗ E)ω` reads at the label `l` as the sum over the left labels `m` of the traces of `F(E)` at `(m, l)`, the
rank of `F(E)` at the right label `l` when `E` is a projection. -/
theorem CupStandard.rightTrace (h : CupStandard R ω) (E : F.homSpan Y Y) (l : Lab) :
    R.map ⟨(ω.1)ᴴ * (((1 : Mat F.dim X X) ⊗ₖ E.1) * ω.1),
        F.comp_mem (F.comp_mem ω.2 (F.tensor_mem (F.one_mem X) E.2)) (F.adjoint_mem ω.2)⟩ l l =
      (∑ m, (R.map E m l).trace) • 1 := by
  rw [eq_smul_one_of_unit l (R.map _ l l)]
  congr 1
  rw [closure_entry ω ⟨(1 : Mat F.dim X X) ⊗ₖ E.1, F.tensor_mem (F.one_mem X) E.2⟩ l, J_conj_one_tensor]
  exact h.rightClosure (fun a b => R.map E a b) l

/-- **The native left trace of a standard cup**: for a generated map `E` on `X`, the closed map `ω^*(E ⊗ 1)ω` reads
at the label `l` as the sum over the right labels `m` of the traces of `F(E)` at `(l, m)`. -/
theorem CupStandard.left_trace (h : CupStandard R ω) (E : F.homSpan X X) (l : Lab) :
    R.map ⟨(ω.1)ᴴ * ((E.1 ⊗ₖ (1 : Mat F.dim Y Y)) * ω.1),
        F.comp_mem (F.comp_mem ω.2 (F.tensor_mem E.2 (F.one_mem Y))) (F.adjoint_mem ω.2)⟩ l l =
      (∑ m, (R.map E l m).trace) • 1 := by
  rw [eq_smul_one_of_unit l (R.map _ l l)]
  congr 1
  rw [closure_entry ω ⟨E.1 ⊗ₖ (1 : Mat F.dim Y Y), F.tensor_mem E.2 (F.one_mem Y)⟩ l, J_conj_tensor_one]
  exact h.left_closure (fun a b => R.map E a b) l

/-- **The weight of a standard cup at a middle label** (the contraction of the loop of the averaged record): the
squared norm of the component at the outer label `x₀` and the middle label `b` is the dimension of the fibre of `Y`
at `(b, x₀)`. -/
theorem CupStandard.weight (h : CupStandard R ω) (x₀ b : Lab) :
    ∑ i, ∑ j, Complex.normSq (cupComp R ω x₀ b i j) = Fintype.card (R.Idx Y b x₀) := by
  have e : ∀ j : R.Idx Y b x₀, ∑ i, (Complex.normSq (cupComp R ω x₀ b i j) : ℂ) = 1 := fun j => by
    have := congrFun (congrFun (h x₀ b).2 j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
    rfl
  have e' : (∑ i, ∑ j, (Complex.normSq (cupComp R ω x₀ b i j) : ℂ)) = Fintype.card (R.Idx Y b x₀) := by
    rw [Finset.sum_comm]
    simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_natCast]
  exact e'

end SymPlGH.Evaluation.Ordinary
