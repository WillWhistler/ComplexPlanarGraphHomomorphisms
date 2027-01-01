module

public import SymPlGH.Evaluation.Ordinary.FermionicTensor
public import SymPlGH.Algebra.Super.Basic
public import SymPlGH.Core.Matrix.MatrixUnitaries
public import SymPlGH.Algebra.Super.Sign

/-!
# Multiplication by vectors of a fibre

See Section 17.

In a fibre with labels `J₀` (a `RegularFibre`: coordinate spaces of the words at pairs of labels and the unitary tensor
structure `J`) let `act : A ⊗ X → X` and `act' : X ⊗ A → X` be families of operators at all pairs of labels (`Fam`),
for instance the fibres of generated maps. A vector `x` of the fibre of `A` at `(a, b)` multiplies the fibre of `X` on
the left, `y ↦ act (J (x ⊗ y))` from `(b, c)` to `(a, c)` (`vecL`), and a vector at `(b, c)` on the right,
`y ↦ act' (J (y ⊗ x))` from `(a, b)` to `(a, c)` (`vecR`). A family on one factor of a tensor word is carried by `J` to
a family on the tensor word (`NatL`, `NatR`, `NatPt`, `NatPtR`; for generated maps the fibres of `f ⊗ 1` and `1 ⊗ g`,
`natL_map`, `natR_map`). For a product `m : A ⊗ A → A` with the vector product `vecProd`:

* if `act` is associative over `m`, left multiplications compose as the products (`vecL_mul`); if `act'` is, right
  multiplications compose as the reversed products (`vecR_mul`);
* if the two actions are associative with each other, left and right multiplications commute (`vecL_vecR_comm`);
* with the unit laws, the fibre of the unit multiplies as the projection that the unit acts by, the identity on `A`
  (`vecL_unit`, `vecR_unit`);
* multiplication is linear in the vector (`vecL_add`, `vecL_smul`, `vecL_sum`, and on the right);
* for a grading under which the actions are even and `J` adds the degrees, multiplication by a vector of degree `e` has
  degree `e` (`vecL_grading`, `vecR_grading`);
* when the adjoint of the action is the action on a leg of a cup `κ`, the adjoint of a multiplication is the
  multiplication by the star of the vector through the cup (`vecL_conjTranspose`, `vecR_conjTranspose`).

No sign enters: the tensor structure carries no Koszul sign.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open RegularFermionFibre (relTensorVec_sum_left relTensorVec_sum_right relTensorVec_smul_left
  relTensorVec_smul_right)
open scoped Matrix Kronecker BigOperators

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFibre F J₀)

/-! ## The relative tensor product with a fixed vector -/

/-- The relative tensor product with a fixed first vector, as a matrix. -/
def relL {A X : Word L} {a c : J₀} (b : J₀) (x : R.Idx A a b → ℂ) :
    Matrix (Σ m : J₀, R.Idx A a m × R.Idx X m c) (R.Idx X b c) ℂ :=
  fun p j => relTensorVec (I₁ := fun m => R.Idx A a m) (I₂ := fun m => R.Idx X m c) b x (Pi.single j 1) p

/-- The relative tensor product with a fixed second vector, as a matrix. -/
def relR {X A : Word L} {a c : J₀} (b : J₀) (x : R.Idx A b c → ℂ) :
    Matrix (Σ m : J₀, R.Idx X a m × R.Idx A m c) (R.Idx X a b) ℂ :=
  fun p j => relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx A m c) b (Pi.single j 1) x p

/-- The left relative multiplication applied to a vector. -/
theorem relL_mulVec {A X : Word L} {a c : J₀} (b : J₀) (x : R.Idx A a b → ℂ) (y : R.Idx X b c → ℂ) :
    R.relL (X := X) (c := c) b x *ᵥ y =
      relTensorVec (I₁ := fun m => R.Idx A a m) (I₂ := fun m => R.Idx X m c) b x y := by
  funext ⟨m, u, v⟩
  simp only [relL, mulVec, dotProduct, relTensorVec]
  by_cases h : m = b
  · subst h
    simp [Pi.single_apply]
  · simp [h]

/-- The right relative multiplication applied to a vector. -/
theorem relR_mulVec {X A : Word L} {a c : J₀} (b : J₀) (x : R.Idx A b c → ℂ) (y : R.Idx X a b → ℂ) :
    R.relR (X := X) (a := a) b x *ᵥ y =
      relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx A m c) b y x := by
  funext ⟨m, u, v⟩
  simp only [relR, mulVec, dotProduct, relTensorVec]
  by_cases h : m = b
  · subst h
    simp [Pi.single_apply, mul_comm]
  · simp [h]

/-- The left relative multiplication is additive. -/
theorem relL_add {A X : Word L} {a c : J₀} (b : J₀) (x x' : R.Idx A a b → ℂ) :
    R.relL (X := X) (c := c) b (x + x') = R.relL b x + R.relL b x' := by
  refine ext_iff_mulVec.mpr fun y => ?_
  rw [add_mulVec, relL_mulVec, relL_mulVec, relL_mulVec]
  funext p
  simp only [relTensorVec, Pi.add_apply]
  split_ifs <;> ring

/-- The left relative multiplication is homogeneous. -/
theorem relL_smul {A X : Word L} {a c : J₀} (b : J₀) (r : ℂ) (x : R.Idx A a b → ℂ) :
    R.relL (X := X) (c := c) b (r • x) = r • R.relL b x := by
  refine ext_iff_mulVec.mpr fun y => ?_
  rw [smul_mulVec, relL_mulVec, relL_mulVec, relTensorVec_smul_left]

/-- The right relative multiplication is additive. -/
theorem relR_add {X A : Word L} {a c : J₀} (b : J₀) (x x' : R.Idx A b c → ℂ) :
    R.relR (X := X) (a := a) b (x + x') = R.relR b x + R.relR b x' := by
  refine ext_iff_mulVec.mpr fun y => ?_
  rw [add_mulVec, relR_mulVec, relR_mulVec, relR_mulVec]
  funext p
  simp only [relTensorVec, Pi.add_apply]
  split_ifs <;> ring

/-- The right relative multiplication is homogeneous. -/
theorem relR_smul {X A : Word L} {a c : J₀} (b : J₀) (r : ℂ) (x : R.Idx A b c → ℂ) :
    R.relR (X := X) (a := a) b (r • x) = r • R.relR b x := by
  refine ext_iff_mulVec.mpr fun y => ?_
  rw [smul_mulVec, relR_mulVec, relR_mulVec, relTensorVec_smul_right]

/-! ## Families of operators carried by the tensor structure -/

/-- A family of operators from the fibres of `W` to those of `W'` at all pairs of labels. -/
abbrev Fam (W W' : Word L) : Type := ∀ a c : J₀, Matrix (R.Idx W' a c) (R.Idx W a c) ℂ

/-- **A family on the first factor carried by `J`**: `J (f x ⊗ y) = f₁ J (x ⊗ y)`. -/
def NatL {X X' Y : Word L} (f : R.Fam X X') (f₁ : R.Fam (.tensor X Y) (.tensor X' Y)) : Prop :=
  ∀ (a b c : J₀) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ),
    R.J X' Y a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X' a m) (I₂ := fun m => R.Idx Y m c) b (f a b *ᵥ x) y =
      f₁ a c *ᵥ (R.J X Y a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y m c) b x y)

/-- **A family on the second factor carried by `J`**: `J (x ⊗ g y) = g₁ J (x ⊗ y)`. -/
def NatR {X Y Y' : Word L} (g : R.Fam Y Y') (g₁ : R.Fam (.tensor X Y) (.tensor X Y')) : Prop :=
  ∀ (a b c : J₀) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ),
    R.J X Y' a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y' m c) b x (g b c *ᵥ y) =
      g₁ a c *ᵥ (R.J X Y a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y m c) b x y)

/-- **A family of points carried by `J`**: `J (κ_a ⊗ z) = κ₁ J (1_a ⊗ z)`. -/
def NatPt {A X : Word L} (κ : ∀ a : J₀, R.Idx A a a → ℂ) (κ₁ : R.Fam (.tensor .empty X) (.tensor A X)) : Prop :=
  ∀ (a c : J₀) (z : R.Idx X a c → ℂ),
    R.J A X a c *ᵥ relTensorVec (I₁ := fun m => R.Idx A a m) (I₂ := fun m => R.Idx X m c) a (κ a) z =
      κ₁ a c *ᵥ (R.J .empty X a c *ᵥ relTensorVec (I₁ := fun m => R.Idx .empty a m) (I₂ := fun m => R.Idx X m c) a
        (Pi.single (R.unitPt a) 1) z)

/-- **A family of points carried by `J` on the right**: `J (z ⊗ κ_c) = κ₁ J (z ⊗ 1_c)`. -/
def NatPtR {A X : Word L} (κ : ∀ a : J₀, R.Idx A a a → ℂ) (κ₁ : R.Fam (.tensor X .empty) (.tensor X A)) : Prop :=
  ∀ (a c : J₀) (z : R.Idx X a c → ℂ),
    R.J X A a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx A m c) c z (κ c) =
      κ₁ a c *ᵥ (R.J X .empty a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx .empty m c) c
        z (Pi.single (R.unitPt c) 1))

/-- The fibre of a point `e : [] → A` at a label. -/
def pointVec {A : Word L} (e : F.homSpan .empty A) (b : J₀) : R.Idx A b b → ℂ :=
  R.map e b b *ᵥ Pi.single (R.unitPt b) 1

/-- The fibres of a generated map are carried by `J` on the first factor. -/
theorem natL_map {X X' Y : Word L} (f : F.homSpan X X') :
    R.NatL (Y := Y) (fun a b => R.map f a b) (fun a c => R.map ⟨f.1 ⊗ₖ (1 : Mat F.dim Y Y),
      F.tensor_mem f.2 (F.one_mem Y)⟩ a c) := fun a b c x y => by
  rw [R.j_natural f ⟨1, F.one_mem Y⟩ a c b x y, R.map_one, one_mulVec]

/-- The fibres of a generated map are carried by `J` on the second factor. -/
theorem natR_map {X Y Y' : Word L} (g : F.homSpan Y Y') :
    R.NatR (X := X) (fun a b => R.map g a b) (fun a c => R.map ⟨(1 : Mat F.dim X X) ⊗ₖ g.1,
      F.tensor_mem (F.one_mem X) g.2⟩ a c) := fun a b c x y => by
  rw [R.j_natural ⟨1, F.one_mem X⟩ g a c b x y, R.map_one, one_mulVec]

/-- The fibres of a generated point are carried by `J`. -/
theorem natPt_map {A X : Word L} (e : F.homSpan .empty A) :
    R.NatPt (X := X) (R.pointVec e) (fun a c => R.map ⟨e.1 ⊗ₖ (1 : Mat F.dim X X),
      F.tensor_mem e.2 (F.one_mem X)⟩ a c) := fun a c z =>
  R.natL_map e a a c _ z

/-- The fibres of a generated point are carried by `J` on the right. -/
theorem natPtR_map {A X : Word L} (e : F.homSpan .empty A) :
    R.NatPtR (X := X) (R.pointVec e) (fun a c => R.map ⟨(1 : Mat F.dim X X) ⊗ₖ e.1,
      F.tensor_mem (F.one_mem X) e.2⟩ a c) := fun a c z =>
  R.natR_map e a c c z _

/-- The fibre map depends only on the matrix, not on the membership proof. -/
theorem map_congr_val {X Y : Word L} {M M' : Mat F.dim X Y} (h : M = M') (hM : M ∈ F.homSpan X Y)
    (hM' : M' ∈ F.homSpan X Y) (a b : J₀) : R.map ⟨M, hM⟩ a b = R.map ⟨M', hM'⟩ a b := by
  subst h; rfl

/-- The associator lies in the span. -/
theorem assoc_mem (F : Alphabet L) (X Y Z : Word L) :
    ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)) ∈
      F.homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)) :=
  F.read_mem (.assoc X Y Z)

/-- The associator of words, as a generated map. -/
def assocRead (F : Alphabet L) (X Y Z : Word L) : F.homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)) :=
  ⟨_, assoc_mem F X Y Z⟩

/-- The inverse of the associator of words, as a generated map. -/
def assocInvW (F : Alphabet L) (X Y Z : Word L) : F.homSpan (.tensor X (.tensor Y Z)) (.tensor (.tensor X Y) Z) :=
  ⟨_, F.adjoint_mem (assoc_mem F X Y Z)⟩

/-- The left unitor lies in the span. -/
theorem unitL_mem (F : Alphabet L) (X : Word L) :
    ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit) ∈ F.homSpan (.tensor .empty X) X :=
  F.read_mem (.unitL X)

/-- The right unitor lies in the span. -/
theorem unitR_mem (F : Alphabet L) (X : Word L) :
    ofEquiv (Equiv.prodUnique (Index F.dim X) Unit) ∈ F.homSpan (.tensor X .empty) X :=
  F.read_mem (.unitR X)

/-- The left unitor of a word, as a generated map. -/
def unitLRead (F : Alphabet L) (X : Word L) : F.homSpan (.tensor .empty X) X := ⟨_, unitL_mem F X⟩

/-- The right unitor of a word, as a generated map. -/
def unitRRead (F : Alphabet L) (X : Word L) : F.homSpan (.tensor X .empty) X := ⟨_, unitR_mem F X⟩

/-- The inverse of the left unitor of a word, as a generated map. -/
def unitLInvW (F : Alphabet L) (X : Word L) : F.homSpan X (.tensor .empty X) := ⟨_, F.adjoint_mem (unitL_mem F X)⟩

/-- The inverse of the right unitor of a word, as a generated map. -/
def unitRInvW (F : Alphabet L) (X : Word L) : F.homSpan X (.tensor X .empty) := ⟨_, F.adjoint_mem (unitR_mem F X)⟩

/-- The fibre of the associator reassociates relative tensors. -/
theorem J_assoc' (X Y Z : Word L) (a b c d : J₀) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ)
    (z : R.Idx Z c d → ℂ) :
    R.map (assocRead F X Y Z) a d *ᵥ
        (R.J (.tensor X Y) Z a d *ᵥ relTensorVec c (R.J X Y a c *ᵥ relTensorVec b x y) z) =
      R.J X (.tensor Y Z) a d *ᵥ relTensorVec b x (R.J Y Z b d *ᵥ relTensorVec c y z) :=
  R.J_assoc X Y Z a b c d x y z

/-- The fibre of the inverse associator reassociates relative tensors. -/
theorem map_assocInvW_J (X Y Z : Word L) (a b c d : J₀) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ)
    (z : R.Idx Z c d → ℂ) :
    R.map (assocInvW F X Y Z) a d *ᵥ
        (R.J X (.tensor Y Z) a d *ᵥ relTensorVec b x (R.J Y Z b d *ᵥ relTensorVec c y z)) =
      R.J (.tensor X Y) Z a d *ᵥ relTensorVec c (R.J X Y a c *ᵥ relTensorVec b x y) z := by
  have hU : R.map (assocInvW F X Y Z) a d * R.map (assocRead F X Y Z) a d = 1 := by
    rw [← R.map_comp, ← R.map_one (.tensor (.tensor X Y) Z) a d]
    congr 1
    exact Subtype.ext (OrderedCoordinateMatrix.ofEquiv_adj_mul _)
  rw [← R.J_assoc' X Y Z a b c d x y z, mulVec_mulVec, hU, one_mulVec]

/-- The fibre of the inverse left unitor tensors with the unit. -/
theorem map_unitLInvW_mulVec (X : Word L) (a c : J₀) (z : R.Idx X a c → ℂ) :
    R.map (unitLInvW F X) a c *ᵥ z =
      R.J .empty X a c *ᵥ relTensorVec (I₁ := fun m => R.Idx .empty a m) (I₂ := fun m => R.Idx X m c) a
        (Pi.single (R.unitPt a) 1) z := by
  have hU : R.map (unitLInvW F X) a c * R.map (unitLRead F X) a c = 1 := by
    rw [← R.map_comp, ← R.map_one (.tensor .empty X) a c]
    congr 1
    exact Subtype.ext (OrderedCoordinateMatrix.ofEquiv_adj_mul _)
  conv_lhs => rw [← R.J_unitL X a c z]
  change R.map (unitLInvW F X) a c *ᵥ (R.map (unitLRead F X) a c *ᵥ _) = _
  rw [mulVec_mulVec, hU, one_mulVec]

/-- The fibre of the inverse right unitor tensors with the unit. -/
theorem map_unitRInvW_mulVec (X : Word L) (a c : J₀) (z : R.Idx X a c → ℂ) :
    R.map (unitRInvW F X) a c *ᵥ z =
      R.J X .empty a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx .empty m c) c
        z (Pi.single (R.unitPt c) 1) := by
  have hU : R.map (unitRInvW F X) a c * R.map (unitRRead F X) a c = 1 := by
    rw [← R.map_comp, ← R.map_one (.tensor X .empty) a c]
    congr 1
    exact Subtype.ext (OrderedCoordinateMatrix.ofEquiv_adj_mul _)
  conv_lhs => rw [← R.J_unitR X a c z]
  change R.map (unitRInvW F X) a c *ᵥ (R.map (unitRRead F X) a c *ᵥ _) = _
  rw [mulVec_mulVec, hU, one_mulVec]

/-! ## Multiplication by a vector -/

/-- **Left multiplication by a vector** `x` of the fibre of `A` at `(a, b)`: `y ↦ act (J (x ⊗ y))` from the fibre
of `X` at `(b, c)` to the fibre at `(a, c)`. -/
def vecL {A X : Word L} (act : R.Fam (.tensor A X) X) {a b : J₀} (x : R.Idx A a b → ℂ) (c : J₀) :
    Matrix (R.Idx X a c) (R.Idx X b c) ℂ :=
  act a c * R.J A X a c * R.relL b x

/-- **Right multiplication by a vector** `x` of the fibre of `A` at `(b, c)`: `y ↦ act (J (y ⊗ x))` from the fibre
of `X` at `(a, b)` to the fibre at `(a, c)`. -/
def vecR {X A : Word L} (act : R.Fam (.tensor X A) X) {b c : J₀} (x : R.Idx A b c → ℂ) (a : J₀) :
    Matrix (R.Idx X a c) (R.Idx X a b) ℂ :=
  act a c * R.J X A a c * R.relR b x

/-- **The product of two vectors** of the fibre of `A` by a product `m : A ⊗ A → A`. -/
def vecProd {A : Word L} (m : R.Fam (.tensor A A) A) {a b c : J₀} (x : R.Idx A a b → ℂ)
    (x' : R.Idx A b c → ℂ) : R.Idx A a c → ℂ :=
  m a c *ᵥ (R.J A A a c *ᵥ relTensorVec (I₁ := fun m => R.Idx A a m) (I₂ := fun m => R.Idx A m c) b x x')

/-- Left vector multiplication applied to a vector. -/
theorem vecL_mulVec {A X : Word L} (act : R.Fam (.tensor A X) X) {a b : J₀} (x : R.Idx A a b → ℂ) (c : J₀)
    (y : R.Idx X b c → ℂ) :
    R.vecL act x c *ᵥ y =
      act a c *ᵥ (R.J A X a c *ᵥ relTensorVec (I₁ := fun m => R.Idx A a m) (I₂ := fun m => R.Idx X m c) b x y) := by
  rw [vecL, ← mulVec_mulVec, ← mulVec_mulVec, relL_mulVec]

/-- Right vector multiplication applied to a vector. -/
theorem vecR_mulVec {X A : Word L} (act : R.Fam (.tensor X A) X) {b c : J₀} (x : R.Idx A b c → ℂ) (a : J₀)
    (y : R.Idx X a b → ℂ) :
    R.vecR act x a *ᵥ y =
      act a c *ᵥ (R.J X A a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx A m c) b y x) := by
  rw [vecR, ← mulVec_mulVec, ← mulVec_mulVec, relR_mulVec]

/-! ## Products, commutation, units -/

variable {R}

/-- **Left multiplications compose as the products** of the vectors when the action is associative over the
product. -/
theorem vecL_mul {A X : Word L} {m : R.Fam (.tensor A A) A} {m₁ : R.Fam (.tensor (.tensor A A) X) (.tensor A X)}
    {act : R.Fam (.tensor A X) X} {act₁ : R.Fam (.tensor A (.tensor A X)) (.tensor A X)}
    (hm : R.NatL m m₁) (hact : R.NatR act act₁)
    (hassoc : ∀ a c, act a c * act₁ a c * R.map (assocRead F A A X) a c = act a c * m₁ a c)
    {a b b' : J₀} (x : R.Idx A a b → ℂ) (x' : R.Idx A b b' → ℂ) (c : J₀) :
    R.vecL act x c * R.vecL act x' c = R.vecL act (R.vecProd m x x') c := by
  refine ext_iff_mulVec.mpr fun y => ?_
  rw [← mulVec_mulVec, vecL_mulVec, vecL_mulVec, vecL_mulVec, vecProd, hact a b c,
    ← R.J_assoc' A A X a b b' c x x' y, hm a b' c]
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, hassoc]

/-- **Right multiplications compose as the reversed products** of the vectors when the action is associative over
the product. -/
theorem vecR_mul {X A : Word L} {m : R.Fam (.tensor A A) A} {m₁ : R.Fam (.tensor X (.tensor A A)) (.tensor X A)}
    {act : R.Fam (.tensor X A) X} {act₁ : R.Fam (.tensor (.tensor X A) A) (.tensor X A)}
    (hm : R.NatR m m₁) (hact : R.NatL act act₁)
    (hassoc : ∀ a c, act a c * act₁ a c = act a c * m₁ a c * R.map (assocRead F X A A) a c)
    {b b' c : J₀} (x : R.Idx A b' c → ℂ) (x' : R.Idx A b b' → ℂ) (a : J₀) :
    R.vecR act x a * R.vecR act x' a = R.vecR act (R.vecProd m x' x) a := by
  refine ext_iff_mulVec.mpr fun y => ?_
  rw [← mulVec_mulVec, vecR_mulVec, vecR_mulVec, vecR_mulVec, vecProd, hact a b' c, hm a b c,
    ← R.J_assoc' X A A a b b' c y x' x]
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, hassoc]

/-- **Left and right multiplications commute** when the two actions are associative with each other. -/
theorem vecL_vecR_comm {A X : Word L} {actL : R.Fam (.tensor A X) X} {actR : R.Fam (.tensor X A) X}
    {actR₁ : R.Fam (.tensor A (.tensor X A)) (.tensor A X)} {actL₁ : R.Fam (.tensor (.tensor A X) A) (.tensor X A)}
    (hR : R.NatR actR actR₁) (hL : R.NatL actL actL₁)
    (hassoc : ∀ a c, actL a c * actR₁ a c * R.map (assocRead F A X A) a c = actR a c * actL₁ a c)
    {a a' b b' : J₀} (x : R.Idx A a a' → ℂ) (x' : R.Idx A b' b → ℂ) :
    R.vecL actL x b * R.vecR actR x' a' = R.vecR actR x' a * R.vecL actL x b' := by
  refine ext_iff_mulVec.mpr fun y => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, vecL_mulVec, vecR_mulVec, vecR_mulVec, vecL_mulVec, hR a a' b,
    ← R.J_assoc' A X A a a' b' b x y x', hL a b' b]
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, hassoc]

/-- **The unit multiplies as the projection it acts by on the left** (as the identity when it acts by the identity):
for points `e` carried by `J` with `act (e ⊗ 1) = Pr λ`. -/
theorem vecL_unit {A X : Word L} {e : ∀ b : J₀, R.Idx A b b → ℂ} {e₁ : R.Fam (.tensor .empty X) (.tensor A X)}
    {act : R.Fam (.tensor A X) X} (he : R.NatPt e e₁) (Pr : R.Fam X X)
    (hunit : ∀ b c, act b c * e₁ b c = Pr b c * R.map (unitLRead F X) b c) (b c : J₀) :
    R.vecL act (e b) c = Pr b c := by
  refine ext_iff_mulVec.mpr fun y => ?_
  rw [vecL_mulVec, he b c, mulVec_mulVec, hunit, ← mulVec_mulVec]
  exact congrArg (Pr b c *ᵥ ·) (R.J_unitL X b c y)

/-- **The unit multiplies as the projection it acts by on the right.** -/
theorem vecR_unit {X A : Word L} {e : ∀ b : J₀, R.Idx A b b → ℂ} {e₁ : R.Fam (.tensor X .empty) (.tensor X A)}
    {act : R.Fam (.tensor X A) X} (he : R.NatPtR e e₁) (Pr : R.Fam X X)
    (hunit : ∀ a b, act a b * e₁ a b = Pr a b * R.map (unitRRead F X) a b) (a b : J₀) :
    R.vecR act (e b) a = Pr a b := by
  refine ext_iff_mulVec.mpr fun y => ?_
  rw [vecR_mulVec, he a b, mulVec_mulVec, hunit, ← mulVec_mulVec]
  exact congrArg (Pr a b *ᵥ ·) (R.J_unitR X a b y)

/-! ## Linearity in the vector -/

variable (R)

/-- Left vector multiplication is additive. -/
theorem vecL_add {A X : Word L} (act : R.Fam (.tensor A X) X) {a b : J₀} (x x' : R.Idx A a b → ℂ) (c : J₀) :
    R.vecL act (x + x') c = R.vecL act x c + R.vecL act x' c := by
  rw [vecL, vecL, vecL, relL_add, Matrix.mul_add]

/-- Left vector multiplication is homogeneous. -/
theorem vecL_smul {A X : Word L} (act : R.Fam (.tensor A X) X) {a b : J₀} (r : ℂ) (x : R.Idx A a b → ℂ)
    (c : J₀) : R.vecL act (r • x) c = r • R.vecL act x c := by
  rw [vecL, vecL, relL_smul, Matrix.mul_smul]

/-- Right vector multiplication is additive. -/
theorem vecR_add {X A : Word L} (act : R.Fam (.tensor X A) X) {b c : J₀} (x x' : R.Idx A b c → ℂ) (a : J₀) :
    R.vecR act (x + x') a = R.vecR act x a + R.vecR act x' a := by
  rw [vecR, vecR, vecR, relR_add, Matrix.mul_add]

/-- Right vector multiplication is homogeneous. -/
theorem vecR_smul {X A : Word L} (act : R.Fam (.tensor X A) X) {b c : J₀} (r : ℂ) (x : R.Idx A b c → ℂ)
    (a : J₀) : R.vecR act (r • x) a = r • R.vecR act x a := by
  rw [vecR, vecR, relR_smul, Matrix.mul_smul]

/-- Left vector multiplication by zero is zero. -/
theorem vecL_zero {A X : Word L} (act : R.Fam (.tensor A X) X) {a b : J₀} (c : J₀) :
    R.vecL act (0 : R.Idx A a b → ℂ) c = 0 := by
  simpa using R.vecL_smul act (0 : ℂ) (0 : R.Idx A a b → ℂ) c

/-- Right vector multiplication by zero is zero. -/
theorem vecR_zero {X A : Word L} (act : R.Fam (.tensor X A) X) {b c : J₀} (a : J₀) :
    R.vecR act (0 : R.Idx A b c → ℂ) a = 0 := by
  simpa using R.vecR_smul act (0 : ℂ) (0 : R.Idx A b c → ℂ) a

/-- Left vector multiplication is additive over finite sums. -/
theorem vecL_sum {A X : Word L} (act : R.Fam (.tensor A X) X) {a b : J₀} {κ : Type} (s : Finset κ)
    (x : κ → R.Idx A a b → ℂ) (c : J₀) :
    R.vecL act (∑ k ∈ s, x k) c = ∑ k ∈ s, R.vecL act (x k) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact R.vecL_zero act c
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, vecL_add, ih]

/-- Right vector multiplication is additive over finite sums. -/
theorem vecR_sum {X A : Word L} (act : R.Fam (.tensor X A) X) {b c : J₀} {κ : Type} (s : Finset κ)
    (x : κ → R.Idx A b c → ℂ) (a : J₀) :
    R.vecR act (∑ k ∈ s, x k) a = ∑ k ∈ s, R.vecR act (x k) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact R.vecR_zero act a
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, vecR_add, ih]

/-! ## Degrees -/

section Grading

variable (par : ∀ W a b, R.Idx W a b → ZMod 2)
  (hparJ : ∀ (X Y : Word L) (a c b : J₀) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))

/-- A matrix scaling the degree of every homogeneous vector by `s` has degree `s`. -/
theorem grading_conj_of_homog {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (pm : m → ZMod 2) (pn : n → ZMod 2) (M : Matrix m n ℂ) (s : ℂ)
    (h : ∀ (y : n → ℂ) (t : ℂ), gradingOp pn *ᵥ y = t • y → gradingOp pm *ᵥ (M *ᵥ y) = (s * t) • (M *ᵥ y)) :
    gradingOp pm * M * gradingOp pn = s • M := by
  refine ext_iff_mulVec.mpr fun y => ?_
  have hΓ : gradingOp pn * gradingOp pn = 1 := SymPlGH.Algebra.Super.gradingOp_mul_self
  set yp : n → ℂ := (1 / 2 : ℂ) • (y + gradingOp pn *ᵥ y)
  set ym : n → ℂ := (1 / 2 : ℂ) • (y - gradingOp pn *ᵥ y)
  have hy : y = yp + ym := by
    simp only [yp, ym, ← smul_add]
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hyp : gradingOp pn *ᵥ yp = (1 : ℂ) • yp := by
    simp only [yp, mulVec_smul, mulVec_add, mulVec_mulVec, hΓ, one_mulVec, one_smul]
    rw [add_comm]
  have hym : gradingOp pn *ᵥ ym = (-1 : ℂ) • ym := by
    simp only [ym, mulVec_smul, mulVec_sub, mulVec_mulVec, hΓ, one_mulVec, smul_sub, neg_smul, one_smul]
    abel
  clear_value yp ym
  subst hy
  have e1 := h yp 1 hyp
  have e2 := h ym (-1) hym
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_add, hyp, hym, one_smul, mulVec_add, mulVec_smul,
    mulVec_add, mulVec_smul, e1, e2, smul_mulVec, mulVec_add]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

include hparJ in
/-- **Left multiplication by a vector of degree `e` has degree `e`**, for an even action. -/
theorem vecL_grading {A X : Word L} (act : R.Fam (.tensor A X) X)
    (hact : ∀ a c, act a c * gradingOp (par (.tensor A X) a c) = gradingOp (par X a c) * act a c)
    {a b : J₀} (x : R.Idx A a b → ℂ) (e : ZMod 2) (hx : gradingOp (par A a b) *ᵥ x = sgn e • x) (c : J₀) :
    gradingOp (par X a c) * R.vecL act x c * gradingOp (par X b c) = sgn e • R.vecL act x c := by
  refine grading_conj_of_homog _ _ _ _ fun y t hy => ?_
  rw [vecL_mulVec, mulVec_mulVec, ← hact, ← mulVec_mulVec, hparJ A X a c b x y _ _ hx hy, mulVec_smul]

include hparJ in
/-- **Right multiplication by a vector of degree `e` has degree `e`**, for an even action. -/
theorem vecR_grading {X A : Word L} (act : R.Fam (.tensor X A) X)
    (hact : ∀ a c, act a c * gradingOp (par (.tensor X A) a c) = gradingOp (par X a c) * act a c)
    {b c : J₀} (x : R.Idx A b c → ℂ) (e : ZMod 2) (hx : gradingOp (par A b c) *ᵥ x = sgn e • x) (a : J₀) :
    gradingOp (par X a c) * R.vecR act x a * gradingOp (par X a b) = sgn e • R.vecR act x a := by
  refine grading_conj_of_homog _ _ _ _ fun y t hy => ?_
  rw [vecR_mulVec, mulVec_mulVec, ← hact, ← mulVec_mulVec, hparJ X A a c b y x _ _ hy hx, mulVec_smul,
    mul_comm]

end Grading

/-! ## Adjoints -/

section Adjoint

/-- Every vector is the combination of the basis vectors. -/
theorem vec_eq_sum_single {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    v = ∑ p, v p • Pi.single p (1 : ℂ) := by
  funext q
  simp [Finset.sum_apply, Pi.single_apply]

/-- A basis vector on the sigma type is a relative tensor of basis vectors. -/
theorem single_sigma_eq_rel {I₁ I₂ : J₀ → Type} [∀ m, DecidableEq (I₁ m)] [∀ m, DecidableEq (I₂ m)]
    (p : Σ m : J₀, I₁ m × I₂ m) :
    Pi.single p (1 : ℂ) = relTensorVec (I₁ := I₁) (I₂ := I₂) p.1 (Pi.single p.2.1 1) (Pi.single p.2.2 1) := by
  obtain ⟨m, i, j⟩ := p
  funext ⟨m', i', j'⟩
  simp only [relTensorVec]
  by_cases h : m' = m
  · subst h
    simp only [dite_true, Pi.single_apply, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and]
    by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj]
  · have : (⟨m', i', j'⟩ : Σ m : J₀, I₁ m × I₂ m) ≠ ⟨m, i, j⟩ := fun e => h (congrArg Sigma.fst e)
    simp [h, this]

/-- The adjoint left relative multiplication applied to a vector. -/
theorem relL_conjTranspose_mulVec {A X : Word L} {a c : J₀} (b : J₀) (x : R.Idx A a b → ℂ)
    (w : (Σ m : J₀, R.Idx A a m × R.Idx X m c) → ℂ) :
    (R.relL (X := X) (c := c) b x)ᴴ *ᵥ w = fun j => ∑ u, star (x u) * w ⟨b, u, j⟩ := by
  funext j
  simp only [mulVec, dotProduct, conjTranspose_apply, relL, relTensorVec, Fintype.sum_sigma,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro v _ hv; simp [hv]
    · simp
  · intro m _ hm; simp [hm]
  · simp

/-- The adjoint right relative multiplication applied to a vector. -/
theorem relR_conjTranspose_mulVec {X A : Word L} {a c : J₀} (b : J₀) (x : R.Idx A b c → ℂ)
    (w : (Σ m : J₀, R.Idx X a m × R.Idx A m c) → ℂ) :
    (R.relR (X := X) (a := a) b x)ᴴ *ᵥ w = fun u => ∑ v, star (x v) * w ⟨b, u, v⟩ := by
  funext u
  simp only [mulVec, dotProduct, conjTranspose_apply, relR, relTensorVec, Fintype.sum_sigma,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hu; simp [hu]
    · simp
  · intro m _ hm; simp [hm]
  · simp

/-- A sum over the relative indices. -/
theorem sum_rel_apply {A X : Word L} {a c b : J₀} (w : (Σ m : J₀, R.Idx A a m × R.Idx A m a) → ℂ)
    (g : ∀ p : (Σ m : J₀, R.Idx A a m × R.Idx A m a), R.Idx X p.1 c → ℂ) (u : R.Idx A a b) (j : R.Idx X b c) :
    (∑ p, w p • relTensorVec (I₁ := fun m => R.Idx A a m) (I₂ := fun m => R.Idx X m c) p.1
        (Pi.single p.2.1 1) (g p)) ⟨b, u, j⟩ = ∑ v, w ⟨b, u, v⟩ * g ⟨b, u, v⟩ j := by
  rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single b]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp [relTensorVec]
    · intro i _ hi
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [relTensorVec, Ne.symm hi]
    · simp
  · intro m _ hm
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [relTensorVec, Ne.symm hm]
  · simp

/-- A sum over the right relative indices. -/
theorem sum_relR_apply {X A : Word L} {a c b : J₀} (w : (Σ m : J₀, R.Idx A c m × R.Idx A m c) → ℂ)
    (g : ∀ p : (Σ m : J₀, R.Idx A c m × R.Idx A m c), R.Idx X a p.1 → ℂ) (u : R.Idx X a b) (v : R.Idx A b c) :
    (∑ p, w p • relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx A m c) p.1
        (g p) (Pi.single p.2.2 1)) ⟨b, u, v⟩ = ∑ i, w ⟨b, i, v⟩ * g ⟨b, i, v⟩ u := by
  rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single b]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single v]
    · simp [relTensorVec, mul_comm]
    · intro j _ hj
      simp [relTensorVec, Ne.symm hj]
    · simp
  · intro m _ hm
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [relTensorVec, Ne.symm hm]
  · simp

/-- A cup `κ_a` of `A ⊗ A` at `(a, a)`, read on the relative tensor product. -/
def cupHat {A : Word L} (κ : ∀ a : J₀, R.Idx (.tensor A A) a a → ℂ) (a : J₀) :
    (Σ m : J₀, R.Idx A a m × R.Idx A m a) → ℂ :=
  (R.J A A a a)ᴴ *ᵥ κ a

/-- **The star of a vector through a cup**: `x* = (x† ⊗ 1) κ`, of the fibre at `(b, a)` for `x` at `(a, b)`. -/
def starL {A : Word L} (κ : ∀ a : J₀, R.Idx (.tensor A A) a a → ℂ) {a b : J₀} (x : R.Idx A a b → ℂ) :
    R.Idx A b a → ℂ :=
  fun j => ∑ i, star (x i) * R.cupHat κ a ⟨b, i, j⟩

/-- **The right star of a vector through a cup**: `x† = (1 ⊗ x†) κ`, of the fibre at `(c, b)` for `x` at
`(b, c)`. -/
def starR {A : Word L} (κ : ∀ a : J₀, R.Idx (.tensor A A) a a → ℂ) {b c : J₀} (x : R.Idx A b c → ℂ) :
    R.Idx A c b → ℂ :=
  fun i => ∑ v, star (x v) * R.cupHat κ c ⟨b, i, v⟩

variable {R}

/-- **The adjoint of a left multiplication is the left multiplication by the star** when the adjoint of the action
is the action on the second leg of the cup. -/
theorem vecL_conjTranspose {A X : Word L} {act : R.Fam (.tensor A X) X}
    {act₁ : R.Fam (.tensor A (.tensor A X)) (.tensor A X)} (hact : R.NatR act act₁)
    {κ : ∀ a : J₀, R.Idx (.tensor A A) a a → ℂ} {κ₁ : R.Fam (.tensor .empty X) (.tensor (.tensor A A) X)}
    (hκ : R.NatPt κ κ₁)
    (hdag : ∀ a c, (act a c)ᴴ = act₁ a c * R.map (assocRead F A A X) a c * κ₁ a c * R.map (unitLInvW F X) a c)
    {a b : J₀} (x : R.Idx A a b → ℂ) (c : J₀) :
    (R.vecL act x c)ᴴ = R.vecL act (R.starL κ x) c := by
  refine ext_iff_mulVec.mpr fun z => ?_
  have hκ' : κ a = R.J A A a a *ᵥ R.cupHat κ a := by
    rw [cupHat, mulVec_mulVec, (R.j_unitary A A a a).2, one_mulVec]
  have hhat := vec_eq_sum_single (R.cupHat κ a)
  simp only [single_sigma_eq_rel (I₁ := fun m => R.Idx A a m) (I₂ := fun m => R.Idx A m a)] at hhat
  have hstep : (act a c)ᴴ *ᵥ z = R.J A X a c *ᵥ ∑ p, R.cupHat κ a p •
      relTensorVec (I₁ := fun m => R.Idx A a m) (I₂ := fun m => R.Idx X m c) p.1 (Pi.single p.2.1 1)
        (R.vecL act (Pi.single p.2.2 (1 : ℂ)) c *ᵥ z) := by
    rw [hdag, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, R.map_unitLInvW_mulVec, ← hκ a c z, hκ',
      show R.J A A a a *ᵥ R.cupHat κ a = R.J A A a a *ᵥ (∑ p, R.cupHat κ a p •
        relTensorVec (I₁ := fun m => R.Idx A a m) (I₂ := fun m => R.Idx A m a) p.1 (Pi.single p.2.1 1)
          (Pi.single p.2.2 1)) from congrArg _ hhat,
      mulVec_sum, relTensorVec_sum_left, mulVec_sum, mulVec_sum, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mulVec_smul, relTensorVec_smul_left, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul,
      R.J_assoc' A A X a p.1 a c, ← hact a p.1 c, vecL_mulVec]
  have hR : R.vecL act (R.starL κ x) c *ᵥ z =
      ∑ v, R.starL κ x v • (R.vecL act (Pi.single v (1 : ℂ)) c *ᵥ z) := by
    conv_lhs => rw [vec_eq_sum_single (R.starL κ x)]
    rw [R.vecL_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [R.vecL_smul, smul_mulVec]
  have hJ : ∀ v, (R.J A X a c)ᴴ *ᵥ (R.J A X a c *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, (R.j_unitary A X a c).1, one_mulVec]
  rw [vecL, conjTranspose_mul, conjTranspose_mul, ← mulVec_mulVec, ← mulVec_mulVec, hstep, hJ,
    relL_conjTranspose_mulVec, hR]
  funext j
  simp only [R.sum_rel_apply]
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, starL, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring)

/-- **The adjoint of a right multiplication is the right multiplication by the right star** when the adjoint of the
action is the action on the first leg of the cup. -/
theorem vecR_conjTranspose {X A : Word L} {act : R.Fam (.tensor X A) X}
    {act₁ : R.Fam (.tensor (.tensor X A) A) (.tensor X A)} (hact : R.NatL act act₁)
    {κ : ∀ a : J₀, R.Idx (.tensor A A) a a → ℂ} {κ₁ : R.Fam (.tensor X .empty) (.tensor X (.tensor A A))}
    (hκ : R.NatPtR κ κ₁)
    (hdag : ∀ a c, (act a c)ᴴ = act₁ a c * R.map (assocInvW F X A A) a c * κ₁ a c * R.map (unitRInvW F X) a c)
    {b c : J₀} (x : R.Idx A b c → ℂ) (a : J₀) :
    (R.vecR act x a)ᴴ = R.vecR act (R.starR κ x) a := by
  refine ext_iff_mulVec.mpr fun z => ?_
  have hκ' : κ c = R.J A A c c *ᵥ R.cupHat κ c := by
    rw [cupHat, mulVec_mulVec, (R.j_unitary A A c c).2, one_mulVec]
  have hhat := vec_eq_sum_single (R.cupHat κ c)
  simp only [single_sigma_eq_rel (I₁ := fun m => R.Idx A c m) (I₂ := fun m => R.Idx A m c)] at hhat
  have hstep : (act a c)ᴴ *ᵥ z = R.J X A a c *ᵥ ∑ p, R.cupHat κ c p •
      relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx A m c) p.1
        (R.vecR act (Pi.single p.2.1 (1 : ℂ)) a *ᵥ z) (Pi.single p.2.2 1) := by
    rw [hdag, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, R.map_unitRInvW_mulVec, ← hκ a c z, hκ',
      show R.J A A c c *ᵥ R.cupHat κ c = R.J A A c c *ᵥ (∑ p, R.cupHat κ c p •
        relTensorVec (I₁ := fun m => R.Idx A c m) (I₂ := fun m => R.Idx A m c) p.1 (Pi.single p.2.1 1)
          (Pi.single p.2.2 1)) from congrArg _ hhat,
      mulVec_sum, relTensorVec_sum_right, mulVec_sum, mulVec_sum, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mulVec_smul, relTensorVec_smul_right, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul,
      R.map_assocInvW_J X A A a c p.1 c, ← hact a p.1 c, vecR_mulVec]
  have hR : R.vecR act (R.starR κ x) a *ᵥ z =
      ∑ i, R.starR κ x i • (R.vecR act (Pi.single i (1 : ℂ)) a *ᵥ z) := by
    conv_lhs => rw [vec_eq_sum_single (R.starR κ x)]
    rw [R.vecR_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [R.vecR_smul, smul_mulVec]
  have hJ : ∀ v, (R.J X A a c)ᴴ *ᵥ (R.J X A a c *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, (R.j_unitary X A a c).1, one_mulVec]
  rw [vecR, conjTranspose_mul, conjTranspose_mul, ← mulVec_mulVec, ← mulVec_mulVec, hstep, hJ,
    relR_conjTranspose_mulVec, hR]
  funext u
  simp only [R.sum_relR_apply]
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, starR, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => by ring)

end Adjoint

end RegularFibre

end SymPlGH.Evaluation.Ordinary
