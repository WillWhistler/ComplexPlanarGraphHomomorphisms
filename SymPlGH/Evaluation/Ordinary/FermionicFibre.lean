module

public import SymPlGH.Evaluation.Ordinary.LabelledFibre
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Bool

/-!
# The fermionic fibre from the regular fibre

See Lemma 17.16. The regular weak fibre of
Lemma 17.16 (`RegularFermionFibre`) reads every word `W` of the typed alphabet
on the coordinate spaces `Hom(a, W ⊗ b)` for labels `a, b` of the pointed
presentation, here written as pairs `(b, s)` of a label of the transversal
`J₀` and the exponent `s` of the fermion, the label `f^s ⊗ b`. It comes with
the composition map `J` from the relative tensor product and the move of the
fermion through a word, `Hom(a, W ⊗ b) → Hom(f ⊗ a, W ⊗ f ⊗ b)`,
`α ↦ (c_{f,W} ⊗ I)(I_f ⊗ α)`, natural, compatible with `J` (the
half-braiding axiom), and an involution (contraction by `ε`).

The fermionic fibre over `J₀` is
`F'(W)_{(a,b)} = Hom(a, W ⊗ b) ⊕ Hom(a, W ⊗ f ⊗ b)`, of degree `s` on the
summand of `f^s` (`fermionIdx`), every generated map acting blockwise; its
tensor structure moves the fermion of the first factor through the second
factor (`fermionJ`). This file proves the properties of Lemma 17.16 on
maps (linearity, faithfulness, functoriality, adjoints, evenness, the unit
fibre `k^{J₀}`, closed values), the unitarity of the tensor structure
(`fermionJ_isometry`, `fermionJ_coisometry`) and its value on pure tensors
(`fermionJ_mulVec`). Without a fermion the regular fibre `RegularFibre` over
`J₀` is itself the fibre with trivial grading.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The label `f ⊗ b` of a label `b = (b₀, s)`. -/
abbrev flipLabel {J₀ : Type} (a : J₀ × Bool) : J₀ × Bool := (a.1, !a.2)

/-- **The regular weak fibre** (Lemma 17.16): the coordinate spaces
`Hom(a, W ⊗ b)` of every word at labels `a, b` of the pointed presentation,
generated maps acting blockwise, and the composition map `J` from the
relative tensor product. -/
structure RegularFibre {L : Type} (F : Alphabet L) (Lab : Type) [Fintype Lab] [DecidableEq Lab] where
  /-- The coordinates of `Hom(a, W ⊗ b)`. -/
  Idx : Word L → Lab → Lab → Type
  idxFintype : ∀ W a b, Fintype (Idx W a b)
  idxDecEq : ∀ W a b, DecidableEq (Idx W a b)
  map : ∀ {X Y : Word L}, F.homSpan X Y → ∀ a b, Matrix (Idx Y a b) (Idx X a b) ℂ
  J : ∀ (X Y : Word L) (a c : Lab), Matrix (Idx (.tensor X Y) a c) (Σ b : Lab, Idx X a b × Idx Y b c) ℂ
  map_add : ∀ {X Y : Word L} (f g : F.homSpan X Y) a b, map (f + g) a b = map f a b + map g a b
  map_smul : ∀ {X Y : Word L} (r : ℂ) (f : F.homSpan X Y) a b, map (r • f) a b = r • map f a b
  faithful : ∀ {X Y : Word L} (f : F.homSpan X Y), (∀ a b, map f a b = 0) → f = 0
  map_one : ∀ (X : Word L) a b, map ⟨1, F.one_mem X⟩ a b = 1
  map_comp : ∀ {X Y Z : Word L} (f : F.homSpan X Y) (g : F.homSpan Y Z) a b,
    map ⟨g.1 * f.1, F.comp_mem f.2 g.2⟩ a b = map g a b * map f a b
  map_adjoint : ∀ {X Y : Word L} (f : F.homSpan X Y) a b,
    map ⟨f.1ᴴ, F.adjoint_mem f.2⟩ a b = (map f a b)ᴴ
  j_unitary : ∀ X Y a c, (J X Y a c)ᴴ * J X Y a c = 1 ∧ J X Y a c * (J X Y a c)ᴴ = 1
  j_natural : ∀ {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') a c b
    (x : Idx X a b → ℂ) (y : Idx Y b c → ℂ),
    map ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩ a c *ᵥ (J X Y a c *ᵥ relTensorVec b x y) =
      J X' Y' a c *ᵥ relTensorVec b (map f a b *ᵥ x) (map g b c *ᵥ y)
  J_assoc : ∀ (X Y Z : Word L) a b c d (x : Idx X a b → ℂ) (y : Idx Y b c → ℂ)
    (z : Idx Z c d → ℂ),
    map ⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)),
        F.read_mem (.assoc X Y Z)⟩ a d *ᵥ
      (J (.tensor X Y) Z a d *ᵥ relTensorVec c (J X Y a c *ᵥ relTensorVec b x y) z) =
      J X (.tensor Y Z) a d *ᵥ relTensorVec b x (J Y Z b d *ᵥ relTensorVec c y z)
  /-- The unit point of the unit fibre `k^{J₀}` at a label. -/
  unitPt : ∀ b, Idx .empty b b
  /-- The left unit constraint: `F'(λ)(J(1_a ⊗ x)) = x`. -/
  J_unitL : ∀ (X : Word L) a c (x : Idx X a c → ℂ),
    map ⟨ofEquiv (Equiv.uniqueProd (Index F.dim X) Unit), F.read_mem (.unitL X)⟩ a c *ᵥ
      (J .empty X a c *ᵥ relTensorVec a (Pi.single (unitPt a) 1) x) = x
  /-- The right unit constraint: `F'(ρ)(J(x ⊗ 1_c)) = x`. -/
  J_unitR : ∀ (X : Word L) a c (x : Idx X a c → ℂ),
    map ⟨ofEquiv (Equiv.prodUnique (Index F.dim X) Unit), F.read_mem (.unitR X)⟩ a c *ᵥ
      (J X .empty a c *ᵥ relTensorVec c x (Pi.single (unitPt c) 1)) = x
  unit_dim : ∀ a b, Fintype.card (Idx .empty a b) = if a = b then 1 else 0
  closed : ∀ (z : F.homSpan .empty .empty) b, map z b b = z.1 () () • 1

attribute [instance] RegularFibre.idxFintype RegularFibre.idxDecEq

/-- **The regular weak fibre with the fermion move** (Lemma 17.16 with a
transparent fermion): labels `(b, s)` for the label `f^s ⊗ b`, `b` in a
transversal `J₀`, and the move of the fermion through words. Without a
fermion the regular fibre over `J₀` is used directly. -/
structure RegularFermionFibre {L : Type} (F : Alphabet L) (J₀ : Type) [Fintype J₀]
    [DecidableEq J₀] extends RegularFibre F (J₀ × Bool) where
  /-- The move of the fermion through a word. -/
  move : ∀ (W : Word L) (a c : J₀ × Bool), Matrix (Idx W (flipLabel a) (flipLabel c)) (Idx W a c) ℂ
  move_unitary : ∀ W a c, (move W a c)ᴴ * move W a c = 1 ∧ move W a c * (move W a c)ᴴ = 1
  /-- The move is natural for generated maps. -/
  move_natural : ∀ {X Y : Word L} (f : F.homSpan X Y) a c,
    map f (flipLabel a) (flipLabel c) * move X a c = move Y a c * map f a c
  /-- The move through a tensor word is the move through both factors (the
  half-braiding axiom). -/
  move_J : ∀ (X Y : Word L) a b c (x : Idx X a b → ℂ) (y : Idx Y b c → ℂ),
    move (.tensor X Y) a c *ᵥ (J X Y a c *ᵥ relTensorVec b x y) =
      J X Y (flipLabel a) (flipLabel c) *ᵥ
        relTensorVec (flipLabel b) (move X a b *ᵥ x) (move Y b c *ᵥ y)
  /-- Moving twice is the identity (contraction by `ε` on both sides). -/
  move_move_ff : ∀ W (c d : J₀) (y : Idx W (c, false) (d, false) → ℂ),
    move W (c, true) (d, true) *ᵥ (move W (c, false) (d, false) *ᵥ y) = y
  move_move_ft : ∀ W (c d : J₀) (y : Idx W (c, false) (d, true) → ℂ),
    move W (c, true) (d, false) *ᵥ (move W (c, false) (d, true) *ᵥ y) = y

namespace RegularFermionFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (R : RegularFermionFibre F J₀)

/-- The coordinates of the fermionic fibre `F'(W)_{(a,b)}`, graded by the
exponent of the fermion. -/
abbrev fermionIdx (W : Word L) (a b : J₀) : Type := Σ s : Bool, R.Idx W (a, false) (b, s)

/-- The parity of the fermionic fibre. -/
def fermionParity (W : Word L) (a b : J₀) : Matrix (R.fermionIdx W a b) (R.fermionIdx W a b) ℂ :=
  blockDiagonal' fun s : Bool => (if s then (-1 : ℂ) else 1) • (1 : Matrix (R.Idx W (a, false) (b, s))
    (R.Idx W (a, false) (b, s)) ℂ)

/-- The reading of a generated map on the fermionic fibre. -/
def fermionMap {X Y : Word L} (f : F.homSpan X Y) (a b : J₀) :
    Matrix (R.fermionIdx Y a b) (R.fermionIdx X a b) ℂ :=
  blockDiagonal' fun s : Bool => R.map f (a, false) (b, s)

/-- The fermion parity is an involution. -/
theorem fermionParity_involution (W : Word L) (a b : J₀) :
    R.fermionParity W a b * R.fermionParity W a b = 1 := by
  unfold fermionParity
  rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
  congr 1
  funext s
  cases s <;> simp

/-- The fermion parity is self-adjoint. -/
theorem fermionParity_selfAdjoint (W : Word L) (a b : J₀) :
    (R.fermionParity W a b)ᴴ = R.fermionParity W a b := by
  unfold fermionParity
  rw [blockDiagonal'_conjTranspose]
  congr 1
  funext s
  cases s <;> simp

/-- The fermionic fibre map is additive. -/
theorem fermionMap_add {X Y : Word L} (f g : F.homSpan X Y) (a b : J₀) :
    R.fermionMap (f + g) a b = R.fermionMap f a b + R.fermionMap g a b := by
  unfold fermionMap
  rw [← blockDiagonal'_add]
  congr 1
  funext s
  exact R.map_add f g _ _

/-- The fermionic fibre map is homogeneous. -/
theorem fermionMap_smul {X Y : Word L} (r : ℂ) (f : F.homSpan X Y) (a b : J₀) :
    R.fermionMap (r • f) a b = r • R.fermionMap f a b := by
  unfold fermionMap
  rw [← blockDiagonal'_smul]
  congr 1
  funext s
  exact R.map_smul r f _ _

/-- The fermionic fibre map sends identities to identities. -/
theorem fermionMap_one (X : Word L) (a b : J₀) : R.fermionMap ⟨1, F.one_mem X⟩ a b = 1 := by
  unfold fermionMap
  rw [← blockDiagonal'_one]
  congr 1
  funext s
  exact R.map_one X _ _

/-- The fermionic fibre map preserves composition. -/
theorem fermionMap_comp {X Y Z : Word L} (f : F.homSpan X Y) (g : F.homSpan Y Z) (a b : J₀) :
    R.fermionMap ⟨g.1 * f.1, F.comp_mem f.2 g.2⟩ a b = R.fermionMap g a b * R.fermionMap f a b := by
  unfold fermionMap
  rw [← blockDiagonal'_mul]
  congr 1
  funext s
  exact R.map_comp f g _ _

/-- The fermionic fibre map preserves adjoints. -/
theorem fermionMap_adjoint {X Y : Word L} (f : F.homSpan X Y) (a b : J₀) :
    R.fermionMap ⟨f.1ᴴ, F.adjoint_mem f.2⟩ a b = (R.fermionMap f a b)ᴴ := by
  unfold fermionMap
  rw [blockDiagonal'_conjTranspose]
  congr 1
  funext s
  exact R.map_adjoint f _ _

/-- The fermionic fibre map commutes with the fermion parities: it is even. -/
theorem fermionMap_even {X Y : Word L} (f : F.homSpan X Y) (a b : J₀) :
    R.fermionMap f a b * R.fermionParity X a b = R.fermionParity Y a b * R.fermionMap f a b := by
  unfold fermionMap fermionParity
  rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
  congr 1
  funext s
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- The block at the left label `f ⊗ a` is the move of the block at `a`. -/
theorem map_flip {X Y : Word L} (f : F.homSpan X Y) (a c : J₀ × Bool) :
    R.map f (flipLabel a) (flipLabel c) =
      R.move Y a c * R.map f a c * (R.move X a c)ᴴ := by
  calc R.map f (flipLabel a) (flipLabel c)
      = R.map f (flipLabel a) (flipLabel c) * (R.move X a c * (R.move X a c)ᴴ) := by
        rw [(R.move_unitary X a c).2, Matrix.mul_one]
    _ = R.move Y a c * R.map f a c * (R.move X a c)ᴴ := by
        rw [← Matrix.mul_assoc, R.move_natural]

/-- **Faithfulness** (Lemma 17.16): the blocks at left labels in `J₀` and
both exponents determine a generated map. -/
theorem fermionMap_faithful {X Y : Word L} (f : F.homSpan X Y)
    (zero : ∀ a b, R.fermionMap f a b = 0) : f = 0 := by
  have z0 : ∀ (a b : J₀) (s : Bool), R.map f (a, false) (b, s) = 0 := by
    intro a b s
    have := congrArg (fun T => fun i j => T ⟨s, i⟩ ⟨s, j⟩) (zero a b)
    funext i j
    simpa [fermionMap, blockDiagonal'_apply_eq] using congrFun (congrFun this i) j
  apply R.faithful
  rintro ⟨a, s⟩ ⟨b, t⟩
  cases s with
  | false => exact z0 a b t
  | true =>
    cases t with
    | false =>
      change R.map f (flipLabel (a, false)) (flipLabel (b, true)) = 0
      rw [R.map_flip, z0, Matrix.mul_zero, Matrix.zero_mul]
    | true =>
      change R.map f (flipLabel (a, false)) (flipLabel (b, false)) = 0
      rw [R.map_flip, z0, Matrix.mul_zero, Matrix.zero_mul]

/-- **The unit fibre is `k^{J₀}`.** -/
theorem fermion_unit_dim (a b : J₀) :
    Fintype.card (R.fermionIdx .empty a b) = if a = b then 1 else 0 := by
  rw [show Fintype.card (R.fermionIdx .empty a b) =
      ∑ s : Bool, Fintype.card (R.Idx .empty (a, false) (b, s)) from Fintype.card_sigma]
  simp only [Fintype.sum_bool, R.unit_dim, Prod.mk.injEq]
  by_cases h : a = b <;> simp [h]

/-- **Closed values are scalars.** -/
theorem fermion_closed (z : F.homSpan .empty .empty) (b : J₀) :
    R.fermionMap z b b = z.1 () () • 1 := by
  unfold fermionMap
  rw [← blockDiagonal'_one, ← blockDiagonal'_smul]
  congr 1
  funext s
  cases s with
  | false => exact R.closed z (b, false)
  | true =>
    have : IsEmpty (R.Idx .empty (b, false) (b, true)) := by
      rw [← Fintype.card_eq_zero_iff, R.unit_dim]
      simp
    ext i
    exact isEmptyElim i

section Tensor

variable (X Y : Word L) (a c : J₀)

/-- The move of the fermion through `Y` at the left label `(b, 1)`, as a
matrix between the fibres graded by the right exponent: it exchanges the
exponents. -/
def moveBlock (b : J₀) :
    Matrix (Σ u : Bool, R.Idx Y (b, true) (c, u)) (Σ t : Bool, R.Idx Y (b, false) (c, t)) ℂ :=
  fun p q => match p, q with
    | ⟨false, j⟩, ⟨true, i⟩ => R.move Y (b, false) (c, true) j i
    | ⟨true, j⟩, ⟨false, i⟩ => R.move Y (b, false) (c, false) j i
    | _, _ => 0

/-- The second factor moved by the exponent of the first. -/
def moveBy : (bs : J₀ × Bool) →
    Matrix (Σ u : Bool, R.Idx Y bs (c, u)) (Σ t : Bool, R.Idx Y (bs.1, false) (c, t)) ℂ
  | (_, false) => 1
  | (b, true) => R.moveBlock Y c b

/-- The source of the tensor structure, by the label `(b, s)` of the first
factor. -/
def tensorSourceEquiv :
    (Σ b : J₀, R.fermionIdx X a b × R.fermionIdx Y b c) ≃
      Σ bs : J₀ × Bool, R.Idx X (a, false) bs × (Σ t : Bool, R.Idx Y (bs.1, false) (c, t)) where
  toFun p := ⟨(p.1, p.2.1.1), p.2.1.2, p.2.2⟩
  invFun p := ⟨p.1.1, ⟨p.1.2, p.2.1⟩, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The relative tensor product of the regular fibre, by the exponent of the
output. -/
def tensorTargetEquiv :
    (Σ bs : J₀ × Bool, R.Idx X (a, false) bs × (Σ u : Bool, R.Idx Y bs (c, u))) ≃
      Σ u : Bool, Σ bs : J₀ × Bool, R.Idx X (a, false) bs × R.Idx Y bs (c, u) where
  toFun p := ⟨p.2.2.1, p.1, p.2.1, p.2.2.2⟩
  invFun p := ⟨p.2.1, p.2.2.1, p.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The inverse of the target equivalence of the fermionic tensor. -/
theorem tensorTargetEquiv_symm_apply (u : Bool) (bs : J₀ × Bool) (x' : R.Idx X (a, false) bs)
    (y' : R.Idx Y bs (c, u)) :
    (R.tensorTargetEquiv X Y a c).symm ⟨u, bs, x', y'⟩ = ⟨bs, x', ⟨u, y'⟩⟩ := rfl

/-- The inverse of the source equivalence of the fermionic tensor. -/
theorem tensorSourceEquiv_symm_apply (bs : J₀ × Bool) (x' : R.Idx X (a, false) bs)
    (yy : Σ t : Bool, R.Idx Y (bs.1, false) (c, t)) :
    (R.tensorSourceEquiv X Y a c).symm ⟨bs, x', yy⟩ = ⟨bs.1, ⟨bs.2, x'⟩, yy⟩ := rfl

/-- **The tensor structure of the fermionic fibre** (Lemma 17.16): the fermion of
the first factor moved through the second factor, then the composition. -/
def fermionJ : Matrix (R.fermionIdx (.tensor X Y) a c)
    (Σ b : J₀, R.fermionIdx X a b × R.fermionIdx Y b c) ℂ :=
  blockDiagonal' (fun u : Bool => R.J X Y (a, false) (c, u)) *
    ofEquiv (R.tensorTargetEquiv X Y a c) *
    blockDiagonal' (fun bs : J₀ × Bool =>
      (1 : Matrix (R.Idx X (a, false) bs) (R.Idx X (a, false) bs) ℂ) ⊗ₖ R.moveBy Y c bs) *
    ofEquiv (R.tensorSourceEquiv X Y a c)

end Tensor

/-- The matrix of an equivalence is unitary. -/
theorem ofEquiv_unitary {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : (ofEquiv e)ᴴ * ofEquiv e = 1 ∧ ofEquiv e * (ofEquiv e)ᴴ = 1 := by
  rw [ofEquiv_adj, ofEquiv_mul, ofEquiv_mul]
  constructor
  · ext x y
    simp only [submatrix_apply, Equiv.symm_symm, id_eq, ofEquiv_apply, Matrix.one_apply,
      e.injective.eq_iff]
  · ext x y
    simp only [submatrix_apply, id_eq, ofEquiv_apply, Matrix.one_apply, e.symm.injective.eq_iff]

/-- The even component of the move block applied to `y` is the move applied to the odd part of `y`. -/
theorem moveBlock_mulVec_false (Y : Word L) (c b : J₀) (y : (Σ t : Bool, R.Idx Y (b, false) (c, t)) → ℂ)
    (j : R.Idx Y (b, true) (c, false)) :
    (R.moveBlock Y c b *ᵥ y) ⟨false, j⟩ = (R.move Y (b, false) (c, true) *ᵥ fun i => y ⟨true, i⟩) j := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_bool, moveBlock, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero]

/-- The odd component of the move block applied to `y` is the move applied to the even part of `y`. -/
theorem moveBlock_mulVec_true (Y : Word L) (c b : J₀) (y : (Σ t : Bool, R.Idx Y (b, false) (c, t)) → ℂ)
    (j : R.Idx Y (b, true) (c, true)) :
    (R.moveBlock Y c b *ᵥ y) ⟨true, j⟩ = (R.move Y (b, false) (c, false) *ᵥ fun i => y ⟨false, i⟩) j := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_bool, moveBlock, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero]

/-- The move block is an isometry. -/
theorem moveBlock_unitary (Y : Word L) (c b : J₀) :
    (R.moveBlock Y c b)ᴴ * R.moveBlock Y c b = 1 := by
  have u0 := (R.move_unitary Y (b, false) (c, false)).1
  have u1 := (R.move_unitary Y (b, false) (c, true)).1
  ext ⟨t, i⟩ ⟨t', i'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sigma, Fintype.sum_bool]
  cases t <;> cases t' <;> simp only [moveBlock, star_zero, zero_mul, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero, Matrix.one_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and,
    Bool.false_eq_true, Bool.true_eq_false, false_and, ite_false, reduceCtorEq]
  · have := congrFun (congrFun u0 i) i'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    exact this
  · have := congrFun (congrFun u1 i) i'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    exact this

/-- The move block is a coisometry. -/
theorem moveBlock_coisometry (Y : Word L) (c b : J₀) :
    R.moveBlock Y c b * (R.moveBlock Y c b)ᴴ = 1 := by
  have u0 := (R.move_unitary Y (b, false) (c, false)).2
  have u1 := (R.move_unitary Y (b, false) (c, true)).2
  ext ⟨u, j⟩ ⟨u', j'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sigma, Fintype.sum_bool]
  cases u <;> cases u' <;> simp only [moveBlock, star_zero, zero_mul, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero, Matrix.one_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and,
    Bool.false_eq_true, Bool.true_eq_false, false_and, ite_false, reduceCtorEq]
  · have := congrFun (congrFun u1 j) j'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    exact this
  · have := congrFun (congrFun u0 j) j'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    exact this

/-- Moving by an exponent is an isometry. -/
theorem moveBy_unitary (Y : Word L) (c : J₀) : ∀ bs, (R.moveBy Y c bs)ᴴ * R.moveBy Y c bs = 1
  | (_, false) => by simp [moveBy]
  | (b, true) => R.moveBlock_unitary Y c b

/-- **`J` is unitary** (Lemma 17.16), one side. -/
theorem fermionJ_isometry (X Y : Word L) (a c : J₀) :
    (R.fermionJ X Y a c)ᴴ * R.fermionJ X Y a c = 1 := by
  unfold fermionJ
  simp only [conjTranspose_mul]
  have hB : (blockDiagonal' fun u : Bool => R.J X Y (a, false) (c, u))ᴴ *
      blockDiagonal' (fun u : Bool => R.J X Y (a, false) (c, u)) = 1 := by
    rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    congr 1
    funext u
    exact (R.j_unitary X Y (a, false) (c, u)).1
  have hD : (blockDiagonal' (fun bs : J₀ × Bool =>
      (1 : Matrix (R.Idx X (a, false) bs) (R.Idx X (a, false) bs) ℂ) ⊗ₖ R.moveBy Y c bs))ᴴ *
      blockDiagonal' (fun bs : J₀ × Bool =>
        (1 : Matrix (R.Idx X (a, false) bs) (R.Idx X (a, false) bs) ℂ) ⊗ₖ R.moveBy Y c bs) = 1 := by
    rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    congr 1
    funext bs
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      R.moveBy_unitary, one_kronecker_one]
    rfl
  calc _ = (ofEquiv (R.tensorSourceEquiv X Y a c))ᴴ *
        ((blockDiagonal' fun bs : J₀ × Bool =>
          (1 : Matrix (R.Idx X (a, false) bs) (R.Idx X (a, false) bs) ℂ) ⊗ₖ R.moveBy Y c bs)ᴴ *
        ((ofEquiv (R.tensorTargetEquiv X Y a c))ᴴ *
          ((blockDiagonal' fun u : Bool => R.J X Y (a, false) (c, u))ᴴ *
            blockDiagonal' (fun u : Bool => R.J X Y (a, false) (c, u))) *
          ofEquiv (R.tensorTargetEquiv X Y a c)) *
        blockDiagonal' (fun bs : J₀ × Bool =>
          (1 : Matrix (R.Idx X (a, false) bs) (R.Idx X (a, false) bs) ℂ) ⊗ₖ R.moveBy Y c bs)) *
        ofEquiv (R.tensorSourceEquiv X Y a c) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hB, Matrix.mul_one, (ofEquiv_unitary _).1, Matrix.mul_one, hD, Matrix.mul_one,
          (ofEquiv_unitary _).1]

/-- Moving by an exponent is a coisometry. -/
theorem moveBy_coisometry (Y : Word L) (c : J₀) : ∀ bs, R.moveBy Y c bs * (R.moveBy Y c bs)ᴴ = 1
  | (_, false) => by simp [moveBy]
  | (b, true) => R.moveBlock_coisometry Y c b

/-- **`J` is unitary** (Lemma 17.16), the other side. -/
theorem fermionJ_coisometry (X Y : Word L) (a c : J₀) :
    R.fermionJ X Y a c * (R.fermionJ X Y a c)ᴴ = 1 := by
  unfold fermionJ
  simp only [conjTranspose_mul]
  have hB : (blockDiagonal' fun u : Bool => R.J X Y (a, false) (c, u)) *
      (blockDiagonal' (fun u : Bool => R.J X Y (a, false) (c, u)))ᴴ = 1 := by
    rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    congr 1
    funext u
    exact (R.j_unitary X Y (a, false) (c, u)).2
  have hD : blockDiagonal' (fun bs : J₀ × Bool =>
      (1 : Matrix (R.Idx X (a, false) bs) (R.Idx X (a, false) bs) ℂ) ⊗ₖ R.moveBy Y c bs) *
      (blockDiagonal' (fun bs : J₀ × Bool =>
        (1 : Matrix (R.Idx X (a, false) bs) (R.Idx X (a, false) bs) ℂ) ⊗ₖ R.moveBy Y c bs))ᴴ = 1 := by
    rw [blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    congr 1
    funext bs
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      R.moveBy_coisometry, one_kronecker_one]
    rfl
  calc _ = blockDiagonal' (fun u : Bool => R.J X Y (a, false) (c, u)) *
        (ofEquiv (R.tensorTargetEquiv X Y a c) *
          (blockDiagonal' (fun bs : J₀ × Bool =>
            (1 : Matrix (R.Idx X (a, false) bs) (R.Idx X (a, false) bs) ℂ) ⊗ₖ R.moveBy Y c bs) *
            (ofEquiv (R.tensorSourceEquiv X Y a c) * (ofEquiv (R.tensorSourceEquiv X Y a c))ᴴ) *
            (blockDiagonal' (fun bs : J₀ × Bool =>
              (1 : Matrix (R.Idx X (a, false) bs) (R.Idx X (a, false) bs) ℂ) ⊗ₖ R.moveBy Y c bs))ᴴ) *
          (ofEquiv (R.tensorTargetEquiv X Y a c))ᴴ) *
        (blockDiagonal' (fun u : Bool => R.J X Y (a, false) (c, u)))ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [(ofEquiv_unitary _).2, Matrix.mul_one, hD, Matrix.mul_one, (ofEquiv_unitary _).2,
          Matrix.mul_one, hB]

/-- A block-diagonal matrix applied to a vector acts blockwise. -/
theorem blockDiagonal'_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ι → Type*}
    [∀ i, Fintype (n i)] (M : ∀ i, Matrix (m i) (n i) ℂ) (v : (Σ i, n i) → ℂ) (k : ι) (i : m k) :
    (blockDiagonal' M *ᵥ v) ⟨k, i⟩ = (M k *ᵥ fun j => v ⟨k, j⟩) i := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · simp [blockDiagonal'_apply_eq]
  · intro k' _ hk
    exact Finset.sum_eq_zero fun j _ => by rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hk), zero_mul]
  · simp

/-- The matrix of an equivalence `e` applied to a vector reindexes it along `e.symm`. -/
theorem ofEquiv_mulVec {α β : Type*} [Fintype α] [DecidableEq β] (e : α ≃ β) (v : α → ℂ) (y : β) :
    (ofEquiv e *ᵥ v) y = v (e.symm y) := by
  simp only [mulVec, dotProduct, ofEquiv_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hx
    have : y ≠ e x := fun h => hx (by rw [h, e.symm_apply_apply])
    simp [this]
  · simp

/-- `1 ⊗ₖ M` applied to a vector acts on the second factor. -/
theorem one_kronecker_mulVec {α β γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α]
    (M : Matrix β γ ℂ) (w : α × γ → ℂ) (i : α) (j : β) :
    (((1 : Matrix α α ℂ) ⊗ₖ M) *ᵥ w) (i, j) = (M *ᵥ fun j' => w (i, j')) j := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · simp

/-- **The tensor structure on pure tensors**: the fermion of the first
factor, of exponent `s`, is moved through the second factor. -/
theorem fermionJ_mulVec (X Y : Word L) (a b c : J₀) (x : R.fermionIdx X a b → ℂ)
    (y : R.fermionIdx Y b c → ℂ) (u : Bool) (o : R.Idx (.tensor X Y) (a, false) (c, u)) :
    (R.fermionJ X Y a c *ᵥ relTensorVec b x y) ⟨u, o⟩ =
      ∑ s : Bool, (R.J X Y (a, false) (c, u) *ᵥ
        relTensorVec (I₁ := fun bs => R.Idx X (a, false) bs) (I₂ := fun bs => R.Idx Y bs (c, u))
          (b, s) (fun i => x ⟨s, i⟩) (fun j => (R.moveBy Y c (b, s) *ᵥ y) ⟨u, j⟩)) o := by
  have split : R.fermionJ X Y a c *ᵥ relTensorVec b x y =
      blockDiagonal' (fun u : Bool => R.J X Y (a, false) (c, u)) *ᵥ
        (ofEquiv (R.tensorTargetEquiv X Y a c) *ᵥ
          (blockDiagonal' (fun bs : J₀ × Bool =>
            (1 : Matrix (R.Idx X (a, false) bs) (R.Idx X (a, false) bs) ℂ) ⊗ₖ R.moveBy Y c bs) *ᵥ
            (ofEquiv (R.tensorSourceEquiv X Y a c) *ᵥ relTensorVec b x y))) := by
    unfold fermionJ
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [split, blockDiagonal'_mulVec]
  rw [show (∑ s : Bool, (R.J X Y (a, false) (c, u) *ᵥ
        relTensorVec (I₁ := fun bs => R.Idx X (a, false) bs) (I₂ := fun bs => R.Idx Y bs (c, u))
          (b, s) (fun i => x ⟨s, i⟩) (fun j => (R.moveBy Y c (b, s) *ᵥ y) ⟨u, j⟩)) o) =
      (R.J X Y (a, false) (c, u) *ᵥ ∑ s : Bool,
        relTensorVec (I₁ := fun bs => R.Idx X (a, false) bs) (I₂ := fun bs => R.Idx Y bs (c, u))
          (b, s) (fun i => x ⟨s, i⟩) (fun j => (R.moveBy Y c (b, s) *ᵥ y) ⟨u, j⟩)) o by
    rw [mulVec_sum, Finset.sum_apply]]
  congr 2
  funext ⟨⟨b', s'⟩, x', y'⟩
  rw [ofEquiv_mulVec, Finset.sum_apply, tensorTargetEquiv_symm_apply, blockDiagonal'_mulVec,
    one_kronecker_mulVec]
  simp only [ofEquiv_mulVec, tensorSourceEquiv_symm_apply]
  by_cases hb : b' = b
  · subst hb
    have e : (fun j' : R.fermionIdx Y b' c =>
        relTensorVec (I₁ := fun m => R.fermionIdx X a m) (I₂ := fun m => R.fermionIdx Y m c)
          b' x y ⟨b', (⟨s', x'⟩, j')⟩) = fun yy => x ⟨s', x'⟩ * y yy := by
      funext yy
      simp [relTensorVec]
    rw [e]
    rw [Finset.sum_eq_single s']
    · simp only [relTensorVec, dite_true]
      rw [show (fun yy => x ⟨s', x'⟩ * y yy) = x ⟨s', x'⟩ • y from rfl, mulVec_smul]
      rfl
    · intro s _ hs
      have hne : ¬ (((b', s') : J₀ × Bool) = (b', s)) := fun h => hs (Prod.ext_iff.mp h).2.symm
      simp only [relTensorVec, hne, dite_false]
    · simp
  · have e : (fun j' : R.fermionIdx Y b' c =>
        relTensorVec (I₁ := fun m => R.fermionIdx X a m) (I₂ := fun m => R.fermionIdx Y m c)
          b x y ⟨b', (⟨s', x'⟩, j')⟩) = 0 := by
      funext yy
      simp [relTensorVec, hb]
    rw [e, mulVec_zero]
    symm
    refine Finset.sum_eq_zero fun s _ => ?_
    have hne : ¬ (((b', s') : J₀ × Bool) = (b, s)) := fun h => hb (Prod.ext_iff.mp h).1
    simp only [relTensorVec, hne, dite_false]

end RegularFermionFibre

end SymPlGH.Evaluation.Ordinary
