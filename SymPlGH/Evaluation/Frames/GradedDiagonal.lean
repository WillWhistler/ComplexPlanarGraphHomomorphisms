module

public import SymPlGH.Evaluation.Frames.GradedBankModel

/-!
# Diagonal families in a graded bank

Lemma 13.19 (the opened category: bimodules over the reference `K`, the balanced tensor
product), Lemma 15.17 (the codes of the opened category are neutral: their multiplicity
spaces sit on the diagonal pairs of points).

A *diagonal* bigraded family has coordinates only at the pairs `(α, α)`: `dIdx X` has the coordinates
`X α` at `(α, α)` and none elsewhere. A graded map between diagonal families is a family of matrices,
one per point (`dMat`). On diagonal families series, identities, adjoints and relabelling are pointwise,
and the fibred product is the pointwise product (`dProdEquiv`, `dMat_kron`). The fibred product of a
diagonal family with an arbitrary one is the product with the coordinates at the first point
(`lmix`, `dLeftEquiv`) or at the second point (`rmix`, `dRightEquiv`): a code next to a carrier between
two points.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix
open scoped Kronecker

variable {G : Type} [Fintype G] [DecidableEq G]

/-- **The diagonal family** with coordinates `X α` at `(α, α)` and none at `(α, β)`, `α ≠ β`. -/
def dIdx (X : G → Type) [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] : GIdx G where
  T a b := {_x : X a // a = b}

section Diagonal

variable {X Y Z X' Y' : G → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] [∀ a, Fintype (Z a)] [∀ a, DecidableEq (Z a)] [∀ a, Fintype (X' a)]
  [∀ a, DecidableEq (X' a)] [∀ a, Fintype (Y' a)] [∀ a, DecidableEq (Y' a)]

/-- **A diagonal graded map**: one matrix at every point. -/
def dMat (M : ∀ a, Matrix (Y a) (X a) ℂ) : GMat (dIdx X) (dIdx Y) := fun a _ y x => M a y.1 x.1

/-- A sum over the diagonal index type at `(a, a)` is a sum over `X a`. -/
theorem sum_dIdx {a b : G} (h : a = b) (f : X a → ℂ) :
    ∑ x : (dIdx X).T a b, f x.1 = ∑ x : X a, f x :=
  Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ => h)) _ _ (fun _ => rfl)

/-- Series of diagonal maps is pointwise. -/
theorem gmul_dMat (N : ∀ a, Matrix (Z a) (Y a) ℂ) (M : ∀ a, Matrix (Y a) (X a) ℂ) :
    gmul (dMat N) (dMat M) = dMat (fun a => N a * M a) := by
  funext a b
  ext z x
  simp only [gmul, dMat, Matrix.mul_apply]
  exact sum_dIdx (X := Y) z.2 (fun y => N a z.1 y * M a y x.1)

/-- **Pointwise equivalences** as equivalences of diagonal families. -/
def dEquiv (e : ∀ a, X' a ≃ X a) : GEquiv (dIdx X') (dIdx X) := fun a _ =>
  (e a).subtypeEquiv (fun _ => Iff.rfl)

/-- Relabelling of a diagonal map is pointwise. -/
theorem gsub_dMat (M : ∀ a, Matrix (Y a) (X a) ℂ) (eY : ∀ a, Y' a ≃ Y a) (eX : ∀ a, X' a ≃ X a) :
    gsub (dMat M) (dEquiv eY) (dEquiv eX) = dMat (fun a => (M a).submatrix (eY a) (eX a)) := by
  funext a b
  ext y x
  rfl

/-- The diagonal equivalence of identities is the identity graded equivalence. -/
theorem dEquiv_refl : dEquiv (fun a => Equiv.refl (X a)) = grefl (dIdx X) := by
  funext a b
  ext x
  rfl

/-- Diagonal equivalences compose gradewise. -/
theorem dEquiv_trans {X'' : G → Type} [∀ a, Fintype (X'' a)] [∀ a, DecidableEq (X'' a)]
    (e : ∀ a, X'' a ≃ X' a) (f : ∀ a, X' a ≃ X a) :
    gtrans (dEquiv e) (dEquiv f) = dEquiv (fun a => (e a).trans (f a)) := by
  funext a b
  ext x
  rfl

/-- **The fibred product of diagonal families is the pointwise product.** -/
def dProdEquiv (X Y : G → Type) [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Fintype (Y a)]
    [∀ a, DecidableEq (Y a)] : GEquiv (dIdx (fun a => X a × Y a)) (fprod (dIdx X) (dIdx Y)) := fun a _ =>
  { toFun := fun p => ⟨a, ⟨p.1.1, rfl⟩, ⟨p.1.2, p.2⟩⟩
    invFun := fun q => ⟨(q.2.1.1, q.2.1.2 ▸ q.2.2.1), q.2.1.2.trans q.2.2.2⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨b, ⟨x, rfl⟩, ⟨y, rfl⟩⟩
      rfl }

/-- **Parallel of diagonal maps is the pointwise Kronecker product.** -/
theorem gkron_dMat (M : ∀ a, Matrix (Y a) (X a) ℂ) (N : ∀ a, Matrix (Y' a) (X' a) ℂ) :
    gsub (gkron (dMat M) (dMat N)) (dProdEquiv Y Y') (dProdEquiv X X') = dMat (fun a => M a ⊗ₖ N a) := by
  funext a b
  ext ⟨⟨y, y'⟩, hy⟩ ⟨⟨x, x'⟩, hx⟩
  change Matrix.blockDiagonal' (fun c => dMat M a c ⊗ₖ dMat N c b) ⟨a, _, _⟩ ⟨a, _, _⟩ = _
  rw [Matrix.blockDiagonal'_apply_eq]
  rfl

end Diagonal

/-! ## A diagonal family next to an arbitrary one -/

section Mixed

variable {X Y : G → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)]

/-- The coordinates of an arbitrary family followed by a diagonal one: at `(α, γ)`, `J_{αγ} × X γ`. -/
abbrev rmix (J : GIdx G) (X : G → Type) [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] : GIdx G where
  T a c := J.T a c × X c

/-- The fibred product of an arbitrary family with a diagonal one. -/
def dRightEquiv (J : GIdx G) (X : G → Type) [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] :
    GEquiv (rmix J X) (fprod J (dIdx X)) := fun _ c =>
  { toFun := fun p => ⟨c, p.1, ⟨p.2, rfl⟩⟩
    invFun := fun q => (q.2.2.2 ▸ q.2.1, q.2.2.2 ▸ q.2.2.1)
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨b, j, ⟨x, rfl⟩⟩
      rfl }

end Mixed

/-- The fibred product of two equivalences. -/
def fprodMap {I I' J J' : GIdx G} (e : GEquiv I' I) (f : GEquiv J' J) : GEquiv (fprod I' J') (fprod I J) :=
  fun a c => Equiv.sigmaCongrRight (fun b => (e a b).prodCongr (f b c))

end SymPlGH.Evaluation.Frames
