module

public import SymPlGH.Core.Matrix.MatrixCablePassage
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# The ordered passage through a cable

Successive passages along a cable multiply the carrier blocks in
port order. Concatenating words gives the successive passage of
their two blocks, so naturality is preserved by horizontal
placement of cable maps.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {U V U' V' Y : Type*}

/-- Change the indexing of the cable on both sides of a passage. -/
def reindexMatrixPassage (e : U' ≃ U) (P : Matrix (Y × U) (U × Y) ℂ) :
    Matrix (Y × U') (U' × Y) ℂ :=
  P.submatrix ((Equiv.refl Y).prodCongr e) (e.prodCongr (Equiv.refl Y))

variable [Fintype U] [Fintype V] [Fintype U'] [Fintype V'] [Fintype Y] [DecidableEq Y]

/-- Naturality is unchanged by a bijection of the cable indices. -/
theorem MatrixPassNatural.reindex
    {source : Matrix (Y × U) (U × Y) ℂ} {target : Matrix (Y × V) (V × Y) ℂ}
    {M : Matrix V U ℂ} (natural : MatrixPassNatural source target M)
    (a : U' ≃ U) (b : V' ≃ V) :
    MatrixPassNatural (reindexMatrixPassage a source) (reindexMatrixPassage b target) (M.submatrix b a) := by
  rw [matrixPassNatural_iff_block] at natural ⊢
  intro v u
  change (∑ k : V', M (b k) (a u) • passageBlock target (b v) (b k)) =
    ∑ k : U', M (b v) (a k) • passageBlock source (a k) (a u)
  calc
    _ = ∑ k : V, M k (a u) • passageBlock target (b v) k :=
      Fintype.sum_equiv b _ _ (fun _ => rfl)
    _ = ∑ k : U, M (b v) k • passageBlock source k (a u) := natural (b v) (a u)
    _ = _ := (Fintype.sum_equiv a _ _ (fun _ => rfl)).symm

variable {C : Type*}

/-- The successive passage of a carrier through all ports of a word. -/
def orderedCablePassage (P : Matrix (Y × C) (C × Y) ℂ) (width : ℕ) :
    Matrix (Y × (Fin width → C)) ((Fin width → C) × Y) ℂ :=
  fun y x => (List.ofFn (fun i : Fin width => passageBlock P (y.2 i) (x.1 i))).prod y.1 x.2

/-- Concatenating cables concatenates their passages. -/
theorem orderedCablePassage_append (P : Matrix (Y × C) (C × Y) ℂ) (m n : ℕ) :
    orderedCablePassage P (m + n) =
      reindexMatrixPassage (Fin.appendEquiv m n).symm
        (successiveCablePassage (orderedCablePassage P m) (orderedCablePassage P n)) := by
  ext ⟨y, target⟩ ⟨source, x⟩
  obtain ⟨⟨t₀, t₁⟩, rfl⟩ := (Fin.appendEquiv m n).surjective target
  obtain ⟨⟨s₀, s₁⟩, rfl⟩ := (Fin.appendEquiv m n).surjective source
  have append : (fun i : Fin (m + n) => passageBlock P (Fin.append t₀ t₁ i) (Fin.append s₀ s₁ i)) =
      Fin.append (fun i : Fin m => passageBlock P (t₀ i) (s₀ i))
        (fun i : Fin n => passageBlock P (t₁ i) (s₁ i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  change (List.ofFn (fun i => passageBlock P (Fin.append t₀ t₁ i) (Fin.append s₀ s₁ i))).prod y x =
    reindexMatrixPassage (Fin.appendEquiv m n).symm
      (successiveCablePassage (orderedCablePassage P m) (orderedCablePassage P n))
      (y, (Fin.appendEquiv m n) (t₀, t₁)) ((Fin.appendEquiv m n) (s₀, s₁), x)
  rw [append, List.ofFn_fin_append, List.prod_append]
  simp only [reindexMatrixPassage, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.symm_apply_apply, successiveCablePassage]
  rfl

/-- The horizontal product of two rectangular word operators. -/
def horizontalCableMatrix {a b c d : ℕ}
    (M : Matrix (Fin b → C) (Fin a → C) ℂ) (N : Matrix (Fin d → C) (Fin c → C) ℂ) :
    Matrix (Fin (b + d) → C) (Fin (a + c) → C) ℂ :=
  (M ⊗ₖ N).submatrix (Fin.appendEquiv b d).symm (Fin.appendEquiv a c).symm

variable [Fintype C]

/-- Horizontal placement preserves naturality for the ordered
passage through a word. -/
theorem MatrixPassNatural.horizontalCableMatrix {a b c d : ℕ}
    (P : Matrix (Y × C) (C × Y) ℂ)
    {M : Matrix (Fin b → C) (Fin a → C) ℂ} {N : Matrix (Fin d → C) (Fin c → C) ℂ}
    (left : MatrixPassNatural (orderedCablePassage P a) (orderedCablePassage P b) M)
    (right : MatrixPassNatural (orderedCablePassage P c) (orderedCablePassage P d) N) :
    MatrixPassNatural (orderedCablePassage P (a + c)) (orderedCablePassage P (b + d))
      (horizontalCableMatrix M N) := by
  rw [orderedCablePassage_append P a c, orderedCablePassage_append P b d]
  exact (MatrixPassNatural.kronecker left right).reindex (Fin.appendEquiv a c).symm (Fin.appendEquiv b d).symm

/-- Transfer the indexing of a word along an equality of widths. -/
def cableAssignmentEquiv {a b : ℕ} (h : a = b) :
    (Fin a → C) ≃ (Fin b → C) :=
  Equiv.arrowCongr (finCongr h) (Equiv.refl C)

omit [Fintype C] in
/-- The inverse of the cable assignment cast along `a = b` is the cast along `b = a`. -/
theorem cableAssignmentEquiv_symm {a b : ℕ} (h : a = b) :
    (cableAssignmentEquiv (C := C) h).symm = cableAssignmentEquiv h.symm := by
  subst b
  rfl

omit [Fintype C] in
/-- The cable assignment equivalence of a single cable is the identity. -/
theorem cableAssignmentEquiv_refl (a : ℕ) :
    cableAssignmentEquiv (C := C) (rfl : a = a) = Equiv.refl (Fin a → C) :=
  rfl

omit [Fintype C] in
/-- Reindexing an ordered cable passage along an equality of lengths gives the ordered cable
    passage. -/
theorem reindexMatrixPassage_cableAssignmentEquiv {a b : ℕ} (h : a = b)
    (P : Matrix (Y × C) (C × Y) ℂ) :
    reindexMatrixPassage (cableAssignmentEquiv h) (orderedCablePassage P b) =
      orderedCablePassage P a := by
  subst b
  rfl

/-- An arithmetic change in width indexing preserves naturality. -/
theorem MatrixPassNatural.change_cable_width {a b a' b' : ℕ}
    (P : Matrix (Y × C) (C × Y) ℂ)
    {M : Matrix (Fin b → C) (Fin a → C) ℂ}
    (natural : MatrixPassNatural (orderedCablePassage P a) (orderedCablePassage P b) M)
    (h : a' = a) (k : b' = b) :
    MatrixPassNatural (orderedCablePassage P a') (orderedCablePassage P b')
      (M.submatrix (cableAssignmentEquiv k) (cableAssignmentEquiv h)) := by
  have read := natural.reindex (cableAssignmentEquiv h) (cableAssignmentEquiv k)
  rwa [reindexMatrixPassage_cableAssignmentEquiv, reindexMatrixPassage_cableAssignmentEquiv] at read

end SymPlGH.CopyPartition
