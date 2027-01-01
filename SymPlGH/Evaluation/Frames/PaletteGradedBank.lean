module

public import SymPlGH.Evaluation.Frames.GradedBank
public import SymPlGH.Even.Direct.Even.EvenRouteFrameCable

/-!
# The palette bank as a graded charted bank

Theorem 15.22, Lemma 13.19
(the frame operations are actual), (Theorem 14.1).

The bank of supported operators of a residue palette at prescribed currents (`currentCodeMapBank`) is a
graded charted bank with one point (`paletteBank`): words are the typed words of the palette, a chart of
a word is a matrix from the coordinates into the colour tuples of the word, the tensor of charts is the
ordered product chart (read on the fibred product over the single point), relabelling is the reindexing
of the columns, and the reassociation of words reads the colour tuples through the cast of lengths.
Every field follows from a closure property of the bank: series, parallel, `recastCuts`, the
associativity of `Fin.append` and of the ordered product chart, and the isometry of ordered products.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q}

/-- The fibred product over one point is the product. -/
def unitFprodEquiv (I J : GIdx Unit) : (fprod I J).T () () ≃ I.T () () × J.T () () :=
  Equiv.uniqueSigma (fun b : Unit => I.T () b × J.T b ())

/-- Appending tuples is associative up to the cast of lengths. -/
theorem fin_append_assoc_cast {α : Type} {a b c : ℕ} (x : Fin a → α) (y : Fin b → α) (z : Fin c → α) :
    Fin.append (Fin.append x y) z ∘ Fin.cast (Nat.add_assoc a b c).symm = Fin.append x (Fin.append y z) := by
  rw [Fin.append_assoc]
  rfl

/-- The shores of `(u ⊗ v) ⊗ w`, cast, are the appended shores. -/
theorem shores_assoc_cast {R : ResiduePalette P} (u v w : Word (Letter R)) :
    shores (.tensor (.tensor u v) w) ∘ Fin.cast (Nat.add_assoc (len u) (len v) (len w)).symm =
      shores (.tensor u (.tensor v w)) := by
  rw [shores_tensor, shores_tensor, shores_tensor, shores_tensor]
  exact fin_append_assoc_cast _ _ _

/-- The currents of `(u ⊗ v) ⊗ w`, cast, are the appended currents. -/
theorem currents_assoc_cast {R : ResiduePalette P} (u v w : Word (Letter R)) :
    currents (.tensor (.tensor u v) w) ∘ Fin.cast (Nat.add_assoc (len u) (len v) (len w)).symm =
      currents (.tensor u (.tensor v w)) := by
  rw [currents_tensor, currents_tensor, currents_tensor, currents_tensor]
  exact fin_append_assoc_cast _ _ _

/-- The shores of `u ⊗ (v ⊗ w)`, cast, are the appended shores. -/
theorem shores_assoc_cast' {R : ResiduePalette P} (u v w : Word (Letter R)) :
    shores (.tensor u (.tensor v w)) ∘ Fin.cast (Nat.add_assoc (len u) (len v) (len w)) =
      shores (.tensor (.tensor u v) w) := by
  rw [shores_tensor, shores_tensor, shores_tensor, shores_tensor]
  exact (Fin.append_assoc _ _ _).symm

/-- The currents of `u ⊗ (v ⊗ w)`, cast, are the appended currents. -/
theorem currents_assoc_cast' {R : ResiduePalette P} (u v w : Word (Letter R)) :
    currents (.tensor u (.tensor v w)) ∘ Fin.cast (Nat.add_assoc (len u) (len v) (len w)) =
      currents (.tensor (.tensor u v) w) := by
  rw [currents_tensor, currents_tensor, currents_tensor, currents_tensor]
  exact (Fin.append_assoc _ _ _).symm

/-- The identity matrix does not depend on the decidable-equality instance. -/
theorem matrix_one_inst {n : Type} [Fintype n] (i₁ i₂ : DecidableEq n) :
    @OfNat.ofNat (Matrix n n ℂ) 1 (@One.toOfNat1 _ (@Matrix.one n ℂ i₁ _ _)) =
      @OfNat.ofNat (Matrix n n ℂ) 1 (@One.toOfNat1 _ (@Matrix.one n ℂ i₂ _ _)) := by
  rw [Subsingleton.elim i₁ i₂]

/-- The graded Kronecker product over the trivial grading is the reindexed Kronecker product. -/
theorem gkron_unit {I I' J J' : GIdx Unit} (M : GMat I J) (N : GMat I' J') :
    gkron M N () () = (M () () ⊗ₖ N () ()).submatrix (unitFprodEquiv J J') (unitFprodEquiv I I') := by
  ext ⟨⟨⟩, j, j'⟩ ⟨⟨⟩, i, i'⟩
  simp [gkron, unitFprodEquiv, Matrix.blockDiagonal'_apply]
  rfl

/-- **The palette bank with one point** (Theorem 15.22 and Lemma 13.19): the bank of supported operators of the
palette at the typed words, as a graded charted bank over a single point. -/
def paletteBank (R : ResiduePalette P) : GradedBank Unit where
  Wd := Word (Letter R)
  tensor := .tensor
  Chart w I := Matrix (Fin (len w) → Fin q ⊕ Fin q) (I.T () ()) ℂ
  iso A := Aᴴ * A = 1
  prod {u v I J} A B := (orderedProductChart A B).submatrix id (unitFprodEquiv I J)
  relabel A e := A.submatrix id (e () ())
  assocW {u v w I} X := X.submatrix (fun pins => pins ∘ Fin.cast (Nat.add_assoc (len u) (len v) (len w))) id
  Mem {u v I J} A B := {M | M () () ∈ R.currentCodeMapBank (shores u) (shores v) (currents u) (currents v) A B}
  series {u v w I J K A B C M N} hB hM hN := R.currentCodeMapBank_series (hB.trans (matrix_one_inst _ _)) hM hN
  parallel {u v u' v' I J I' J' A B A' B' M N} hM hN := by
    have p := R.currentCodeMapBank_parallel hM hN
    have h := R.currentCodeMapBank_recastCuts (u' := shores (.tensor u u')) (v' := shores (.tensor v v'))
      (p' := currents (.tensor u u')) (q' := currents (.tensor v v'))
      (A' := (orderedProductChart A A').submatrix id (unitFprodEquiv I I'))
      (B' := (orderedProductChart B B').submatrix id (unitFprodEquiv J J')) p rfl rfl
      (by rw [shores_tensor]; rfl) (by rw [shores_tensor]; rfl)
      (by rw [currents_tensor]; rfl) (by rw [currents_tensor]; rfl)
      (unitFprodEquiv I I') (unitFprodEquiv J J') rfl rfl
    exact (show gkron M N () () ∈ R.currentCodeMapBank (shores (.tensor u u')) (shores (.tensor v v'))
      (currents (.tensor u u')) (currents (.tensor v v'))
      ((orderedProductChart A A').submatrix id (unitFprodEquiv I I'))
      ((orderedProductChart B B').submatrix id (unitFprodEquiv J J')) from
        Set.mem_of_eq_of_mem (gkron_unit M N) h)
  relabel_mem {u v I J I' J' A B M} eI eJ hM :=
    R.currentCodeMapBank_recastCuts hM rfl rfl rfl rfl rfl rfl (eI () ()) (eJ () ()) rfl rfl
  relabel_refl A := by
    change A.submatrix id (Equiv.refl _) = A
    simp
  relabel_relabel A e f := rfl
  assocW_in {u v w x I J} X Y M := by
    constructor
    · intro h
      exact R.currentCodeMapBank_recastCuts h (Nat.add_assoc _ _ _).symm rfl (shores_assoc_cast u v w) rfl
        (currents_assoc_cast u v w) rfl (Equiv.refl _) (Equiv.refl _) rfl rfl
    · intro h
      have h' := R.currentCodeMapBank_recastCuts (A' := X) (B' := Y) h (Nat.add_assoc _ _ _) rfl
        (shores_assoc_cast' u v w) rfl (currents_assoc_cast' u v w) rfl (Equiv.refl _) (Equiv.refl _) rfl rfl
      simpa using h'
  assocW_out {u v w x I J} Y X M := by
    constructor
    · intro h
      exact R.currentCodeMapBank_recastCuts h rfl (Nat.add_assoc _ _ _).symm rfl (shores_assoc_cast u v w) rfl
        (currents_assoc_cast u v w) (Equiv.refl _) (Equiv.refl _) rfl rfl
    · intro h
      have h' := R.currentCodeMapBank_recastCuts (A' := Y) (B' := X) h rfl (Nat.add_assoc _ _ _) rfl
        (shores_assoc_cast' u v w) rfl (currents_assoc_cast' u v w) (Equiv.refl _) (Equiv.refl _) rfl rfl
      simpa using h'
  assocW_prod {u v w I J K} A B C := by
    ext z ⟨⟨⟩, ⟨⟨⟩, i, j⟩, k⟩
    have h := congrFun (congrFun (orderedProductChart_assocRight A B C) z) (i, (j, k))
    simp only [Matrix.submatrix_apply, id] at h ⊢
    convert h using 1 <;> simp [unitFprodEquiv, fprodAssoc, orderedProductChart] <;> rfl
  iso_prod {u v I J A B} hA hB :=
    SymPlGH.Record.Direct.isometry_submatrix _ _ (orderedProductChart_isometry A B hA hB)
  iso_relabel {w I I' A} e hA := SymPlGH.Record.Direct.isometry_submatrix _ _ hA
  iso_assocW {u v w I X} hX := by
    ext i j
    rw [← congrFun (congrFun hX i) j]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id]
    exact Fintype.sum_equiv (Equiv.arrowCongr (finCongr (Nat.add_assoc (len u) (len v) (len w)).symm)
      (Equiv.refl (Fin q ⊕ Fin q))) _ _ (fun pins => rfl)

end SymPlGH.Evaluation.Frames
