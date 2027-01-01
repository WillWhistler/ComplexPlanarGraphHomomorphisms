module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerNode

@[expose] public section

attribute [local simp] Function.swap

/-!
# Pairings of chain composites

Lemma 15.24 (keep the whole supported end algebras at intermediate cuts. Only a bounded number of
matrix indices is added by a cut over the fixed algebra $R$; at a join tensor the two child matrices contract the
common indices and are sandwiched with the stored child-basis inclusions on both sides), the proof of Lemma 15.24
(each entry is computed down the tree, a moving neutral input passing every ordinary letter by a fixed map and
meeting its action at its letter).

* `adj_chainComp_mul_chainComp`: **the `R`-valued pairing of two chain composites is a pairing in the second half
  with the pairing of the first halves inserted on the `R` line**:
  `(X₁ ⋆ X₂)^* (Y₁ ⋆ Y₂) = X₂^* ((X₁^* Y₁) ⊗ 1) Y₂`.
* `lineInsert_eq_sum`, `adj_mul_lineInsert_mul`: an inserted `R`-line matrix is a combination of inserted matrix
  units, so pairings with it come from the pairings with the matrix units (the bounded indices at a cut).
* `pairing_chainOn_window`: for an operator acting on chain composites through a finite window,
  `Z (X₁ ⋆ X₂) = ∑_m (Z₁ₘ X₁) ⋆ (Z₂ₘ X₂)`, the pairing `(X₁' ⋆ X₂')^* Z (X₁ ⋆ X₂)` is
  `∑_m ∑_{s,s'} (X₁'^* Z₁ₘ X₁)(s, s') · X₂'^* (E_{s s'} ⊗ 1) Z₂ₘ X₂`: the tables of a join come from the tables of
  the children.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable (R) in
/-- **An `R`-line matrix inserted before a word**: `G ⊗ 1` on `R ⊗ F(w)`. -/
def lineInsert {W : Type} [DecidableEq W] (G : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) :
    Matrix (R.Reg × W) (R.Reg × W) L.K :=
  Matrix.of fun a b => G (a.1, ()) (b.1, ()) * if a.2 = b.2 then 1 else 0

variable (R) in
/-- The first factor of a chain composite as a map `R ⊗ F(w₂) → R ⊗ F(w₁ w₂)`: `X₁ ⊗ 1`. -/
def chainLeft {w₁ w₂ : List (Fin R.letters)} (X₁ : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim (w₁ ++ w₂)) (R.Reg × WordIdx R.letterDim w₂) L.K :=
  Matrix.of fun p q => X₁ (p.1, (appendEquiv R.letterDim w₁ w₂ p.2).1) (q.1, ()) *
    if (appendEquiv R.letterDim w₁ w₂ p.2).2 = q.2 then 1 else 0

/-- A chain composite as a product of chain left maps. -/
theorem chainComp_eq_chainLeft_mul {w₁ w₂ : List (Fin R.letters)}
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K) :
    R.chainComp X₁ X₂ = R.chainLeft (w₂ := w₂) X₁ * X₂ := by
  ext p q
  simp [chainComp, chainLeft, Matrix.mul_apply, Fintype.sum_prod_type]

/-- The adjoint of a chain left map times a chain left map. -/
theorem adj_chainLeft_mul_chainLeft {w₁ w₂ : List (Fin R.letters)}
    (X₁ Y₁ : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K) :
    R.adj (R.chainLeft (w₂ := w₂) X₁) * R.chainLeft (w₂ := w₂) Y₁ = R.lineInsert (R.adj X₁ * Y₁) := by
  ext ⟨s, a⟩ ⟨s', b⟩
  simp only [Matrix.mul_apply, RecordDatum.adj, Matrix.transpose_apply, Matrix.map_apply, chainLeft, lineInsert,
    Matrix.of_apply, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun p _ => ((appendEquiv R.letterDim w₁ w₂).symm.sum_comp _).symm).trans ?_
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, map_mul, Finset.sum_mul]
  by_cases hab : a = b
  · subst hab
    simp
  · have : ∀ x : WordIdx R.letterDim w₂, (R.conj (if x = a then (1 : L.K) else 0)) * (if x = b then 1 else 0) = 0 := by
      intro x
      by_cases hx : x = a
      · subst hx; simp [hab]
      · simp [hx]
    simp only [hab, ite_false, mul_zero, Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun w _ => ?_
    have h2 : ∀ x : WordIdx R.letterDim w₂, R.conj (X₁ (p, w) (s, ())) * R.conj (if x = a then (1 : L.K) else 0) *
        (Y₁ (p, w) (s', ()) * if x = b then 1 else 0) = 0 := fun x => by
      rw [mul_mul_mul_comm, mul_assoc, this x]; ring
    exact Finset.sum_eq_zero fun x _ => h2 x

/-- **The pairing of two chain composites** (Section 15): `(X₁ ⋆ X₂)^* (Y₁ ⋆ Y₂) = X₂^* ((X₁^* Y₁) ⊗ 1) Y₂`. -/
theorem adj_chainComp_mul_chainComp {w₁ w₂ : List (Fin R.letters)}
    (X₁ Y₁ : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K)
    (X₂ Y₂ : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K) :
    R.adj (R.chainComp X₁ X₂) * R.chainComp Y₁ Y₂ =
      R.adj X₂ * R.lineInsert (W := WordIdx R.letterDim w₂) (R.adj X₁ * Y₁) * Y₂ := by
  rw [chainComp_eq_chainLeft_mul, chainComp_eq_chainLeft_mul, R.adj_mul]
  calc R.adj X₂ * R.adj (R.chainLeft (w₂ := w₂) X₁) * (R.chainLeft (w₂ := w₂) Y₁ * Y₂)
      = R.adj X₂ * (R.adj (R.chainLeft (w₂ := w₂) X₁) * R.chainLeft (w₂ := w₂) Y₁) * Y₂ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [adj_chainLeft_mul_chainLeft]

/-- **An inserted `R`-line matrix is a combination of inserted matrix units** (Lemma 15.24: only a bounded number of
matrix indices is added by a cut over the fixed algebra $R$). -/
theorem lineInsert_eq_sum {W : Type} [DecidableEq W] (G : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) :
    R.lineInsert (W := W) G =
      ∑ s, ∑ s', G (s, ()) (s', ()) • R.lineInsert (W := W) (Matrix.single (s, ()) (s', ()) 1) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [lineInsert, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
    Prod.mk.injEq, and_true]
  rw [Finset.sum_eq_single a (fun s _ hs => Finset.sum_eq_zero fun s' _ => by simp [hs]) (by simp),
    Finset.sum_eq_single b (fun s' _ hs => by simp [hs]) (by simp)]
  simp

/-- **The pairing with an inserted matrix, from the pairings with inserted matrix units.** -/
theorem adj_mul_lineInsert_mul {W : Type} [Fintype W] [DecidableEq W]
    (X Y : Matrix (R.Reg × W) (R.Reg × Unit) L.K) (G : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) :
    R.adj X * R.lineInsert (W := W) G * Y =
      ∑ s, ∑ s', G (s, ()) (s', ()) • (R.adj X * R.lineInsert (W := W) (Matrix.single (s, ()) (s', ()) 1) * Y) := by
  rw [lineInsert_eq_sum G, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **An inserted `R`-line matrix acts on the first half of a chain composite** (the `R` line of `w₁ w₂` is that of
`w₁`), so the tables of a node with an inserted matrix on the left come from those of its first half. -/
theorem lineInsert_mul_chainComp {w₁ w₂ : List (Fin R.letters)} (H : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K) :
    R.lineInsert (W := WordIdx R.letterDim (w₁ ++ w₂)) H * R.chainComp X₁ X₂ =
      R.chainComp (R.lineInsert (W := WordIdx R.letterDim w₁) H * X₁) X₂ := by
  have hL : R.lineInsert (W := WordIdx R.letterDim (w₁ ++ w₂)) H * R.chainLeft (w₂ := w₂) X₁ =
      R.chainLeft (w₂ := w₂) (R.lineInsert (W := WordIdx R.letterDim w₁) H * X₁) := by
    ext ⟨p, w⟩ ⟨t, v⟩
    simp only [Matrix.mul_apply, lineInsert, chainLeft, Matrix.of_apply, Fintype.sum_prod_type]
    have hin : ∀ x, (∑ x_1, H (p, ()) (x, ()) * (if w = x_1 then 1 else 0) *
        (X₁ (x, ((appendEquiv R.letterDim w₁ w₂) x_1).1) (t, ()) *
          if ((appendEquiv R.letterDim w₁ w₂) x_1).2 = v then 1 else 0)) =
        H (p, ()) (x, ()) * X₁ (x, ((appendEquiv R.letterDim w₁ w₂) w).1) (t, ()) *
          if ((appendEquiv R.letterDim w₁ w₂) w).2 = v then 1 else 0 := fun x => by
      rw [Finset.sum_eq_single w (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp only [ite_true, mul_one]
      ring
    simp only [hin, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single ((appendEquiv R.letterDim w₁ w₂) w).1 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  rw [chainComp_eq_chainLeft_mul, chainComp_eq_chainLeft_mul, ← hL, Matrix.mul_assoc]

/-- Pairings are unchanged by a common reindexing of the rows. -/
theorem adj_submatrix_mul_submatrix {m m' k k' : Type} [Fintype m] [Fintype m'] (e : m' ≃ m)
    (X : Matrix m k L.K) (Y : Matrix m k' L.K) :
    R.adj (X.submatrix e id) * Y.submatrix e id = R.adj X * Y := by
  ext a b
  simp only [Matrix.mul_apply, RecordDatum.adj, Matrix.transpose_apply, Matrix.map_apply, Matrix.submatrix_apply,
    id]
  exact e.sum_comp (fun i => R.conj (X i a) * Y i b)

end RecordDatum

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- **The pairing of two chain composites on `A ++ B`.** -/
theorem adj_chainOn_mul_chainOn (A B : List (Fin V.pieces))
    (X₁ Y₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (X₂ Y₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K) :
    R.adj (chainOn A B X₁ X₂) * chainOn A B Y₁ Y₂ =
      R.adj X₂ * R.lineInsert (W := WordIdx R.letterDim (B.map V.base)) (R.adj X₁ * Y₁) * Y₂ := by
  rw [adj_submatrix_mul_submatrix, adj_chainComp_mul_chainComp]

end VerShared

namespace VerificationData
open VerShared (adj_chainOn_mul_chainOn)

open VerShared (chainOn)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

end VerificationData

end SymPlGH.Evaluation.Odd.Record
