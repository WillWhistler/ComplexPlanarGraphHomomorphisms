module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMergeLeft

/-!
# Maps of the frame with the pairs carried into a larger word through an isometry (Lemmas 15.16 and 15.17)

Lemma 15.17 (after forgetting to `K′`, `A` is an actual supported object in a word of `F_(K′)(V)` and its
dual), Lemma 15.16 (a subspace of a word kept by the passages is a carrier).

For an isometry `V : A′ → A` of the coordinates of a word and a map `X′` of the frame with the pairs beside `A′` and
`Y`, `isoWordConj V X′ = ((1 ⊗ V) ⊗ 1) X′ ((1 ⊗ V) ⊗ 1)ᴴ` is the map beside `A`:

* `isoWordConj_comm`, `isoWordConj_idem`: the commutations with the maps of the frame beside the identities and
  idempotence pass to `isoWordConj`;
* `pairsSummand_isoWordConj`, `pairsRaw_isoWordConj`: the summands and the raw merged maps of `isoWordConj V X′` are
  those of `X′` carried through `1 ⊗ (V ⊗ 1)`;
* `isoWordConj_passage_comm`: a passage of the frame through `A × Y` carrying the range of `V ⊗ 1` as a passage through
  `A′ × Y` does carries the commutation with the conjugated right actions;
* `cable_natural_compress_iso`: a cable natural for an isometric image `W S′ Wᴴ` is natural for `S′` after
  compressing by `W`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Plain

variable {T T' A A' Y Z B B' : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] [Fintype A]
  [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']

/-- A map of the frame beside the identities passes the isometry of the word. -/
theorem kron_one_one_mul_wordIso (M : Matrix T T' ℂ) (V : Matrix A A' ℂ) :
    ((M ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * (((1 : Matrix T' T' ℂ) ⊗ₖ V) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (((1 : Matrix T T ℂ) ⊗ₖ V) ⊗ₖ (1 : Matrix Y Y ℂ)) * ((M ⊗ₖ (1 : Matrix A' A' ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- **A map beside `A′` carried into `A` through an isometry `V`**: `((1 ⊗ V) ⊗ 1) X′ ((1 ⊗ V) ⊗ 1)ᴴ`. -/
def isoWordConj (V : Matrix A A' ℂ) (X' : Matrix ((T × A') × Y) ((T × A') × Y) ℂ) :
    Matrix ((T × A) × Y) ((T × A) × Y) ℂ :=
  (((1 : Matrix T T ℂ) ⊗ₖ V) ⊗ₖ (1 : Matrix Y Y ℂ)) * X' * (((1 : Matrix T T ℂ) ⊗ₖ V) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ

/-- The adjoint of `1 ⊗ V` on the middle factor commutes past `M ⊗ 1` on the first factor: `(1 ⊗
    V)ᴴ (M ⊗ 1) = (M ⊗ 1) (1 ⊗ V)ᴴ`, with the identities resized. -/
theorem kron_one_one_adjoint_wordIso (M : Matrix T T' ℂ) (V : Matrix A A' ℂ) :
    (((1 : Matrix T T ℂ) ⊗ₖ V) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * ((M ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((M ⊗ₖ (1 : Matrix A' A' ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * (((1 : Matrix T' T' ℂ) ⊗ₖ V) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
  simp only [conjTranspose_kronecker, conjTranspose_one]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- The compression of `isoWordConj V X′` by maps of the frame beside the identities. -/
theorem compress_isoWordConj (V : Matrix A A' ℂ) (X' : Matrix ((T × A') × Y) ((T × A') × Y) ℂ) (M : Matrix T T' ℂ) :
    ((M ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * isoWordConj V X' * ((M ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ)) =
      isoWordConj V (((M ⊗ₖ (1 : Matrix A' A' ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * X' * ((M ⊗ₖ (1 : Matrix A' A' ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ))) := by
  have h2 := kron_one_one_adjoint_wordIso (Y := Y) M V
  have h1' : ((M ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * (((1 : Matrix T T ℂ) ⊗ₖ V) ⊗ₖ
      (1 : Matrix Y Y ℂ)) = (((1 : Matrix T' T' ℂ) ⊗ₖ V) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((M ⊗ₖ (1 : Matrix A' A' ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
    have := congrArg conjTranspose (kron_one_one_adjoint_wordIso (Y := Y) M V)
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using this
  unfold isoWordConj
  calc _ = (((M ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * (((1 : Matrix T T ℂ) ⊗ₖ V) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        X' * ((((1 : Matrix T T ℂ) ⊗ₖ V) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
          ((M ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1', h2]; simp only [Matrix.mul_assoc]

/-- **Commutation with a map of the frame beside the identities passes to `isoWordConj`.** -/
theorem isoWordConj_comm (V : Matrix A A' ℂ) (X' : Matrix ((T × A') × Y) ((T × A') × Y) ℂ) (M : Matrix T T ℂ)
    (h : ((M ⊗ₖ (1 : Matrix A' A' ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * X' = X' * ((M ⊗ₖ (1 : Matrix A' A' ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ))) :
    ((M ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * isoWordConj V X' =
      isoWordConj V X' * ((M ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have h2 := kron_one_one_adjoint_wordIso (Y := Y) M V
  unfold isoWordConj
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kron_one_one_mul_wordIso, Matrix.mul_assoc _ _ X', h,
    Matrix.mul_assoc, Matrix.mul_assoc, ← h2]
  simp only [Matrix.mul_assoc]

/-- The isometry beside the frame, regrouped. -/
theorem wordIso_submatrix_assoc (V : Matrix A A' ℂ) :
    (((1 : Matrix T T ℂ) ⊗ₖ V) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc T A Y).symm
        (Equiv.prodAssoc T A' Y).symm = (1 : Matrix T T ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext ⟨t, a, y⟩ ⟨t', a', y'⟩
  simp [Matrix.kroneckerMap_apply, mul_assoc]

/-- `isoWordConj`, regrouped: the isometry `1 ⊗ (V ⊗ 1)` on the regrouped coordinates. -/
theorem isoWordConj_submatrix_assoc (V : Matrix A A' ℂ) (X' : Matrix ((T × A') × Y) ((T × A') × Y) ℂ) :
    (isoWordConj V X').submatrix (Equiv.prodAssoc T A Y).symm (Equiv.prodAssoc T A Y).symm =
      ((1 : Matrix T T ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix Y Y ℂ))) *
        X'.submatrix (Equiv.prodAssoc T A' Y).symm (Equiv.prodAssoc T A' Y).symm *
        ((1 : Matrix T T ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix Y Y ℂ)))ᴴ := by
  unfold isoWordConj
  rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc T A' Y).symm,
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc T A' Y).symm, wordIso_submatrix_assoc,
    ← wordIso_submatrix_assoc (Y := Y) V, conjTranspose_submatrix]

/-- **A passage carrying the range of the isometry carries the commutation with the conjugated right actions**: if
`Π (1 ⊗ (V ⊗ 1)) = ((V ⊗ 1) ⊗ 1) Π′` and `Πᴴ ((V ⊗ 1) ⊗ 1) = (1 ⊗ (V ⊗ 1)) Π′ᴴ`, a map `X′` commuting with
`Π′ᴴ (1 ⊗ R) Π′` gives `isoWordConj V X′` commuting with `Πᴴ (1 ⊗ R) Π`, read on the regrouped coordinates. -/
theorem isoWordConj_passage_comm (V : Matrix A A' ℂ) (X' : Matrix ((T × A') × Y) ((T × A') × Y) ℂ)
    (Pi : Matrix ((A × Y) × T) (T × (A × Y)) ℂ) (Pi' : Matrix ((A' × Y) × T) (T × (A' × Y)) ℂ)
    (hPi : Pi * ((1 : Matrix T T ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix Y Y ℂ))) = ((V ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ
      (1 : Matrix T T ℂ)) * Pi')
    (hPi' : Piᴴ * ((V ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ
      (V ⊗ₖ (1 : Matrix Y Y ℂ))) * Pi'ᴴ)
    (R : Matrix T T ℂ)
    (h : X'.submatrix (Equiv.prodAssoc T A' Y).symm (Equiv.prodAssoc T A' Y).symm *
        (Pi'ᴴ * ((1 : Matrix (A' × Y) (A' × Y) ℂ) ⊗ₖ R) * Pi') =
      (Pi'ᴴ * ((1 : Matrix (A' × Y) (A' × Y) ℂ) ⊗ₖ R) * Pi') *
        X'.submatrix (Equiv.prodAssoc T A' Y).symm (Equiv.prodAssoc T A' Y).symm) :
    (isoWordConj V X').submatrix (Equiv.prodAssoc T A Y).symm (Equiv.prodAssoc T A Y).symm *
        (Piᴴ * ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ R) * Pi) =
      (Piᴴ * ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ R) * Pi) *
        (isoWordConj V X').submatrix (Equiv.prodAssoc T A Y).symm (Equiv.prodAssoc T A Y).symm := by
  rw [isoWordConj_submatrix_assoc]
  set Vw := V ⊗ₖ (1 : Matrix Y Y ℂ)
  have hR : ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ R) * (Vw ⊗ₖ (1 : Matrix T T ℂ)) =
      (Vw ⊗ₖ (1 : Matrix T T ℂ)) * ((1 : Matrix (A' × Y) (A' × Y) ℂ) ⊗ₖ R) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have hRa : ((1 : Matrix (A' × Y) (A' × Y) ℂ) ⊗ₖ R) * (Vw ⊗ₖ (1 : Matrix T T ℂ))ᴴ =
      (Vw ⊗ₖ (1 : Matrix T T ℂ))ᴴ * ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ R) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  -- T (1 ⊗ Vw) = (1 ⊗ Vw) T′
  have k1 : (Piᴴ * ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ R) * Pi) * ((1 : Matrix T T ℂ) ⊗ₖ Vw) =
      ((1 : Matrix T T ℂ) ⊗ₖ Vw) * (Pi'ᴴ * ((1 : Matrix (A' × Y) (A' × Y) ℂ) ⊗ₖ R) * Pi') := by
    rw [Matrix.mul_assoc, hPi, ← Matrix.mul_assoc, Matrix.mul_assoc Piᴴ, hR, ← Matrix.mul_assoc, hPi']
    simp only [Matrix.mul_assoc]
  -- (1 ⊗ Vw)ᴴ T = T′ (1 ⊗ Vw)ᴴ
  have hPia : ((1 : Matrix T T ℂ) ⊗ₖ Vw)ᴴ * Piᴴ = Pi'ᴴ * (Vw ⊗ₖ (1 : Matrix T T ℂ))ᴴ := by
    have := congrArg conjTranspose hPi
    simpa only [conjTranspose_mul] using this
  have hPia' : (Vw ⊗ₖ (1 : Matrix T T ℂ))ᴴ * Pi = Pi' * ((1 : Matrix T T ℂ) ⊗ₖ Vw)ᴴ := by
    have := congrArg conjTranspose hPi'
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using this
  have k2 : ((1 : Matrix T T ℂ) ⊗ₖ Vw)ᴴ * (Piᴴ * ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ R) * Pi) =
      (Pi'ᴴ * ((1 : Matrix (A' × Y) (A' × Y) ℂ) ⊗ₖ R) * Pi') * ((1 : Matrix T T ℂ) ⊗ₖ Vw)ᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPia, Matrix.mul_assoc Pi'ᴴ, ← hRa, Matrix.mul_assoc,
      Matrix.mul_assoc, hPia']
    simp only [Matrix.mul_assoc]
  calc _ = ((1 : Matrix T T ℂ) ⊗ₖ Vw) * (X'.submatrix (Equiv.prodAssoc T A' Y).symm (Equiv.prodAssoc T A' Y).symm *
        (((1 : Matrix T T ℂ) ⊗ₖ Vw)ᴴ * (Piᴴ * ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ R) * Pi))) := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix T T ℂ) ⊗ₖ Vw) * ((X'.submatrix (Equiv.prodAssoc T A' Y).symm (Equiv.prodAssoc T A' Y).symm *
        (Pi'ᴴ * ((1 : Matrix (A' × Y) (A' × Y) ℂ) ⊗ₖ R) * Pi')) * ((1 : Matrix T T ℂ) ⊗ₖ Vw)ᴴ) := by
        rw [k2]; simp only [Matrix.mul_assoc]
    _ = (((1 : Matrix T T ℂ) ⊗ₖ Vw) * (Pi'ᴴ * ((1 : Matrix (A' × Y) (A' × Y) ℂ) ⊗ₖ R) * Pi')) *
        (X'.submatrix (Equiv.prodAssoc T A' Y).symm (Equiv.prodAssoc T A' Y).symm * ((1 : Matrix T T ℂ) ⊗ₖ Vw)ᴴ) := by
        rw [h]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← k1]; simp only [Matrix.mul_assoc]

/-- **A cable natural for a partial-isometric image is natural after compression**: if `Wᴴ W` fixes `S′` on both
sides and `Old` is natural for `W S′ Wᴴ`, then `(Wᴴ ⊗ 1) Old (1 ⊗ W)` is natural for `S′`. -/
theorem cable_natural_compress_partial (Wm : Matrix B B' ℂ) (S' : Matrix B' B' ℂ) (hl : Wmᴴ * Wm * S' = S')
    (hr : S' * (Wmᴴ * Wm) = S') (Old : Matrix (B × Z) (Z × B) ℂ)
    (h : Old * ((1 : Matrix Z Z ℂ) ⊗ₖ (Wm * S' * Wmᴴ)) = ((Wm * S' * Wmᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * Old) :
    ((Wmᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * Old * ((1 : Matrix Z Z ℂ) ⊗ₖ Wm)) * ((1 : Matrix Z Z ℂ) ⊗ₖ S') =
      (S' ⊗ₖ (1 : Matrix Z Z ℂ)) * ((Wmᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * Old * ((1 : Matrix Z Z ℂ) ⊗ₖ Wm)) := by
  have e1 : ((1 : Matrix Z Z ℂ) ⊗ₖ Wm) * ((1 : Matrix Z Z ℂ) ⊗ₖ S') =
      ((1 : Matrix Z Z ℂ) ⊗ₖ (Wm * S' * Wmᴴ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ Wm) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]
    congr 1
    simp only [Matrix.mul_assoc] at hr ⊢
    rw [hr]
  have e2 : (Wmᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * ((Wm * S' * Wmᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (S' ⊗ₖ (1 : Matrix Z Z ℂ)) * (Wmᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.mul_one]
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ Old, h, ← Matrix.mul_assoc, e2]
  simp only [Matrix.mul_assoc]

end Plain

variable (F : CodeFamily Bool) (O : OuterOpening F) (J : Type) [Fintype J] [DecidableEq J]
  (e : J ≃ Fin (Fintype.card J)) {A A' Y : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  [Fintype Y] [DecidableEq Y]

/-- **The summands of a map carried through an isometry of the word** are the summands of the map carried through
`1 ⊗ (V ⊗ 1)`. -/
theorem pairsSummand_isoWordConj (V : Matrix A A' ℂ)
    (X' : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × A') × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × A') × Y) ℂ) (c : J → PositionPair F O) :
    pairsSummand F O J e (isoWordConj V X') c =
      ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix Y Y ℂ))) * pairsSummand F O J e X' c *
        ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix Y Y ℂ)))ᴴ := by
  unfold pairsSummand pairsCompress
  have h1 := compress_isoWordConj (Y := Y) V X' (adjoinedIota F O J e)
  have h2 := compress_isoWordConj (Y := Y) V (((adjoinedIota F O J e ⊗ₖ (1 : Matrix A' A' ℂ)) ⊗ₖ
    (1 : Matrix Y Y ℂ))ᴴ * X' * ((adjoinedIota F O J e ⊗ₖ (1 : Matrix A' A' ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)))
    (mergeCoord F O J e c)
  have e1 : ((adjoinedIota F O J e ⊗ₖ (1 : Matrix A A ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((adjoinedIota F O J e ⊗ₖ (1 : Matrix A A ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
    rw [conjTranspose_kronecker _ (1 : Matrix Y Y ℂ), conjTranspose_one]
  have e2 : ((adjoinedIota F O J e ⊗ₖ (1 : Matrix A' A' ℂ))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((adjoinedIota F O J e ⊗ₖ (1 : Matrix A' A' ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
    rw [conjTranspose_kronecker _ (1 : Matrix Y Y ℂ), conjTranspose_one]
  rw [e1, h1, e2, h2, isoWordConj_submatrix_assoc]

end SymPlGH.Evaluation.Odd
