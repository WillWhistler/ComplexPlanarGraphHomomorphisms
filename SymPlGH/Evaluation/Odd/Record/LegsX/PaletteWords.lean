module

public import SymPlGH.Evaluation.Odd.Typed.ChargedPalette

/-!
# Palette maps between words of charged letters

Theorem 15.22 and Lemma 15.17 (the expansion maps are composites of palette maps), Lemma 15.7.

A complex matrix between the coordinates of two words of letters of the odd datum is a palette map on these words
(`PM u v M`) when, read on the typed words of the letters (`chargeWord`), it is a palette map. A palette map from one
letter stays one when the letter is replaced by a letter with the same typed letter, the same shore and charge
(`PM.congr_in`). Palette maps on words of letters compose (`PM.comp`), have adjoints (`PM.adjoint`), and the tensor
product of two of them on the concatenated words is one (`PM.append`): the concatenation is the tensor product of the
typed words up to the associators of the typed diagrams (`assocDiag`, `read_assocDiag`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.LegsX

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P) (N : ℕ) [NeZero N]
  (hL : R.leftOrder ∣ N) (hR : R.rightOrder ∣ N) (emb : P.field.K →+* ℂ)

local notation "Ld" => Fin (Record.Charged.dLetters N)
local notation "cw" => chargeWord R N hL hR
local notation "cwi" => chargeWordIndex R N hL hR
local notation "dq" => (fun _ : Ld => q)

/-- **A palette map on words of letters**: the matrix read on the typed words of the letters is a palette map. -/
def PM (u v : List (Ld)) (M : Matrix (Record.WordIdx dq v) (Record.WordIdx dq u) ℂ) : Prop :=
  IsPaletteMap emb (X := cw u) (Y := cw v) (M.submatrix (cwi v) (cwi u))

variable {R N hL hR emb}

theorem PM.comp {u v w : List (Ld)} {M : Matrix (Record.WordIdx dq v) (Record.WordIdx dq u) ℂ}
    {M' : Matrix (Record.WordIdx dq w) (Record.WordIdx dq v) ℂ} (h : PM R N hL hR emb u v M)
    (h' : PM R N hL hR emb v w M') : PM R N hL hR emb u w (M' * M) := by
  unfold PM at *
  rw [← Matrix.submatrix_mul_equiv _ _ _ (cwi v)]
  exact h.comp h'

theorem PM.adjoint {u v : List (Ld)} {M : Matrix (Record.WordIdx dq v) (Record.WordIdx dq u) ℂ}
    (h : PM R N hL hR emb u v M) : PM R N hL hR emb v u Mᴴ := by
  unfold PM at *
  rw [← Matrix.conjTranspose_submatrix]
  exact h.adjoint

theorem PM.smul {u v : List (Ld)} {M : Matrix (Record.WordIdx dq v) (Record.WordIdx dq u) ℂ}
    (h : PM R N hL hR emb u v M) {c : ℂ} (hc : c ≠ 0) : PM R N hL hR emb u v (c • M) := by
  unfold PM at *
  rw [Matrix.submatrix_smul]
  exact h.smul hc

theorem PM.of_eq {u v : List (Ld)} {M M' : Matrix (Record.WordIdx dq v) (Record.WordIdx dq u) ℂ}
    (h : PM R N hL hR emb u v M) (e : M = M') : PM R N hL hR emb u v M' := e ▸ h

/-- **A palette map on words stays one when its input letter is replaced by a letter with the same typed letter**
(the same shore and the same charge). -/
theorem PM.congr_in {x x' : Ld} {v : List (Ld)} (h : chargeLetter R N hL hR x = chargeLetter R N hL hR x')
    {M : Matrix (Record.WordIdx dq v) (Record.WordIdx dq [x']) ℂ} (hM : PM R N hL hR emb [x] v M) :
    PM R N hL hR emb [x'] v M := by
  unfold PM at *
  simp only [chargeWord, chargeWordIndex] at *
  rw [← h]
  exact hM

variable (R N hL hR emb)

/-- **The associator of a concatenation**: the typed word of `u ++ v` to the tensor product of those of `u` and
`v`. -/
def assocDiag : ∀ u v : List (Ld),
    Diagram (typedAlphabet R emb).Gen (cw (u ++ v)) (.tensor (cw u) (cw v))
  | [], v => .adjoint (.unitL (cw v))
  | a :: u, v => .comp (.tensor (.id (.letter (chargeLetter R N hL hR a))) (assocDiag u v))
      (.adjoint (.assoc (.letter (chargeLetter R N hL hR a)) (cw u) (cw v)))

/-- The coordinates of the typed word of a concatenation, split as the two typed words. -/
def assocEquiv (u v : List (Ld)) :
    Index (fun _ : Letter R => q) (cw (u ++ v)) ≃
      Index (fun _ : Letter R => q) (cw u) × Index (fun _ : Letter R => q) (cw v) :=
  (cwi (u ++ v)).trans ((Record.appendEquiv dq u v).trans (Equiv.prodCongr (cwi u).symm (cwi v).symm))

/-- **The associator is the permutation of the split of the coordinates.** -/
theorem read_assocDiag : ∀ u v : List (Ld),
    (typedAlphabet R emb).read' (assocDiag R N hL hR emb u v) = ofEquiv (assocEquiv R N hL hR u v)
  | [], v => by
    ext ⟨⟨⟩, y⟩ x
    change (ofEquiv (Equiv.uniqueProd _ Unit))ᴴ ((), y) x = _
    rw [ofEquiv_adj, ofEquiv_apply, ofEquiv_apply]
    have e : assocEquiv R N hL hR [] v x = ((), x) := by
      simp only [assocEquiv, Record.appendEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map]
      exact Prod.ext rfl (Equiv.symm_apply_apply _ _)
    rw [e]
    rfl
  | a :: u, v => by
    ext ⟨⟨i, y₁⟩, y₂⟩ ⟨j, x⟩
    rw [show (typedAlphabet R emb).read' (assocDiag R N hL hR emb (a :: u) v) =
      (ofEquiv (Equiv.prodAssoc (Fin q) (Index (fun _ : Letter R => q) (cw u))
        (Index (fun _ : Letter R => q) (cw v))))ᴴ *
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (typedAlphabet R emb).read' (assocDiag R N hL hR emb u v)) from rfl]
    rw [read_assocDiag u v, ofEquiv_adj, ofEquiv_mul]
    show (1 : Matrix (Fin q) (Fin q) ℂ) i j * ofEquiv (assocEquiv R N hL hR u v) (y₁, y₂) x =
      ofEquiv (assocEquiv R N hL hR (a :: u) v) ((i, y₁), y₂) (j, x)
    show (1 : Matrix (Fin q) (Fin q) ℂ) i j * (if (y₁, y₂) = assocEquiv R N hL hR u v x then 1 else 0) =
      (if ((i, y₁), y₂) = ((j, (assocEquiv R N hL hR u v x).1), (assocEquiv R N hL hR u v x).2) then (1 : ℂ) else 0)
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, one_mul]
      congr 1
      apply propext
      constructor
      · intro h; rw [← h]
      · intro h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.2 h.2
    · rw [Matrix.one_apply_ne hij, zero_mul]
      refine (ite_eq_right_iff.mpr fun h => ?_).symm
      simp only [Prod.mk.injEq] at h; exact absurd h.1.1 hij

variable {R N hL hR emb}

/-- **The tensor product of two palette maps on the concatenated words** is a palette map. -/
theorem PM.append {u v u' v' : List (Ld)} {M : Matrix (Record.WordIdx dq v) (Record.WordIdx dq u) ℂ}
    {M' : Matrix (Record.WordIdx dq v') (Record.WordIdx dq u') ℂ} (h : PM R N hL hR emb u v M)
    (h' : PM R N hL hR emb u' v' M') :
    PM R N hL hR emb (u ++ u') (v ++ v')
      ((M ⊗ₖ M').submatrix (Record.appendEquiv dq v v') (Record.appendEquiv dq u u')) := by
  have hT := ((isPaletteMap_read' emb (assocDiag R N hL hR emb u u')).comp (h.tensor h')).comp
    (isPaletteMap_read' emb (assocDiag R N hL hR emb v v')).adjoint
  rw [read_assocDiag, read_assocDiag, ofEquiv_adj, ofEquiv_mul, mul_ofEquiv] at hT
  unfold PM
  convert hT using 1
  ext y x
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.symm_symm, id, assocEquiv,
    Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.apply_symm_apply]

end SymPlGH.Evaluation.Odd.Record.LegsX
