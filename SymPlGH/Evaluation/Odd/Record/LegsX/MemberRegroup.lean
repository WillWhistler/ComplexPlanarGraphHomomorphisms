module

public import SymPlGH.Evaluation.Odd.Record.LegsX.PaletteWords
public import SymPlGH.Evaluation.Odd.Record.Fusion

/-!
# Palette maps on grouped words of letters

Lemma 15.17 (a fused letter is a word of letters), Theorem 15.22.

Let every letter `k` of a second alphabet stand for a word `pw k` of letters of the odd datum. A word `U` of such
letters is placed on the typed word `groupWord pw U`: the typed words of the `pw k`, tensored from the left. The typed
word of the flat word `flatWords pw U` is regrouped into it by associators (`regroup`), whose reading is the
permutation of the split coordinates (`read_regroup`). So a palette map on the flat words, read on the grouped words,
is a palette map (`isPaletteMap_regroup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.LegsX

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P) (N : ℕ) [NeZero N]
  (hL : R.leftOrder ∣ N) (hR : R.rightOrder ∣ N) (emb : P.field.K →+* ℂ)

local notation "cw" => chargeWord R N hL hR
local notation "cwi" => chargeWordIndex R N hL hR
local notation "dq" => (fun _ : Fin (Record.Charged.dLetters N) => q)

variable {n : ℕ} (pw : Fin n → List (Fin (Record.Charged.dLetters N)))

/-- **The grouped typed word** of a word of grouped letters: the typed words of their words, tensored. -/
def groupWord : List (Fin n) → Word (Letter R)
  | [] => .empty
  | k :: U => .tensor (cw (pw k)) (groupWord U)

/-- **The regrouping of a flat typed word** into the grouped typed word, by associators. -/
def regroup : ∀ U : List (Fin n),
    Diagram (typedAlphabet R emb).Gen (cw (RecordDatum.flatWords pw U)) (groupWord R N hL hR pw U)
  | [] => .id .empty
  | k :: U => .comp (assocDiag R N hL hR emb (pw k) (RecordDatum.flatWords pw U))
      (.tensor (.id (cw (pw k))) (regroup U))

/-- The coordinates of the flat typed word, split as those of the grouped typed word. -/
def regroupEquiv : ∀ U : List (Fin n),
    Index (fun _ : Letter R => q) (cw (RecordDatum.flatWords pw U)) ≃
      Index (fun _ : Letter R => q) (groupWord R N hL hR pw U)
  | [] => Equiv.refl _
  | k :: U => (assocEquiv R N hL hR (pw k) (RecordDatum.flatWords pw U)).trans
      (Equiv.prodCongr (Equiv.refl _) (regroupEquiv U))

/-- **The regrouping is the permutation of the split coordinates.** -/
theorem read_regroup : ∀ U : List (Fin n),
    (typedAlphabet R emb).read' (regroup R N hL hR emb pw U) = ofEquiv (regroupEquiv R N hL hR pw U)
  | [] => by
    ext ⟨⟩ ⟨⟩
    rfl
  | k :: U => by
    rw [show (typedAlphabet R emb).read' (regroup R N hL hR emb pw (k :: U)) =
      ((1 : Matrix (Index (fun _ : Letter R => q) (cw (pw k))) (Index (fun _ : Letter R => q) (cw (pw k))) ℂ) ⊗ₖ
        (typedAlphabet R emb).read' (regroup R N hL hR emb pw U) :
          Matrix (Index (fun _ : Letter R => q) (cw (pw k)) × Index (fun _ : Letter R => q) (groupWord R N hL hR pw U))
            (Index (fun _ : Letter R => q) (cw (pw k)) ×
              Index (fun _ : Letter R => q) (cw (RecordDatum.flatWords pw U))) ℂ) *
        (typedAlphabet R emb).read' (assocDiag R N hL hR emb (pw k) (RecordDatum.flatWords pw U)) from rfl]
    rw [read_regroup U, read_assocDiag, mul_ofEquiv]
    ext ⟨y₁, y₂⟩ x
    simp only [Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply, ofEquiv_apply, Matrix.one_apply]
    change _ = if (y₁, y₂) = ((assocEquiv R N hL hR (pw k) (RecordDatum.flatWords pw U) x).1,
      regroupEquiv R N hL hR pw U (assocEquiv R N hL hR (pw k) (RecordDatum.flatWords pw U) x).2) then (1 : ℂ) else 0
    by_cases h1 : y₁ = (assocEquiv R N hL hR (pw k) (RecordDatum.flatWords pw U) x).1
    · by_cases h2 : y₂ = regroupEquiv R N hL hR pw U (assocEquiv R N hL hR (pw k) (RecordDatum.flatWords pw U) x).2
      · simp [h1, h2]
      · simp [h2]
    · simp [h1]

variable {R N hL hR emb pw}

/-- **A palette map on flat words is a palette map on the grouped words.** -/
theorem isPaletteMap_regroup {U V : List (Fin n)}
    {M : Matrix (Record.WordIdx dq (RecordDatum.flatWords pw V)) (Record.WordIdx dq (RecordDatum.flatWords pw U)) ℂ}
    (h : PM R N hL hR emb _ _ M) :
    IsPaletteMap emb (X := groupWord R N hL hR pw U) (Y := groupWord R N hL hR pw V)
      ((M.submatrix (cwi (RecordDatum.flatWords pw V)) (cwi (RecordDatum.flatWords pw U))).submatrix
        (regroupEquiv R N hL hR pw V).symm (regroupEquiv R N hL hR pw U).symm) := by
  have hT := ((isPaletteMap_read' emb (regroup R N hL hR emb pw U)).adjoint.comp h).comp
    (isPaletteMap_read' emb (regroup R N hL hR emb pw V))
  rw [read_regroup, read_regroup, ofEquiv_adj, ofEquiv_mul, mul_ofEquiv] at hT
  exact hT

end SymPlGH.Evaluation.Odd.Record.LegsX
