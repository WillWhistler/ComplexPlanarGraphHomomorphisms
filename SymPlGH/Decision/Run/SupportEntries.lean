module

public import SymPlGH.Decision.Run.SupportGraph

/-!
# The entries and the zero pattern at the code of a presentation

See Lemma 45.3. At the code of a
presentation `P` the selected embedding is a ring homomorphism `σ`
(`selectEmbedding_spec`); `selected P` re-embeds `P` along it. The entry
fractions take the values of the table of `selected P` (`val_entryNum`), and
the computed zero pattern is its zero pattern (`zget_zeroPattern`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision

variable {q : ℕ} (P : Presentation q)

/-- The entry code of the matrix code at `(i, j)` is the value code of the entry. -/
theorem entryCode_matrixCode {i j : ℕ} (hi : i < q) (hj : j < q) :
    ((matrixCode P).2.2.getD i []).getD j [] =
      valueCode P.field (P.interaction.table ⟨i, hi⟩ ⟨j, hj⟩) := by
  simp [matrixCode, List.getD_eq_getElem?_getD, hi, hj]

/-- The matrix code has `q` rows. -/
theorem order_matrixCode : (matrixCode P).2.2.length = q := by simp [matrixCode]

/-- The reals described by the selected embedding. -/
noncomputable def selReals : List ℝ := Classical.choose (selectEmbedding_spec P).2

/-- The selected reals are described by the selected embedding of the matrix code. -/
theorem selReals_describes : List.Forall₂ Describes (selectEmbedding (matrixCode P)) (selReals P) :=
  (Classical.choose_spec (selectEmbedding_spec P).2).1

/-- The selected embedding. -/
noncomputable def selHom : P.field.K →+* ℂ :=
  Classical.choose (Classical.choose_spec (selectEmbedding_spec P).2).2

/-- The selected embedding sends each basis element to its complex unknown. -/
theorem selHom_basis (k : Fin P.field.dimension) :
    selHom P (basis P.field k) = CP.unknown (envOf (selReals P)) k :=
  Classical.choose_spec (Classical.choose_spec (selectEmbedding_spec P).2).2 k

/-- The presentation re-embedded along the selected embedding. -/
noncomputable def selected : Presentation q := P.reembed (selHom P)

/-- The selected presentation has the selected homomorphism as complex embedding. -/
theorem selected_embedding (x : P.field.K) :
    (selected P).field.complexEmbedding x = selHom P x :=
  complexEmbedding_presentation_reembed P (selHom P) x

/-- The entry fractions take the values of the table. -/
theorem val_entryNum {i j : ℕ} (hi : i < q) (hj : j < q) :
    NumC.Good (envOf (selReals P)) (entryNum (matrixCode P) i j) ∧
      NumC.val (envOf (selReals P)) (entryNum (matrixCode P) i j) =
        selHom P (P.interaction.table ⟨i, hi⟩ ⟨j, hj⟩) := by
  have hL : ((clearDen (valueCode P.field (P.interaction.table ⟨i, hi⟩ ⟨j, hj⟩))).1 : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (clearDen_pos (valueCode_den_pos _ _)).ne'
  simp only [entryNum, entryCode_matrixCode P hi hj, NumC.Good, NumC.val, CP.eval_int]
  refine ⟨by exact_mod_cast hL, ?_⟩
  rw [eval_lin_valueCode, ringHom_eq_sum]
  push_cast
  rw [mul_div_cancel_left₀ _ hL]
  exact Finset.sum_congr rfl fun k _ => by rw [selHom_basis]

/-- The exact zero test is the zero test of the table. -/
theorem isZero_iff {i j : ℕ} (hi : i < q) (hj : j < q) :
    isZero (selectEmbedding (matrixCode P)) (matrixCode P) i j = true ↔
      P.interaction.table ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
  obtain ⟨good, val⟩ := val_entryNum P hi hj
  rw [isZero, ← code_conjF, decide_described (selReals_describes P), holds_conjF,
    holds_zeroAtoms_val _ good, val, map_eq_zero]

/-- The zero pattern has one row per colour. -/
theorem length_zeroPattern : (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)).length = q := by
  simp [zeroPattern, order_matrixCode]

/-- The computed zero pattern is the zero pattern of the table. -/
theorem zget_zeroPattern (a b : Fin q) :
    zget (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) a b = true ↔
      (selected P).interaction.table a b = 0 := by
  have h := isZero_iff P a.isLt b.isLt
  simp only [zget, zeroPattern, order_matrixCode, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range a.isLt, List.getElem?_range b.isLt, Option.map_some,
    Option.getD_some]
  exact h

end SymPlGH.Decision.Run
