module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryMatrixPencil

/-!
# Tensor factor from the ternary rank-one pencil

The row-or-column split after Cai–Fu (7.44) is upgraded to an
explicit unary-times-binary factorization of the whole three-port
table. The finite-cube indexing below records the physical first,
second and third ports and does not silently permute them.
-/

@[expose] public section

namespace SymPlGH.Bridge

variable {K : Type} [Field K]

/-- Eight entries of a Boolean ternary table, grouped as two
first-port binary slices. -/
def caiFuMatrixPencilValue
    (a b c d e f g h : K)
    (state row column : Fin 2) : K :=
  if state = 0 then
    if row = 0 then
      if column = 0 then a else b
    else if column = 0 then c else d
  else if row = 0 then
    if column = 0 then e else f
  else if column = 0 then g else h

/-- The common-factor disjunction is an exact cross-multiplied
tensor equation on all eight Boolean assignments. -/
theorem caiFuRankOnePencil_crossFactor_of_corner
    (a b c d e f g h : K)
    (ha : a ≠ 0)
    (hfirst : a * d - b * c = 0)
    (hmixed : a * h + e * d - b * g - f * c = 0)
    (hsecond : e * h - f * g = 0) :
    (∀ state row column : Fin 2,
      a * caiFuMatrixPencilValue
          a b c d e f g h state row column =
        caiFuMatrixPencilValue
          a b c d e f g h state row 0 *
        caiFuMatrixPencilValue
          a b c d e f g h 0 0 column) ∨
    (∀ state row column : Fin 2,
      a * caiFuMatrixPencilValue
          a b c d e f g h state row column =
        caiFuMatrixPencilValue
          a b c d e f g h 0 row 0 *
        caiFuMatrixPencilValue
          a b c d e f g h state 0 column) := by
  have hA : a * d = b * c := sub_eq_zero.mp hfirst
  rcases caiFuRankOnePencil_commonFactor_of_corner
      a b c d e f g h ha hfirst hmixed hsecond with
    ⟨hF, hH⟩ | ⟨hG, hH⟩
  · left
    intro state row column
    fin_cases state <;> fin_cases row <;>
      fin_cases column <;>
      simp [caiFuMatrixPencilValue] <;>
      first
      | (solve | ring)
      | (rw [hA]; ring)
      | (rw [hF]; ring)
      | (rw [hH]; ring)
  · right
    intro state row column
    fin_cases state <;> fin_cases row <;>
      fin_cases column <;>
      simp [caiFuMatrixPencilValue] <;>
      first
      | (solve | ring)
      | exact hG
      | exact hH
      | (rw [hA]; ring)

/-- The common projective row or column gives an explicit
unary-times-binary tensor factorization of all eight entries. -/
theorem caiFuRankOnePencil_tensorFactor_of_corner
    (a b c d e f g h : K)
    (ha : a ≠ 0)
    (hfirst : a * d - b * c = 0)
    (hmixed : a * h + e * d - b * g - f * c = 0)
    (hsecond : e * h - f * g = 0) :
    (∃ (unary : Fin 2 → K)
        (binary : Fin 2 → Fin 2 → K),
      ∀ state row column : Fin 2,
        caiFuMatrixPencilValue
            a b c d e f g h state row column =
          binary state row * unary column) ∨
    (∃ (unary : Fin 2 → K)
        (binary : Fin 2 → Fin 2 → K),
      ∀ state row column : Fin 2,
        caiFuMatrixPencilValue
            a b c d e f g h state row column =
          unary row * binary state column) := by
  have hinv : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
  rcases caiFuRankOnePencil_crossFactor_of_corner
      a b c d e f g h ha hfirst hmixed hsecond with
    hrow | hcolumn
  · left
    refine ⟨(fun column => a⁻¹ *
        caiFuMatrixPencilValue
          a b c d e f g h 0 0 column),
      (fun state row => caiFuMatrixPencilValue
        a b c d e f g h state row 0), ?_⟩
    intro state row column
    calc
      _ = a⁻¹ *
          (a * caiFuMatrixPencilValue
            a b c d e f g h state row column) := by
              rw [← mul_assoc, hinv, one_mul]
      _ = a⁻¹ *
          (caiFuMatrixPencilValue
              a b c d e f g h state row 0 *
            caiFuMatrixPencilValue
              a b c d e f g h 0 0 column) := by
              rw [hrow]
      _ = _ := by ring
  · right
    refine ⟨(fun row => a⁻¹ *
        caiFuMatrixPencilValue
          a b c d e f g h 0 row 0),
      (fun state column => caiFuMatrixPencilValue
        a b c d e f g h state 0 column), ?_⟩
    intro state row column
    calc
      _ = a⁻¹ *
          (a * caiFuMatrixPencilValue
            a b c d e f g h state row column) := by
              rw [← mul_assoc, hinv, one_mul]
      _ = a⁻¹ *
          (caiFuMatrixPencilValue
              a b c d e f g h 0 row 0 *
            caiFuMatrixPencilValue
              a b c d e f g h state 0 column) := by
              rw [hcolumn]
      _ = _ := by ring

end SymPlGH.Bridge
