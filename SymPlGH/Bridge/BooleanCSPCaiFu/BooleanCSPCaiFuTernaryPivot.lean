module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryPencilFactor

/-!
# Moving a nonzero ternary pencil pivot to the corner

The rank-one pencil factorization uses a nonzero top-left
entry in the first binary slice. A Boolean row or column reversal
moves any nonzero entry of that slice to the corner while preserving
all three determinant coefficient equations. The resulting tensor
factor is transported back to the physical port order.
-/

@[expose] public section

namespace SymPlGH.Bridge

variable {K : Type} [Field K]

private def flip (bit : Fin 2) : Fin 2 :=
  if bit = 0 then 1 else 0

private theorem flip_flip (bit : Fin 2) : flip (flip bit) = bit := by
  fin_cases bit <;> rfl

private theorem flip_zero : flip (0 : Fin 2) = 1 := rfl

/-- The first slice of a rank-one pencil may be pivoted at any of
its four entries. The tensor factor remains on the second or third
physical port after moving the pivot back. -/
theorem caiFuRankOnePencil_tensorFactor_of_nonzero_firstSlice
    (a b c d e f g h : K)
    (hfirst : a * d - b * c = 0)
    (hmixed : a * h + e * d - b * g - f * c = 0)
    (hsecond : e * h - f * g = 0)
    (hnonzero : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    (∃ (unary : Fin 2 → K)
        (binary : Fin 2 → Fin 2 → K),
      ∀ state row column : Fin 2,
        caiFuMatrixPencilValue a b c d e f g h state row column =
          binary state row * unary column) ∨
    (∃ (unary : Fin 2 → K)
        (binary : Fin 2 → Fin 2 → K),
      ∀ state row column : Fin 2,
        caiFuMatrixPencilValue a b c d e f g h state row column =
          unary row * binary state column) := by
  rcases hnonzero with ha | hb | hc | hd
  · exact caiFuRankOnePencil_tensorFactor_of_corner
      a b c d e f g h ha hfirst hmixed hsecond
  · have hfirst' : b * c - a * d = 0 := by
      linear_combination -hfirst
    have hmixed' : b * g + f * c - a * h - e * d = 0 := by
      linear_combination -hmixed
    have hsecond' : f * g - e * h = 0 := by
      linear_combination -hsecond
    have hperm (state row column : Fin 2) :
        caiFuMatrixPencilValue b a d c f e h g state row column =
          caiFuMatrixPencilValue a b c d e f g h state row (flip column) := by
      fin_cases state <;> fin_cases row <;> fin_cases column <;>
        rfl
    rcases caiFuRankOnePencil_tensorFactor_of_corner
        b a d c f e h g hb hfirst' hmixed' hsecond' with
      ⟨unary, binary, hfactor⟩ | ⟨unary, binary, hfactor⟩
    · left
      refine ⟨(fun column => unary (flip column)), binary, ?_⟩
      intro state row column
      calc
        _ = caiFuMatrixPencilValue
              b a d c f e h g state row (flip column) := by
              rw [hperm, flip_flip]
        _ = binary state row * unary (flip column) :=
              hfactor state row (flip column)
    · right
      refine ⟨unary, (fun state column => binary state (flip column)), ?_⟩
      intro state row column
      calc
        _ = caiFuMatrixPencilValue
              b a d c f e h g state row (flip column) := by
              rw [hperm, flip_flip]
        _ = unary row * binary state (flip column) :=
              hfactor state row (flip column)
  · have hfirst' : c * b - d * a = 0 := by
      linear_combination -hfirst
    have hmixed' : c * f + g * b - d * e - h * a = 0 := by
      linear_combination -hmixed
    have hsecond' : g * f - h * e = 0 := by
      linear_combination -hsecond
    have hperm (state row column : Fin 2) :
        caiFuMatrixPencilValue c d a b g h e f state row column =
          caiFuMatrixPencilValue a b c d e f g h state (flip row) column := by
      fin_cases state <;> fin_cases row <;> fin_cases column <;>
        rfl
    rcases caiFuRankOnePencil_tensorFactor_of_corner
        c d a b g h e f hc hfirst' hmixed' hsecond' with
      ⟨unary, binary, hfactor⟩ | ⟨unary, binary, hfactor⟩
    · left
      refine ⟨unary, (fun state row => binary state (flip row)), ?_⟩
      intro state row column
      calc
        _ = caiFuMatrixPencilValue
              c d a b g h e f state (flip row) column := by
              rw [hperm, flip_flip]
        _ = binary state (flip row) * unary column :=
              hfactor state (flip row) column
    · right
      refine ⟨(fun row => unary (flip row)), binary, ?_⟩
      intro state row column
      calc
        _ = caiFuMatrixPencilValue
              c d a b g h e f state (flip row) column := by
              rw [hperm, flip_flip]
        _ = unary (flip row) * binary state column :=
              hfactor state (flip row) column
  · have hfirst' : d * a - c * b = 0 := by
      linear_combination hfirst
    have hmixed' : d * e + h * a - c * f - g * b = 0 := by
      linear_combination hmixed
    have hsecond' : h * e - g * f = 0 := by
      linear_combination hsecond
    have hperm (state row column : Fin 2) :
        caiFuMatrixPencilValue d c b a h g f e state row column =
          caiFuMatrixPencilValue a b c d e f g h state (flip row) (flip column) := by
      fin_cases state <;> fin_cases row <;> fin_cases column <;>
        rfl
    rcases caiFuRankOnePencil_tensorFactor_of_corner
        d c b a h g f e hd hfirst' hmixed' hsecond' with
      ⟨unary, binary, hfactor⟩ | ⟨unary, binary, hfactor⟩
    · left
      refine ⟨(fun column => unary (flip column)),
        (fun state row => binary state (flip row)), ?_⟩
      intro state row column
      calc
        _ = caiFuMatrixPencilValue
              d c b a h g f e state (flip row) (flip column) := by
              rw [hperm, flip_flip, flip_flip]
        _ = binary state (flip row) * unary (flip column) :=
              hfactor state (flip row) (flip column)
    · right
      refine ⟨(fun row => unary (flip row)),
        (fun state column => binary state (flip column)), ?_⟩
      intro state row column
      calc
        _ = caiFuMatrixPencilValue
              d c b a h g f e state (flip row) (flip column) := by
              rw [hperm, flip_flip, flip_flip]
        _ = unary (flip row) * binary state (flip column) :=
              hfactor state (flip row) (flip column)

/-- A nonzero entry anywhere in the first physical binary slice
is enough for the rank-one pencil tensor factorization. -/
theorem caiFuTernaryFirstDet_tensorFactor_of_nonzero_firstSlice
    (table : (Fin 3 → Fin 2) → K)
    (hnonzero : ∃ row column : Fin 2,
      table (Fin.cons 0 ![row, column]) ≠ 0)
    (hcoeff0 : caiFuTernaryFirstDetCoeff0 table = 0)
    (hcoeff1 : caiFuTernaryFirstDetCoeff1 table = 0)
    (hcoeff2 : caiFuTernaryFirstDetCoeff2 table = 0) :
    (∃ (unary : Fin 2 → K)
        (binary : Fin 2 → Fin 2 → K),
      ∀ bits : Fin 3 → Fin 2,
        table bits =
          binary (bits 0) (bits 1) * unary (bits 2)) ∨
    (∃ (unary : Fin 2 → K)
        (binary : Fin 2 → Fin 2 → K),
      ∀ bits : Fin 3 → Fin 2,
        table bits =
          unary (bits 1) * binary (bits 0) (bits 2)) := by
  let a := table (Fin.cons 0 ![0, 0])
  let b := table (Fin.cons 0 ![0, 1])
  let c := table (Fin.cons 0 ![1, 0])
  let d := table (Fin.cons 0 ![1, 1])
  let e := table (Fin.cons 1 ![0, 0])
  let f := table (Fin.cons 1 ![0, 1])
  let g := table (Fin.cons 1 ![1, 0])
  let h := table (Fin.cons 1 ![1, 1])
  have hfirst : a * d - b * c = 0 := hcoeff0
  have hmixed : a * h + e * d - b * g - f * c = 0 := hcoeff1
  have hsecond : e * h - f * g = 0 := hcoeff2
  have hnonzero' : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 := by
    obtain ⟨row, column, hvalue⟩ := hnonzero
    fin_cases row <;> fin_cases column
    · exact Or.inl hvalue
    · exact Or.inr (Or.inl hvalue)
    · exact Or.inr (Or.inr (Or.inl hvalue))
    · exact Or.inr (Or.inr (Or.inr hvalue))
  have hvalue (state row column : Fin 2) :
      table (Fin.cons state ![row, column]) =
        caiFuMatrixPencilValue
          a b c d e f g h state row column := by
    fin_cases state <;> fin_cases row <;>
      fin_cases column <;>
      simp [a, b, c, d, e, f, g, h,
        caiFuMatrixPencilValue]
  have hbits (bits : Fin 3 → Fin 2) :
      bits = Fin.cons (bits 0) ![bits 1, bits 2] := by
    funext port
    fin_cases port <;> rfl
  rcases caiFuRankOnePencil_tensorFactor_of_nonzero_firstSlice
      a b c d e f g h hfirst hmixed hsecond hnonzero' with
    ⟨unary, binary, hfactor⟩ |
      ⟨unary, binary, hfactor⟩
  · left
    refine ⟨unary, binary, ?_⟩
    intro bits
    rw [hbits bits, hvalue]
    simpa using hfactor (bits 0) (bits 1) (bits 2)
  · right
    refine ⟨unary, binary, ?_⟩
    intro bits
    rw [hbits bits, hvalue]
    simpa using hfactor (bits 0) (bits 1) (bits 2)

end SymPlGH.Bridge
