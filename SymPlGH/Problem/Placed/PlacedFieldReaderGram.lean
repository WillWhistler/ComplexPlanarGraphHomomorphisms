module

public import SymPlGH.Problem.Placed.PlacedFieldReader
public import SymPlGH.Problem.Marked.MarkedRectangularConjugation
public import SymPlGH.Problem.Marked.MarkedTypedCutRead
public import SymPlGH.Problem.Field.FieldReaderFiniteRays

/-!
# Actual charged Gram of the field reader

Conjugate the reader in place, then sew it to its genuine mate on
the two neutral left ports. The remaining binary has the opposite
currents of the control line.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope
open scoped Matrix Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- Number the two left colours in their physical output positions. -/
def outputEmbedding (l r : ℕ) : Fin l × Fin l ↪ (Fin 2 → Fin l ⊕ Fin r) where
  toFun p := outputPins p.1 p.2
  inj' := by
    intro p q same
    exact Prod.ext (Sum.inl.inj (congrFun same 1)) (Sum.inl.inj (congrFun same 0))

/-- The output embedding covers every typed output pin word. -/
theorem outputEmbedding_complete (pins : Fin 2 → Fin l ⊕ Fin r)
    (typed : ∀ j, shoreSide (pins j) = leftOutputs j) :
    pins ∈ Set.range (outputEmbedding l r) := by
  cases a : pins 0 with
  | inr y =>
    have wrong := typed 0
    simp [a,shoreSide] at wrong
  | inl z =>
    cases b : pins 1 with
    | inr y =>
      have wrong := typed 1
      simp [b,shoreSide] at wrong
    | inl x =>
      refine ⟨(x,z), funext fun i => ?_⟩
      fin_cases i
      · exact a.symm
      · exact b.symm

/-- Number the one right input or output by its physical colour. -/
def controlEmbedding (l r : ℕ) : Fin r ↪ (Fin 1 → Fin l ⊕ Fin r) where
  toFun := controlPins
  inj' := by intro y z h; exact Sum.inr.inj (congrFun h 0)

/-- The control embedding covers every typed control pin word. -/
theorem controlEmbedding_complete (pins : Fin 1 → Fin l ⊕ Fin r)
    (typed : ∀ j, shoreSide (pins j) = rightControl j) :
    pins ∈ Set.range (controlEmbedding l r) := by
  cases a : pins 0 with
  | inl x =>
    have wrong := typed 0
    simp [a,shoreSide] at wrong
  | inr y =>
    refine ⟨y,funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    exact a.symm

section RightLineGram

variable {n : ℕ} {word : Fin n → Bool} {p : Fin 1 → R.PortCurrent} {u : Fin n → R.PortCurrent}
  (F : MarkedRectangularOperator R rightControl word p u)
  (mirror : MarkedMirrorPlacement R)

/-- Use the conjugated reader, so that its Gram reads the class
phase rather than its conjugate on the row endpoint. -/
def placedRightLineGram : MarkedRectangularOperator R rightControl rightControl (-p) (-p) :=
  (F.conjugate mirror).series ((F.conjugate mirror).adjoint mirror)

/-- If a placed operator reads as a scalar times `V` through a complete middle chart, the control
    block of its right line Gram operator is the squared modulus of the scalar times the field
    reader Gram matrix of `V`. -/
theorem placedRightLineGram_table
    (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ x, embed (conj x) = star (embed x))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (mirror.rightLabel m) y = conj (P.rightFields.get m y))
    {I : Type*} [Fintype I] (middle : I ↪ (Fin n → Fin l ⊕ Fin r))
    (complete : ∀ pins, (∀ j, shoreSide (pins j) = word j) → pins ∈ Set.range middle)
    (V : Fin r → I → P.field.K) (scalar : P.field.K)
    (read : ∀ y i, F.table (middle i) (controlEmbedding l r y) = scalar * V y i) :
    (placedRightLineGram F mirror).table.submatrix (controlEmbedding l r) (controlEmbedding l r) =
      (scalar * conj scalar) • fieldReaderGramMatrix conj V := by
  have involutive (x : P.field.K) : conj (conj x) = x := by
    apply embed.injective
    rw [compatible,compatible,star_star]
  unfold placedRightLineGram
  rw [MarkedRectangularOperator.table_series_submatrix _ _ _ _ _ complete,
    MarkedRectangularOperator.table_adjoint _ mirror conj edge left right,
    MarkedRectangularOperator.table_conjugate F mirror conj edge left right]
  ext y z
  simp only [Matrix.mul_apply,Matrix.submatrix_apply,Matrix.transpose_apply,Matrix.map_apply,
    involutive, Matrix.smul_apply, smul_eq_mul, fieldReaderGramMatrix, Matrix.of_apply,
    fieldReaderGram, read, map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

end RightLineGram

variable {p : Fin 1 → R.PortCurrent} {u : Fin 2 → R.PortCurrent}
  (F : MarkedRectangularOperator R rightControl leftOutputs p u)
  (mirror : MarkedMirrorPlacement R)

/-- Use the conjugated reader, so that its Gram reads the class
phase rather than its conjugate on the row endpoint. -/
def placedReaderGram : MarkedRectangularOperator R rightControl rightControl (-p) (-p) :=
  placedRightLineGram F mirror

/-- If the field operator reads the vectors `V` with scalar `s`, then the placed reader Gram
    restricted to the control pins is `s · conj(s)` times the field reader Gram matrix of `V`. -/
theorem placedReaderGram_table
    (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ x, embed (conj x) = star (embed x))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (mirror.rightLabel m) y = conj (P.rightFields.get m y))
    (V : Fin r → Fin l × Fin l → P.field.K) (scalar : P.field.K)
    (read : ∀ y p, F.table (outputEmbedding l r p) (controlEmbedding l r y) = scalar * V y p) :
    (placedReaderGram F mirror).table.submatrix (controlEmbedding l r) (controlEmbedding l r) =
      (scalar * conj scalar) • fieldReaderGramMatrix conj V :=
  placedRightLineGram_table F mirror embed conj compatible edge left right
    (outputEmbedding l r) outputEmbedding_complete V scalar read

end SymPlGH.TwoSorted.FieldReaderCycle
