module

public import SymPlGH.Paper.Section15SideCalculus
public import SymPlGH.Paper.OddWeightEveryInstanceTable
public import SymPlGH.Problem.BlackFace.BlackFaceEdgeless

/-!
# The expansion of every instance (Lemma 15.7)

Lemma 15.7 of the paper with its printed scope, every plane instance, through the reduction to
admitted instances. The finite set of tensors is the union of three signatures, all fixed by the
evaluation datum and the palette and not by the instance:

* the signature of the record datum, over which an admitted instance has its compiled expression;
* for each side, the copying calculus of that side (`sideSignature`): the weights of the side
  as diagonal maps, the all-ones state and the sum.

A closed plane expression over the union is written as the juxtaposition of closed expressions
over one of the three (`Piece`); its value is the product of their values (`juxtValue`). The
expression of an instance (`instancePieces`) is:

* for an admitted instance, its compiled expression;
* otherwise the juxtaposition over its connected components, a component that is admitted
  contributing its compiled expression and any other component the juxtaposition of the trunks
  of its vertices (`sideTrunk`). Such a component has no edge, and then the trunks give its
  value, or a vertex at which the product of the weights is the zero function, and then that
  trunk is zero, as is the value.

* `instanceValue_eq_juxtValue` (**Lemma 15.7, the value**): for every instance,
  `Z = √n^{|E|} · value(expression)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryInstance

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
open scoped BigOperators Classical

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} (E : OddRecordEvaluation D period)

/-- The weights of the left side of the palette, read in the record field. -/
abbrev left_weights : List (Fin p → E.L.K) := (recordPresentation D E.ι).leftFields

/-- The weights of the right side of the palette, read in the record field. -/
abbrev right_weights : List (Fin p → E.L.K) := (recordPresentation D E.ι).rightFields

/-- A closed plane expression over one of the three signatures: the record datum, the left
side, the right side. -/
abbrev Piece :=
  Expr E.datum.signature [] [] ⊕
    (Expr (sideSignature (left_weights E).length) [] [] ⊕ Expr (sideSignature (right_weights E).length) [] [])

/-- The value of a piece. -/
def pieceValue : Piece E → E.L.K
  | .inl e => Expr.value E.datum.letterDim E.datum.signatureMat e () ()
  | .inr (.inl e) => sideValue (left_weights E) e
  | .inr (.inr e) => sideValue (right_weights E) e

/-- The value of a juxtaposition of closed pieces: the product of their values. -/
def juxtValue (es : List (Piece E)) : E.L.K := (es.map (pieceValue E)).prod

theorem juxtValue_append (a b : List (Piece E)) :
    juxtValue E (a ++ b) = juxtValue E a * juxtValue E b := by
  simp [juxtValue, List.map_append, List.prod_append]

theorem juxtValue_flatten (es : List (List (Piece E))) :
    juxtValue E es.flatten = (es.map (juxtValue E)).prod := by
  induction es with
  | nil => simp [juxtValue]
  | cons a es ih => rw [List.flatten_cons, juxtValue_append, ih, List.map_cons, List.prod_cons]

/-- The juxtaposition of the trunks of all vertices of an instance, the left vertices first. -/
def vertexPieces (y : Instance E) : List (Piece E) :=
  List.ofFn (fun v => (.inr (.inl (sideTrunk (left_weights E) (y.val.leftMarks v))) : Piece E)) ++
    List.ofFn (fun v => (.inr (.inr (sideTrunk (right_weights E) (y.val.rightMarks v))) : Piece E))

/-- The trunks of all vertices have, as product of values, the product of the values of the
vertices on their own. -/
theorem juxtValue_vertexPieces (y : Instance E) :
    juxtValue E (vertexPieces E y) =
      (∏ v, ∑ x : Fin p, ((y.val.leftMarks v).map (fun k => (left_weights E).get k x)).prod) *
        ∏ v, ∑ x : Fin p, ((y.val.rightMarks v).map (fun k => (right_weights E).get k x)).prod := by
  rw [vertexPieces, juxtValue_append]
  simp only [juxtValue, List.map_ofFn, List.prod_ofFn, Function.comp_def, pieceValue,
    sideValue_trunk]

/-- The expression of a component: its compiled expression if it is admitted, and otherwise the
trunks of its vertices. -/
def partPieces (y : Instance E) : List (Piece E) :=
  if h : IsAdmitted E y then [.inl (E.compilation.expr (admittedContext E y h))]
  else vertexPieces E y

/-- **The expression of an instance** (Lemma 15.7, with the reduction to admitted instances):
the compiled expression of an admitted instance, and otherwise the juxtaposition of the
expressions of its components. -/
def instancePieces (x : Instance E) : List (Piece E) :=
  if h : IsAdmitted E x then [.inl (E.compilation.expr (admittedContext E x h))]
  else (List.ofFn (fun i => partPieces E (component E x i))).flatten

theorem instanceValue_admitted (y : Instance E) (h : IsAdmitted E y) :
    instanceValue E y = E.root ^ instanceEdges E y *
      juxtValue E [.inl (E.compilation.expr (admittedContext E y h))] := by
  have := E.compilation.value_eq (admittedContext E y h)
  simp only [juxtValue, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    pieceValue]
  exact this

/-- The value of a component is `√n^{|E|}` times the value of its expression. -/
theorem instanceValue_partPieces (y : Instance E) (hy : 0 < instanceEdges E y → IsConnected E y) :
    instanceValue E y = E.root ^ instanceEdges E y * juxtValue E (partPieces E y) := by
  unfold partPieces
  by_cases ha : IsAdmitted E y
  · rw [dif_pos ha]
    exact instanceValue_admitted E y ha
  · rw [dif_neg ha, juxtValue_vertexPieces]
    by_cases he : instanceEdges E y = 0
    · rw [he, pow_zero, one_mul]
      have edgeless : y.val.graph.val.edges = [] := List.length_eq_zero_iff.mp he
      rw [instanceValue, ← fieldedIsolatedRowsProgram_exact _ _ edgeless,
        fieldedIsolatedRowsProgram_run]
      rfl
    · have hpos : 0 < instanceEdges E y := Nat.pos_of_ne_zero he
      have hz : y.val.HasZeroMarkState := by
        by_contra hz
        exact ha ⟨hpos, hy hpos, hz⟩
      rw [show instanceValue E y = 0 from fieldedValue_eq_zero_of_zeroMarkState _ hz]
      rcases hz with ⟨v, hv⟩ | ⟨v, hv⟩
      · rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp only [hv, Finset.sum_const_zero]),
          zero_mul, mul_zero]
      · rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp only [hv, Finset.sum_const_zero]),
          mul_zero, mul_zero]

/-- **Lemma 15.7 (the expansion), the value, for every instance**: the value of an instance is
`√n^{|E|}` times the value of its expression. -/
theorem instanceValue_eq_juxtValue (x : Instance E) :
    instanceValue E x = E.root ^ instanceEdges E x * juxtValue E (instancePieces E x) := by
  unfold instancePieces
  by_cases ha : IsAdmitted E x
  · rw [dif_pos ha]
    exact instanceValue_admitted E x ha
  · rw [dif_neg ha, juxtValue_flatten, List.map_ofFn, List.prod_ofFn]
    have hv : instanceValue E x = ∏ i, instanceValue E (component E x i) :=
      residueValue_eq_numberedComponentsProduct _ x
    rw [hv, ← edges_eq_sum_components E x, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ =>
      instanceValue_partPieces E _ (fun _ => component_connected E x i))

end SymPlGH.Paper.OddWeightEveryInstance
