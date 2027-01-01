module

public import SymPlGH.Problem.EvenDegreeMachine
public import SymPlGH.Problem.EvenSelectorAlgorithm

/-!
# Selector evaluation from an even-degree GH evaluator

The selector vanishes off the even-degree promise. The routed evaluator tests
degree parity, sends even inputs to the supplied evaluator, and returns zero
on odd inputs. The dummy empty graph gives a total, honestly typed input
writer for the even-degree evaluator.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

def emptyEvenPlaneInput : EvenPlaneInput := by
  let g : PlanarCounting.Statement.GraphCode := ⟨0, []⟩
  have hvalid : g.Valid := by
    intro e
    exact Fin.elim0 e
  have hplane : (g.toGraph hvalid).IsPlane := by
    refine ⟨{
      point := fun v => Fin.elim0 v
      point_injective := ?_
      curve := fun e => Fin.elim0 e
      curve_zero := ?_
      curve_one := ?_
      interior_injective := ?_
      interior_avoids := ?_
    }⟩
    · intro v
      exact Fin.elim0 v
    · intro e
      exact Fin.elim0 e
    · intro e
      exact Fin.elim0 e
    · intro e
      exact Fin.elim0 e
    · intro e
      exact Fin.elim0 e
  let input : PlaneGraphInput := ⟨g, hvalid, hplane⟩
  refine ⟨input, ?_⟩
  intro v
  exact Fin.elim0 v

/-- Send an even graph unchanged to the promised language; use the empty
even graph as a total dummy query when parity fails. -/
def routedEvenInput (input : PlaneGraphInput) : EvenPlaneInput :=
  if h : GraphCode.evenDegreeTest input.val = true then
    ⟨input,
      (GraphCode.evenDegreeTest_spec input.val
        (Classical.choose input.property)).mp h⟩
  else emptyEvenPlaneInput

/-- Routing a public input to the even-degree branch is polynomial-time computable. -/
theorem fp_routedEvenInput :
    FP publicInputBits
      (publicInputBits.restrict
        (fun input => GraphCode.EvenDegree input.val
          (Classical.choose input.property)))
      routedEvenInput := by
  let E := publicInputBits.restrict
    (fun input => GraphCode.EvenDegree input.val
      (Classical.choose input.property))
  have htest : FP publicInputBits BitEncoding.bool
      (fun input : PlaneGraphInput =>
        decide (GraphCode.evenDegreeTest input.val = true)) :=
    fp_evenDegreeTest.congr (fun input => by
      cases GraphCode.evenDegreeTest input.val <;> simp)
  have hraw : FP publicInputBits publicInputBits
      (fun input : PlaneGraphInput =>
        if GraphCode.evenDegreeTest input.val = true then
          input else emptyEvenPlaneInput.val) :=
    htest.ite (fp_id publicInputBits)
      (fp_const publicInputBits publicInputBits emptyEvenPlaneInput.val)
  obtain ⟨machine⟩ := hraw
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro input
  have hword : E.encode (routedEvenInput input) =
      publicInputBits.encode
        (if GraphCode.evenDegreeTest input.val = true then
          input else emptyEvenPlaneInput.val) := by
    by_cases h : GraphCode.evenDegreeTest input.val = true
    · simp [E, routedEvenInput, h, BitEncoding.restrict]
    · simp [E, routedEvenInput, h, BitEncoding.restrict]
  simp only [BitEncoding.toFinEncoding]
  rw [hword]
  exact machine.outputsFun input

/-- The routed query recovers the selector value exactly. The even branch
uses the original graph; the odd branch makes no use of the dummy answer. -/
theorem selector_value_eq_routedEvenInput
    {q : ℕ} (P : Presentation q) (input : PlaneGraphInput) :
    value (selectorPresentation P) input =
      if GraphCode.evenDegreeTest input.val = true then
        (2 : P.field.K) ^ input.val.vertices *
          evenValue P (routedEvenInput input)
      else 0 := by
  symm
  by_cases h : GraphCode.evenDegreeTest input.val = true
  · have heven : GraphCode.EvenDegree input.val
        (Classical.choose input.property) :=
      (GraphCode.evenDegreeTest_spec input.val
        (Classical.choose input.property)).mp h
    simp only [ite_eq_left h, routedEvenInput, dite_eq_left h]
    rw [selectorPresentation_value_eq_evenValue P input, ite_eq_left heven]
    rfl
  · have hodd : ¬GraphCode.EvenDegree input.val
        (Classical.choose input.property) := by
      intro heven
      exact h ((GraphCode.evenDegreeTest_spec input.val
        (Classical.choose input.property)).mpr heven)
    simp only [ite_eq_right h, selectorPresentation_value_off_even P input hodd]
    rfl

end SymPlGH.GHStatement
