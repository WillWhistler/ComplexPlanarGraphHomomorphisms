module

public import SymPlGH.Problem.Planar.PlanarHomAnswerReverse

/-!
# One-label mixed graphs as public GH inputs

A promised mixed graph with one binary label and no unary labels has only
zero edge labels and no unary occurrences. Erasing those fixed fields gives
a public plane graph, and rebuilding its mixed code recovers the original
instance exactly.
-/

@[expose] public section

namespace PlanarCounting.Statement

open PlanarHom.Complexity

/-- A planar valid one-label mixed code as a public plane graph input. -/
def PlaneGraphInput.ofPlanarHomMixedInput
    (input : {g : MixedCode // g.PlanarValid 1 0}) :
    PlaneGraphInput :=
  PlaneGraphInput.ofPlanarHomPlanarValid
    input.val.underlying input.property.2

private theorem mixedCode_zeroLabels
    (g : MixedCode) (h : g.Valid 1 0) :
    g.edges.map (fun e => (e.1, (e.2.1, 0))) = g.edges := by
  conv_rhs => rw [← List.map_id g.edges]
  apply List.map_congr_left
  intro e he
  have hzero : e.2.2 = 0 := by
    have hlt := (h.1 e he).2.2
    omega
  rcases e with ⟨u, v, label⟩
  cases hzero
  rfl

private theorem mixedCode_noUnaries
    (g : MixedCode) (h : g.Valid 1 0) :
    g.unaries = [] := by
  cases hlist : g.unaries with
  | nil => rfl
  | cons u us =>
      have hmem : u ∈ g.unaries := by rw [hlist]; simp
      have hu := h.2 u hmem
      omega

/-- Rebuilding the one-label mixed code after the public conversion is
exact, including edge order, loops, multiplicities and isolated vertices. -/
theorem PlaneGraphInput.ofPlanarHomMixedInput_roundtrip
    (input : {g : MixedCode // g.PlanarValid 1 0}) :
    (PlaneGraphInput.ofPlanarHomMixedInput input).val.toPlanarHomMixedCode =
      input.val := by
  have hlabels := mixedCode_zeroLabels input.val input.property.1
  have hunaries := mixedCode_noUnaries input.val input.property.1
  rcases input with ⟨⟨vertices, edges, unaries⟩, h⟩
  simp [PlaneGraphInput.ofPlanarHomMixedInput,
    PlaneGraphInput.ofPlanarHomPlanarValid,
    GraphCode.toPlanarHomMixedCode, MixedCode.underlying,
    GraphCode.ofPlanarHomCode] at hlabels hunaries ⊢
  exact ⟨hlabels, hunaries⟩

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

/-- Evaluation of a promised one-label mixed instance is exactly the
public planar GH value of its inverse graph input. -/
theorem planarHomMixed_value_eq_public
    {q : ℕ} (P : Presentation q)
    (input : {g : MixedCode // g.PlanarValid 1 0}) :
    input.val.evaluate input.property.1
      (fun _ : Fin 1 => P.interaction.table)
      (fun u : Fin 0 => Fin.elim0 u)
      (fun _ => 1) =
      value P (PlaneGraphInput.ofPlanarHomMixedInput input) := by
  have h := value_eq_planarHomMixed P
    (PlaneGraphInput.ofPlanarHomMixedInput input)
  simpa only
    [PlaneGraphInput.ofPlanarHomMixedInput_roundtrip] using h.symm

end SymPlGH.GHStatement
