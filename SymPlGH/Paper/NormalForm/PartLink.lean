module

public import SymPlGH.Paper.NormalForm.ValuePart
public import SymPlGH.Paper.NormalForm.TypesForm

/-!
# The value formula for every Hadamard part of a normal form

For every Hadamard part `D` of a normal form (`NormalForm.IsHadamardPartOf`),
the value of the block on every finite multigraph is given by the formula with
`D`: a scalar per edge, the local factor read off `D` per vertex, the value of
`D` on the same graph, and one signed Ising sum per bit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open scoped BigOperators

variable {K : Type} [Field K]

namespace NormalForm

variable {X : Type} {A : X → X → K} (F : NormalForm A)

/-- **A block in normal form has the value formula, with any of its Hadamard
parts.** If `D = μ ψψᵀ ∘ H` (rows and columns of `H` repeated as twins) is a
Hadamard part of the form, then on every finite multigraph, with loops,
parallel edges and isolated vertices, the value of the block is
`(λ/μ)^{|E|} ∏_v r(deg v) · Z_D(G) · ∏_j I(G, S_j; κ_j)`, with
`r(d) = ∑_k (ρ_k θ_{(0,a,k)})^d / ∑_{a_y = a} ψ_y^d` at any index `a` where the
denominator is not zero (zero if there is none) and `S_j = {v : b_j(deg v) = 1}`. -/
theorem homSum_eq_expansion_of_isHadamardPartOf [Fintype X] {Y : Type} [Fintype Y]
    {D : Matrix Y Y K}
    (hD : F.IsHadamardPartOf D) :
    ∃ T : TwinnedExpansion F.hadamard D, ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      [DecidableEq E] (G : MultiGraph V E),
      homSum G A = (F.scale / T.scale) ^ Fintype.card E *
        (∏ v, F.partFactor T.index T.phase (G.degree v)) * homSum G D *
        ∏ j, siteInsertedIsingSum G (fun _ => F.coupling j)
          (fun v => F.signVector (G.degree v) j) := by
  obtain ⟨T, c, hc, -, hμ⟩ := hD
  exact ⟨T, fun G => homSum_eq_of_part (F := F) T.scale_ne_zero T.entry F.profileLaw.profile_eq
    (fun d hd => (hd : ∀ a, phaseProfile F.phase F.magnitude 0 a d = 0)) hc (fun a d => hμ a d) G⟩

end NormalForm

end SymPlGH.Paper
