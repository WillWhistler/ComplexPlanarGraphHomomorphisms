module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWDiagonalFinisherHardTransport
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF3M2ActualInterpolation

/-!
# Three paid diagonal removals for the regular Figure 4.2 finisher

The regular six-generator path uses exactly three fixed left diagonal
recognizers. We append them in the order θ, γ, ρ, then remove them in
reverse order by three standard-TM2 finite queries. The interpolation
family is the source-specific remaining resource, supplied by the
actual F₃M₂^j construction when its starter hypotheses hold.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Matrix

variable (P : Presentation 2) (a b : P.K)

abbrev regularBase := guoWilliamsGeneratorPresentation P a b

/-- The exact paid one-diagonal interpolation resource at any fixed
extra left palette. The source adds one marked `[u,0,v]` row after
those extras; the target retains their existing order. -/
abbrev GuoWilliamsPaidDiagonalInterpolationFamily : Type :=
  ∀ (left : List (Statement.Signature P.K 2)) (u v : P.K),
    let target := (regularBase P a b).extend left []
    let source := guoWilliamsMarkedDiagonalPresentation target u v
    StructuredFiniteQuery
      (planeInputBitEncoding source) (planeInputBitEncoding target)
      (valueBitEncoding target) (valueBitEncoding target)
      (planarHolantTarget source) (planarHolantTarget target)

/-- A paid diagonal family whose inserted gadgets use only EQ₄ on
their left shores. Each oracle query therefore preserves any accepted
left labels already present in its host. -/
structure GuoWilliamsDegreeFourDiagonalInterpolation where
  query : GuoWilliamsPaidDiagonalInterpolationFamily P a b
  leftLabels : ∀ (accept : ℕ → Prop), accept 4 →
    ∀ (left : List (Statement.Signature P.K 2)) (u v : P.K),
      let target := (regularBase P a b).extend left []
      let source := guoWilliamsMarkedDiagonalPresentation target u v
      ∀ (input : PlaneInput source),
        (∀ row ∈ input.val.left, accept row.label) →
        ∀ output ∈ (query left u v).queries input,
          ∀ row ∈ output.val.left, accept row.label

/-- The checked physical F₃M₂^j interpolation supplies the entire
arbitrary-extra-left-row family from one circle-free paid starter.
This is the direct insertion point for the M₁₃ recursive starter. -/
noncomputable def guoWilliamsPaidDiagonalInterpolationFamilyOfF3M2
    (starter : Program (List Unit)
      (PaletteLabelledOpenBoundary (guoWilliamsF2Palette a b)
        (fun _ : Fin 2 => false))
      (listBitEncoding unitBitEncoding)
      (paletteLabelledOpenBoundaryEncoding (guoWilliamsF2Palette a b)
        (fun _ : Fin 2 => false)))
    (boundary : ℕ → PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false))
    (starterCode : ∀ i,
      starter.run (List.replicate i ()) =
        PaletteLabelledOpenBoundary.ofBoundary (boundary i))
    (starterCircleFree : ∀ i, (boundary i).gadget.shape.circles = 0)
    (A B : Matrix (Fin 2) (Fin 2) P.K)
    (symmetricA : A.IsSymm) (symmetricB : B.IsSymm)
    (starterUnit : IsUnit A) (transitionUnit : IsUnit (A * B))
    (nonScalar : ∀ k : ℕ, 0 < k → ∀ c : P.K,
      (A * B) ^ k ≠ c • (1 : Matrix (Fin 2) (Fin 2) P.K))
    (starterTable : ∀ i x y,
      (boundary i).sourceValue ![x,y] = ((A * B) ^ i * A) x y)
    (normalDet :
      (guoWilliamsFinisherNormalMatrix
        (guoWilliamsThreeFinisherFamily guoWilliamsF3DegreeFour
          (guoWilliamsM2 4 a b))).det ≠ 0) :
    GuoWilliamsPaidDiagonalInterpolationFamily P a b := by
  intro left u v
  exact guoWilliamsF3M2ActualInterpolation P a b
    starter boundary starterCode starterCircleFree
    left u v A B symmetricA symmetricB starterUnit
    transitionUnit nonScalar starterTable normalDet

end SymPlGH.Bridge
