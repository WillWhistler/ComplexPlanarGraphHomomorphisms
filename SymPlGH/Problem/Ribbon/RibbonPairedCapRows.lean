module

public import SymPlGH.Problem.Ribbon.RibbonMeasuredFrontier
public import SymPlGH.Problem.RoundRimArcCoordinates
public import SymPlGH.Problem.RoundRimPieceComparison
public import SymPlGH.Problem.VertexRimComparison
/-!
# Match full vertex comparisons in two signed cap rows

A prescribed strip reflection acts on both ends of that strip.
Pairing the signed cap rows keeps each cap's actual parameter
while all unoccupied gap pieces use their affine parameters.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set Kasteleyn unitInterval RibbonDrawing

variable {V E : Type} {G : MultiGraph V E}

/-- The measured endpoints of one full cap row, retaining the
signed original dart at each consecutive cap position. -/
structure RibbonCapRows {D : PlaneDrawing G} {U : V → Set Plane}
    {C : ∀ v, ExactDrawingVertexDisk D v (U v)} {R : E → Set Plane}
    (S : ∀ e, ExactDrawingEdgeStrip C e (R e)) (m : V → ℕ)
    (label : ∀ v, Fin (m v) ≃ {a : Dart E // (G.dartPair a).1 = v})
    (reverseCap : ∀ v, Fin (m v) → Bool) where
  base : V → Circle
  time : ∀ v, Fin (m v*2) → I
  ordered : ∀ v, StrictMono (time v)
  inside : ∀ v i, Inside (time v i)
  offBase : ∀ v j t, (S (label v j).val.1).capArc (label v j).val.2
    (orientedTime (reverseCap v j) t) ≠ roundRimTraversal (C v).chart (base v) 0
  ends : ∀ v j,
    let a := label v j
    let cap := ((S a.val.1).capArc a.val.2).comp (orientedTime (reverseCap v j))
    let arc := ribbonMeasuredPiece S m base time ordered inside (.inl ⟨v,orderedCapPiece (m v) j⟩)
    cap 0 = arc 0 ∧ cap 1 = arc 1

namespace RibbonCapRows

variable {D : PlaneDrawing G} {U : V → Set Plane}
variable {C : ∀ v, ExactDrawingVertexDisk D v (U v)} {R : E → Set Plane}
variable {S : ∀ e, ExactDrawingEdgeStrip C e (R e)} {m : V → ℕ}
variable {label : ∀ v, Fin (m v) ≃ {a : Dart E // (G.dartPair a).1 = v}}
variable {reverseCap : ∀ v, Fin (m v) → Bool}

/-- The literal circle or strip path named by the measured row. -/
def arc (R : RibbonCapRows S m label reverseCap) : RibbonPiece m E → C(I,Plane) :=
  ribbonMeasuredPiece S m R.base R.time R.ordered R.inside

/-- The measured vertex-rim point at a literal cut or the basepoint. -/
def point (R : RibbonCapRows S m label reverseCap) (j : Σ v, Unit ⊕ (Σ _ : Unit, Fin (m v*2))) : Plane :=
  (roundRimCutDrawing (C j.1).chart (R.base j.1) (R.time j.1) (R.ordered j.1) (R.inside j.1)).point j.2

end RibbonCapRows

variable {D₀ D₁ : PlaneDrawing G} {U₀ U₁ : V → Set Plane} {R₀ R₁ : E → Set Plane}
variable {C₀ : ∀ v, ExactDrawingVertexDisk D₀ v (U₀ v)}
variable {C₁ : ∀ v, ExactDrawingVertexDisk D₁ v (U₁ v)}
variable {S₀ : ∀ e, ExactDrawingEdgeStrip C₀ e (R₀ e)}
variable {S₁ : ∀ e, ExactDrawingEdgeStrip C₁ e (R₁ e)}

end PlanarHom.MultiGraph.PlaneDrawing
