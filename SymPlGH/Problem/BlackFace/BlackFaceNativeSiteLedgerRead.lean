module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeRecovery

/-!
# Native table on the actual arm word and its site scale

The placed charged circuit reads the whole original marked
moment. Its split sequence is indexed by the literal arm row,
and its scalar is the one printed in the public scale record.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.Source SymPlGH.Record
open scoped BigOperators Classical

variable {l r d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable (input : SeededCheckerboardInput P)
variable (sigma : PublicBlockAssignment input.source.graph l r)
variable (well : (publicBlockFaceMap input.source.graph).WellFormed)
variable (v : PublicExteriorSite input.source.graph)
variable (leftMenu rightMenu : CheckerboardLocalScaleMenu P.field.toValueCodecPresentation)
variable {target : Bool} {grade p leaf : R.PortCurrent}

private abbrev menu := checkerboardSourceSiteMenu P leftMenu rightMenu input v
private abbrev marks := (checkerboardSourceSiteControl P input v).2
private abbrev x := checkerboardSiteColour input.source sigma v

local notation "one[" b "]" => (fun _ : Fin 1 => b)
local notation "Colour" => Fin l ⊕ Fin r

variable (arm : MarkedRectangularOperator R one[shoreSide v] one[shoreSide v] one[grade] one[grade])
variable (unit : MarkedRectangularOperator R one[shoreSide v] one[shoreSide v] one[0] one[0])
variable (primal : MarkedRectangularOperator R one[shoreSide v] one[target] one[p] one[leaf])
variable (dual : MarkedRectangularOperator R one[shoreSide v] one[target] one[-p] one[-leaf])
variable (steps : ∀ k, CheckerboardSiteSplit (R := R) (shoreSide v) grade k) (n : ℕ)
variable (root : MarkedRectangularOperator R one[shoreSide v] (checkerboardTailShore (shoreSide v))
  one[checkerboardWorkCurrent grade n] (checkerboardTailCurrent grade n))
variable (work : ℕ → PortState P 1)
variable (leftPhase : Fin l → P.field.K) (rightPhase : Fin r → P.field.K)
variable (primalColumn dualColumn : Fin l → Fin r → P.field.K)
variable (basis : Domain d ≃ Fin l × Fin l) (host : Fin l → Fin l ⊕ Fin r)
variable (decodeArm : Domain d → Fin l ⊕ Fin r) (code : Domain d)

private abbrev unitScale : P.field.K := (menu input v leftMenu rightMenu).unitScale
private abbrev armScale : P.field.K := (menu input v leftMenu rightMenu).armScale
private abbrev splitScale (k : ℕ) : P.field.K := (menu input v leftMenu rightMenu).split.run k
private abbrev rootScale : P.field.K := (menu input v leftMenu rightMenu).root.run (n+1,marks input v)
private abbrev moment := checkerboardPublicMoment input.source leftPhase rightPhase sigma v

end SymPlGH.TwoSorted.MarkedRectangularOperator
