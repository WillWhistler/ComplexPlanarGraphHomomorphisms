module

public import SymPlGH.Problem.Checkerboard.CheckerboardOpenFoldTransportedInterior
public import SymPlGH.Problem.Folded.FoldedRationalBodyInput
public import SymPlGH.Problem.Rational.RationalRootedRimAssembly

/-!
# Replay the fold on the measured original body

The rooted window supplies the original owner contour. Its computed
grafts order the registered vacuum sources before the paid sweep.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH PlaneDrawing Kasteleyn

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => Set.range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {n : ℕ} (site : V ≃ Fin n) (edges : Fin (Fintype.card E) ≃ E)

local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece
local notation "Old" => MultiGraph.subdivide (M.cuts.graph G)
local notation "Half" => M.cuts.Piece × Bool

/-- Keep the measured original site number as a natural address. -/
def oldBodySiteAddress : Site ↪ ℕ :=
  (M.oldBodySiteNumber site edges).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩

open PlanarityLRRealization SymPlGH.Record

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open CategoryTheory MonoidalCategory SymPlGH.PhysicalPassage SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k l r : ℕ}
  {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
  (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  (bank : CurrentBanks host right.Label left.Label)
  (leftRows : List (WordBlockRoute (Nat.card left.Label))) (leftDefault : WordBlockRoute (Nat.card left.Label))
  (rightRows : List (WordBlockRoute (Nat.card right.Label))) (rightDefault : WordBlockRoute (Nat.card right.Label))

local notation "State" => checkerboardReplayStateBits G k
local notation "Move" => prodBitEncoding State fieldedCheckerboardStepBits
private abbrev Measured := prodBitEncoding foldedVacuumPathsBits foldedRationalBodyInputBits
local notation "Replay" => checkerboardOpenFoldTransportedInteriorProgram
  (G := G) (k := k) (sources := sources) (one := one) left right bank leftRows leftDefault rightRows rightDefault

attribute [local irreducible] checkerboardOpenFoldTransportedInteriorProgram foldedRationalInteriorInputProgram

end SymPlGH.Record
