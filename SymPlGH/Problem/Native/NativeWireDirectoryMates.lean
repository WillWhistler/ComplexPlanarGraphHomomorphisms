module

public import SymPlGH.Problem.White.WhiteBigonMeasuredRimWordRead
public import SymPlGH.Problem.Native.NativeFringePacketReplay

/-!
# Preserve the original signed mate at each measured wire

An original dual receipt reads the exact typed mate. The
subdivision writer retains both original handles at every
numbered pair of new arms, including through bank grouping.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH.NativeOwner

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one) (words : WordDag ℕ n)

end SymPlGH.TwoSorted.NativeSourceOneSegment

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted
open Set PlaneDrawing Kasteleyn PlanarityLRRealization

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {H W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart H (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart H boundary} (M : old.SweptWindowSubdivision gates W)
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)
  (edges : Fin (Fintype.card E) ≃ E) (gateNumber : B ↪ ℕ)
  [Finite V] [DecidableEq (Dart E)] [DecidableEq (Dart M.cuts.Piece)]
  {rim : (M.cuts.drawing D).SweptSharedComponentRim W M.clear M.rimRow}
  (banks : SweptSharedComponentRim.NumberedBanks rim)

local notation "Draw" => OrderedEdgeCuts.drawing (SweptWindowSubdivision.cuts M) D
local notation "Piece" => OrderedEdgeCuts.Piece (SweptWindowSubdivision.cuts M)
local notation "Port" => PlaneDrawing.SweptCutPort Draw W
local notation "contact" => (SweptSharedComponentRim.contactDart : Port → Dart Piece)
local notation "flag" => Fin.val ∘ EdgeOccurrenceAlignment.rotationDartNumber (numberedCutAlignment M align edges)

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (Q : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

attribute [local irreducible] NativeSourceOneSegment.tape measuredWhiteBigonCutAndWordsProgram
  whiteBigonWordsAtMeasuredRimProgram

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
