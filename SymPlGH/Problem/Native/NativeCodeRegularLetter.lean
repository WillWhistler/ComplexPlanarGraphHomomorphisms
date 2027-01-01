module

public import SymPlGH.Problem.Native.NativeCodePowerPassage
public import SymPlGH.Core.Physical.PhysicalRegularGeneratorPassage

/-!
# Typed regular passage from a single original code crossing

The chosen code source changes at the letter, using its original
placed word on each shore. COPY and exchange naturality at those
codes give the moving regular projection on the complete word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeCodeDiagramPlacement

open SymPlGH CopyPartition Matrix
open scoped Matrix

variable {l r m : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {K : Type*} {width : K → ℕ} {side : K → Bool} {C : Type} [Fintype C] [DecidableEq C] [Nonempty C]
  {S : CodeDiagramSeed C} (placement : ∀ a, NativeCodeDiagramPlacement R (side a) (width a) emb S)
  {start stop : K} (carrier : NativeReferenceChart R emb)

local notation "Reference" a => NativeCodeDiagramPlacement.occupiedReference (placement a) (m+2)

variable (square : S.exchange * S.exchange = 1) (braid : SatisfiesAdjacentBraid S.exchange)
  (self : S.exchangeᴴ = S.exchange)
  (fix : ∀ c x, S.exchange x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality S.exchange)

local notation "Projection" => Subtype.val (physicalDistinctTupleProjection (n := m)
  S.exchange square braid self fix natural)

end SymPlGH.TwoSorted.NativeCodeDiagramPlacement
