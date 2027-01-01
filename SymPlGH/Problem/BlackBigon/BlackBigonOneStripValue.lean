module

public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripCut
public import SymPlGH.Problem.Projected.ProjectedHostProductCut
public import SymPlGH.Problem.Native.NativeCurriedHostCornerSweep
public import SymPlGH.Problem.Native.NativeCurriedHostProduct

/-!
# Read both visits on the original black-bigon strip

The two visits use one packet. Their interior coordinates are
contracted with the same packet's action on the original COPY
stem. The remaining operands keep their old placements.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.BlackBigonOneStripCut

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry Matrix
open scoped BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  {host : ProjectedHostTree} {mark : LiveHostProjectorMark} (cut : BlackBigonOneStripCut host mark)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)

local notation "H" => PlacedCheckerboardSource.matrix (sources one)

local notation "Strip" => NativeArchivedHostStrip words letters sources one

variable [Nonempty I]

/-- The value of a projected host tree read at a directory. -/
abbrev readAt (directory : ℕ → Strip) (fringe : ArchivedHostFringe → I → ℂ)
    (colour : LiveHostProjectorMark → I) (tree : ProjectedHostTree) : Matrix I I ℂ :=
  LayeredHostProduct.value (K := ℂ) (C := Matrix I I ℂ) (A := fun _ => I → ℂ)
    (NativeArchivedHostStrip.archiveStrip ∘ directory) ProjectedHostLeaf.shore
    (projectedHostLeafRead fringe colour) tree

variable (fringe : ArchivedHostFringe → I → ℂ) (colour : LiveHostProjectorMark → I)

private theorem product_read (table : ℕ → Strip) (colours : LiveHostProjectorMark → I)
    (pieces : List ProjectedHostTree) :
    readAt table fringe colours (projectedProduct pieces) = (pieces.map (readAt table fringe colours)).prod :=
  projectedProduct_read H _ fringe colours pieces

private theorem corner_read (table : ℕ → Strip) (colours : LiveHostProjectorMark → I)
    (m : LiveHostProjectorMark) (hints : List Unit) :
    readAt table fringe colours (bareProjectedHostFlag m hints) = nativeBareCorner H m.1 (colours m) :=
  projectedHostLeafValue_projector H _ fringe colours m hints

private theorem old_read :
    let strip := directory cut.address
    let Γ := strip.packet.sourceOneArchiveRead
    let value := readAt directory fringe colour ∘ projectedProduct
    readAt directory fringe colour host =
      value cut.before * Γ.whole.block strip.target strip.source
        (value cut.left * nativeBareCorner H mark.1 (colour mark) * value cut.right) * value cut.after := by
  intro strip Γ value
  have readFactors (tree : ProjectedHostTree) : readAt directory fringe colour tree =
      ((projectedHostFactors tree).map (readAt directory fringe colour)).prod :=
    (projectedHostFactors_value H (NativeArchivedHostStrip.archiveStrip ∘ directory) fringe colour tree).symm
  have inner : readAt directory fringe colour cut.child =
      value cut.left * nativeBareCorner H mark.1 (colour mark) * value cut.right := by
    rw [readFactors cut.child,cut.inner]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, corner_read, value,
        Function.comp_apply, product_read, mul_assoc]
  have wrapped : readAt directory fringe colour (.unary cut.address cut.stripHints cut.child) =
      Γ.whole.block strip.target strip.source (readAt directory fringe colour cut.child) := rfl
  rw [readFactors host,cut.outer]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, wrapped, value, Function.comp_apply,
      product_read, mul_assoc]
  rw [inner]
  simp only [value,Function.comp_apply,product_read,mul_assoc]

end SymPlGH.Record.BlackBigonOneStripCut
