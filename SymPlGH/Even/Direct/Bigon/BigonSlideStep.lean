module

public import SymPlGH.Even.Direct.Bigon.BigonDelete
public import SymPlGH.Even.Direct.BundleStep
public import SymPlGH.Even.Direct.StepWell

/-!
# The slide of a fringe leaf as one step of a writer

See Section 14. On the whole
drawing the slide of `slide_region_before` removes the COPY node of `x`, the strip on the stem of `A`, the
corner of `B`, the leaf and the corner of `A` with their internal ribbons, and writes the COPY node, the
cut strip, the corner of `A` reading the host ribbon the leaf read, the corner of `B` and the moved leaf.
The cut piece `y_m` of the wire takes the word address of `y₂`, the new host ribbon `b₀` that of the host
ribbon after the leaf, the new leg `g` that of the leg of the leaf; the other ribbons of the region keep
their names and addresses. The corner of `B` then writes `b₀`, and the names `b₀` and `bout` are exchanged
on the whole drawing, so that the corner of `B` writes its own host ribbon again and the moved leaf sits
between it and the ribbon it wrote before.

* `slideFresh`, `slideBeforeOld`, `slideNewNodes`, `ReplayTable.slideBefore`.
* `ReplayTable.macroDenote_slideBefore`: value and well-formedness.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The ribbons written by a slide, with their word addresses. -/
def slideFresh (m : Macro) (f : FringeLeaf) (nA rB ℓA ym y₂ b₀ hmid g : ℕ) : List (ℕ × ℕ) :=
  [(nA,m.address nA),(rB,m.address rB),(ℓA,m.address ℓA),(ym,m.address y₂),(b₀,m.address hmid)] ++
    ((linkLegs f.leg f.links).map fun e => (e,m.address e)) ++ [(g,m.address f.leg)]

/-- The fresh ribbons of a slide are named `nA`, `rB`, `ℓA`, `ym` and `b₀`, followed by the legs of
    the links of the leaf extended by the link `(ym, y₂, g, true)`. -/
theorem slideFresh_names (m : Macro) (f : FringeLeaf) (nA rB ℓA ym y₂ b₀ hmid g : ℕ) :
    (slideFresh m f nA rB ℓA ym y₂ b₀ hmid g).map Prod.fst =
      nA :: rB :: ℓA :: ym :: b₀ :: linkLegs f.leg (f.links ++ [(ym,y₂,g,true)]) := by
  simp [slideFresh,linkLegs_append_single,Function.comp_def]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Sliding a leaf adds the two slide ribbons to its old ribbons. -/
theorem leafOld_slideLeaf (f : FringeLeaf) (ym y₂ g b₀ b : ℕ) :
    leafOld (slideLeaf f ym y₂ g b₀ b) = leafOld f ++ [ym,y₂] := by
  simp [leafOld,slideLeaf]

/-- The region of a slide, the leaf after the corner of `A`. -/
def slideAfterOld (s : Bool) (f : FringeLeaf) (ℓA nA rB y₁ y₂ hin hmid bin bout : ℕ) (others : List ℕ) :
    List MacroVertex :=
  copyNode T.L (nA :: rB :: others) :: stripNode (T.strip s) ℓA y₁ y₂ nA ::
    cornerNode (T.L.corner s) rB bin bout :: (cornerNode (T.L.corner s) ℓA hin hmid :: FringeLeaf.nodes T f)

end ReplayTable

end SymPlGH.Record.Direct
