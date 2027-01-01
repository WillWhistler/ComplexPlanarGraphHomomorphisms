module

public import SymPlGH.Paper.Section14RecordKitCorrespondBoxes
public import SymPlGH.Paper.Section14RecordKitMachines
public import SymPlGH.Paper.Section14RecordEntranceForms

/-!
# The base-vector forms of the boxes of the entrance at the matrix of the datum

The boxes of the entrance (Lemma 14.21) are written with their completed maps (proof of Lemma 14.23, `Boxes`): the
box `w_f` of the weight of a vertex, the split box of a corner and the box of an edge each stand on the base vectors
of at most one bank wire type of each side, through the fixed tensor of the kit at the label of its completed map
(`recordKit_vboxMap`, `recordKit_splitMap`, `recordKit_edgeMap`). `concreteBoxes X r` records, at the root order
`r` of the keys, these bank wire types and labels: for the box `w_f` by the index of the key of the vertex, for a
split box by its shore and the grade of its corner, and for the box of an edge once. Each is read off a fixed
finite table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14Record

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (r : ℕ)

/-- **The period of the carriers is positive**: it is the number of the strands of the entrance kit. -/
theorem period_pos_of_route (Y : RouteEntrance D DL DR C) : 0 < period := by
  rw [← routeEntKit_N (X := Y)]
  exact str_one_le (X := Y)

/-- The bank wire types of the box `w_f` of the key of index `key`, the right one first. -/
def vboxBanks (key : ℕ) : Option ℕ × Option ℕ :=
  if h : keyStateIdx X r key < (routeEnt X).fieldCount (keyAt X r key).1 then
    ((recordKit_vboxMap X r _ h).choose, (recordKit_vboxMap X r _ h).choose_spec.choose)
  else (none, none)

/-- The bank wire types of the split box of the grade `g` of the shore `s`, the right one first. -/
def splitBanks (s : Bool) (g : ℕ) : Option ℕ × Option ℕ :=
  if h : 1 ≤ g ∧ g ≤ (routeEnt X).N then
    ((recordKit_splitMap X r s g h.1 h.2).choose, (recordKit_splitMap X r s g h.1 h.2).choose_spec.choose)
  else (none, none)

/-- The bank wire types of the box of an edge, the right one first. -/
def edgeBanks : Option ℕ × Option ℕ :=
  ((recordKit_edgeMap X r).choose, (recordKit_edgeMap X r).choose_spec.choose)

/-- **The base-vector forms of the boxes of the entrance at the matrix of the datum**: the bank wire types and the
labels of the completed maps of the box `w_f` of each key, of the split box of each corner (by its shore and grade)
and of the box of an edge. -/
def concreteBoxes : EntranceBoxData where
  wR key := (vboxBanks X r key).1
  wL key := (vboxBanks X r key).2
  wTag := (routeWboxMapP X r).run
  sR s _ i := (splitBanks X r s (gradeOf (routeEnt X).N i)).1
  sL s _ i := (splitBanks X r s (gradeOf (routeEnt X).N i)).2
  sTag s _ i := (routeSplitMapP X).run (s, i)
  eR := (edgeBanks X r).1
  eL := (edgeBanks X r).2
  eTag := entEdgeMapTag X

end Route

end SymPlGH.Paper.Section14RecordKit
