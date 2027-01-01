module

public import PlanarHom.RadialPottsNumericVertices
public import SymPlGH.Source.ShapeFlagNumbering
public import SymPlGH.Source.ShapeOddBoundaryExpansion

/-!
# Physical addresses for odd boundary routing

Original edges retain their input order. The added edges follow in
order of original odd vertices, and endpoint bits are the low flag bit.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.IncidenceOrdering

open SymPlGH.Diagram SymPlGH.Source
open PlanarHom.RadialPotts.Assembly (dartIndexEquiv dartIndexEquiv_val dartIndex)

variable {v e : ℕ} {G : MultiGraph (Fin v) (Fin e)} (ordering : G.IncidenceOrdering)

/-- The original odd rows in original vertex order. -/
def oddRows : List (Fin v) :=
  (List.finRange v).filter (fun x => decide (ordering.degree x % 2 = 1))

/-- A vertex is an odd row exactly when its degree is odd. -/
@[simp] theorem mem_oddRows (x : Fin v) :
    x ∈ ordering.oddRows ↔ ordering.degree x % 2 = 1 := by
  simp [oddRows]

/-- The odd rows have no repeats. -/
theorem oddRows_nodup : ordering.oddRows.Nodup :=
  (List.nodup_finRange v).filter _

/-- The boundary label is the rank of the original vertex among the odd rows. -/
def oddRowNumber : ordering.OddVertex ≃ Fin ordering.oddRows.length where
  toFun x := ⟨ordering.oddRows.idxOf x.val,
    List.idxOf_lt_length_of_mem ((ordering.mem_oddRows x.val).mpr x.property)⟩
  invFun i := ⟨ordering.oddRows.get i,
    (ordering.mem_oddRows _).mp (List.get_mem _ _)⟩
  left_inv _ := Subtype.ext (List.idxOf_get _)
  right_inv i := Fin.ext (List.get_idxOf ordering.oddRows_nodup i)

/-- The odd row number is the index in the odd rows. -/
@[simp] theorem oddRowNumber_val (x : ordering.OddVertex) :
    (ordering.oddRowNumber x).val = ordering.oddRows.idxOf x.val := rfl

/-- Equivalence between expanded darts and the explicit dense flag array. -/
noncomputable def packedOddDartNumber :
    ordering.ExpandedDart ≃ Fin (2 * (e + ordering.oddRows.length)) :=
  (Equiv.prodCongr
    ((Equiv.sumCongr (Equiv.refl (Fin e)) ordering.oddRowNumber).trans finSumFinEquiv)
    (Equiv.refl Bool)).trans (dartIndexEquiv (e + ordering.oddRows.length))

/-- An original dart is numbered `2i` plus its side bit. -/
@[simp] theorem packedOddDartNumber_original (i : Fin e) (side : Bool) :
    (ordering.packedOddDartNumber (.inl i,side)).val = 2 * i.val + side.toNat := by
  change (dartIndexEquiv _ (Fin.castAdd ordering.oddRows.length i,side)).val = _
  rw [dartIndexEquiv_val]
  cases side <;> rfl

/-- The added dart of an odd vertex on side `s` is numbered after the edge darts by twice its odd
    row position plus `s`. -/
@[simp] theorem packedOddDartNumber_added (x : ordering.OddVertex) (side : Bool) :
    (ordering.packedOddDartNumber (.inr x,side)).val =
      2 * (e + ordering.oddRows.idxOf x.val) + side.toNat := by
  change (dartIndexEquiv _ (Fin.natAdd e (ordering.oddRowNumber x),side)).val = _
  rw [dartIndexEquiv_val]
  cases side <;> rfl

/-- The change from the proof-side flag names to the packed array. -/
noncomputable def oddFlagRenumbering :
    Fin ordering.oddBoundaryShape.flag_count ≃ Fin (2 * (e + ordering.oddRows.length)) :=
  ordering.expandedDartNumber.symm.trans ordering.packedOddDartNumber

/-- The change from the proof-side boundary names to the printed odd-row rank. -/
noncomputable def oddBoundaryRenumbering :
    Fin ordering.oddBoundaryShape.boundaryCount ≃ Fin ordering.oddRows.length :=
  ordering.oddVertexNumber.symm.trans ordering.oddRowNumber

/-- The flag renumbering sends each expanded dart to its packed number. -/
@[simp] theorem oddFlagRenumbering_expanded (d : ordering.ExpandedDart) :
    ordering.oddFlagRenumbering (ordering.expandedDartNumber d) =
      ordering.packedOddDartNumber d := by
  exact congrArg ordering.packedOddDartNumber (ordering.expandedDartNumber.symm_apply_apply d)

/-- Renumbering sends odd vertex numbers to odd row numbers. -/
@[simp] theorem oddBoundaryRenumbering_oddVertex (x : ordering.OddVertex) :
    ordering.oddBoundaryRenumbering (ordering.oddVertexNumber x) = ordering.oddRowNumber x := by
  exact congrArg ordering.oddRowNumber (ordering.oddVertexNumber.symm_apply_apply x)

/-- The usual expanded shape with the flag addresses used by the printer. -/
noncomputable def numberedOddBoundaryShape : ShapeCode :=
  ordering.oddBoundaryShape.numberFlags ordering.oddFlagRenumbering ordering.oddBoundaryRenumbering

set_option backward.isDefEq.respectTransparency false in
/-- The numbered odd boundary shape pairs a dart with its reverse. -/
@[simp] theorem numberedOddBoundaryShape_pairing (d : ordering.ExpandedDart) :
    ordering.numberedOddBoundaryShape.pairing (ordering.packedOddDartNumber d) =
      ordering.packedOddDartNumber (d.1,!d.2) := by
  unfold numberedOddBoundaryShape
  rw [← ordering.oddFlagRenumbering_expanded,
    ShapeCode.numberFlags_pairing,ordering.oddBoundaryShape_pairing_at,
    ordering.oddFlagRenumbering_expanded]

/-- The old ports of a vertex in the numbered odd boundary shape carry the packed numbers of its
    darts. -/
@[simp] theorem numberedOddBoundaryShape_portFlag_old (x : Fin v) (i : Fin (ordering.degree x)) :
    ordering.numberedOddBoundaryShape.portFlag x (Fin.castAdd (ordering.degree x % 2) i) =
      ordering.packedOddDartNumber (.inl (ordering.atVertex x i).val.1,(ordering.atVertex x i).val.2) := by
  change ordering.oddFlagRenumbering (ordering.oddBoundaryShape.portFlag x _) = _
  rw [ordering.oddBoundaryShape_portFlag_old,ordering.oddFlagRenumbering_expanded]

set_option backward.isDefEq.respectTransparency false in
/-- The last port of an odd vertex carries its added dart. -/
@[simp] theorem numberedOddBoundaryShape_portFlag_last (x : ordering.OddVertex) :
    ordering.numberedOddBoundaryShape.portFlag x.val
      ⟨ordering.degree x.val,by change _ < ordering.degree x.val + ordering.degree x.val % 2; simp [x.property]⟩ =
      ordering.packedOddDartNumber (.inr x,false) := by
  change ordering.oddFlagRenumbering (ordering.oddBoundaryShape.portFlag x.val _) = _
  rw [ordering.oddBoundaryShape_portFlag_last,ordering.oddFlagRenumbering_expanded]

set_option backward.isDefEq.respectTransparency false in
/-- The boundary flag of the numbered odd boundary shape at the row number of an odd vertex `x` is
    the packed number of the dart `(inr x, true)`. -/
@[simp] theorem numberedOddBoundaryShape_boundaryFlag (x : ordering.OddVertex) :
    ordering.numberedOddBoundaryShape.boundaryFlag (ordering.oddRowNumber x) =
      ordering.packedOddDartNumber (.inr x,true) := by
  unfold numberedOddBoundaryShape
  rw [← ordering.oddBoundaryRenumbering_oddVertex,
    ShapeCode.numberFlags_boundaryFlag,ordering.oddBoundaryShape_boundaryFlag_number,
    ordering.oddFlagRenumbering_expanded]

/-- The initial adjacency state keeps the same position in every local row. -/
noncomputable def numberedInitialOddBoundaryPairing :
    FixedPortPairing ordering.numberedOddBoundaryShape :=
  ordering.initialOddBoundaryPairing.numberFlags ordering.oddFlagRenumbering
    ordering.oddBoundaryRenumbering

/-- The initial pairing is the adjacent port matching. -/
@[simp] theorem numberedInitialOddBoundaryPairing_mate
    (x : Fin v) (i : Fin (ordering.expandedArity x)) :
    ordering.numberedInitialOddBoundaryPairing.mate x i =
      adjacentPortMate (ordering.expandedArity_even x) i := rfl

end PlanarHom.MultiGraph.IncidenceOrdering
