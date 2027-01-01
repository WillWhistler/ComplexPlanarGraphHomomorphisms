module

public import SymPlGH.Problem.Native.NativeRailRosterShoreNumber
public import SymPlGH.Problem.BlackFace.BlackFaceNativeTemplateBands
public import SymPlGH.Problem.NativeSeam.NativeSeamAssignmentChart

/-!
# Read the placed vertices in the deterministic native roster

The coupon order and the shared wire numbers are explicit.
The private numbers come from the allocator. Each original
local graph and mark word stays at its literal coupon position.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.NativeRailPiece
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {C Wire : Type} {Port : C → Type}
    (seam : ∀ c, Port c → Wire) (side : Wire → Bool)
    (pieces : ∀ c, NativeOrderedRailPiece R (Port c) (side ∘ seam c))

/-- Assemble the original actual ordered pieces at their seam names. -/
def NativeSeamGraph.ofOrderedPieces : NativeSeamGraph P Port Wire where
  input c := (pieces c).gadget.input
  ports c := (pieces c).ports
  seam := seam
  side := side
  type_agrees c p := (pieces c).ports_typed p

/-- Explicit finite enumeration data for the given pieces and rails.
The allocation of all other vertices is determined by the writer. -/
structure NativeSeamRosterNames where
  count : ℕ
  coupon : Fin count ≃ C
  shared : ℕ × ℕ
  wire : Wire ≃ Fin shared.1 ⊕ Fin shared.2
  wire_shore : ∀ w, shoreSide (wire w) = side w
  logical : ∀ c, Fin (pieces c).width ≃ Port c

namespace NativeSeamRosterNames

variable {seam side pieces} (D : NativeSeamRosterNames seam side pieces)

local notation "A" => NativeSeamGraph.ofOrderedPieces seam side pieces

/-- The logical shared address attached to an actual socket. -/
def socketAddress (c : C) (p : Port c) : TemplateSocket :=
  (D.wire (seam c p)).elim (fun v => (false,v.val)) (fun v => (true,v.val))

/-- The literal template of a coupon. -/
def literalTemplate (c : C) : TemplateOccurrence P :=
  (pieces c).templateOccurrence (D.logical c) (D.socketAddress c)

/-- The original graphs, physical port rows and logical wire words
in their specified finite coupon order. -/
def rows : List (TemplateOccurrence P) := List.ofFn (D.literalTemplate ∘ D.coupon)

/-- The roster has one row per coupon. -/
theorem rows_length : D.rows.length = D.count := List.length_ofFn

/-- The rows of the roster are the coupons. -/
def rowCoupon : Fin D.rows.length ≃ C := (finCongr D.rows_length).trans D.coupon

/-- Each roster row is the literal template of its coupon. -/
theorem row_read (i : Fin D.rows.length) : D.rows.get i = D.literalTemplate (D.rowCoupon i) := by
  change (List.ofFn (D.literalTemplate ∘ D.coupon)).get ⟨i.val,i.isLt⟩ = _
  rw [List.get_ofFn]
  rfl

/-- The row of a coupon is its literal template. -/
theorem row_read_at (c : C) : D.rows.get (D.rowCoupon.symm c) = D.literalTemplate c :=
  (D.row_read (D.rowCoupon.symm c)).trans (congrArg D.literalTemplate (D.rowCoupon.apply_symm_apply c))

/-- The rail placement of the roster. -/
def layout : NativeRailPlacement := (templateRosterProgram P).run (D.shared,D.rows)

/-- The header of the roster layout is the roster start addresses after all rows. -/
theorem layout_header : D.layout.1 = rosterStarts P D.shared D.rows D.rows.length :=
  congrArg Prod.fst (templateRosterProgram_run P D.shared D.rows)

abbrev request (c : C) := ((pieces c).templateInput (D.logical c) (D.socketAddress c)
  (rosterStarts P D.shared D.rows (D.rowCoupon.symm c).val)).2

/-- Read the actual addressed native template at its written position. -/
theorem layout_piece (c : C) :
    D.layout.2[(D.rowCoupon.symm c).val]? =
      some (fromPortAddresses ((A).input c) ((A).ports c) (fun p => (D.socketAddress c p).2)
        (fun v => TemplateAddresses.privateAtLocal ((A).input c) (D.request c) v.val)) := by
  exact (pieces c).templateRosterProgram_namedPiece (D.logical c) (D.socketAddress c) D.shared D.rows
    (D.rowCoupon.symm c) (D.row_read_at c)

def sideCoordinate {m n : ℕ} (right : Bool) :
    {v : Fin m ⊕ Fin n // shoreSide v = right} ≃ Fin (if right then n else m) := by
  cases right
  · exact
      { toFun := fun v => match v.val,v.property with
          | .inl i,_ => i
          | .inr _,h => (Bool.false_ne_true h.symm).elim
        invFun := fun i => ⟨.inl i,rfl⟩
        left_inv := by rintro ⟨(i|i),h⟩ <;> first | rfl | cases h
        right_inv := fun _ => rfl }
  · exact
      { toFun := fun v => match v.val,v.property with
          | .inl _,h => (Bool.false_ne_true h).elim
          | .inr i,_ => i
        invFun := fun i => ⟨.inr i,rfl⟩
        left_inv := by rintro ⟨(i|i),h⟩ <;> first | rfl | cases h
        right_inv := fun _ => rfl }

theorem sideCoordinate_read {m n : ℕ} (right : Bool)
    (v : {v : Fin m ⊕ Fin n // shoreSide v = right}) :
    v.val.elim (fun i => (false,i.val)) (fun i => (true,i.val)) =
      (right,(sideCoordinate right v).val) := by
  cases right <;> rcases v with ⟨(i|i),h⟩ <;> first | rfl | cases h

/-- The wires on a shore are the shared coordinates. -/
def wireCoordinate (right : Bool) : (A).TypedWire right ≃ Fin (rosterSharedSize D.shared right) :=
  (D.wire.subtypeEquiv (fun w => by rw [D.wire_shore w]; rfl)).trans (sideCoordinate right)

/-- The roster wire number of a typed wire is the wire coordinate on its own shore. -/
theorem wireCoordinate_read (right : Bool) (w : (A).TypedWire right) :
    (D.wire w.val).elim (fun i => (false,i.val)) (fun i => (true,i.val)) =
      (right,(D.wireCoordinate right w).val) :=
  sideCoordinate_read right ⟨D.wire w.val,(D.wire_shore w.val).trans w.property⟩

private theorem localNumbers_injective (c : C) :
    Function.Injective (localSocketNumber (graph := ((A).input c).graph.val)) := by
  rintro (i|i) (j|j) equal
  · exact congrArg Sum.inl (Fin.ext (congrArg Prod.snd equal))
  · exact (Bool.false_ne_true (congrArg Prod.fst equal)).elim
  · exact (Bool.false_ne_true (congrArg Prod.fst equal).symm).elim
  · exact congrArg Sum.inr (Fin.ext (congrArg Prod.snd equal))

theorem mem_literalPorts (c : C) (v : (A).Local c) :
    localSocketNumber v ∈ (D.literalTemplate c).2.1 ↔ v ∈ Set.range ((A).ports c) := by
  change localSocketNumber v ∈ List.ofFn (localSocketNumber ∘ (pieces c).gadget.ports) ↔ _
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i,read⟩
    refine ⟨(pieces c).order i,?_⟩
    change (pieces c).gadget.ports ((pieces c).order.symm ((pieces c).order i)) = v
    rw [Equiv.symm_apply_apply]
    exact localNumbers_injective (seam := seam) (side := side) (pieces := pieces) c read
  · rintro ⟨p,rfl⟩
    exact ⟨(pieces c).order.symm p,rfl⟩

/-- Decode the local vertex at a private row on the indicated shore. -/
structure PrivateRowChart (D : NativeSeamRosterNames seam side pieces) (c : C) (entry : TemplateOccurrence P) (right : Bool) where
  coordinate : (A).TypedPrivate right c ≃ {v : Fin (entry.capacity right) // (right,v.val) ∉ entry.2.1}
  oldVertex : ∀ v, localSocketNumber v.val.val = (right,(coordinate v).val.val)

def privateChartLiteral (c : C) (right : Bool) : D.PrivateRowChart c (D.literalTemplate c) right := by
  let reorder : (A).TypedPrivate right c ≃
      {v : {v : (A).Local c // shoreSide v = right} // v.val ∉ Set.range ((A).ports c)} :=
    { toFun := fun v => ⟨⟨v.val.val,v.property⟩,v.val.property⟩
      invFun := fun v => ⟨⟨v.val.val,v.property⟩,v.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let name : {v : (A).Local c // shoreSide v = right} ≃ Fin ((D.literalTemplate c).capacity right) :=
    sideCoordinate right
  have off (v : {v : (A).Local c // shoreSide v = right}) :
      v.val ∉ Set.range ((A).ports c) ↔ (right,(name v).val) ∉ (D.literalTemplate c).2.1 := by
    have code : localSocketNumber v.val = (right,(name v).val) := sideCoordinate_read right v
    rw [← code,D.mem_literalPorts c v.val]
  refine ⟨reorder.trans (name.subtypeEquiv off),fun v => ?_⟩
  exact sideCoordinate_read right ⟨v.val.val,v.property⟩

/-- The private row chart of a coupon. -/
def privateRowChart (c : C) (right : Bool) :
    D.PrivateRowChart c (D.rows.get (D.rowCoupon.symm c)) right := by
  rw [D.row_read_at c]
  exact D.privateChartLiteral c right

/-- The private vertices on a shore are the private coordinates. -/
def privateCoordinate (right : Bool) : ((c : C) × (A).TypedPrivate right c) ≃ RosterPrivateVertex P D.rows right :=
  Equiv.sigmaCongr D.rowCoupon.symm (fun c => (D.privateRowChart c right).coordinate)

/-- The explicit numbering of the assembled vertices on one shore. -/
def shoreNumber (right : Bool) : {v : (A).Vertex // (A).vertexSide v = right} ≃
    Fin (rosterShoreSize P D.shared D.rows right) :=
  ((A).shoreSplit right).symm.trans ((D.wireCoordinate right).sumCongr (D.privateCoordinate right) |>.trans
    (rosterShoreNumbering P D.shared D.rows right))

/-- The shore number of a wire is its wire coordinate. -/
theorem shoreNumber_wire (right : Bool) (w : (A).TypedWire right) :
    (D.shoreNumber right ⟨.inl w.val,w.property⟩).val = (D.wireCoordinate right w).val :=
  rosterShoreNumbering_shared P D.shared D.rows right (D.wireCoordinate right w)

/-- Private vertices are written at their shore numbers. -/
theorem shoreNumber_private_written (right : Bool) (c : C) (v : (A).TypedPrivate right c) :
    writtenTemplateAddress D.layout (D.rowCoupon.symm c).val right
        ((D.privateRowChart c right).coordinate v).val.val =
      some (D.shoreNumber right ⟨.inr ⟨c,v.val⟩,v.property⟩).val :=
  rosterShoreNumbering_private_written P D.shared D.rows right (D.privateCoordinate right ⟨c,v⟩)

/-- The assembled name read at an original local vertex. -/
def localAddress (c : C) (v : (A).Local c) : ℕ :=
  (D.shoreNumber (shoreSide v) ⟨(A).vertex c v,(A).vertex_side c v⟩).val

private abbrev templateAddress (c : C) :=
  NativeRailPiece.vertexAddress ((A).input c) ((A).ports c) (fun p => (D.socketAddress c p).2)
    (fun v => TemplateAddresses.privateAtLocal ((A).input c) (D.request c) v.val)

private theorem address_written (c : C) (v : (A).Local c) :
    writtenTemplateAddress D.layout (D.rowCoupon.symm c).val (localSocketNumber v).1 (localSocketNumber v).2 =
      some (D.templateAddress c v) := by
  unfold writtenTemplateAddress
  rw [D.layout_piece]
  cases v with
  | inl i =>
    change (List.ofFn fun j => D.templateAddress c (.inl j))[i.val]? = _
    rw [List.getElem?_ofFn,dite_eq_left i.isLt]
  | inr i =>
    change (List.ofFn fun j => D.templateAddress c (.inr j))[i.val]? = _
    rw [List.getElem?_ofFn,dite_eq_left i.isLt]

private theorem templateAddress_eq (c : C) (v : (A).Local c) :
    D.templateAddress c v = D.localAddress c v := by
  obtain ⟨p|q,rfl⟩ := (SymPlGH.orderedPortVertexEquiv ((A).ports c)).surjective v
  · rw [SymPlGH.orderedPortVertexEquiv_port]
    let right := shoreSide ((A).ports c p)
    let w : (A).TypedWire right := ⟨seam c p,((A).type_agrees c p).symm⟩
    have same : (⟨(A).vertex c ((A).ports c p),(A).vertex_side c ((A).ports c p)⟩ :
      {v : (A).Vertex // (A).vertexSide v = right}) = ⟨.inl w.val,w.property⟩ :=
      Subtype.ext ((A).vertex_port c p)
    unfold templateAddress localAddress
    rw [NativeRailPiece.vertexAddress_port,same,D.shoreNumber_wire]
    exact congrArg Prod.snd (D.wireCoordinate_read right w)
  · rw [SymPlGH.orderedPortVertexEquiv_private]
    let right := shoreSide q.val
    let old : (A).TypedPrivate right c := ⟨q,rfl⟩
    have same : (⟨(A).vertex c q.val,(A).vertex_side c q.val⟩ : {v : (A).Vertex // (A).vertexSide v = right}) =
        ⟨.inr ⟨c,old.val⟩,old.property⟩ := Subtype.ext ((A).vertex_private c q)
    have literal := D.address_written c q.val
    have oldNumber := (D.privateRowChart c right).oldVertex old
    change localSocketNumber q.val = _ at oldNumber
    rw [oldNumber] at literal
    have written := D.shoreNumber_private_written right c old
    unfold localAddress
    rw [same]
    exact Option.some.inj (literal.symm.trans written)

/-- The numbered rail piece of a coupon. -/
def numberedPiece (c : C) : NativeRailPiece :=
  ofFielded P ((List.ofFn (D.localAddress c ∘ Sum.inl),List.ofFn (D.localAddress c ∘ Sum.inr)),(A).input c)

/-- The layout entry at the row of coupon `c` is the numbered piece of `c`. -/
theorem layout_piece_numbered (c : C) :
    D.layout.2[(D.rowCoupon.symm c).val]? = some (D.numberedPiece c) := by
  refine (D.layout_piece c).trans (congrArg some ?_)
  unfold fromPortAddresses numberedPiece
  apply congrArg (fun pair => ofFielded P (pair,(A).input c))
  apply Prod.ext
  · change List.ofFn _ = List.ofFn _
    exact congrArg List.ofFn (funext fun v => D.templateAddress_eq c (.inl v))
  · change List.ofFn _ = List.ofFn _
    exact congrArg List.ofFn (funext fun v => D.templateAddress_eq c (.inr v))

/-- The layout has one piece per row. -/
theorem layout_length : D.layout.2.length = D.rows.length := by
  unfold layout
  rw [templateRosterProgram_run]
  exact List.length_mapIdx

/-- The layout lists the numbered pieces of the coupons in row order. -/
theorem layout_numberedPieces : D.layout.2 = List.ofFn (D.numberedPiece ∘ D.rowCoupon) := by
  apply List.ext_getElem (D.layout_length.trans List.length_ofFn.symm)
  intro i inside _
  let j : Fin D.rows.length := ⟨i,D.layout_length ▸ inside⟩
  have written := D.layout_piece_numbered (D.rowCoupon j)
  rw [Equiv.symm_apply_apply] at written
  rw [List.getElem_ofFn]
  exact Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans written)

end NativeSeamRosterNames
end SymPlGH.TwoSorted
