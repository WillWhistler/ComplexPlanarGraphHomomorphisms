module

public import SymPlGH.Problem.NativeSeam.NativeSeamRosterIncidence
public import SymPlGH.Problem.NativeSeam.NativeSeamCurrentCertification
public import SymPlGH.Problem.BlackFace.BlackFaceNativeCertifiedRail

/-!
# Residue currents at the deterministic roster addresses

The written degree and the retained marks at an address count
precisely the old vertices in that seam fibre. The original
paired port balance and the legality of each private vertex
therefore certify the deterministically numbered query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamRosterNames

open PlanarHom.MultiGraph SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeRailPlacement
open scoped BigOperators Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {C Wire : Type} {Port : C → Type}
    {seam : ∀ c, Port c → Wire} {side : Wire → Bool}
    {pieces : ∀ c, NativeOrderedRailPiece R (Port c) (side ∘ seam c)}
    (D : NativeSeamRosterNames seam side pieces)

local notation "A" => NativeSeamGraph.ofOrderedPieces seam side pieces

private def locate {n : ℕ} (holds : Fin n → Prop) : Option (Fin n) :=
  if nonempty : ∃ u, holds u then some (Classical.choose nonempty) else none

private theorem locate_exact {n : ℕ} (holds : Fin n → Prop)
    (unique : ∀ u v, holds u → holds v → u = v) (i : Fin n) :
    holds i ↔ some i = locate holds := by
  unfold locate
  split
  · rename_i nonempty
    rw [Option.some_inj]
    exact ⟨fun yes => unique i _ yes (Classical.choose_spec nonempty),
      fun same => same ▸ Classical.choose_spec nonempty⟩
  · rename_i empty
    exact ⟨fun yes => (empty ⟨i,yes⟩).elim,fun same => (Option.some_ne_none i same).elim⟩

private theorem sum_located {n : ℕ} {H : Type} [AddCommMonoid H]
    (holds : Fin n → Prop) [DecidablePred holds] (unique : ∀ u v, holds u → holds v → u = v) (value : Fin n → H) :
    (locate holds).elim 0 value = ∑ i, if holds i then value i else 0 := by
  simp only [locate_exact holds unique]
  cases locate holds <;> simp

private theorem left_piece_current (injectiveSeams : ∀ c : C, Function.Injective (seam c)) (v : {x : (A).Vertex // (A).vertexSide x = false}) (c : C) :
    localCurrent R.leftOrder (encodedMarkGrade R.left_grade) false (D.leftNumber v).val (D.numberedPiece c) =
      ∑ i : Fin ((A).input c).graph.val.leftVertices,
        if (A).vertex c (.inl i) = v.val then (R.vertexCurrent ((A).input c) (.inl i)).1 else 0 := by
  let holds (i : Fin ((A).input c).graph.val.leftVertices) := (A).vertex c (.inl i) = v.val
  have one (i j : Fin ((A).input c).graph.val.leftVertices) (hi : holds i) (hj : holds j) : i = j :=
    Sum.inl.inj ((A).vertex_injective_of_seams c (injectiveSeams c) (hi.trans hj.symm))
  have address (i : Fin ((A).input c).graph.val.leftVertices) :
      D.localAddress c (.inl i) = (D.leftNumber v).val ↔ holds i := by
    let old : {x : (A).Vertex // (A).vertexSide x = false} := ⟨(A).vertex c (.inl i),(A).vertex_side c (.inl i)⟩
    change (D.leftNumber old).val = (D.leftNumber v).val ↔ old.val = v.val
    exact ⟨fun h => congrArg Subtype.val (D.leftNumber.injective (Fin.ext h)),
      fun h => congrArg (fun a => (D.leftNumber a).val) (Subtype.ext h)⟩
  exact (localCurrent_ofFielded_left R ((A).input c) (D.localAddress c ∘ Sum.inl) (D.localAddress c ∘ Sum.inr)
    (D.leftNumber v).val (locate holds) (fun i => (address i).trans (locate_exact holds one i))).trans
    (sum_located (fun i => (A).vertex c (.inl i) = v.val) one (fun i => (R.vertexCurrent ((A).input c) (.inl i)).1))

private theorem right_piece_current (injectiveSeams : ∀ c : C, Function.Injective (seam c)) (v : {x : (A).Vertex // (A).vertexSide x = true}) (c : C) :
    localCurrent R.rightOrder (encodedMarkGrade R.right_grade) true (D.rightNumber v).val (D.numberedPiece c) =
      ∑ i : Fin ((A).input c).graph.val.rightVertices,
        if (A).vertex c (.inr i) = v.val then (R.vertexCurrent ((A).input c) (.inr i)).2 else 0 := by
  let holds (i : Fin ((A).input c).graph.val.rightVertices) := (A).vertex c (.inr i) = v.val
  have one (i j : Fin ((A).input c).graph.val.rightVertices) (hi : holds i) (hj : holds j) : i = j :=
    Sum.inr.inj ((A).vertex_injective_of_seams c (injectiveSeams c) (hi.trans hj.symm))
  have address (i : Fin ((A).input c).graph.val.rightVertices) :
      D.localAddress c (.inr i) = (D.rightNumber v).val ↔ holds i := by
    let old : {x : (A).Vertex // (A).vertexSide x = true} := ⟨(A).vertex c (.inr i),(A).vertex_side c (.inr i)⟩
    change (D.rightNumber old).val = (D.rightNumber v).val ↔ old.val = v.val
    exact ⟨fun h => congrArg Subtype.val (D.rightNumber.injective (Fin.ext h)),
      fun h => congrArg (fun a => (D.rightNumber a).val) (Subtype.ext h)⟩
  exact (localCurrent_ofFielded_right R ((A).input c) (D.localAddress c ∘ Sum.inl) (D.localAddress c ∘ Sum.inr)
    (D.rightNumber v).val (locate holds) (fun i => (address i).trans (locate_exact holds one i))).trans
    (sum_located (fun i => (A).vertex c (.inr i) = v.val) one (fun i => (R.vertexCurrent ((A).input c) (.inr i)).2))

variable [Fintype C]

private theorem sum_pieces {H : Type} [AddCommMonoid H] (read : NativeRailPiece → H) :
    (D.layout.2.map read).sum = ∑ c, read (D.numberedPiece c) := by
  rw [D.layout_numberedPieces,List.map_ofFn,List.sum_ofFn]
  exact D.rowCoupon.sum_comp (read ∘ D.numberedPiece)

private theorem restrict_fibre_sum {H : Type} [AddCommMonoid H] (v : (A).Vertex)
    (read : ((c : C) × (A).Local c) → H) :
    (∑ c, ∑ p : (A).Local c, if (A).vertex c p = v then read ⟨c,p⟩ else 0) =
      ∑ p : (A).CurrentFibre v, read p.val := by
  rw [← Fintype.sum_sigma',← Finset.sum_filter]
  have sums := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset ((c : C) × (A).Local c)))
    (p := fun a => (A).vertex a.fst a.snd = v) read
  exact (by simpa only [Finset.subtype_univ] using sums.symm)

/-- The written left current of a vertex is the sum of the currents of its fibre. -/
theorem layoutCurrent_left (injectiveSeams : ∀ c : C, Function.Injective (seam c)) (v : {x : (A).Vertex // (A).vertexSide x = false}) :
    (D.layout.2.map (localCurrent R.leftOrder (encodedMarkGrade R.left_grade) false
      (D.leftNumber v).val)).sum =
      ∑ p : (A).CurrentFibre v.val, (R.vertexCurrent ((A).input p.val.1) p.val.2).1 := by
  rw [D.sum_pieces]
  rw [← restrict_fibre_sum (pieces := pieces) v.val (fun p => (R.vertexCurrent ((A).input p.1) p.2).1)]
  apply Finset.sum_congr rfl
  intro c _
  rw [D.left_piece_current injectiveSeams v c]
  rw [Fintype.sum_sum_type]
  have other : (∑ i : Fin ((A).input c).graph.val.rightVertices,
      if (A).vertex c (.inr i) = v.val then (R.vertexCurrent ((A).input c) (.inr i)).1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have impossible : (A).vertex c (.inr i) ≠ v.val := by
      intro equal
      have tag := congrArg ((A).vertexSide) equal
      rw [(A).vertex_side,v.property] at tag
      exact Bool.noConfusion tag
    rw [ite_eq_right impossible]
  rw [other,add_zero]

/-- The written right current of a vertex is the sum of the currents of its fibre. -/
theorem layoutCurrent_right (injectiveSeams : ∀ c : C, Function.Injective (seam c)) (v : {x : (A).Vertex // (A).vertexSide x = true}) :
    (D.layout.2.map (localCurrent R.rightOrder (encodedMarkGrade R.right_grade) true
      (D.rightNumber v).val)).sum =
      ∑ p : (A).CurrentFibre v.val, (R.vertexCurrent ((A).input p.val.1) p.val.2).2 := by
  rw [D.sum_pieces]
  rw [← restrict_fibre_sum (pieces := pieces) v.val (fun p => (R.vertexCurrent ((A).input p.1) p.2).2)]
  apply Finset.sum_congr rfl
  intro c _
  rw [D.right_piece_current injectiveSeams v c]
  rw [Fintype.sum_sum_type]
  have other : (∑ i : Fin ((A).input c).graph.val.leftVertices,
      if (A).vertex c (.inl i) = v.val then (R.vertexCurrent ((A).input c) (.inl i)).2 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have impossible : (A).vertex c (.inl i) ≠ v.val := by
      intro equal
      have tag := congrArg ((A).vertexSide) equal
      rw [(A).vertex_side,v.property] at tag
      exact Bool.noConfusion tag
    rw [ite_eq_right impossible]
  rw [other,zero_add]

omit [Fintype C] in
theorem markBounds_left :
    ∀ row ∈ D.layout.markRows false, ∀ mark ∈ row.2, mark < P.leftFields.length := by
  intro row member mark label
  obtain ⟨piece,present,fromPiece⟩ := List.mem_flatMap.mp member
  rw [D.layout_numberedPieces] at present
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp present
  change row ∈ markAddresses (D.numberedPiece (D.rowCoupon i)).1.1
    (D.numberedPiece (D.rowCoupon i)).2.2.1 at fromPiece
  rw [numberedPiece,markAddresses_left_ofFielded] at fromPiece
  obtain ⟨_,rfl⟩ := List.mem_ofFn.mp fromPiece
  obtain ⟨index,_,rfl⟩ := List.mem_map.mp label
  exact index.isLt

omit [Fintype C] in
theorem markBounds_right :
    ∀ row ∈ D.layout.markRows true, ∀ mark ∈ row.2, mark < P.rightFields.length := by
  intro row member mark label
  obtain ⟨piece,present,fromPiece⟩ := List.mem_flatMap.mp member
  rw [D.layout_numberedPieces] at present
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp present
  change row ∈ markAddresses (D.numberedPiece (D.rowCoupon i)).1.2
    (D.numberedPiece (D.rowCoupon i)).2.2.2 at fromPiece
  rw [numberedPiece,markAddresses_right_ofFielded] at fromPiece
  obtain ⟨_,rfl⟩ := List.mem_ofFn.mp fromPiece
  obtain ⟨index,_,rfl⟩ := List.mem_map.mp label
  exact index.isLt

omit [Fintype C] in
/-- Read the exact fielded graph of the numbered roster on its
original shore palette. The drawing may have open charged ports. -/
def layoutFielded (plane : (A).graph.Planar) : FieldedLayout P :=
  ⟨D.layout,⟨D.layout_valid,D.layout_isPlane plane⟩,D.markBounds_left,D.markBounds_right⟩

omit [Fintype C] in
/-- Keep the original exterior order at precisely the addresses
printed in the roster. -/
def layoutPorts {n : ℕ} (ports : Fin n ↪ (A).Vertex) :
    Fin n ↪ ShoreVertices D.layout.graph :=
  ports.trans D.layoutIncidence.vertex.toEmbedding

omit [Fintype C] in
/-- The literal shore and number of a shared socket. -/
theorem layoutWire_number (w : Wire) :
    localSocketNumber (D.layoutIncidence.vertex (.inl w)) =
      (D.wire w).elim (fun i => (false,i.val)) (fun i => (true,i.val)) := by
  rcases tag : side w with _ | _
  · change (A).vertexSide (.inl w) = false at tag
    change localSocketNumber (D.vertexNumber (.inl w)) = _
    rw [D.vertexNumber_left ⟨.inl w,tag⟩]
    change (false,(D.shoreNumber false ⟨.inl w,tag⟩).val) = _
    rw [D.shoreNumber_wire false (⟨w,tag⟩ : (A).TypedWire false)]
    exact (D.wireCoordinate_read false ⟨w,tag⟩).symm
  · change (A).vertexSide (.inl w) = true at tag
    change localSocketNumber (D.vertexNumber (.inl w)) = _
    rw [D.vertexNumber_right ⟨.inl w,tag⟩]
    change (true,(D.shoreNumber true ⟨.inl w,tag⟩).val) = _
    rw [D.shoreNumber_wire true (⟨w,tag⟩ : (A).TypedWire true)]
    exact (D.wireCoordinate_read true ⟨w,tag⟩).symm

/-- Certify the writer's exact numbered graph with the original
native drawing and compensated port currents. -/
theorem layout_legal (injectiveSeams : ∀ c : C, Function.Injective (seam c))
    (ends : ((c : C) × Port c) ≃ Wire × Bool)
    (names : ∀ c p, (ends ⟨c,p⟩).1 = seam c p)
    (balance : ∀ w, R.CurrentNeutral (side w) ((A).endCurrent ends R w false + (A).endCurrent ends R w true))
    (plane : (A).graph.Planar) : Legal R D.layout := by
  let law := fun c => (pieces c).legal_offSockets
  refine legal_of_balanced R D.layout ⟨D.layout_valid,D.layout_isPlane plane⟩
    D.markBounds_left D.markBounds_right ?_ ?_
  · intro number
    let v := D.leftNumber.symm number
    have current := D.layoutCurrent_left injectiveSeams v
    rw [D.leftNumber.apply_symm_apply number] at current
    have neutral := (A).currentFibre_neutral ends names R law balance v.val
    rw [v.property] at neutral
    change (∑ p : (A).CurrentFibre v.val, R.vertexCurrent ((A).input p.val.1) p.val.2).1 = 0 at neutral
    rw [current]
    exact (map_sum (AddMonoidHom.fst (ZMod R.leftOrder) (ZMod R.rightOrder))
      (fun p : (A).CurrentFibre v.val => R.vertexCurrent ((A).input p.val.1) p.val.2) Finset.univ).symm.trans neutral
  · intro number
    let v := D.rightNumber.symm number
    have current := D.layoutCurrent_right injectiveSeams v
    rw [D.rightNumber.apply_symm_apply number] at current
    have neutral := (A).currentFibre_neutral ends names R law balance v.val
    rw [v.property] at neutral
    change (∑ p : (A).CurrentFibre v.val, R.vertexCurrent ((A).input p.val.1) p.val.2).2 = 0 at neutral
    rw [current]
    exact (map_sum (AddMonoidHom.snd (ZMod R.leftOrder) (ZMod R.rightOrder))
      (fun p : (A).CurrentFibre v.val => R.vertexCurrent ((A).input p.val.1) p.val.2) Finset.univ).symm.trans neutral

end SymPlGH.TwoSorted.NativeSeamRosterNames
