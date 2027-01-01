module

public import SymPlGH.Problem.HolantNetworkSlots

/-!
# The measured host of the gate network of a plane code

The spoke system steps to the next port at a gate (`spokeSystem_left_gate`)
and exchanges the two ends of a Holant edge at its variable. With no extra base
edges, the printed incidence graph has exactly these rows
(`spokeRows`); its rotation system is the spoke system, of Euler measure zero
for a plane code, so the measured host drawing exists and the compiled code is
plane (`network_planarValid`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.FixedGadgetNetwork
open PlanarHom.PlanarityLRRealization PlanarHom.MultiGraph.Kasteleyn
open SymPlGH.OrderedGateFamily SymPlGH.Statement SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Bridge
open SymPlGH.Bridge.RotationContour
open scoped Classical

variable (code : RawCode)
variable (leftCount : ∀ x : Fin code.edgeCount, (sidePorts code.left).count x = 1)
variable (rightCount : ∀ x : Fin code.edgeCount, (sidePorts code.right).count x = 1)

/-- The raw rotation moves each row port to the next port of the row. -/
theorem rawRotation_row (side : Bool) (r : ℕ) (hr : r < (if side then code.right else code.left).length)
    (i : ℕ) (hi : i < (if side then code.right else code.left)[r].ports.length) :
    (rawIncidenceRotationRows code leftCount rightCount).rotation
        ((if side then code.right else code.left)[r].ports[i], side) =
      ((if side then code.right else code.left)[r].ports[(i + 1) %
        (if side then code.right else code.left)[r].ports.length]'(Nat.mod_lt _ (by omega)), side) := by
  let R := rawIncidenceRotationRows code leftCount rightCount
  let v : Fin code.left.length ⊕ Fin code.right.length :=
    if h : side then .inr ⟨r, by simpa [h] using hr⟩ else .inl ⟨r, by simpa [h] using hr⟩
  have row : R.row v = (if side then code.right else code.left)[r].ports.map (fun e => (e, side)) := by
    cases side <;> rfl
  have mem : ((if side then code.right else code.left)[r].ports[i], side) ∈ R.row v := by
    rw [row]; exact List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩
  have host := (R.mem v _).mp mem
  rw [RotationRows.rotation_apply, host, row]
  have nd : ((if side then code.right else code.left)[r].ports.map (fun e => (e, side))).Nodup := by
    rw [← row]; exact R.nodup v
  have := List.formPerm_apply_getElem _ nd i (by simpa using hi)
  simpa using this

/-- The rotation of `Fin n` sends `i` to `(i + 1) mod n`. -/
theorem finRotate_val {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  rcases n with _ | n
  · exact i.elim0
  · rw [finRotate_apply, Fin.val_add]
    simp

variable {b L Rn : ℕ} {arL : Fin L → ℕ} {arR : Fin Rn → ℕ}
variable (TL : (i : Fin L) → DrawnTemplate b (arL i)) (TR : (i : Fin Rn) → DrawnTemplate b (arR i))
variable (shift : ℕ) (extra : List (ℕ × ℕ × ℕ))
variable (fits : Fits arL arR code)
variable (extraValid : ∀ x ∈ extra, x.1 < shift + code.edgeCount ∧ x.2.1 < shift + code.edgeCount ∧ x.2.2 < b)

/-- The rotation of the code at a gate is the next printed port. -/
theorem slotDart_rotate (g : Fin (net L shift extra code).gates.length)
    (i : Fin (arity (family arL arR TL TR) (net L shift extra code) (valid TL TR shift extra code fits extraValid) g)) :
    slotDart TL TR shift extra code fits extraValid ⟨g, finRotate _ i⟩ =
      (rawIncidenceRotationRows code leftCount rightCount).rotation
        (slotDart TL TR shift extra code fits extraValid ⟨g, i⟩) := by
  have hl := gates_length (L := L) shift extra code
  have ar := arity_eq TL TR shift extra code fits extraValid g
  by_cases h : g.val < code.left.length
  · have row := gateRow_left shift extra code g h
    have hi : i.val < code.left[g.val].ports.length := by rw [← row, ← ar]; exact i.isLt
    have base : slotDart TL TR shift extra code fits extraValid ⟨g, i⟩ = (code.left[g.val].ports[i.val], false) := by
      refine Prod.ext (Fin.ext ?_) ?_
      · rw [slotDart_fst]; simp only [row]
      · simp [slotDart, gateSide, h]
    have := rawRotation_row code leftCount rightCount false g.val h i.val hi
    simp only [Bool.false_eq_true, ite_false] at this
    rw [base, this]
    refine Prod.ext (Fin.ext ?_) ?_
    · rw [slotDart_fst]; simp only [row, finRotate_val, ar]
    · simp [slotDart, gateSide, h]
  · have row := gateRow_right shift extra code g h
    have hr : g.val - code.left.length < code.right.length := by have := g.isLt; omega
    have hi : i.val < code.right[g.val - code.left.length].ports.length := by rw [← row, ← ar]; exact i.isLt
    have base : slotDart TL TR shift extra code fits extraValid ⟨g, i⟩ =
        (code.right[g.val - code.left.length].ports[i.val], true) := by
      refine Prod.ext (Fin.ext ?_) ?_
      · rw [slotDart_fst]; simp only [row]
      · simp [slotDart, gateSide]; omega
    have := rawRotation_row code leftCount rightCount true _ hr i.val hi
    simp only [ite_true] at this
    rw [base, this]
    refine Prod.ext (Fin.ext ?_) ?_
    · rw [slotDart_fst]; simp only [row, finRotate_val, ar]
    · simp [slotDart, gateSide]; omega

/-- The spoke system rotates the ports of each gate. -/
theorem spokeSystem_left_gate (g : Fin (net L shift extra code).gates.length)
    (i : Fin (arity (family arL arR TL TR) (net L shift extra code) (valid TL TR shift extra code fits extraValid) g)) :
    (spokeSystem TL TR shift extra code fits extraValid leftCount rightCount).left (⟨g, i⟩, false) =
      (⟨g, finRotate _ i⟩, false) := by
  rw [spokeSystem_left_false, ← slotDart_rotate code leftCount rightCount TL TR shift extra fits extraValid]
  exact Prod.ext ((slotEquiv TL TR shift extra code fits extraValid leftCount rightCount).symm_apply_apply _) rfl

/-! ### The rows of the network without extra edges -/

variable (L)


/-- The gate family of the code. -/
abbrev Tf := family arL arR TL TR

/-- The gate network with no extra edges. -/
abbrev net0 := net L shift [] code

/-- The validity of the network with no extra edges. -/
abbrev valid0 := valid TL TR shift [] code fits (by simp)

/-- The slot equivalence of the network with no extra edges. -/
abbrev E0 := slotEquiv TL TR shift [] code fits (by simp) leftCount rightCount

/-- The incidence graph printed by the network without extra edges. -/
abbrev printed0 := printedIncidence (Tf L TL TR) (net0 code L shift) (valid0 code L TL TR shift fits)

/-- The two spoke darts at the variable of a Holant edge. -/
def variableRow (v : Fin (net0 code L shift).base.vertices) :
    List (Dart (Incidence (Fin (net0 code L shift).base.edges.length) (Fin (net0 code L shift).gates.length)
      (arity (Tf L TL TR) (net0 code L shift) (valid0 code L TL TR shift fits)))) :=
  if h : shift ≤ v.val then
    [(.inr ((E0 code leftCount rightCount L TL TR shift fits).symm (⟨v.val - shift, by
        have := v.isLt; simp [network] at this; omega⟩, false)), true),
     (.inr ((E0 code leftCount rightCount L TL TR shift fits).symm (⟨v.val - shift, by
        have := v.isLt; simp [network] at this; omega⟩, true)), true)]
  else []

/-- The `true` dart at slot `s` has host the printed port of the slot, as a left vertex. -/
theorem host_true (s : Slots TL TR shift [] code fits (by simp)) :
    ((printed0 code L TL TR shift fits).dartPair (.inr s, true)).1 =
      .inl (printedPorts (Tf L TL TR) (net0 code L shift) (valid0 code L TL TR shift fits) s.1 s.2) := rfl

/-- The `false` dart at slot `s` has host the slot's first component, as a right vertex. -/
theorem host_false (s : Slots TL TR shift [] code fits (by simp)) :
    ((printed0 code L TL TR shift fits).dartPair (.inr s, false)).1 = .inr s.1 := rfl

/-- Every slot is the inverse image of its slot dart. -/
theorem slot_eq_symm (s : Slots TL TR shift [] code fits (by simp)) :
    s = (E0 code leftCount rightCount L TL TR shift fits).symm
      (slotDart TL TR shift [] code fits (by simp) s) :=
  ((E0 code leftCount rightCount L TL TR shift fits).symm_apply_apply s).symm

/-- The variable row of a vertex consists of the slots printed at that vertex. -/
theorem mem_variableRow (v : Fin (net0 code L shift).base.vertices) (s : Slots TL TR shift [] code fits (by simp))
    (c : Bool) :
    ((.inr s, c) ∈ variableRow code leftCount rightCount L TL TR shift fits v) ↔
      c = true ∧ (printedPorts (Tf L TL TR) (net0 code L shift) (valid0 code L TL TR shift fits) s.1 s.2) = v := by
  have pp := printedPorts_eq TL TR shift [] code fits (by simp) s.1 s.2
  unfold variableRow
  split_ifs with h
  · constructor
    · intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Sum.inr.injEq] at hm
      rcases hm with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ <;>
      · refine ⟨rfl, Fin.ext ?_⟩
        rw [pp]
        subst hs
        change shift + ((slotDart TL TR shift [] code fits (by simp)
          ((E0 code leftCount rightCount L TL TR shift fits).symm _)).1).val = v.val
        rw [← slotEquiv_apply TL TR shift [] code fits (by simp) leftCount rightCount, Equiv.apply_symm_apply]
        simp only
        omega
    · rintro ⟨rfl, hv⟩
      have he : (slotDart TL TR shift [] code fits (by simp) s).1 =
          ⟨v.val - shift, by have := v.isLt; simp [network] at this; omega⟩ := by
        have hv' := congrArg Fin.val hv
        rw [pp] at hv'
        apply Fin.ext
        show (slotEdge TL TR shift [] code fits (by simp) s.1 s.2).val = v.val - shift
        omega
      have := slot_eq_symm code leftCount rightCount L TL TR shift fits s
      have hd : slotDart TL TR shift [] code fits (by simp) s =
          (⟨v.val - shift, by have := v.isLt; simp [network] at this; omega⟩,
            (slotDart TL TR shift [] code fits (by simp) s).2) := Prod.ext he rfl
      rw [hd] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Sum.inr.injEq, and_true]
      cases hside : (slotDart TL TR shift [] code fits (by simp) s).2
      · left; rw [this, hside]
      · right; rw [this, hside]
  · simp only [List.not_mem_nil, false_iff, not_and]
    intro _ hv
    apply h
    rw [← hv, pp]; omega

/-- **The rows of the printed incidence graph**: gates list their ports in
order; a variable lists its two spoke ends. -/
def spokeRows : RotationRows (printed0 code L TL TR shift fits) where
  row
    | .inl v => variableRow code leftCount rightCount L TL TR shift fits v
    | .inr g => List.ofFn fun i => (.inr ⟨g, i⟩, false)
  nodup := by
    rintro (v | g)
    · change (variableRow code leftCount rightCount L TL TR shift fits v).Nodup
      unfold variableRow
      split_ifs
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          not_false_eq_true, and_true, Prod.mk.injEq, Sum.inr.injEq]
        intro h
        have := congrArg Prod.snd ((E0 code leftCount rightCount L TL TR shift fits).symm.injective h)
        simp at this
      · exact List.nodup_nil
    · rw [List.nodup_ofFn]
      intro i j h
      simpa using h
  mem := by
    rintro (v | g) ⟨x | s, c⟩
    · exact x.elim0
    · cases c
      · simp only [mem_variableRow, Bool.false_eq_true, false_and, false_iff]
        rw [host_false]; exact Sum.inr_ne_inl
      · simp only [mem_variableRow, true_and]
        rw [host_true]; exact ⟨fun h => congrArg Sum.inl h, fun h => Sum.inl_injective h⟩
    · exact x.elim0
    · simp only [List.mem_ofFn]
      cases c
      · rw [host_false]
        constructor
        · rintro ⟨i, hi⟩; cases hi; rfl
        · intro h; cases h; exact ⟨s.2, rfl⟩
      · rw [host_true]
        simp only [reduceCtorEq, iff_false, not_exists]
        intro i hi; cases hi

/-- The spoke darts of the printed incidence graph without extra edges. -/
def spokeDartEquiv0 :
    Dart (Incidence (Fin (net0 code L shift).base.edges.length) (Fin (net0 code L shift).gates.length)
      (arity (Tf L TL TR) (net0 code L shift) (valid0 code L TL TR shift fits))) ≃
      Slots TL TR shift [] code fits (by simp) × Bool where
  toFun x := match x with
    | (.inl z, _) => z.elim0
    | (.inr s, c) => (s, c)
  invFun y := (.inr y.1, y.2)
  left_inv x := by rcases x with ⟨z | s, c⟩; exact z.elim0; rfl
  right_inv y := rfl

/-- The cyclic permutation of a two-element list swaps its elements. -/
theorem formPerm_pair {α : Type} [DecidableEq α] (x y : α) :
    [x, y].formPerm x = y ∧ [x, y].formPerm y = x := by
  simp [List.formPerm_cons_cons, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- The cyclic permutation of an injective tuple sends each entry to the next. -/
theorem formPerm_ofFn_apply {α : Type} [DecidableEq α] {n : ℕ} (f : Fin n → α) (hf : Function.Injective f)
    (i : Fin n) : (List.ofFn f).formPerm (f i) = f (finRotate n i) := by
  have nd : (List.ofFn f).Nodup := List.nodup_ofFn.mpr hf
  have := List.formPerm_apply_getElem _ nd i.val (by simp)
  simp only [List.getElem_ofFn, List.length_ofFn] at this
  rw [this]
  congr 1
  exact Fin.ext (finRotate_val i).symm

/-- **The rows of the printed incidence graph are the spoke system.** -/
def spokeRowsIso : (rotationSystem (spokeRows code leftCount rightCount L TL TR shift fits)).Isomorphism
    (spokeSystem TL TR shift [] code fits (by simp) leftCount rightCount) where
  pointEquiv := spokeDartEquiv0 code L TL TR shift fits
  left_commutes x := by
    rcases x with ⟨z | ⟨g, i⟩, c⟩
    · exact z.elim0
    cases c
    · change spokeDartEquiv0 code L TL TR shift fits
          ((List.ofFn fun j => ((.inr ⟨g, j⟩ : Incidence _ _ _), false)).formPerm (.inr ⟨g, i⟩, false)) = _
      rw [formPerm_ofFn_apply (fun j => ((.inr ⟨g, j⟩ : Incidence _ _ _), false))
        (fun j j' h => by simpa using h)]
      exact (spokeSystem_left_gate code leftCount rightCount TL TR shift [] fits (by simp) g i).symm
    · let s : Slots TL TR shift [] code fits (by simp) := ⟨g, i⟩
      let v := printedPorts (Tf L TL TR) (net0 code L shift) (valid0 code L TL TR shift fits) g i
      change spokeDartEquiv0 code L TL TR shift fits
          ((variableRow code leftCount rightCount L TL TR shift fits v).formPerm (.inr s, true)) = _
      have pp := printedPorts_eq TL TR shift [] code fits (by simp) g i
      have hv : shift ≤ v.val := by simp only [v, pp]; omega
      have he : (⟨v.val - shift, by have := v.isLt; simp [network] at this; omega⟩ : Fin code.edgeCount) =
          (slotDart TL TR shift [] code fits (by simp) s).1 := by
        apply Fin.ext; show v.val - shift = (slotEdge TL TR shift [] code fits (by simp) g i).val
        simp only [v, pp]; omega
      unfold variableRow
      rw [dite_eq_left hv]
      change _ = (spokeSystem TL TR shift [] code fits (by simp) leftCount rightCount).left (s, true)
      rw [spokeSystem_left_true]
      have hs := slot_eq_symm code leftCount rightCount L TL TR shift fits s
      have ne : (E0 code leftCount rightCount L TL TR shift fits).symm
            ((slotDart TL TR shift [] code fits (by simp) s).1, false) ≠
          (E0 code leftCount rightCount L TL TR shift fits).symm
            ((slotDart TL TR shift [] code fits (by simp) s).1, true) := by
        intro h; simpa using (E0 code leftCount rightCount L TL TR shift fits).symm.injective h
      simp only [he]
      cases hside : (slotDart TL TR shift [] code fits (by simp) s).2
      · have hs' : s = (E0 code leftCount rightCount L TL TR shift fits).symm
            ((slotDart TL TR shift [] code fits (by simp) s).1, false) := by
          conv_lhs => rw [hs]
          rw [show slotDart TL TR shift [] code fits (by simp) s =
            ((slotDart TL TR shift [] code fits (by simp) s).1, false) from Prod.ext rfl hside]
        rw [show ((Sum.inr s : Incidence _ _ _), true) = ((.inr ((E0 code leftCount rightCount L TL TR shift fits).symm
            ((slotDart TL TR shift [] code fits (by simp) s).1, false)) : Incidence _ _ _), true) by rw [← hs'],
          (formPerm_pair _ _).1]
        simp [spokeDartEquiv0, reversePerm, hside]
      · have hs' : s = (E0 code leftCount rightCount L TL TR shift fits).symm
            ((slotDart TL TR shift [] code fits (by simp) s).1, true) := by
          conv_lhs => rw [hs]
          rw [show slotDart TL TR shift [] code fits (by simp) s =
            ((slotDart TL TR shift [] code fits (by simp) s).1, true) from Prod.ext rfl hside]
        rw [show ((Sum.inr s : Incidence _ _ _), true) = ((.inr ((E0 code leftCount rightCount L TL TR shift fits).symm
            ((slotDart TL TR shift [] code fits (by simp) s).1, true)) : Incidence _ _ _), true) by rw [← hs'],
          (formPerm_pair _ _).2]
        simp [spokeDartEquiv0, reversePerm, hside]
  right_commutes x := by
    rcases x with ⟨z | s, c⟩
    · exact z.elim0
    rw [spokeSystem_right]
    rfl

/-- For a plane code, the rotation system of the spoke rows has planar Euler measure `0`. -/
theorem spokeRows_plane (plane : code.IsPlane) :
    (rotationSystem (spokeRows code leftCount rightCount L TL TR shift fits)).planarEulerMeasure = 0 := by
  rw [(spokeRowsIso code leftCount rightCount L TL TR shift fits).planarEulerMeasure_eq]
  exact spokeSystem_planarEulerMeasure TL TR shift [] code fits (by simp) leftCount rightCount plane

include fits leftCount rightCount in
/-- **The compiled network of a plane code without extra edges is plane.** -/
theorem network_planarValid (plane : code.IsPlane) :
    (compile (templates (Tf L TL TR)) (net0 code L shift)).PlanarValid b 0 := by
  obtain ⟨D⟩ := exists_hostDrawing_of_rotation (Tf L TL TR) (net0 code L shift) (valid0 code L TL TR shift fits)
    (spokeRows code leftCount rightCount L TL TR shift fits)
    (spokeRows_plane code leftCount rightCount L TL TR shift fits plane) (fun g => rfl)
  exact compile_planarValid _ _ _ D

end SymPlGH.HolantNetwork
