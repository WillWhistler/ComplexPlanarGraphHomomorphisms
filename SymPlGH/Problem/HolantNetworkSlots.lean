module

public import SymPlGH.Problem.HolantNetwork
public import SymPlGH.Source.Permutation.PermutationSelectedSubdivisionEuler
public import SymPlGH.Source.Map.MapInvariantComponentPlanarity

/-!
# The slots of the gate network of a Holant code

Every slot of a gate is one occurrence of a Holant edge on one side of the
code, so the slots are numbered by the darts of the raw incidence map
(`slotEquiv`). The spoke darts of the printed incidence graph form the raw
incidence map with every edge subdivided once (`spokeSystem`); its Euler
measure is that of the code (`spokeSystem_planarEulerMeasure`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.FixedGadgetNetwork
open PlanarHom.PlanarityLRRealization
open SymPlGH.OrderedGateFamily SymPlGH.Statement SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Bridge
open scoped Classical

/-! ### Subdividing every edge keeps the Euler measure -/

/-- Subdividing every edge preserves planar Euler measure. -/
theorem subdivideAll_planarEulerMeasure {A : Type} [Fintype A] [DecidableEq A]
    (mate : Equiv.Perm A) (involutive : Function.Involutive mate) (fixedFree : ∀ d, mate d ≠ d)
    (rotate : Equiv.Perm A) :
    (eulerComponentSystem
        (selectedSubdivisionRotation (fun _ => true) mate (fun _ => rfl) rotate)
        (selectedSubdivisionMate (fun _ => true) mate (fun _ => rfl) involutive)).planarEulerMeasure =
      (eulerComponentSystem rotate mate).planarEulerMeasure := by
  have euler := selectedSubdivision_euler (fun _ : A => true) mate (fun _ => rfl) involutive rotate fixedFree
  have components := Nat.card_congr
    (selectedSubdivisionComponentEquiv (fun _ : A => true) mate (fun _ => rfl) involutive rotate)
  dsimp only at euler
  unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential PermutationSystem.componentCount
  simp only [eulerComponentSystem_left, eulerComponentSystem_right]
  rw [components]
  linarith

/-! ### Gates and rows -/

variable {b L Rn : ℕ} {arL : Fin L → ℕ} {arR : Fin Rn → ℕ}
variable (TL : (i : Fin L) → DrawnTemplate b (arL i)) (TR : (i : Fin Rn) → DrawnTemplate b (arR i))
variable (shift : ℕ) (extra : List (ℕ × ℕ × ℕ)) (code : RawCode)

/-- The gate network of a code. -/
abbrev net (L shift : ℕ) (extra : List (ℕ × ℕ × ℕ)) (code : RawCode) := network L shift extra code

/-- The gate network has one gate per vertex of the code. -/
theorem gates_length : (net L shift extra code).gates.length = code.left.length + code.right.length := by
  simp [network]

/-- For `r` below the number of left rows, the `r`-th gate of the network is the row gate of the
    `r`-th left row at offset `0`. -/
theorem gate_left (r : ℕ) (hr : r < code.left.length) (h : r < (net L shift extra code).gates.length) :
    (net L shift extra code).gates[r] = rowGate 0 shift code.left[r] := by
  simp only [network]
  rw [List.getElem_append_left (by simpa using hr), List.getElem_map]

/-- For `r` below the number of right rows, the gate at position (number of left rows) `+ r` is the
    row gate of the `r`-th right row at offset `L`. -/
theorem gate_right (r : ℕ) (hr : r < code.right.length)
    (h : code.left.length + r < (net L shift extra code).gates.length) :
    (net L shift extra code).gates[code.left.length + r] = rowGate L shift code.right[r] := by
  simp only [network]
  rw [List.getElem_append_right (by simp), List.getElem_map]
  simp

/-- The row of a gate. -/
def gateRow (g : Fin (net L shift extra code).gates.length) : Row code.edgeCount :=
  if h : g.val < code.left.length then code.left[g.val]
  else code.right[g.val - code.left.length]'(by
    have := g.isLt; have hl := gates_length (L := L) shift extra code; omega)

/-- The side of a gate: `false` on the left. -/
def gateSide (g : Fin (net L shift extra code).gates.length) : Bool := decide (code.left.length ≤ g.val)

/-- The ports of a gate are the shifted ports of its row. -/
theorem gate_ports (g : Fin (net L shift extra code).gates.length) :
    (net L shift extra code).gates[g].2 = (gateRow shift extra code g).ports.map fun x => shift + x.val := by
  unfold gateRow
  split_ifs with h
  · rw [show (net L shift extra code).gates[g] = (net L shift extra code).gates[g.val] from rfl,
      gate_left shift extra code g.val h]
    rfl
  · have hl := gates_length (L := L) shift extra code
    have hr : g.val - code.left.length < code.right.length := by
      have := g.isLt; omega
    have key := gate_right (L := L) shift extra code (g.val - code.left.length) hr (by have := g.isLt; omega)
    have key2 : (net L shift extra code).gates[g.val] = rowGate L shift code.right[g.val - code.left.length] := by
      convert key using 2; omega
    rw [show (net L shift extra code).gates[g] = (net L shift extra code).gates[g.val] from rfl, key2]
    rfl

variable (fits : Fits arL arR code)
variable (extraValid : ∀ x ∈ extra, x.1 < shift + code.edgeCount ∧ x.2.1 < shift + code.edgeCount ∧ x.2.2 < b)

/-- The validity of the gate network. -/
abbrev valid := network_valid TL TR shift extra code fits extraValid

/-- The arity of each gate is the arity of its vertex. -/
theorem arity_eq (g : Fin (net L shift extra code).gates.length) :
    arity (family arL arR TL TR) (net L shift extra code) (valid TL TR shift extra code fits extraValid) g =
      (gateRow shift extra code g).ports.length := by
  rw [← ports_length, gate_ports, List.length_map]

/-- The edge at a slot. -/
def slotEdge (g : Fin (net L shift extra code).gates.length)
    (i : Fin (arity (family arL arR TL TR) (net L shift extra code) (valid TL TR shift extra code fits extraValid) g)) :
    Fin code.edgeCount :=
  (gateRow shift extra code g).ports.get (Fin.cast (arity_eq TL TR shift extra code fits extraValid g) i)

/-- The printed ports of each gate are the ports of its vertex. -/
theorem printedPorts_eq (g : Fin (net L shift extra code).gates.length)
    (i : Fin (arity (family arL arR TL TR) (net L shift extra code) (valid TL TR shift extra code fits extraValid) g)) :
    (printedPorts (family arL arR TL TR) (net L shift extra code) (valid TL TR shift extra code fits extraValid) g i).val =
      shift + (slotEdge TL TR shift extra code fits extraValid g i).val := by
  unfold printedPorts slotEdge
  have fits' : i.val < (gateRow shift extra code g).ports.length :=
    (arity_eq TL TR shift extra code fits extraValid g) ▸ i.isLt
  simp only
  rw [List.getD_eq_getElem _ _ (by rw [gate_ports]; simpa using fits')]
  simp only [gate_ports, List.getElem_map, List.get_eq_getElem, Fin.val_cast]

/-- The slots of the gate network. -/
abbrev Slots := Slot (Fin (net L shift extra code).gates.length)
  (arity (family arL arR TL TR) (net L shift extra code) (valid TL TR shift extra code fits extraValid))

/-- The raw dart of a slot. -/
def slotDart (s : Slots TL TR shift extra code fits extraValid) : Dart code :=
  (slotEdge TL TR shift extra code fits extraValid s.1 s.2, gateSide shift extra code s.1)

/-- The vertex of the dart of a slot `(g, j)` is the `j`-th port of the row of gate `g`. -/
theorem slotDart_fst (s : Slots TL TR shift extra code fits extraValid) :
    (slotDart TL TR shift extra code fits extraValid s).1.val =
      (gateRow shift extra code s.1).ports[s.2.val]'((arity_eq TL TR shift extra code fits extraValid s.1) ▸ s.2.isLt) := by
  simp [slotDart, slotEdge]

/-- A gate with index below the number of left rows has as its row the left row of the same index. -/
theorem gateRow_left (g : Fin (net L shift extra code).gates.length) (h : g.val < code.left.length) :
    gateRow shift extra code g = code.left[g.val] := by
  simp [gateRow, h]

/-- A gate with index at least the number of left rows `l` has as its row the right row of index `g
    - l`. -/
theorem gateRow_right (g : Fin (net L shift extra code).gates.length) (h : ¬ g.val < code.left.length) :
    gateRow shift extra code g = code.right[g.val - code.left.length]'(by
      have := g.isLt; have hl := gates_length (L := L) shift extra code; omega) := by
  simp [gateRow, h]

/-- Two ports of a side with the same edge are the same port. -/
theorem port_unique {e : ℕ} (rows : List (Row e)) (count : ∀ x : Fin e, (sidePorts rows).count x = 1)
    (r r' : ℕ) (hr : r < rows.length) (hr' : r' < rows.length) (j j' : ℕ)
    (hj : j < rows[r].ports.length) (hj' : j' < rows[r'].ports.length)
    (same : rows[r].ports[j] = rows[r'].ports[j']) : r = r' ∧ j = j' := by
  have inj := (edgeAt_bijective rows count).1
  have := @inj ⟨⟨r, hr⟩, ⟨j, hj⟩⟩ ⟨⟨r', hr'⟩, ⟨j', hj'⟩⟩ (by simpa [edgeAt] using same)
  simp only [Sigma.mk.injEq, Fin.mk.injEq] at this
  obtain ⟨rfl, h⟩ := this
  exact ⟨rfl, by simpa using congrArg Fin.val (eq_of_heq h)⟩

variable (leftCount : ∀ x : Fin code.edgeCount, (sidePorts code.left).count x = 1)
variable (rightCount : ∀ x : Fin code.edgeCount, (sidePorts code.right).count x = 1)

include leftCount rightCount in
/-- The slot dart map is injective. -/
theorem slotDart_injective : Function.Injective (slotDart TL TR shift extra code fits extraValid) := by
  rintro ⟨g, i⟩ ⟨g', i'⟩ h
  have hside := congrArg Prod.snd h
  have hedge := congrArg (fun d => d.1.val) h
  simp only [slotDart, gateSide, decide_eq_decide] at hside
  simp only [slotDart_fst] at hedge
  have hl := gates_length (L := L) shift extra code
  have key : g.val = g'.val ∧ i.val = i'.val := by
    by_cases hg : g.val < code.left.length
    · have hg' : g'.val < code.left.length := by
        by_contra c; exact (not_le.mpr hg) (hside.mpr (not_lt.mp c))
      simp only [gateRow_left shift extra code g hg, gateRow_left shift extra code g' hg'] at hedge
      exact port_unique code.left leftCount _ _ hg hg' _ _ _ _ (Fin.ext hedge)
    · have hg' : ¬ g'.val < code.left.length := fun c => hg (by
        by_contra c'; exact (not_le.mpr c) (hside.mp (not_lt.mp c')))
      simp only [gateRow_right shift extra code g hg, gateRow_right shift extra code g' hg'] at hedge
      have := port_unique code.right rightCount _ _ _ _ _ _ _ _ (Fin.ext hedge)
      exact ⟨by omega, this.2⟩
  obtain ⟨hg, hi⟩ := key
  have : g = g' := Fin.ext hg
  subst this
  have : i = i' := Fin.ext hi
  subst this
  rfl

include leftCount rightCount in
/-- The slot dart map is surjective. -/
theorem slotDart_surjective : Function.Surjective (slotDart TL TR shift extra code fits extraValid) := by
  have hl := gates_length (L := L) shift extra code
  rintro ⟨x, side⟩
  cases side
  · obtain ⟨⟨r, j⟩, hx⟩ := (edgeAt_bijective code.left leftCount).2 x
    let g : Fin (net L shift extra code).gates.length := ⟨r.val, by have := r.isLt; omega⟩
    have hg : g.val < code.left.length := r.isLt
    have hlen : j.val < arity (family arL arR TL TR) (net L shift extra code)
        (valid TL TR shift extra code fits extraValid) g := by
      rw [arity_eq TL TR shift extra code fits extraValid, gateRow_left shift extra code g hg]; exact j.isLt
    refine ⟨⟨g, ⟨j.val, hlen⟩⟩, Prod.ext (Fin.ext ?_) ?_⟩
    · rw [slotDart_fst]
      simp only [gateRow_left shift extra code g hg]
      rw [← hx]; rfl
    · simp [slotDart, gateSide, g]
  · obtain ⟨⟨r, j⟩, hx⟩ := (edgeAt_bijective code.right rightCount).2 x
    let g : Fin (net L shift extra code).gates.length := ⟨code.left.length + r.val, by have := r.isLt; omega⟩
    have hg : ¬ g.val < code.left.length := by simp [g]
    have hlen : j.val < arity (family arL arR TL TR) (net L shift extra code)
        (valid TL TR shift extra code fits extraValid) g := by
      rw [arity_eq TL TR shift extra code fits extraValid, gateRow_right shift extra code g hg]; simp [g]
    refine ⟨⟨g, ⟨j.val, hlen⟩⟩, Prod.ext (Fin.ext ?_) ?_⟩
    · rw [slotDart_fst]
      simp only [gateRow_right shift extra code g hg]
      rw [← hx]; simp [g, edgeAt]
    · simp [slotDart, gateSide, g]

/-- **The slots are the darts of the raw incidence map.** -/
def slotEquiv : Slots TL TR shift extra code fits extraValid ≃ Dart code :=
  Equiv.ofBijective _ ⟨slotDart_injective TL TR shift extra code fits extraValid leftCount rightCount,
    slotDart_surjective TL TR shift extra code fits extraValid leftCount rightCount⟩

/-- The slot equivalence sends a slot to its slot dart. -/
@[simp] theorem slotEquiv_apply (s : Slots TL TR shift extra code fits extraValid) :
    slotEquiv TL TR shift extra code fits extraValid leftCount rightCount s =
      slotDart TL TR shift extra code fits extraValid s := rfl

/-- The raw incidence map with every edge subdivided once. -/
abbrev subdividedRaw : PermutationSystem (SubdividedDart (fun _ : Dart code => true)) :=
  eulerComponentSystem
    (selectedSubdivisionRotation (fun _ => true) (reversePerm (Fin code.edgeCount)) (fun _ => rfl)
      (rawIncidenceRotationRows code leftCount rightCount).rotation)
    (selectedSubdivisionMate (fun _ => true) (reversePerm (Fin code.edgeCount)) (fun _ => rfl)
      (fun d => by rcases d with ⟨x, c⟩; simp [reversePerm]))

/-- A gate-side spoke dart is an old dart, a variable-side spoke dart a new one. -/
def spokeDartEquiv : Slots TL TR shift extra code fits extraValid × Bool ≃
    SubdividedDart (fun _ : Dart code => true) where
  toFun x := if x.2 then .inr ⟨slotDart TL TR shift extra code fits extraValid x.1, rfl⟩
    else .inl (slotDart TL TR shift extra code fits extraValid x.1)
  invFun y := match y with
    | .inl d => ((slotEquiv TL TR shift extra code fits extraValid leftCount rightCount).symm d, false)
    | .inr d => ((slotEquiv TL TR shift extra code fits extraValid leftCount rightCount).symm d.val, true)
  left_inv x := by
    rcases x with ⟨s, c⟩
    cases c
    · exact Prod.ext ((slotEquiv TL TR shift extra code fits extraValid leftCount rightCount).symm_apply_apply s) rfl
    · exact Prod.ext ((slotEquiv TL TR shift extra code fits extraValid leftCount rightCount).symm_apply_apply s) rfl
  right_inv y := by
    rcases y with d | ⟨d, hd⟩
    · exact congrArg Sum.inl ((slotEquiv TL TR shift extra code fits extraValid leftCount rightCount).apply_symm_apply d)
    · exact congrArg Sum.inr (Subtype.ext ((slotEquiv TL TR shift extra code fits extraValid leftCount rightCount).apply_symm_apply d))

/-- **The spoke darts of the printed incidence graph**: the subdivided raw map
relabelled by the slots. -/
def spokeSystem : PermutationSystem (Slots TL TR shift extra code fits extraValid × Bool) where
  left := (spokeDartEquiv TL TR shift extra code fits extraValid leftCount rightCount).symm.permCongr
    (subdividedRaw code leftCount rightCount).left
  right := (spokeDartEquiv TL TR shift extra code fits extraValid leftCount rightCount).symm.permCongr
    (subdividedRaw code leftCount rightCount).right

/-- The spoke system is isomorphic to the system of the network. -/
def spokeSystemIso : (spokeSystem TL TR shift extra code fits extraValid leftCount rightCount).Isomorphism
    (subdividedRaw code leftCount rightCount) where
  pointEquiv := spokeDartEquiv TL TR shift extra code fits extraValid leftCount rightCount
  left_commutes x := by simp [spokeSystem, Equiv.permCongr_apply]
  right_commutes x := by simp [spokeSystem, Equiv.permCongr_apply]

/-- For a plane code, the spoke system has planar Euler measure zero. -/
theorem spokeSystem_planarEulerMeasure (plane : code.IsPlane) :
    (spokeSystem TL TR shift extra code fits extraValid leftCount rightCount).planarEulerMeasure = 0 := by
  rw [(spokeSystemIso TL TR shift extra code fits extraValid leftCount rightCount).planarEulerMeasure_eq]
  exact (subdivideAll_planarEulerMeasure (reversePerm (Fin code.edgeCount)) _
    (by rintro ⟨x, c⟩; simp [reversePerm]) _).trans
    (rawIncidencePermutationSystem_planarEulerMeasure_eq_zero code leftCount rightCount plane)

/-- The right permutation of the spoke system keeps the slot and negates the Boolean flag. -/
theorem spokeSystem_right (x : Slots TL TR shift extra code fits extraValid × Bool) :
    (spokeSystem TL TR shift extra code fits extraValid leftCount rightCount).right x = (x.1, !x.2) := by
  rcases x with ⟨s, c⟩
  cases c
  · exact Prod.ext ((slotEquiv TL TR shift extra code fits extraValid leftCount rightCount).symm_apply_apply s) rfl
  · exact Prod.ext ((slotEquiv TL TR shift extra code fits extraValid leftCount rightCount).symm_apply_apply s) rfl

/-- On a slot with flag `true`, the left permutation of the spoke system applies the dart reversal
    to the slot's dart and keeps the flag `true`. -/
theorem spokeSystem_left_true (s : Slots TL TR shift extra code fits extraValid) :
    (spokeSystem TL TR shift extra code fits extraValid leftCount rightCount).left (s, true) =
      ((slotEquiv TL TR shift extra code fits extraValid leftCount rightCount).symm
        (reversePerm _ (slotDart TL TR shift extra code fits extraValid s)), true) := by
  rfl

/-- On a slot with flag `false`, the left permutation of the spoke system applies the incidence
    rotation to the slot's dart and keeps the flag `false`. -/
theorem spokeSystem_left_false (s : Slots TL TR shift extra code fits extraValid) :
    (spokeSystem TL TR shift extra code fits extraValid leftCount rightCount).left (s, false) =
      ((slotEquiv TL TR shift extra code fits extraValid leftCount rightCount).symm
        ((rawIncidenceRotationRows code leftCount rightCount).rotation
          (slotDart TL TR shift extra code fits extraValid s)), false) := by
  rfl

end SymPlGH.HolantNetwork
