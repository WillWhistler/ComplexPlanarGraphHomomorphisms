module

public import SymPlGH.Problem.Local.LocalPeriodBoundaryRays
public import SymPlGH.Core.ProjectiveFrame

/-!
# Raw type under period loosening

At a fixed ordered shore word, compare the nonzero rays of actual
marked plane gadgets. A residue completion preserves the boundary
tensor up to the product of the terminal-free component values.
The finitely many terminal-charge words refine the same ray set.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH

/-- The shore of a vertex: false on the left, true on the right. -/
def shoreSide {L R : Type*} : L ⊕ R → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

/-- The left colour of a vertex, if it is on the left. -/
def leftState {L R : Type*} : L ⊕ R → Option L
  | .inl a => some a
  | .inr _ => none

/-- The right colour of a vertex, if it is on the right. -/
def rightState {L R : Type*} : L ⊕ R → Option R
  | .inl _ => none
  | .inr b => some b

/-- The colour at a vertex if it is a port. -/
def portState {V C : Type*} {n : ℕ}
    (ports : Fin n ↪ V) (colour : Fin n → C) (v : V) : Option C := by
  classical
  exact if h : ∃ i, ports i = v then some (colour (Classical.choose h)) else none

private theorem portState_none {V C : Type*} {n : ℕ} (ports : Fin n ↪ V)
    (colour : Fin n → C) {v : V} (interior : v ∉ Set.range ports) :
    portState ports colour v = none := by
  have h : ¬ ∃ i, ports i = v := interior
  simp [portState,h]

private theorem portState_lift {V W C : Type*} {n : ℕ}
    (new : Fin n ↪ V) (old : Fin n ↪ W) (lift : V ↪ W)
    (same : ∀ i, lift (new i) = old i) (colour : Fin n → C) (v : V) :
    portState old colour (lift v) = portState new colour v := by
  have hiff : (∃ i, old i = lift v) ↔ ∃ i, new i = v := ⟨
    fun ⟨i,h⟩ => ⟨i, lift.injective ((same i).trans h)⟩,
    fun ⟨i,h⟩ => ⟨i, (same i).symm.trans (congrArg lift h)⟩⟩
  by_cases h : ∃ i, new i = v
  · have ho := hiff.mpr h
    simp only [portState, dite_eq_left h, dite_eq_left ho]
    apply congrArg some
    apply congrArg colour
    apply new.injective
    exact (lift.injective ((same _).trans (Classical.choose_spec ho))).trans
      (Classical.choose_spec h).symm
  · simp [portState, h, mt hiff.mp h]

variable {l r : ℕ} {P : Presentation l r}

/-- An actual plane gadget with a fixed ordered word of shore types. -/
structure ResidueBoundaryGadget (R : ResiduePalette P) {n : ℕ} (word : Fin n → Bool) where
  input : FieldedInput P
  ports : Fin n ↪ ShoreVertices input.graph.val
  typed : ∀ i, shoreSide (ports i) = word i
  ordered : input.graph.HasOrderedBoundary ports
  legal : R.LawOffBoundary input (Set.range ports)

/-- The phase-loosened palette satisfies the residue law away from the boundary. -/
theorem ResiduePalette.phaseLoosened_lawOffBoundary (R : ResiduePalette P) (period : ℕ)
    (input : FieldedInput P) (boundary : Set (ShoreVertices input.graph.val))
    (legal : R.LawOffBoundary input boundary) :
    (R.phaseLoosened period).LawOffBoundary input boundary :=
  ⟨fun v interior => gradeLaw_of_dvd R.left_grade (input.leftMarks v)
      (Nat.gcd_dvd_left _ _) _ (legal.1 v interior),
   fun v interior => gradeLaw_of_dvd R.right_grade (input.rightMarks v)
      (Nat.gcd_dvd_left _ _) _ (legal.2 v interior)⟩

namespace ResidueBoundaryGadget

variable {R : ResiduePalette P} {n : ℕ} {word : Fin n → Bool}

/-- Extend the typed tensor by zero at wrong-shore assignments. -/
def tensor (G : ResidueBoundaryGadget R word) (colour : Fin n → Fin l ⊕ Fin r) : P.field.K := by
  classical
  exact if ∀ i, shoreSide (colour i) = word i then
    G.input.pinnedValue
      (fun v => (portState G.ports colour (.inl v)).bind leftState)
      (fun v => (portState G.ports colour (.inr v)).bind rightState)
    else 0

/-- Pins at the ordered left ports describe the same tensor if
every vertex outside the port image is left free. -/
theorem tensor_inl_eq_of_leftPins {n : ℕ} (G : ResidueBoundaryGadget R (fun _ : Fin n => false))
    (colour : Fin n → Fin l) (pins : Fin G.input.graph.val.leftVertices → Option (Fin l))
    (pin_at : ∀ i v, G.ports i = Sum.inl v → pins v = some (colour i))
    (pin_off : ∀ v, Sum.inl v ∉ Set.range G.ports → pins v = none) :
    G.tensor (fun i => Sum.inl (colour i)) =
      G.input.pinnedValue pins (fun _ => none) := by
  classical
  unfold tensor
  have good : ∀ i : Fin n, shoreSide (Sum.inl (β := Fin r) (colour i)) = false := fun _ => rfl
  rw [ite_eq_left good]
  congr 1
  · funext v
    by_cases hit : ∃ i, G.ports i = Sum.inl v
    · rw [portState, dite_eq_left hit, pin_at _ _ (Classical.choose_spec hit)]
      rfl
    · rw [portState, dite_eq_right hit, pin_off _ hit]
      rfl
  · funext v
    have miss : ¬ ∃ i, G.ports i = Sum.inr v := by
      rintro ⟨i, hit⟩
      have wrong := G.typed i
      rw [hit] at wrong
      cases wrong
    rw [portState, dite_eq_right miss]
    rfl

/-- If the ordered ports enumerate the left shore, their assignment
fixes every left colour and leaves every right vertex free. -/
theorem tensor_inl_eq_of_ports {n : ℕ} (G : ResidueBoundaryGadget R (fun _ : Fin n => false))
    (e : Fin n ≃ Fin G.input.graph.val.leftVertices)
    (ports : ∀ i, G.ports i = Sum.inl (e i)) (colour : Fin n → Fin l) :
    G.tensor (fun i => Sum.inl (colour i)) =
      G.input.pinnedValue (fun i => some (colour (e.symm i))) (fun _ => none) :=
  G.tensor_inl_eq_of_leftPins colour _ (fun i v hit => by
    rw [ports] at hit
    rw [← Sum.inl.inj hit, Equiv.symm_apply_apply])
    (fun v off => False.elim (off ⟨e.symm v, by rw [ports, Equiv.apply_symm_apply]⟩))

/-- Counts actual nonzero rays of plane gadgets at this ordered shore word. -/
def rays (R : ResiduePalette P) (word : Fin n → Bool) :
    Set (Submodule P.field.K ((Fin n → Fin l ⊕ Fin r) → P.field.K)) :=
  {ray | ∃ G : ResidueBoundaryGadget R word, G.tensor ≠ 0 ∧ projectiveRay P.field.K G.tensor = ray}

/-- Restore the residue law and the same typed word, with one scalar
for the entire tensor. -/
theorem exists_strong_tensor_reachingBoundary_with_markRows (R : ResiduePalette P) (period : ℕ)
    (G : ResidueBoundaryGadget (R.phaseLoosened period) word)
    (periodic : ∀ x y, P.block x y ^ period = 1) :
    ∃ (H : ResidueBoundaryGadget R word) (c : P.field.K)
      (left : Fin H.input.graph.val.leftVertices ↪ Fin G.input.graph.val.leftVertices)
      (right : Fin H.input.graph.val.rightVertices ↪ Fin G.input.graph.val.rightVertices),
      H.input.graph.ReachesBoundary H.ports ∧
      (∀ i, Sum.map left right (H.ports i) = G.ports i) ∧
      (∀ v, H.input.leftMarks v = G.input.leftMarks (left v)) ∧
      (∀ v, H.input.rightMarks v = G.input.rightMarks (right v)) ∧
      G.tensor = c • H.tensor := by
  classical
  obtain ⟨out, ports, left, right, scale, order, reaches, legal, keep, leftMarks, rightMarks, value⟩ :=
    exists_ordered_periodCompletion_reachingBoundary_with_markRows R period G.input G.ports G.ordered periodic G.legal
  let lift : ShoreVertices out.graph.val ↪ ShoreVertices G.input.graph.val :=
    ⟨Sum.map left right, left.injective.sumMap right.injective⟩
  have same (i : Fin n) : lift (ports i) = G.ports i := keep i
  have typed (i : Fin n) : shoreSide (ports i) = word i := by
    calc
      _ = shoreSide (lift (ports i)) := by cases ports i <;> rfl
      _ = word i := (congrArg shoreSide (same i)).trans (G.typed i)
  let H : ResidueBoundaryGadget R word := ⟨out,ports,typed,order,legal⟩
  refine ⟨H, scale, left, right, reaches, keep, leftMarks, rightMarks, ?_⟩
  funext colour
  change G.tensor colour = scale * H.tensor colour
  by_cases correct : ∀ i, shoreSide (colour i) = word i
  · simp only [tensor, ite_eq_left correct]
    let lpin (v : Fin G.input.graph.val.leftVertices) :=
      (portState G.ports colour (.inl v)).bind leftState
    let rpin (v : Fin G.input.graph.val.rightVertices) :=
      (portState G.ports colour (.inr v)).bind rightState
    have source := value lpin rpin
      (fun v inner => by simp [lpin, portState_none G.ports colour inner])
      (fun v inner => by simp [rpin, portState_none G.ports colour inner])
    have lpins : lpin ∘ left = fun v => (portState ports colour (.inl v)).bind leftState := by
      funext v
      exact congrArg (fun a => a.bind leftState)
        (portState_lift ports G.ports lift same colour (.inl v))
    have rpins : rpin ∘ right = fun v => (portState ports colour (.inr v)).bind rightState := by
      funext v
      exact congrArg (fun a => a.bind rightState)
        (portState_lift ports G.ports lift same colour (.inr v))
    change G.input.pinnedValue lpin rpin = scale * out.pinnedValue _ _
    exact source.trans (congrArg (scale * ·) (congrArg₂ out.pinnedValue lpins rpins))
  · simp [tensor,correct]

/-- For a periodic block, every gadget of the phase-loosened palette has a gadget of the original
    palette, embedded in it with the same ports and marks, whose tensor it is a scalar multiple of. -/
theorem exists_strong_tensor_with_markRows (R : ResiduePalette P) (period : ℕ)
    (G : ResidueBoundaryGadget (R.phaseLoosened period) word)
    (periodic : ∀ x y, P.block x y ^ period = 1) :
    ∃ (H : ResidueBoundaryGadget R word) (c : P.field.K)
      (left : Fin H.input.graph.val.leftVertices ↪ Fin G.input.graph.val.leftVertices)
      (right : Fin H.input.graph.val.rightVertices ↪ Fin G.input.graph.val.rightVertices),
      (∀ i, Sum.map left right (H.ports i) = G.ports i) ∧
      (∀ v, H.input.leftMarks v = G.input.leftMarks (left v)) ∧
      (∀ v, H.input.rightMarks v = G.input.rightMarks (right v)) ∧
      G.tensor = c • H.tensor := by
  obtain ⟨H,scale,left,right,_,keep,leftMarks,rightMarks,value⟩ :=
    exists_strong_tensor_reachingBoundary_with_markRows R period G periodic
  exact ⟨H,scale,left,right,keep,leftMarks,rightMarks,value⟩


/-- For a periodic block, the tensor of every gadget of the phase-loosened palette is a scalar
    multiple of the tensor of a gadget of the original palette. -/
theorem exists_strong_tensor (R : ResiduePalette P) (period : ℕ)
    (G : ResidueBoundaryGadget (R.phaseLoosened period) word)
    (periodic : ∀ x y, P.block x y ^ period = 1) :
    ∃ (H : ResidueBoundaryGadget R word) (c : P.field.K), G.tensor = c • H.tensor := by
  obtain ⟨H,c,_,_,_,_,_,value⟩ := exists_strong_tensor_with_markRows R period G periodic
  exact ⟨H,c,value⟩

/-- For a periodic block, the rays of the phase-loosened palette are among the rays of the original
    palette. -/
theorem phaseLoosened_rays_subset (R : ResiduePalette P) (period : ℕ) (word : Fin n → Bool)
    (periodic : ∀ x y, P.block x y ^ period = 1) :
    rays (R.phaseLoosened period) word ⊆ rays R word := by
  intro ray
  rintro ⟨G, nz, rfl⟩
  obtain ⟨H,c,eq⟩ := exists_strong_tensor R period G periodic
  have cne : c ≠ 0 := by
    rintro rfl
    exact nz (eq.trans (zero_smul _ _))
  have Hne : H.tensor ≠ 0 := by
    intro zero
    exact nz (eq.trans (by rw [zero,smul_zero]))
  exact ⟨H,Hne,((congrArg (projectiveRay P.field.K) eq).trans
    (projectiveRay_smul_nonzero P.field.K c cne H.tensor)).symm⟩

/-- The two congruence readings use the same nonzero rays. -/
theorem phaseLoosened_rays_eq (R : ResiduePalette P) (period : ℕ) (word : Fin n → Bool)
    (periodic : ∀ x y, P.block x y ^ period = 1) :
    rays (R.phaseLoosened period) word = rays R word := by
  apply Set.Subset.antisymm (phaseLoosened_rays_subset R period word periodic)
  intro ray
  rintro ⟨G,nz,rfl⟩
  let weak : ResidueBoundaryGadget (R.phaseLoosened period) word :=
    ⟨G.input,G.ports,G.typed,G.ordered,R.phaseLoosened_lawOffBoundary period G.input _ G.legal⟩
  exact ⟨weak,nz,rfl⟩

/-- A charge at each port of the word. -/
abbrev ChargeWord (R : ResiduePalette P) (word : Fin n → Bool) :=
  ∀ i : Fin n, Fin (if word i then R.rightOrder else R.leftOrder)

/-- The charge word of a boundary gadget. -/
def charge (G : ResidueBoundaryGadget R word) : ChargeWord R word := by
  intro i
  have typed := G.typed i
  cases read : G.ports i with
  | inl v =>
    have left : word i = false := by simpa [read, shoreSide] using typed.symm
    rw [left]
    exact ⟨G.input.graph.val.leftDegree v % R.leftOrder, Nat.mod_lt _ R.leftPositive⟩
  | inr v =>
    have right : word i = true := by simpa [read, shoreSide] using typed.symm
    rw [right]
    exact ⟨G.input.graph.val.rightDegree v % R.rightOrder, Nat.mod_lt _ R.rightPositive⟩

/-- The rays of the gadgets with a given charge word. -/
def raysAt (R : ResiduePalette P) (word : Fin n → Bool) (c : ChargeWord R word) :
    Set (Submodule P.field.K ((Fin n → Fin l ⊕ Fin r) → P.field.K)) :=
  {ray | ∃ G : ResidueBoundaryGadget R word,
    G.charge = c ∧ G.tensor ≠ 0 ∧ projectiveRay P.field.K G.tensor = ray}

end ResidueBoundaryGadget

end SymPlGH.TwoSorted
