module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAntipodalTraceStep
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualScatteredZeroCaps
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOddCycleEqualPair

/-!
# Moving an adjacent antipodal pair to the actual trace ports

The physical boundary rotation keeps the right shore and cyclic port
order. Its inverse assignment moves any chosen adjacent source pair to
the first two ports, including a pair crossing the cyclic seam.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget

private theorem fin_add_complement_eq_zero
    {n : ℕ} [NeZero n] (port : Fin n) :
    port + Fin.ofNat n (n - port.val) = 0 := by
  apply Fin.ext
  by_cases hzero : port.val = 0
  · have hp : port = 0 := Fin.ext hzero
    subst port
    simp
  · have hpositive : 0 < port.val := Nat.pos_of_ne_zero hzero
    have hsteps : n - port.val < n := by omega
    simp only [Fin.val_add]
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt hsteps]
    have hsum : port.val + (n - port.val) = n := by omega
    rw [hsum, Nat.mod_self]
    simp

/-- Reading the inverse rotation at the first two positions reads an
arbitrary old adjacent pair in the same cyclic order. -/
theorem caiFuInverseRotate_adjacentHead
    {n : ℕ} [NeZero n] (_hn : 1 < n) (port : Fin n)
    (word : Fin n → Fin 2) :
    let shifted := caiFuInverseRotateAssignment
      (n - port.val) word
    shifted 0 = word port ∧
    shifted 1 = word (finRotate n port) := by
  let steps := n - port.val
  let shifted := caiFuInverseRotateAssignment steps word
  have hinverse : rotateAssignmentN steps shifted = word :=
    caiFuRotate_inverse steps word
  have hzero : port + Fin.ofNat n steps = 0 :=
    fin_add_complement_eq_zero port
  have hone : (finRotate n port) + Fin.ofNat n steps = 1 := by
    rw [finRotate_apply]
    calc
      (port + 1) + Fin.ofNat n steps =
          (port + Fin.ofNat n steps) + 1 := by ac_rfl
      _ = 1 := by rw [hzero]; simp
  constructor
  · have h := congrFun hinverse port
    rw [rotateAssignmentN_apply, hzero] at h
    exact h
  · have h := congrFun hinverse (finRotate n port)
    rw [rotateAssignmentN_apply, hone] at h
    exact h

theorem allRight_rotateN_word (n steps : ℕ) :
    rotateBoundaryWordN steps (fun _ : Fin n => false) =
      (fun _ : Fin n => false) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [rotateBoundaryWordN_succ]
      have hrotate : rotateBoundaryColour
          (fun _ : Fin n => false) =
          (fun _ : Fin n => false) := by
        funext port
        rfl
      rw [hrotate]
      exact ih

/-- Physically rotate an all-right actual boundary without changing
its shore, retaining an exact inverse-assignment value law. -/
noncomputable def caiFuRotateAllRight
    {F : Type} [Field F] {palette : Palette F 2}
    {n : ℕ} (steps : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin n => false)) :
    PaletteFormalBoundary palette (fun _ : Fin n => false) :=
  (source.rotateN steps).relabelColour (allRight_rotateN_word n steps)

/-- Rotating a boundary by `steps` reads the source at the rotated assignment. -/
theorem caiFuRotateAllRight_value
    {F : Type} [Field F] {palette : Palette F 2}
    {n : ℕ} (steps : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (assignment : Fin n → Fin 2) :
    (caiFuRotateAllRight steps source).sourceValue assignment =
      source.sourceValue (rotateAssignmentN steps assignment) := by
  rw [caiFuRotateAllRight,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]

/-- The inverse rotation undoes the rotation of an assignment. -/
theorem caiFuInverseRotate_rotateAssignment
    {n : ℕ} (steps : ℕ) (assignment : Fin n → Fin 2) :
    caiFuInverseRotateAssignment steps
      (rotateAssignmentN steps assignment) = assignment := by
  rw [rotateAssignmentN_eq_iterate]
  funext port
  have hinv : Function.LeftInverse
      (⇑(finRotate n)) (⇑(finRotate n).symm) :=
    (finRotate n).apply_symm_apply
  have hiter := (hinv.iterate steps) port
  simpa [caiFuInverseRotateAssignment,
    Function.comp_apply] using congrArg assignment hiter

/-- An odd right boundary has an equal cyclic adjacent pair in each
Boolean word. The returned index uses the actual boundary's arity. -/
theorem caiFuOddRight_equalAdjacent
    (n : ℕ) (hodd : (n + 2) % 2 = 1)
    (word : Fin (n + 2) → Fin 2) :
    ∃ port : Fin (n + 2),
      word port = word (finRotate (n + 2) port) := by
  let k := (n + 2) / 2
  have hsize : n + 2 = 2 * k + 1 := by
    dsimp [k]
    omega
  let equivalent : Fin (2 * k + 1) → Fin (n + 2) :=
    Fin.cast hsize.symm
  let word' : Fin (2 * k + 1) → Fin 2 :=
    word ∘ equivalent
  rcases caiFuOddBinaryCycle_equalAdjacent k word' with hlinear | hseam
  · obtain ⟨index, hpair⟩ := hlinear
    let port : Fin (n + 2) := ⟨index.val, by omega⟩
    refine ⟨port, ?_⟩
    have hnext : finRotate (n + 2) port =
        ⟨index.val + 1, by omega⟩ := by
      apply Fin.ext
      rw [finRotate_apply]
      change (index.val + 1) % (n + 2) = index.val + 1
      exact Nat.mod_eq_of_lt (by omega)
    simpa only [word', equivalent, Function.comp_apply,
      Fin.cast_mk, hnext] using hpair
  · let port : Fin (n + 2) := ⟨2 * k, by omega⟩
    refine ⟨port, ?_⟩
    have hnext : finRotate (n + 2) port = 0 := by
      apply Fin.ext
      rw [finRotate_apply]
      change (2 * k + 1) % (n + 2) = 0
      rw [hsize]
      simp
    simpa [word', equivalent, port, hnext] using hseam

/-- One actual right-shore trace at any cyclic adjacent equal pair.
The chosen physical rotation is part of the output boundary, while
the two coefficient equalities refer to the original table. -/
theorem caiFuActualAntipodal_adjacentTrace
    {F : Type} [Field F] {palette : Palette F 2}
    (n : ℕ) (hpositive : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : CaiFuEvenParityGateResource palette 1)
    (first second : Fin (n + 2) → Fin 2)
    (hfull : ∀ port, first port ≠ second port)
    (hsupport : ∀ bits, source.sourceValue bits ≠ 0 →
      bits = first ∨ bits = second)
    (port : Fin (n + 2))
    (hequal : first port = first (finRotate (n + 2) port)) :
    let steps := n + 2 - port.val
    let firstRot := caiFuInverseRotateAssignment steps first
    let secondRot := caiFuInverseRotateAssignment steps second
    let traced := caiFuActualHeadTrace n
      (caiFuRotateAllRight steps source) gate.boundary
    traced.sourceValue (caiFuDropTwo firstRot) =
        source.sourceValue first ∧
    traced.sourceValue (caiFuDropTwo secondRot) =
        source.sourceValue second ∧
    (∀ tailPort : Fin n,
      caiFuDropTwo firstRot tailPort ≠
        caiFuDropTwo secondRot tailPort) ∧
    (∀ bits, traced.sourceValue bits ≠ 0 →
      bits = caiFuDropTwo firstRot ∨
        bits = caiFuDropTwo secondRot) := by
  let steps := n + 2 - port.val
  let firstRot := caiFuInverseRotateAssignment steps first
  let secondRot := caiFuInverseRotateAssignment steps second
  let rotated := caiFuRotateAllRight steps source
  have hvalueFirst : rotated.sourceValue firstRot =
      source.sourceValue first := by
    rw [caiFuRotateAllRight_value]
    exact congrArg source.sourceValue
      (caiFuRotate_inverse steps first)
  have hvalueSecond : rotated.sourceValue secondRot =
      source.sourceValue second := by
    rw [caiFuRotateAllRight_value]
    exact congrArg source.sourceValue
      (caiFuRotate_inverse steps second)
  have hfullRot : ∀ p : Fin (n + 2),
      firstRot p ≠ secondRot p := by
    intro p
    exact hfull (((finRotate (n + 2)).symm)^[steps] p)
  have hsupportRot : ∀ bits,
      rotated.sourceValue bits ≠ 0 →
      bits = firstRot ∨ bits = secondRot := by
    intro bits hnonzero
    have hsource : source.sourceValue
        (rotateAssignmentN steps bits) ≠ 0 := by
      change (caiFuRotateAllRight steps source).sourceValue bits ≠ 0
        at hnonzero
      rw [caiFuRotateAllRight_value] at hnonzero
      exact hnonzero
    rcases hsupport _ hsource with hfirst | hsecond
    · left
      have h := congrArg
        (caiFuInverseRotateAssignment steps) hfirst
      simpa only [caiFuInverseRotate_rotateAssignment] using h
    · right
      have h := congrArg
        (caiFuInverseRotateAssignment steps) hsecond
      simpa only [caiFuInverseRotate_rotateAssignment] using h
  have hheadPair := caiFuInverseRotate_adjacentHead
    (n := n + 2) (by omega) port first
  have hhead : firstRot 0 = firstRot 1 :=
    hheadPair.1.trans (hequal.trans hheadPair.2.symm)
  have htrace := caiFuActualAntipodal_headTrace n hpositive
    rotated gate firstRot secondRot hfullRot hsupportRot hhead
  dsimp only at htrace ⊢
  exact ⟨htrace.1.trans hvalueFirst,
    htrace.2.1.trans hvalueSecond,
    htrace.2.2.1, htrace.2.2.2⟩

/-- Every two-point antipodal right face of odd arity at least three
admits one actual planar `EQᶜ₂` trace. The reduced right boundary has
the same two exact coefficients and remains an odd antipodal face. -/
theorem caiFuActualAntipodal_oddReduceStep
    {F : Type} [Field F] {palette : Palette F 2}
    (n : ℕ) (hpositive : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : CaiFuEvenParityGateResource palette 1)
    (first second : Fin (n + 2) → Fin 2)
    (hfirst : source.sourceValue first ≠ 0)
    (hsecond : source.sourceValue second ≠ 0)
    (hodd : booleanHammingDistance first second % 2 = 1)
    (hfull : ∀ port, first port ≠ second port)
    (hsupport : ∀ bits, source.sourceValue bits ≠ 0 →
      bits = first ∨ bits = second) :
    ∃ (reduced : PaletteFormalBoundary palette
        (fun _ : Fin n => false))
      (first' second' : Fin n → Fin 2),
      reduced.sourceValue first' = source.sourceValue first ∧
      reduced.sourceValue second' = source.sourceValue second ∧
      reduced.sourceValue first' ≠ 0 ∧
      reduced.sourceValue second' ≠ 0 ∧
      booleanHammingDistance first' second' % 2 = 1 ∧
      (∀ port, first' port ≠ second' port) ∧
      (∀ bits, reduced.sourceValue bits ≠ 0 →
        bits = first' ∨ bits = second') := by
  have hoddArity : (n + 2) % 2 = 1 := by
    rw [caiFuAntipodal_distance_eq_arity _ _ _ hfull] at hodd
    exact hodd
  obtain ⟨port, hpair⟩ :=
    caiFuOddRight_equalAdjacent n hoddArity first
  let steps := n + 2 - port.val
  let firstRot := caiFuInverseRotateAssignment steps first
  let secondRot := caiFuInverseRotateAssignment steps second
  let reduced := caiFuActualHeadTrace n
    (caiFuRotateAllRight steps source) gate.boundary
  have hstep := caiFuActualAntipodal_adjacentTrace n hpositive
    source gate first second hfull hsupport port hpair
  change reduced.sourceValue (caiFuDropTwo firstRot) =
      source.sourceValue first ∧
    reduced.sourceValue (caiFuDropTwo secondRot) =
      source.sourceValue second ∧
    (∀ tailPort : Fin n,
      caiFuDropTwo firstRot tailPort ≠
        caiFuDropTwo secondRot tailPort) ∧
    (∀ bits, reduced.sourceValue bits ≠ 0 →
      bits = caiFuDropTwo firstRot ∨
        bits = caiFuDropTwo secondRot) at hstep
  refine ⟨reduced, caiFuDropTwo firstRot,
    caiFuDropTwo secondRot, hstep.1, hstep.2.1,
    ?_, ?_, ?_, hstep.2.2.1, hstep.2.2.2⟩
  · rw [hstep.1]
    exact hfirst
  · rw [hstep.2.1]
    exact hsecond
  · rw [caiFuAntipodal_distance_eq_arity _ _ _ hstep.2.2.1]
    omega

end SymPlGH.Bridge
