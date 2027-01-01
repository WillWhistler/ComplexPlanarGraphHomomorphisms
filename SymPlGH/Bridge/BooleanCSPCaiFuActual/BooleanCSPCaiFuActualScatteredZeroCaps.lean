module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualZeroSuffix
public import SymPlGH.Core.CaiFuMinimalOddSupport

/-!
# Selecting scattered zero ports by planar boundary rotation

The one-step selected cap rotates the outer-face cut before attaching
the named `EQᶜ` zero pin. Its inverse assignment map preserves
Hamming weight and takes an original zero coordinate to the last
port of the rotated right boundary. This supports an induction over
all zero positions of a minimum supported odd word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget


variable {F : Type} [Field F]

/-- Inverse permutation of an ordered Boolean boundary assignment. -/
def caiFuInverseRotateAssignment {n : ℕ}
    (steps : ℕ) (assignment : Fin n → Fin 2) :
    Fin n → Fin 2 :=
  assignment ∘ (((finRotate n).symm)^[steps])

/-- Rotating after the inverse rotation recovers the assignment. -/
theorem caiFuRotate_inverse {n : ℕ}
    (steps : ℕ) (assignment : Fin n → Fin 2) :
    rotateAssignmentN steps
        (caiFuInverseRotateAssignment steps assignment) =
      assignment := by
  rw [rotateAssignmentN_eq_iterate]
  funext port
  have hinv : Function.LeftInverse
      (⇑(finRotate n).symm) (⇑(finRotate n)) :=
    (finRotate n).symm_apply_apply
  have hiter := (hinv.iterate steps) port
  exact congrArg assignment hiter

/-- The specified original zero port becomes the final port after
inverse rotation. -/
theorem caiFuInverseRotate_selectedLast
    (k : ℕ) (port : Fin (k + 2))
    (assignment : Fin (k + 2) → Fin 2)
    (hzero : assignment port = 0) :
    caiFuInverseRotateAssignment
        (k + 1 - port.val) assignment
        (Fin.last (k + 1)) = 0 := by
  let steps := k + 1 - port.val
  let : NeZero (k + 2) := ⟨by omega⟩
  have hindex :
      port + Fin.ofNat (k + 2) steps =
        Fin.last (k + 1) := by
    apply Fin.ext
    have hsteps : steps < k + 2 := by dsimp [steps]; omega
    have hsum : port.val + steps = k + 1 := by
      dsimp [steps]
      omega
    simp [Fin.val_add, Nat.mod_eq_of_lt hsteps, hsum]
  have hrotate : ((finRotate (k + 2))^[steps]) port =
      Fin.last (k + 1) := by
    have h := rotateAssignmentN_apply steps
      (fun index : Fin (k + 2) => index) port
    rw [rotateAssignmentN_eq_iterate] at h
    simpa only [Function.comp_apply] using h.trans hindex
  have hinv : Function.LeftInverse
      (⇑(finRotate (k + 2)).symm)
      (⇑(finRotate (k + 2))) :=
    (finRotate (k + 2)).symm_apply_apply
  have hiter := (hinv.iterate steps) port
  rw [hrotate] at hiter
  simp only [caiFuInverseRotateAssignment, Function.comp_apply]
  rw [hiter]
  exact hzero

/-- Undoing the boundary rotation yields an assignment whose final
port is zero, hence it splits into the remaining ordered ports and
the zero pin. -/
theorem caiFuSelectedZero_preimage
    (k : ℕ) (port : Fin (k + 2))
    (assignment : Fin (k + 2) → Fin 2)
    (hzero : assignment port = 0) :
    ∃ bits : Fin (k + 1) → Fin 2,
      rotateAssignmentN (k + 1 - port.val)
        (Fin.append (m := k + 1) (n := 1)
          bits ![(0 : Fin 2)]) = assignment := by
  let steps := k + 1 - port.val
  let shifted := caiFuInverseRotateAssignment steps assignment
  let bits : Fin (k + 1) → Fin 2 :=
    shifted ∘ Fin.castAdd 1
  have hlast : shifted (Fin.last (k + 1)) = 0 :=
    caiFuInverseRotate_selectedLast k port assignment hzero
  have htail :
      (fun index : Fin 1 => shifted (Fin.natAdd (k + 1) index)) =
        ![(0 : Fin 2)] := by
    funext index
    fin_cases index
    have hindex : Fin.natAdd (k + 1) (0 : Fin 1) =
        Fin.last (k + 1) := Fin.ext rfl
    change shifted (Fin.natAdd (k + 1) (0 : Fin 1)) = 0
    rw [hindex]
    exact hlast
  have hsplit : Fin.append (m := k + 1) (n := 1)
      bits ![(0 : Fin 2)] = shifted := by
    rw [← htail]
    exact Fin.append_castAdd_natAdd
  exact ⟨bits, by rw [hsplit]; exact caiFuRotate_inverse steps assignment⟩

/-- Cyclic boundary rotation only permutes Boolean coordinates. -/
theorem booleanHammingWeight_rotateAssignmentN
    {n : ℕ} (steps : ℕ)
    (bits : Fin n → Fin 2) :
    booleanHammingWeight (rotateAssignmentN steps bits) =
      booleanHammingWeight bits := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [rotateAssignmentN_succ]
      change booleanHammingWeight
        ((rotateAssignmentN steps bits) ∘ finRotate n) = _
      unfold booleanHammingWeight
      have hsum := Equiv.sum_comp (finRotate n)
        (fun index : Fin n => (rotateAssignmentN steps bits index).val)
      exact hsum.trans ih

/-- Starting from any minimum supported odd assignment, repeatedly
select its zero coordinates, rotate the outer-face cut, and cap each
selected port with the named `EQᶜ` zero pin. The resulting actual
planar boundary has exactly the original Hamming weight many ports;
its all-ones value is the original nonzero table entry, and it has
no other supported odd word. -/
theorem caiFuActual_minimumOdd_zeroCapSchedule
    (palette : Palette F 2) (pin : CaiFuZeroPinResource palette) :
    ∀ (arity : ℕ)
      (right : PaletteFormalBoundary palette
        (fun _ : Fin arity => false))
      (oddPoint : Fin arity → Fin 2),
      booleanHammingWeight oddPoint % 2 = 1 →
      right.sourceValue oddPoint ≠ 0 →
      (∀ bits, right.sourceValue bits ≠ 0 →
        booleanHammingWeight bits % 2 = 1 →
          booleanHammingWeight oddPoint ≤
            booleanHammingWeight bits) →
      ∃ (residualArity : ℕ)
        (residual : PaletteFormalBoundary palette
          (fun _ : Fin residualArity => false)),
        residualArity = booleanHammingWeight oddPoint ∧
        residual.sourceValue (fun _ => 1) =
          right.sourceValue oddPoint ∧
        (∀ bits, residual.sourceValue bits ≠ 0 →
          booleanHammingWeight bits % 2 = 1 →
            bits = fun _ => 1) := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
      intro right oddPoint hodd hnonzero hminimal
      by_cases hones : oddPoint = fun _ => 1
      · have hweight : booleanHammingWeight oddPoint = arity := by
          rw [hones]
          simp [booleanHammingWeight]
        refine ⟨arity, right, hweight.symm, ?_, ?_⟩
        · exact congrArg right.sourceValue hones.symm
        · apply uniqueOdd_of_minimal_allOnes
            (⟨arity, right.sourceValue⟩ :
              SymPlGH.Statement.Signature F 2)
          intro bits hbits hbitsOdd
          simpa only [hweight] using
            hminimal bits hbits hbitsOdd
      · have hlt :=
          booleanHammingWeight_lt_arity_of_ne_ones oddPoint hones
        have harity : 2 ≤ arity := by omega
        cases arity with
        | zero => omega
        | succ arity =>
          cases arity with
          | zero => omega
          | succ k =>
            have hport : ∃ port : Fin (k + 2), oddPoint port = 0 := by
              by_contra hnone
              have hne : ∀ port : Fin (k + 2),
                  oddPoint port ≠ 0 := by
                intro port hzero
                exact hnone ⟨port, hzero⟩
              exact hones (funext fun port =>
                Fin.eq_one_of_ne_zero (oddPoint port) (hne port))
            obtain ⟨port, hzero⟩ := hport
            obtain ⟨residualPoint, hrestore⟩ :=
              caiFuSelectedZero_preimage k port oddPoint hzero
            let selected : PaletteFormalBoundary palette
                (fun _ : Fin (k + 1) => false) :=
              caiFuActualZeroCapAfterRotation palette k
                (k + 1 - port.val) right pin
            have hvalue : selected.sourceValue residualPoint =
                right.sourceValue oddPoint := by
              change (caiFuActualZeroCapAfterRotation palette k
                (k + 1 - port.val) right pin).sourceValue
                  residualPoint = _
              rw [caiFuActualZeroCapAfterRotation_value, hrestore]
            have hweight : booleanHammingWeight residualPoint =
                booleanHammingWeight oddPoint := by
              have h := booleanHammingWeight_rotateAssignmentN
                (k + 1 - port.val)
                (Fin.append (m := k + 1) (n := 1)
                  residualPoint ![(0 : Fin 2)])
              rw [hrestore, booleanHammingWeight_append_zero] at h
              exact h.symm
            have hodd' :
                booleanHammingWeight residualPoint % 2 = 1 := by
              rw [hweight]
              exact hodd
            have hnonzero' :
                selected.sourceValue residualPoint ≠ 0 := by
              rw [hvalue]
              exact hnonzero
            have hminimal' : ∀ bits,
                selected.sourceValue bits ≠ 0 →
                booleanHammingWeight bits % 2 = 1 →
                  booleanHammingWeight residualPoint ≤
                    booleanHammingWeight bits := by
              intro bits hbits hbitsOdd
              have hsource : right.sourceValue
                  (rotateAssignmentN (k + 1 - port.val)
                    (Fin.append (m := k + 1) (n := 1)
                      bits ![(0 : Fin 2)])) ≠ 0 := by
                change (caiFuActualZeroCapAfterRotation palette k
                  (k + 1 - port.val) right pin).sourceValue bits ≠ 0
                  at hbits
                rw [caiFuActualZeroCapAfterRotation_value] at hbits
                exact hbits
              have hsourceWeight :
                  booleanHammingWeight
                    (rotateAssignmentN (k + 1 - port.val)
                      (Fin.append (m := k + 1) (n := 1)
                        bits ![(0 : Fin 2)])) =
                    booleanHammingWeight bits := by
                rw [booleanHammingWeight_rotateAssignmentN,
                  booleanHammingWeight_append_zero]
              have hsourceOdd :
                  booleanHammingWeight
                    (rotateAssignmentN (k + 1 - port.val)
                      (Fin.append (m := k + 1) (n := 1)
                        bits ![(0 : Fin 2)])) % 2 = 1 := by
                rw [hsourceWeight]
                exact hbitsOdd
              have hle := hminimal _ hsource hsourceOdd
              rw [hsourceWeight] at hle
              rw [hweight]
              exact hle
            obtain ⟨residualArity, residual, hcount,
              hresidualValue, hresidualUnique⟩ :=
              ih (k + 1) (by omega) selected residualPoint
                hodd' hnonzero' hminimal'
            exact ⟨residualArity, residual,
              hcount.trans hweight, hresidualValue.trans hvalue,
              hresidualUnique⟩

/-- The same construction at the exact arity of the chosen odd word. -/
theorem caiFuActual_minimumOdd_zeroCapSchedule_exact
    (palette : Palette F 2) (pin : CaiFuZeroPinResource palette)
    (arity : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (oddPoint : Fin arity → Fin 2)
    (hodd : booleanHammingWeight oddPoint % 2 = 1)
    (hnonzero : right.sourceValue oddPoint ≠ 0)
    (hminimal : ∀ bits, right.sourceValue bits ≠ 0 →
      booleanHammingWeight bits % 2 = 1 →
        booleanHammingWeight oddPoint ≤
          booleanHammingWeight bits) :
    ∃ residual : PaletteFormalBoundary palette
        (fun _ : Fin (booleanHammingWeight oddPoint) => false),
      residual.sourceValue (fun _ => 1) =
        right.sourceValue oddPoint ∧
      (∀ bits, residual.sourceValue bits ≠ 0 →
        booleanHammingWeight bits % 2 = 1 →
          bits = fun _ => 1) := by
  obtain ⟨residualArity, residual, hcount, hvalue,
    hunique⟩ :=
    caiFuActual_minimumOdd_zeroCapSchedule palette pin arity
      right oddPoint hodd hnonzero hminimal
  subst residualArity
  exact ⟨residual, hvalue, hunique⟩

/-- The physical unary is a nonzero scalar multiple of `[0,1]`. -/
def CaiFuScaledOnePinTable
    (table : (Fin 1 → Fin 2) → F) : Prop :=
  ∃ scalar : F, scalar ≠ 0 ∧
    ∀ state : Fin 2,
      table ![state] = if state = 1 then scalar else 0

/-- The physical unary has the projective form `a·[1,w]`, where
both `a` and `w` are nonzero. -/
def CaiFuProjectiveMixedUnaryTable
    (table : (Fin 1 → Fin 2) → F) : Prop :=
  ∃ a w : F, a ≠ 0 ∧ w ≠ 0 ∧
    ∀ state : Fin 2,
      table ![state] = if state = 0 then a else a * w

/-- Every Boolean word has weight at most its number of ports. -/
theorem booleanHammingWeight_le_arity
    {arity : ℕ} (bits : Fin arity → Fin 2) :
    booleanHammingWeight bits ≤ arity := by
  classical
  calc
    booleanHammingWeight bits =
        ∑ port : Fin arity, (bits port).val := rfl
    _ ≤ ∑ _port : Fin arity, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro port _
      have := (bits port).isLt
      omega
    _ = arity := by simp

/-- Only finitely many `EQᶜ` corollas, up to the source arity, are
needed for the first branch on a fixed finite source table. -/
structure CaiFuEQcResourcesUpTo
    (palette : Palette F 2) (maxArity : ℕ) where
  zero_pin : CaiFuZeroPinResource palette
  evenParity : ∀ arity : ℕ, arity ≤ maxArity →
    CaiFuEvenParityGateResource palette arity

/-- The source signature itself is a named right palette corolla.
This keeps the first-branch theorem tied to an actual source label. -/
def caiFuActualRightSourceBoundary
    (palette : Palette F 2)
    (label : Fin palette.right.length) (arity : ℕ)
    (harity : (palette.right.get label).arity = arity) :
    PaletteFormalBoundary palette
      (fun _ : Fin arity => false) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity palette true
    label arity harity

/-- The boundary of a single right corolla has the right signature as its value. -/
theorem caiFuActualRightSourceBoundary_value
    (palette : Palette F 2)
    (label : Fin palette.right.length) (arity : ℕ)
    (harity : (palette.right.get label).arity = arity) :
    (caiFuActualRightSourceBoundary palette label arity harity).sourceValue =
      fun assignment =>
        (palette.right.get label).table
          (assignment ∘ Fin.cast harity) := by
  simpa [caiFuActualRightSourceBoundary, paletteSide] using
    (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
      palette true label arity harity)

end SymPlGH.Bridge
