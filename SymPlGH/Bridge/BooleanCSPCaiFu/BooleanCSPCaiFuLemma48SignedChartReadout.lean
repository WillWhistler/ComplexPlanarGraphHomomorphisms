module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualSelectedPortSign
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma48EvenVacuumGeometry

/-!
# Signed even-vacuum readout at a selected original right port

Dress an arbitrary list of original right ports, move one selected
port to the first position by a physical cyclic cut, and contract all
other ports against actual left even parity. The final binary boundary
is all right. The exact diagonal sum keeps the original source
coordinate order explicit.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget
  SymPlGH.Core.CaiFu
open scoped BigOperators

variable {K : Type} [Field K] {palette : Palette K 2}

private theorem caiFuHammingWeight_rotateAssignmentN
    (n steps : ℕ) (word : Fin n → Fin 2) :
    booleanHammingWeight (rotateAssignmentN steps word) =
      booleanHammingWeight word := by
  induction steps generalizing word with
  | zero => rfl
  | succ steps ih =>
      rw [rotateAssignmentN_succ]
      unfold booleanHammingWeight
      change (∑ i : Fin n,
        (rotateAssignmentN steps word (finRotate n i)).val) =
        ∑ i : Fin n, (word i).val
      rw [Equiv.sum_comp (finRotate n)
        (fun i => (rotateAssignmentN steps word i).val)]
      exact ih word

/-- The original assignment represented by one first-bit fibre word
after moving the chosen physical port to position zero. -/
def caiFuSelectedRightFibreWord
    (n : ℕ) (slot : Fin (n + 1))
    (x : Fin 2) (tail : Fin n → Fin 2) :
    Fin (n + 1) → Fin 2 :=
  rotateAssignmentN ((n + 1) - slot.val) (Fin.cons x tail)

/-- The source word from the selected fibre has the declared bit at
the original selected port, without reordering other source slots in
the final diagram. -/
theorem caiFuSelectedRightFibreWord_slot
    (n : ℕ) (slot : Fin (n + 1))
    (x : Fin 2) (tail : Fin n → Fin 2) :
    caiFuSelectedRightFibreWord n slot x tail slot = x := by
  have hinst : NeZero (n + 1) := ⟨by omega⟩
  unfold caiFuSelectedRightFibreWord
  rw [@rotateAssignmentN_apply 2 (n + 1) hinst
    ((n + 1) - slot.val) (Fin.cons x tail) slot]
  have hindex : slot + Fin.ofNat (n + 1) ((n + 1) - slot.val) = 0 := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_zero, Fin.val_ofNat]
    by_cases hzero : slot.val = 0
    · simp [hzero]
    · have hlt : (n + 1) - slot.val < n + 1 := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hsum : slot.val + ((n + 1) - slot.val) = n + 1 := by omega
      rw [hsum, Nat.mod_self]
  rw [hindex]
  rfl

/-- The source-facing signed boundary before the vacuum readout. -/
noncomputable def caiFuSignedRightSource
    (n : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (rightSign : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (caps : ActualEqualityCaps palette)
    (wire : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (ports : List (Fin (n + 1))) :
    PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false) :=
  caiFuActualRightSignsOfRight n source rightSign caps wire ports

/-- Signed dressing cannot create support on an odd-parity word. -/
theorem caiFuSignedRightSource_odd_zero
    (n : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (rightSign : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (caps : ActualEqualityCaps palette)
    (wire : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (wireValue : ∀ a b : Fin 2, wire.sourceValue ![a,b] =
      if a = b then 1 else 0)
    (scale : K)
    (signValue : ∀ a b : Fin 2, rightSign.sourceValue ![a,b] =
      if a = b then (if a = 0 then scale else -scale) else 0)
    (ports : List (Fin (n + 1)))
    (hsource : ∀ word : Fin (n + 1) → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 →
        source.sourceValue word = 0)
    (word : Fin (n + 1) → Fin 2)
    (hodd : booleanHammingWeight word % 2 ≠ 0) :
    (caiFuSignedRightSource n source rightSign caps wire ports).sourceValue
      word = 0 := by
  rw [caiFuSignedRightSource,
    caiFuActualRightSignsOfRight_value n source rightSign caps wire
      wireValue scale signValue ports word,
    hsource word hodd, mul_zero]

/-- Rotate the signed source so the selected original right port
becomes first, then cast the harmless width equality for the parity
bundle's `1+n` convention. -/
noncomputable def caiFuSignedRightSourceAtFirst
    (n : ℕ) (slot : Fin (n + 1))
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (rightSign : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (caps : ActualEqualityCaps palette)
    (wire : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (ports : List (Fin (n + 1))) :
    PaletteFormalBoundary palette
      (fun _ : Fin (1 + n) => false) := by
  let signed := caiFuSignedRightSource n source rightSign caps wire ports
  let rotated := (signed.rotateN ((n + 1) - slot.val)).relabelColour
    (caiFuAllNegative_rotateWord ((n + 1) - slot.val) (n + 1))
  let casted := rotated.castPortCount (by omega : n + 1 = 1 + n)
  exact casted.relabelColour (by funext i; rfl)

/-- The physically rotated source still vanishes on odd words. -/
theorem caiFuSignedRightSourceAtFirst_odd_zero
    (n : ℕ) (slot : Fin (n + 1))
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (rightSign : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (caps : ActualEqualityCaps palette)
    (wire : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (wireValue : ∀ a b : Fin 2, wire.sourceValue ![a,b] =
      if a = b then 1 else 0)
    (scale : K)
    (signValue : ∀ a b : Fin 2, rightSign.sourceValue ![a,b] =
      if a = b then (if a = 0 then scale else -scale) else 0)
    (ports : List (Fin (n + 1)))
    (hsource : ∀ word : Fin (n + 1) → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 →
        source.sourceValue word = 0)
    (word : Fin (1 + n) → Fin 2)
    (hodd : booleanHammingWeight word % 2 ≠ 0) :
    (caiFuSignedRightSourceAtFirst n slot source rightSign caps wire ports).sourceValue
      word = 0 := by
  unfold caiFuSignedRightSourceAtFirst
  simp only [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_castPortCount,
    PaletteFormalBoundary.sourceValue_rotateN]
  apply caiFuSignedRightSource_odd_zero n source rightSign caps wire
    wireValue scale signValue ports hsource
  rw [caiFuHammingWeight_rotateAssignmentN,
    caiFuHammingWeight_cast]
  exact hodd

/-- Exact signed source readout after physically cutting at the
selected original port and before applying the parity vacuum. -/
theorem caiFuSignedRightSourceAtFirst_value
    (n : ℕ) (slot : Fin (n + 1))
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (rightSign : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (caps : ActualEqualityCaps palette)
    (wire : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (wireValue : ∀ a b : Fin 2, wire.sourceValue ![a,b] =
      if a = b then 1 else 0)
    (scale : K)
    (signValue : ∀ a b : Fin 2, rightSign.sourceValue ![a,b] =
      if a = b then (if a = 0 then scale else -scale) else 0)
    (ports : List (Fin (n + 1)))
    (word : Fin (1 + n) → Fin 2) :
    (caiFuSignedRightSourceAtFirst n slot source rightSign caps wire ports).sourceValue
      word =
      scale ^ ports.length *
        (ports.map (fun port => caiFuRightPortSign
          ((rotateAssignmentN ((n + 1) - slot.val)
            (word ∘ Fin.cast (by omega : n + 1 = 1 + n))) port))).prod *
          source.sourceValue
            (rotateAssignmentN ((n + 1) - slot.val)
              (word ∘ Fin.cast (by omega : n + 1 = 1 + n))) := by
  unfold caiFuSignedRightSourceAtFirst
  simp only [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_castPortCount,
    PaletteFormalBoundary.sourceValue_rotateN,
    caiFuSignedRightSource]
  exact caiFuActualRightSignsOfRight_value n source rightSign caps wire
    wireValue scale signValue ports _

/-- The actual selected-port signed readout. The right source is
first dressed at the listed original coordinates, then physically
cut at `slot`, then contracted against the actual even-parity gate.
The equality wire returns the surviving parity output to the right. -/
noncomputable def caiFuActualSignedEvenVacuumAt
    (n : ℕ) (slot : Fin (n + 1))
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (resources : CaiFuActualLowParityResources palette)
    (rightSign : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (caps : ActualEqualityCaps palette)
    (wire : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (wireValue : ∀ a b : Fin 2, wire.sourceValue ![a,b] =
      if a = b then 1 else 0)
    (ports : List (Fin (n + 1))) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  caiFuActualEvenVacuumRight resources wire wireValue n
    (caiFuSignedRightSourceAtFirst n slot source rightSign caps wire ports)

private theorem caiFuSignedReadout_casts
    (n : ℕ) (x : Fin 2) (tail : Fin n → Fin 2) :
    (Fin.cons x tail ∘ Fin.cast (by omega : 1 + n = n + 1)) ∘
      Fin.cast (by omega : n + 1 = 1 + n) =
        Fin.cons x tail := by
  funext i
  rfl

/-- Exact all-right selected-chart diagonal. Every diagonal entry is
the unscaled selected-bit fibre sum of the *original* right source,
weighted by the physical sign on the listed original coordinates.
No analytic classification or phase inequality is used. -/
theorem caiFuActualSignedEvenVacuumAt_diagonal
    (n : ℕ) (slot : Fin (n + 1))
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (resources : CaiFuActualLowParityResources palette)
    (rightSign : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (caps : ActualEqualityCaps palette)
    (wire : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (wireValue : ∀ a b : Fin 2, wire.sourceValue ![a,b] =
      if a = b then 1 else 0)
    (scale : K)
    (signValue : ∀ a b : Fin 2, rightSign.sourceValue ![a,b] =
      if a = b then (if a = 0 then scale else -scale) else 0)
    (ports : List (Fin (n + 1)))
    (hsource : ∀ word : Fin (n + 1) → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 →
        source.sourceValue word = 0)
    (x y : Fin 2) :
    (caiFuActualSignedEvenVacuumAt n slot source resources rightSign caps
      wire wireValue ports).sourceValue ![x,y] =
      if x = y then
        scale ^ ports.length *
          ∑ tail : Fin n → Fin 2,
            (ports.map (fun port => caiFuRightPortSign
              (caiFuSelectedRightFibreWord n slot x tail port))).prod *
              source.sourceValue
                (caiFuSelectedRightFibreWord n slot x tail)
      else 0 := by
  let rotated := caiFuSignedRightSourceAtFirst n slot source rightSign
    caps wire ports
  have hrotated : ∀ word : Fin (1 + n) → Fin 2,
      booleanHammingWeight word % 2 ≠ 0 →
        rotated.sourceValue word = 0 := by
    intro word hodd
    exact caiFuSignedRightSourceAtFirst_odd_zero n slot source rightSign
      caps wire wireValue scale signValue ports hsource word hodd
  have hterm (bit : Fin 2) (tail : Fin n → Fin 2) :
      rotated.sourceValue
          (Fin.cons bit tail ∘
            Fin.cast (by omega : 1 + n = n + 1)) =
        scale ^ ports.length *
          (ports.map (fun port => caiFuRightPortSign
            (caiFuSelectedRightFibreWord n slot bit tail port))).prod *
            source.sourceValue
              (caiFuSelectedRightFibreWord n slot bit tail) := by
    rw [caiFuSignedRightSourceAtFirst_value n slot source rightSign
      caps wire wireValue scale signValue ports]
    rw [caiFuSignedReadout_casts]
    rfl
  change (caiFuActualEvenVacuumRight resources wire wireValue n rotated).sourceValue
    ![x,y] = _
  rw [caiFuActualEvenVacuumRight_diagonal resources wire wireValue
    n rotated hrotated x y]
  by_cases hxy : x = y
  · subst y
    simp only [ite_true]
    simp_rw [hterm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro tail _
    ring
  · simp [hxy]

end SymPlGH.Bridge
