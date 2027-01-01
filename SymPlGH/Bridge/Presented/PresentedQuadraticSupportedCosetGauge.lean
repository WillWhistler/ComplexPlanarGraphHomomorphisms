module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductLocalValue
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseShift

/-!
# Quadratic gauges on Smith-supported coordinate subgroups

A common-modulus quadratic word need only have its claimed field
value on the affine support selected by the Smith system. In a mixed
cyclic presentation, that support may be a proper subgroup of the
ambient common-modulus coordinates. This lemma deliberately does not
ask the source phase to extend to the ambient coordinate group.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open FiniteNetworkCyclicSmith

/-- A fixed-field packet table agrees with a normalized quadratic
phase at every supported common-modulus coefficient vector. -/
def FixedProductSupportedFieldLaw
    {d : ℕ} (P : Presentation d)
    (embedding : P.K →+* ℂ)
    (modulus width : ℕ)
    (support : AddSubgroup (Fin width → ZMod modulus))
    (phase : support → ℂ)
    (packet : FixedProductLocalQuadraticPacket P) : Prop :=
  ∀ word : support,
    embedding
      ((P.fieldQuadraticCoefficientWordProgram modulus).run
        ((List.ofFn fun index : Fin width => (word.val index).val),
          packet.2.2)) = phase word

/-- A supported field law induces the exact normalized packet gauge
on a successful affine Smith coset, even when the support is a proper
subgroup of the common-modulus coefficient space. -/
theorem fixedProductSupportedFieldLaw_cosetGauge
    {d : ℕ} (P : Presentation d)
    (embedding : P.K →+* ℂ)
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (support : AddSubgroup (Fin coset.1 → ZMod modulus))
    (phase : support → ℂ)
    (hphase : GroupCopyQuadraticPhase support phase)
    (packet : FixedProductLocalQuadraticPacket P)
    (hbase : cosetTypedVector modulus coset.1 coset.2.1 ∈ support)
    (hrange : ∀ kernel : (cosetTypedGeneratorHom modulus coset).range,
      kernel.val ∈ support)
    (hfield : FixedProductSupportedFieldLaw P embedding modulus
      coset.1 support phase packet) :
    ∃ gauge :
        (cosetTypedGeneratorHom modulus coset).range → ℂ,
      FixedProductLocalPacketNormalizedPhase P modulus
        embedding packet coset gauge ∧
      GroupCopyQuadraticPhase
        (cosetTypedGeneratorHom modulus coset).range gauge := by
  let L := (cosetTypedGeneratorHom modulus coset).range
  let base : support :=
    ⟨cosetTypedVector modulus coset.1 coset.2.1, hbase⟩
  let projection : L →+ support := {
    toFun kernel := ⟨kernel.val, hrange kernel⟩
    map_zero' := by apply Subtype.ext; rfl
    map_add' := by intro x y; apply Subtype.ext; rfl }
  let gauge : L → ℂ := fun kernel =>
    groupCopyShiftPhase phase base (projection kernel)
  refine ⟨gauge, ?_, (hphase.shift base).comp projection⟩
  intro kernel
  have hbaseWord :
      (List.ofFn fun index : Fin coset.1 =>
        (cosetTypedVector modulus coset.1 coset.2.1 index).val) =
          coset.2.1 := by
    apply List.ext_get
    · simp [hvalid.2.1]
    · intro index hleft hright
      have hcanonical := hvalid.2.2.1
        coset.2.1[index] (List.getElem_mem hright)
      simp [cosetTypedVector,
        List.getElem?_eq_getElem hright]
      exact Nat.mod_eq_of_lt hcanonical
  have hbasePhase :
      embedding
        ((P.fieldQuadraticCoefficientWordProgram modulus).run
          (coset.2.1, packet.2.2)) = phase base := by
    rw [← hbaseWord]
    exact hfield base
  let translated : support :=
    ⟨base.val + kernel.val, support.add_mem hbase (hrange kernel)⟩
  have htranslatedPhase :
      embedding
        ((P.fieldQuadraticCoefficientWordProgram modulus).run
          ((List.ofFn fun index : Fin coset.1 =>
            (cosetTypedVector modulus coset.1 coset.2.1 index +
              kernel.val index).val), packet.2.2)) =
        phase (base + projection kernel) := by
    simpa [translated, base, projection, Pi.add_apply]
      using hfield translated
  change embedding
      ((P.fieldQuadraticCoefficientWordProgram modulus).run
        ((List.ofFn fun index : Fin coset.1 =>
          (cosetTypedVector modulus coset.1 coset.2.1 index +
            kernel.val index).val), packet.2.2)) =
      embedding
        ((P.fieldQuadraticCoefficientWordProgram modulus).run
          (coset.2.1, packet.2.2)) * gauge kernel
  rw [htranslatedPhase, hbasePhase]
  change phase (base + projection kernel) =
    phase base * groupCopyShiftPhase phase base
      (projection kernel)
  unfold groupCopyShiftPhase
  exact (mul_div_cancel₀ _ (hphase.ne_zero base)).symm

end SymPlGH.Bridge
