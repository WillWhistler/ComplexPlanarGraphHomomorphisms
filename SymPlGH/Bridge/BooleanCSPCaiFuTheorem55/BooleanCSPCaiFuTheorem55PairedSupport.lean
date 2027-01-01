module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55RotatePaired

/-!
# Support of the actual Lemma 2.38 power chain

The physical pair contraction never creates a mixed-pair entry if
both inputs have the paired-only normal form. Thus the two-state
power readout determines the complete four-port table, including
every zero entry needed by the interpolation reduction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

noncomputable section

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Paired-only support survives one literal planar two-copy join. -/
theorem caiFuFourPairedOnly_pair_rotate
    (caps : ActualEqualityCaps palette)
    (first second : PaletteFormalBoundary palette
      (fun _ : Fin 4 => false))
    (hfirst : CaiFuFourPairedOnly first.sourceValue)
    (hsecond : CaiFuFourPairedOnly second.sourceValue) :
    CaiFuFourPairedOnly
      (caiFuLemma46QuaternaryPair first (caiFuFourRotateTwo second)
        (caps.cap false) (caps.cap false)).sourceValue := by
  have hcap (a b : Fin 2) :
      (caps.cap false).sourceValue ![a,b] =
        if a = b then 1 else 0 := by
    simpa using congrFun (caps.value false) ![a,b]
  intro bits hbad
  rw [caiFuLemma46QuaternaryPair_copyValue _ _ _ _ hcap hcap]
  simp_rw [caiFuFourRotateTwo_value]
  rcases hbad with hleft | hright
  · have hzero (a w : Fin 2) :
        first.sourceValue ![bits 0,bits 1,a,w] = 0 :=
      hfirst _ (Or.inl hleft)
    simp_rw [hzero]
    simp
  · have hzero (w a : Fin 2) :
        second.sourceValue ![w,a,bits 2,bits 3] = 0 :=
      hsecond _ (Or.inr hright)
    simp_rw [hzero]
    simp

/-- Every actual positive chain retains precisely the paired-only
support of its original four-port source. -/
theorem caiFuFourPowerBoundary_pairedOnly
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (hsupport : CaiFuFourPairedOnly source.sourceValue)
    (n : ℕ) :
    CaiFuFourPairedOnly
      (caiFuFourPowerBoundary caps source n).sourceValue := by
  induction n with
  | zero => exact hsupport
  | succ n ih =>
      change CaiFuFourPairedOnly
        (caiFuLemma46QuaternaryPair
          (caiFuFourPowerBoundary caps source n)
          (caiFuFourRotateTwo source)
          (caps.cap false) (caps.cap false)).sourceValue
      exact caiFuFourPairedOnly_pair_rotate caps
        (caiFuFourPowerBoundary caps source n) source ih hsupport

/-- The two-state matrix power specifies every entry of the actual
four-port chain, including all twelve off-support entries. -/
theorem caiFuFourPowerBoundary_completeTable
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (hsupport : CaiFuFourPairedOnly source.sourceValue)
    (n : ℕ) (bits : Fin 4 → Fin 2) :
    (caiFuFourPowerBoundary caps source n).sourceValue bits =
      if bits 0 = bits 1 ∧ bits 2 = bits 3 then
        (caiFuFourOuterBlock source.sourceValue ^ (n + 1))
          (bits 0) (bits 2)
      else 0 := by
  by_cases hpair : bits 0 = bits 1 ∧ bits 2 = bits 3
  · have hbits : bits = ![bits 0,bits 0,bits 2,bits 2] := by
      funext i
      fin_cases i <;> simp [hpair.1, hpair.2]
    rw [hbits]
    simpa using caiFuFourPowerBoundary_paired_entry caps source hsupport n
      (bits 0) (bits 2)
  · have hbad : bits 0 ≠ bits 1 ∨ bits 2 ≠ bits 3 := by
      tauto
    simp [hpair, caiFuFourPowerBoundary_pairedOnly caps source hsupport n bits hbad]

end

end SymPlGH.Bridge
