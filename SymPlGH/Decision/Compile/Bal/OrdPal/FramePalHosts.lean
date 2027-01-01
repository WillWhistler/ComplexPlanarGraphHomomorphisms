module

public import SymPlGH.Decision.Compile.Bal.OrdPal.PaletteStates
public import SymPlGH.Evaluation.Ordinary.FrameExtras
public import SymPlGH.Evaluation.Ordinary.OddExtrasHZ
public import SymPlGH.Evaluation.Ordinary.OddReads
public import SymPlGH.Evaluation.Ordinary.ProbeOddLines
public import SymPlGH.Evaluation.Ordinary.ClassWeights
public import SymPlGH.FiniteType.SheetAlgebra

/-!
# The hosts of the palette in the frame ambient

Section 43 (the tested palette: balanced products, unit on `A`, edge state
`vec S`, weights `W'(n, j)` of parity `n`, with `n` read modulo `l`; the concrete category over
the pointed regular frame, in the ambient of the frame with its extras).

The generated maps of the frame ambient of an ordinary sheet (`frameAlph`), at the reference odd
residue `r₀` with the normalisation of the reference field (`probeRefNorm`), form a closed family
containing the hosts of the generators of the palette (`framePalHosts`) in the chart
`j = oddIso D φ` of the reference field `φ = probeRefPhi L r₀`:
* the unit and COPY of `A` and the COPY product on the class strand of `X` are structural;
* the split of `X` is an extra, and the range projection of `X` is `split* split`;
* the class product of two odd letters and the edge state are extras in the same chart.

The weights of every residue `k` are hosted there too (`frame_oddWeight_mem`,
`frame_evenWeight_mem`): the moments are periodic modulo the even period of the lift, which keeps the
parity of `k`; the odd and the nonzero even residues below the period are extras, and at residue zero
the moment of every class is the class size, so the weight is a multiple of the unit.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Evaluation.Structural
open scoped BigOperators Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M)

/-- The generated maps of the frame ambient as a closed family. -/
abbrev frameClosed (r₀ : ℕ) (c₀ : ℂ) : ClosedMaps (cdim L.order) :=
  ClosedMaps.ofAlphabet (frameAlph L hdiag frt r₀ c₀)

/-- The spaces of the closed frame family are the spans of the frame alphabet. -/
theorem frameClosed_S (r₀ : ℕ) (c₀ : ℂ) (X Y : Word Unit) :
    (frameClosed L hdiag frt r₀ c₀).S X Y = (frameAlph L hdiag frt r₀ c₀).homSpan X Y := rfl

/-- A generated map of the structural alphabet is a generated map of the frame ambient. -/
theorem structural_mem_frame (r₀ : ℕ) (c₀ : ℂ) {X Y : Word Unit} {f : Word.Mat (cdim L.order) X Y}
    (hf : f ∈ (structuralAlphabet (triangleDataOfLift L hdiag)).homSpan X Y) :
    f ∈ (frameAlph L hdiag frt r₀ c₀).homSpan X Y :=
  liftAlph_le_frame L hdiag frt r₀ c₀ X Y (structural_mem _ _ hf)

/-- **The hosts of the generators of the palette lie in the frame ambient** (for Theorem 43.9), in the
chart of the reference field of an odd residue `r₀` with a nonzero moment. -/
theorem framePalHosts {r₀ : ℕ} (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) :
    PalHosts (triangleDataOfLift L hdiag) (probeRefPhi L r₀)
      (frameClosed L hdiag frt r₀ (probeRefNorm L r₀)) where
  norm := probeRefPhi_norm L hW₀
  unit := structural_mem_frame L hdiag frt r₀ _ (unit_mem_s (triangleDataOfLift L hdiag))
  copy := structural_mem_frame L hdiag frt r₀ _ (copy_mem_s (triangleDataOfLift L hdiag))
  range := by
    have hs := frameOddExtra_mem L hdiag frt r₀ (probeRefNorm L r₀) OddExtra.split
    have h := (frameAlph L hdiag frt r₀ (probeRefNorm L r₀)).comp_mem hs
      ((frameAlph L hdiag frt r₀ (probeRefNorm L r₀)).adjoint_mem hs)
    have e : chartRange (triangleDataOfLift L hdiag) (probeRefPhi L r₀) (.letter true) =
        (splitTilde (triangleDataOfLift L hdiag) (probeRefPhi L r₀))ᴴ *
          splitTilde (triangleDataOfLift L hdiag) (probeRefPhi L r₀) :=
      (splitTilde_gram (triangleDataOfLift L hdiag) (probeRefPhi_norm L hW₀)).symm
    rw [frameClosed_S, e]
    exact h
  leftAct := structural_mem_frame L hdiag frt r₀ _ (leftActTilde_mem (triangleDataOfLift L hdiag))
  split := frameOddExtra_mem L hdiag frt r₀ (probeRefNorm L r₀) OddExtra.split
  pair := by
    have h := frameSelfPair_mem L hdiag frt r₀ (probeRefNorm L r₀)
    have e : classLeftAct (n := L.order) *
        (oddIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀) ⊗ₖ
          oddIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀))ᴴ =
        (classCopy (n := L.order))ᴴ * ((frameOddChart L hdiag r₀ (probeRefNorm L r₀))ᴴ ⊗ₖ
          (frameOddChart L hdiag r₀ (probeRefNorm L r₀))ᴴ) := by
      rw [conjTranspose_kronecker]
      congr 1
      ext C p
      simp [classLeftAct, classCopy, conjTranspose_apply]
    rw [frameClosed_S, e]
    exact h
  edge := frameEdgeState_mem L hdiag frt r₀ (probeRefNorm L r₀)

/-- The moments are periodic modulo the period of the lift. -/
theorem liftMoment_mod_period (a : Fin L.order) (k : ℕ) :
    liftMoment L a (k % L.period) = liftMoment L a k :=
  liftMoment_mod L (fun x => L.rowPhase_pow_period x) a k

/-- Reducing modulo the even period keeps the parity. -/
theorem mod_period_mod_two (k : ℕ) : k % L.period % 2 = k % 2 :=
  Nat.mod_mod_of_dvd k (even_iff_two_dvd.mp (SymPlGH.Evaluation.Parity.lift_period_even L))

/-- **The odd weights of every odd residue are hosted in the frame ambient**, in the chart. -/
theorem frame_oddWeight_mem (r₀ : ℕ) (c₀ : ℂ) {k : ℕ} (hk : par k = true) :
    oddIso (triangleDataOfLift L hdiag) (liftPhi L r₀ c₀) * clsState (fun C => liftMoment L C k) ∈
      (frameClosed L hdiag frt r₀ c₀).S .empty (.tensor (.letter ()) (.letter ())) := by
  have hk2 : k % 2 = 1 := by simpa [par] using hk
  have hodd : Odd (k % L.period) := Nat.odd_iff.mpr ((mod_period_mod_two L k).trans hk2)
  have hlt : k % L.period < L.period := Nat.mod_lt _ L.period_pos
  have h := frameOddWeight_mem L hdiag frt r₀ c₀ hodd hlt
  have e : frameMomentVec L (k % L.period) = clsState (fun C => liftMoment L C k) := by
    ext C u
    exact liftMoment_mod_period L C k
  rw [e] at h
  exact h

/-- **The even weights of every even residue are hosted in the frame ambient.** -/
theorem frame_evenWeight_mem (r₀ : ℕ) (c₀ : ℂ) {k : ℕ} (hk : par k = false) :
    clsState (fun C => liftMoment L C k) ∈ (frameClosed L hdiag frt r₀ c₀).S .empty (.letter ()) := by
  have hk2 : k % 2 = 0 := by
    have : ¬ (k % 2 = 1) := by simpa [par] using hk
    omega
  have hm : k % L.period % 2 = 0 := (mod_period_mod_two L k).trans hk2
  have e : clsState (fun C => liftMoment L C k) = frameMomentVec L (k % L.period) := by
    ext C u
    exact (liftMoment_mod_period L C k).symm
  rw [e]
  by_cases h0 : k % L.period = 0
  · have e0 : frameMomentVec L (k % L.period) = (L.rowSize : ℂ) • unitMatrix (n := L.order) := by
      ext C u
      simp only [frameMomentVec, Matrix.of_apply, h0, SymPlGH.Evaluation.Ordinary.liftMoment_zero,
        Matrix.smul_apply, unitMatrix,
        smul_eq_mul, mul_one]
    rw [e0]
    exact Submodule.smul_mem _ _
      (structural_mem_frame L hdiag frt r₀ c₀ (unit_mem_s (triangleDataOfLift L hdiag)))
  · have h2 : 2 ≤ k % L.period := by omega
    exact frameEvenWeight_mem L hdiag frt r₀ c₀ (Nat.even_iff.mpr hm) h2 (Nat.mod_lt _ L.period_pos)

end SymPlGH.Decision.Compile.Bal.OrdPal
