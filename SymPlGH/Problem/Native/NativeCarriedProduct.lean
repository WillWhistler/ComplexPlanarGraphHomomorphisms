module

public import SymPlGH.Problem.Native.NativeCarriedCurrentCharts
public import SymPlGH.Problem.Native.NativeCurrentProductCoordinates
public import SymPlGH.Problem.Native.NativeMatrixReaderNaturality

/-!
# Current products in the original carried charts

The original matrix product restricted to the three current charts
is the normalized version of the atom product. Its opposite-passage
square is the compressed square of the ambient mixed cable.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "H" => I × I
local notation "μ" => (matrixHostProductMatrix : Matrix H (H × H) ℂ)

/-- Matrix multiplication has the atom product as its normalized
read on the two actual current charts. -/
theorem carriedCurrentProduct_coordinates
    (a₀ : Atom) (V W : Matrix I I ℂ) (p : Equiv.Perm Atom)
    (iso : Wᴴ * W = 1) (permutes : ∀ a, W * C.split.codeAtom a * Wᴴ = C.split.codeAtom (p a)) :
    (C.codeAtomLength a₀ • μ) *
        (C.carriedAtomProbeChart V a₀ ⊗ₖ C.carriedAtomProbeChart W a₀) =
      C.carriedAtomProbeChart (V * W) a₀ * permutedAtomProduct p := by
  let J := C.carriedAtomProbeChart V a₀
  let K := C.carriedAtomProbeChart W a₀
  let L := C.carriedAtomProbeChart (V * W) a₀
  let s := C.codeAtomLength a₀
  let X (g : Atom) := normalizedCurrentAtom C.split.codeAtom V s g
  let Y (h : Atom) := normalizedCurrentAtom C.split.codeAtom W s h
  ext q ⟨g, h⟩
  have col : (J ⊗ₖ K).col (g, h) = matrixHostPairEntries (X g) (Y h) := by
    funext ⟨⟨a,b⟩,⟨c,d⟩⟩
    change J (a,b) g * K (c,d) h = X g a b * Y h c d
    dsimp only [J, K]
    rw [C.carriedAtomProbeChart_entry, C.carriedAtomProbeChart_entry]
    rfl
  have out : (L * permutedAtomProduct p) q (g, h) = if g = p h then L q h else 0 := by
    rw [Matrix.mul_apply]
    by_cases same : g = p h <;> simp [permutedAtomProduct, same, mul_ite]
  have hh : ((s • μ) * (J ⊗ₖ K)) q (g,h) =
      entries (s • (X g * Y h)) q := by
    change ((s • μ) *ᵥ (J ⊗ₖ K).col (g,h)) q = _
    rw [col, Matrix.smul_mulVec, matrixHostProductMatrix_mulVec]
    rfl
  change ((s • μ) * (J ⊗ₖ K)) q (g,h) = (L * permutedAtomProduct p) q (g,h)
  rw [hh, out, normalizedCurrentAtom_mul _ C.split.codeAtom_mul _ _ p iso permutes _ (C.atomChartLength_live a₀)]
  by_cases same : g = p h
  · rw [ite_eq_left same, ite_eq_left same]
    exact (C.carriedAtomProbeChart_entry (V * W) a₀ h q.1 q.2).symm
  · simp only [ite_eq_right same, entries, Matrix.zero_apply]

/-- Restrict the original product to the literal two input ranges
and the product range. -/
theorem carriedCurrentProduct_sandwich
    (a₀ : Atom) (V W : Matrix I I ℂ) (p : Equiv.Perm Atom)
    (vi : Vᴴ * V = 1) (vc : V * Vᴴ = 1) (wi : Wᴴ * W = 1) (wc : W * Wᴴ = 1)
    (permutes : ∀ a, W * C.split.codeAtom a * Wᴴ = C.split.codeAtom (p a)) :
    let J := C.carriedAtomProbeChart V a₀
    let K := C.carriedAtomProbeChart W a₀
    let L := C.carriedAtomProbeChart (V * W) a₀
    (L * Lᴴ) * (C.codeAtomLength a₀ • μ) * ((J * Jᴴ) ⊗ₖ (K * Kᴴ)) =
      L * permutedAtomProduct p * (J ⊗ₖ K)ᴴ := by
  let J := C.carriedAtomProbeChart V a₀
  let K := C.carriedAtomProbeChart W a₀
  let L := C.carriedAtomProbeChart (V * W) a₀
  have li : Lᴴ * L = 1 := by
    apply C.carriedAtomProbeChart_isometry
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc Vᴴ V, vi, Matrix.one_mul, wi]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc V, ← Matrix.mul_assoc W Wᴴ, wc, Matrix.one_mul, vc]
  change (L*Lᴴ) * (C.codeAtomLength a₀ • μ) * ((J*Jᴴ) ⊗ₖ (K*Kᴴ)) =
    L * permutedAtomProduct p * (J ⊗ₖ K)ᴴ
  have both : (J * Jᴴ) ⊗ₖ (K * Kᴴ) = (J ⊗ₖ K) * (J ⊗ₖ K)ᴴ := by
    rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
  have fixed : (L * Lᴴ) * L = L := by rw [Matrix.mul_assoc, li, Matrix.mul_one]
  calc
    _ = (L * Lᴴ) * ((C.codeAtomLength a₀ • μ) * (J ⊗ₖ K)) * (J ⊗ₖ K)ᴴ := by
      rw [both]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [C.carriedCurrentProduct_coordinates a₀ V W p wi permutes,
        ← Matrix.mul_assoc (L * Lᴴ) L, fixed]

end SymPlGH.TwoSorted.NativeUniformCodeModel
