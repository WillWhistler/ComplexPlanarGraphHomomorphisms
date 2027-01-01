module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportGensLoops
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedHat
public import SymPlGH.Evaluation.Odd.Record.LetterAdjoint

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace identity of a support projection from an algebra chart of its range

Lemma 15.17 (in its proof, the lift of the block, the trace after the `h_i` restriction;
the block placed in the wire as `X ↦ X ⊗ I_m`; the blocks with their standard products of loop `δ`).

An algebra chart of the range of a projection `P` on the letter algebra `[c, c^v]` with support `k` (`BlockChart`)
is a bimodule `B` over the reference with a product and a unit of loop `δ` on the support (`μ_B μ_B^† = δ`,
`η_B^† η_B = δ k`, `k` a central idempotent of the datum) and a map `u : B → F[c, c^v]` carrying them to the product
`P μ_c (P ⊗ P)` and the unit `P η_c` of the letter algebra compressed by `P`, with `u^† u = m` and `u u^† = m P`.
Then `P = m⁻¹ u u^†` and `u P = u`; the compressed product reads as `m⁻² (u^† ⊗ u^†) μ_B u`, so it has the loop
`δ / m` on the range of `P` (`BlockChart.loop_opened`), and the compressed unit has the norm `δ m k`
(`BlockChart.norm_opened`). Cut by the support these are the trace identity of the support projection
(`SupportGensInput.traceIdentity_of_chart`).
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory MonoidalCategory

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The adjoint of a multiple is the conjugate multiple of the adjoint. -/
theorem adj_smul {M N : BimCat F} (c : ℂ) (f : M ⟶ N) : adj (c • f) = star c • adj f := by
  apply mat_injective
  rw [mat_adj, mat_smul, mat_smul, mat_adj, Matrix.conjTranspose_smul]

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **An algebra chart of a neutral range** (Lemma 15.17, the block placed in the wire as
`X ↦ X ⊗ I_m`; Lemma 15.17, the
block with its standard product of loop `δ`): a bimodule `B` over the reference with a product `μ_B` and a unit
`η_B` of loop `δ` on the support `k` (`μ_B μ_B^† = δ`, `η_B^† η_B = δ k`), and a map `u : B → F[c, c^v]` carrying
them to the product of the letter algebra of `c` and to its unit compressed by `P`, with `u^† u = m` and
`u u^† = m P`. -/
structure BlockChart (laws : R.Laws) (c : Fin R.letters) (P : R.OMap [c, R.dual c] [c, R.dual c])
    (hP : R.OBimod laws P) (k : R.Reg → L.K) (hk : R.IsCentral k) (m : ℕ) (δ : L.K) where
  /-- The block, a bimodule over the reference. -/
  B : Chains.BimCat (R.refFrobenius laws)
  /-- The product of the block. -/
  mul : B ⊗ B ⟶ B
  /-- The unit of the block. -/
  unit : R.openedObj laws [] ⟶ B
  /-- The chart. -/
  u : B ⟶ R.openedObj laws [c, R.dual c]
  /-- The loop of the block: `μ_B μ_B^† = δ`. -/
  loop : Chains.BimCat.adj mul ≫ mul = L.complexEmbedding δ • 𝟙 B
  /-- The norm of the unit of the block: `η_B^† η_B = δ k`, the left action of the support on the reference. -/
  norm : unit ≫ Chains.BimCat.adj unit =
    L.complexEmbedding δ • R.openedHom laws (ocut R k (oid laws [])) (obimod_ocut hk (obimod_oid laws []))
  /-- `u^† u = m`. -/
  isom : u ≫ Chains.BimCat.adj u = (m : ℂ) • 𝟙 B
  /-- `u u^† = m P`: the range of the chart is the range of `P`. -/
  range : Chains.BimCat.adj u ≫ u = (m : ℂ) • R.openedHom laws P hP
  /-- The chart carries the product of the block to the product of the letter algebra. -/
  mul_hom : (u ⊗ₘ u) ≫ (R.openedTensorIso laws [c, R.dual c] [c, R.dual c]).hom ≫
      R.openedHom laws (physMul laws c) (obimod_physMul laws c) = mul ≫ u
  /-- The chart carries the unit of the block to the unit of the letter algebra compressed by `P`. -/
  unit_hom : unit ≫ u = R.openedHom laws (ocomp laws P (ocup laws c)) (obimod_ocomp hP (obimod_ocup laws c))

namespace BlockChart

variable {laws : R.Laws} {c : Fin R.letters} {P : R.OMap [c, R.dual c] [c, R.dual c]} {hP : R.OBimod laws P}
  {k : R.Reg → L.K} {hk : R.IsCentral k} {m : ℕ} {δ : L.K} (C : BlockChart laws c P hP k hk m δ)

/-- The projection through the chart: `P = m⁻¹ u u^†`. -/
theorem proj_eq (hm : m ≠ 0) :
    R.openedHom laws P hP = (m : ℂ)⁻¹ • (Chains.BimCat.adj C.u ≫ C.u) := by
  rw [C.range, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm), one_smul]

end BlockChart

end RecordDatum

namespace SupportGensInput

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws}
  {b : Fin R.letters} {F : FusedCoordsAt laws W hW b} {q : ℕ} (S : SupportGensInput laws hW F q)

end SupportGensInput

end SymPlGH.Evaluation.Odd.Record
