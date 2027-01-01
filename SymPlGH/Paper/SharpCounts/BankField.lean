module

public import SymPlGH.Decision.Even.Bound.BankBound

/-!
# The bank bound over the field of the `M`-th roots of unity

The bound of the currents of a bank of Section 42 (Step 2 of the proof of Theorem 42.2, through Lemma 42.3) over
the field `ℚ(ζ_M)` of any `M` for which the block of the presentation consists of `M`-th roots of unity and the
fields take the values `0` and `M`-th roots of unity, read in `ℂ`: every table of a marked operator then lies in
`ℚ(ζ_M)`, so do the channels of the currents, and a bank on a shore with colour set `I` has at most
`3^(φ(M) |I|⁴)` currents (`card_label_le_of_roots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Bound

open SymPlGH.TwoSorted SymPlGH SymPlGH.Decision.GroupBound Module
open scoped Matrix

section Roots

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ (Fin q ⊕ Fin q)}
  {C₀ : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}

/-- **The tables of a presentation whose block and fields are `M`-th roots of unity or zero lie in `ℚ(ζ_M)`.** -/
theorem table_mem_of_roots {M : ℕ} (hM : 0 < M)
    (hb : ∀ x y, D.presentation.field.complexEmbedding (D.presentation.block x y) ^ M = 1)
    (hl : ∀ μ x, D.presentation.field.complexEmbedding (D.presentation.leftFields.get μ x) = 0 ∨
      D.presentation.field.complexEmbedding (D.presentation.leftFields.get μ x) ^ M = 1)
    (hr : ∀ μ y, D.presentation.field.complexEmbedding (D.presentation.rightFields.get μ y) = 0 ∨
      D.presentation.field.complexEmbedding (D.presentation.rightFields.get μ y) ^ M = 1)
    {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → D.residuePalette.PortCurrent}
    {p' : Fin b → D.residuePalette.PortCurrent} (G : MarkedRectangularOperator D.residuePalette u v p p')
    (y : Fin b → Fin q ⊕ Fin q) (x : Fin a → Fin q ⊕ Fin q) :
    D.presentation.field.complexEmbedding (G.table y x) ∈ cycField M := by
  let S : Subsemiring D.presentation.field.K :=
    (cycField M).toSubalgebra.toSubsemiring.comap D.presentation.field.complexEmbedding
  exact table_mem S (fun i j => mem_cycField hM (hb i j))
    (fun μ x => SymPlGH.Decision.Arithmetic.mem_cycField_of_rootOrZero hM (hl μ x))
    (fun μ y => SymPlGH.Decision.Arithmetic.mem_cycField_of_rootOrZero hM (hr μ y)) G y x

/-- **At most `3^(φ(M) |I|⁴)` currents per bank** when the block and the fields of the presentation are `M`-th
roots of unity or zero, read in `ℂ` (Step 2 of the proof of Theorem 42.2). -/
theorem card_label_le_of_roots (B : NativeBankShoreData C₀) {M : ℕ} (hM : 0 < M)
    (hb : ∀ x y, D.presentation.field.complexEmbedding (D.presentation.block x y) ^ M = 1)
    (hl : ∀ μ x, D.presentation.field.complexEmbedding (D.presentation.leftFields.get μ x) = 0 ∨
      D.presentation.field.complexEmbedding (D.presentation.leftFields.get μ x) ^ M = 1)
    (hr : ∀ μ y, D.presentation.field.complexEmbedding (D.presentation.rightFields.get μ y) = 0 ∨
      D.presentation.field.complexEmbedding (D.presentation.rightFields.get μ y) ^ M = 1) :
    Nat.card B.Label ≤ 3 ^ (Nat.totient M * Fintype.card I ^ 4) := by
  have : FiniteDimensional ℚ (cycField M) := finiteDimensional_cycField hM
  have h := card_label_le_of_field B (cycField M) fun x p p' =>
    nativeAnchoredChannel_mem (cycField M)
      (fun G y z => table_mem_of_roots hM hb hl hr G y z) x.selected.channel p p'
  rwa [finrank_cycField hM] at h

end Roots

end SymPlGH.Decision.Even.Bound
