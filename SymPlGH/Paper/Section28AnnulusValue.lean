module

public import SymPlGH.Paper.AnnulusPrinted

/-!
# The value of the averaging annulus (Lemma 28.2(iv))

Lemma 28.2(iv) of the paper with the value written out: the averaging annulus of a gadget with
two terminals on the left whose value `F` is constant on pairs of twin classes has the value
`t² t'² m³ Φ(F)`, where `t` and `t'` are the numbers of twins in a class on the left and on the
right and `m` is the order of the Hadamard factor, times the power `κ^{4ℓ}` of the scalar `κ` of
the presentation of the matrix (`ℓ` the period), which is `1` for the twinned Hadamard matrix
itself; and with the two terminals exchanged it is the same multiple of `Φ(Fᵀ) = Φ(F)ᵀ`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.AnnulusValue

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Hardness.Sorted.PumpOne SymPlGH.Assembly
open SymPlGH.Hardness.Sorted SymPlGH.Paper.AnnulusFree
open scoped Matrix

variable {l r : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) {B : Fin l → Fin r → K}
  (P : PeriodicLift fun x y => ι (B x y))

/-- The constant of the annulus is `κ^{4ℓ} t² t'² m³`. -/
theorem annConst_eq (m : ℕ) (hm : P.period = m + 1) :
    annConst ι P m = P.scale ^ (4 * P.period) * (P.rowSize : ℂ) ^ 2 * (P.colSize : ℂ) ^ 2 *
      (P.order : ℂ) ^ 3 := by
  rw [hm]; rfl

/-- **Lemma 28.2(iv), with the value `t² t'² m³ Φ(F)`.** Under the hypotheses of
`AnnulusFree.lemma_28_2_iv`, the averaging annulus of `G` has the claims of the lemma, its value
on twin classes is `κ^{4ℓ} t² t'² m³ Φ(F)`, and the annulus of the gadget with its terminals
exchanged has the value `κ^{4ℓ} t² t'² m³ Φ(Fᵀ)`, with `Φ(Fᵀ) = Φ(F)ᵀ`. -/
theorem annulus_value (m : ℕ) (hm : P.period = m + 1) {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 2 ⊕ V) E) (hD : Nonempty (OrderedBoundaryDrawing G)) (sort : V → Fin 2)
    (Y : Matrix (Fin P.order) (Fin P.order) ℂ)
    (hY : ∀ s s', ι (AnnulusFree.gadgetValue (B := B) G ![0, 0] sort ![Sum.inl s, Sum.inl s']) =
      Y (P.rowClass s) (P.rowClass s')) :
    annConst ι P m = P.scale ^ (4 * P.period) * (P.rowSize : ℂ) ^ 2 * (P.colSize : ℂ) ^ 2 *
        (P.order : ℂ) ^ 3 ∧
      AnnulusOf ι P m G (Channel.phi P.core Y) ∧
      AnnulusOf ι P m (reflectedBoundaryGraph G) (Channel.phi P.core Yᵀ) ∧
      Channel.phi P.core Yᵀ = (Channel.phi P.core Y)ᵀ := by
  obtain ⟨-, h1, -, h2, h3⟩ := lemma_28_2_iv ι P m hm G hD sort Y hY
  exact ⟨annConst_eq ι P m hm, h1, h2, h3⟩

end SymPlGH.Paper.AnnulusValue
