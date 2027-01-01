module

public import SymPlGH.Paper.Section28AnnulusValue

/-!
# The value of the averaging annulus when the scalar is one (Lemma 28.2(iv))

In Sections 28 and 29 the twinned Hadamard matrix is divided by its scalar, so that its entries
are roots of unity of the full period `ℓ`. Then the averaging annulus of a gadget with two
terminals on the left whose value `F` is constant on pairs of twin classes has the value
`t² t'² m³ Φ(F)`, and with the two terminals exchanged the value `t² t'² m³ Φ(Fᵀ)`, with
`Φ(Fᵀ) = Φ(F)ᵀ`.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.AnnulusValue

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Hardness.Sorted.PumpOne SymPlGH.Assembly
open SymPlGH.Hardness.Sorted SymPlGH.Paper.AnnulusFree
open scoped Matrix

variable {l r : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) {B : Fin l → Fin r → K}
  (P : PeriodicLift fun x y => ι (B x y))

/-- If every entry of the matrix is a root of unity of the full period, so is the scalar of the
presentation. -/
theorem scale_pow_period (hroot : ∀ x y, ι (B x y) ^ P.period = 1) :
    P.scale ^ P.period = 1 := by
  obtain ⟨x, -⟩ : Nonempty {x // P.rowClass x = ⟨0, P.order_pos⟩} :=
    Fintype.card_pos_iff.mp (by rw [P.row_card]; exact P.rowSize_pos)
  obtain ⟨y, -⟩ : Nonempty {y // P.colClass y = ⟨0, P.order_pos⟩} :=
    Fintype.card_pos_iff.mp (by rw [P.col_card]; exact P.colSize_pos)
  have h := hroot x y
  rw [P.entry x y, mul_pow, mul_pow, mul_pow, P.rowPhase_pow_period, P.colPhase_pow_period,
    P.core_pow_period] at h
  simpa using h

/-- **Lemma 28.2(iv), with the scalar one.** Let the entries of the matrix be roots of unity of
the full period `ℓ = m + 1` (the matrix divided by its scalar, as in Sections 28 and 29), and let
`G` be a gadget with two terminals on the left whose value `F` is constant on pairs of twin
classes, read on the classes as `Y`. Then the constant of the averaging annulus is
`t² t'² m³` (`t`, `t'` the numbers of twins in a class on the left and on the right, `m` the order
of the Hadamard factor); the averaging annulus of `G` has two terminals of degree `ℓ` on the
left, its new inner vertices are neutral except for `w` and `z` at terminals of `G` that are not
neutral, it is connected if `G` is, and its value on twin classes is `t² t'² m³ Φ(F)`; the gadget
with its terminals exchanged has the value `Fᵀ`, its annulus has the value `t² t'² m³ Φ(Fᵀ)`, and
`Φ(Fᵀ) = Φ(F)ᵀ`. -/
theorem lemma_28_2_iv_printed (hroot : ∀ x y, ι (B x y) ^ P.period = 1) (m : ℕ)
    (hm : P.period = m + 1) {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 2 ⊕ V) E) (hD : Nonempty (OrderedBoundaryDrawing G)) (sort : V → Fin 2)
    (Y : Matrix (Fin P.order) (Fin P.order) ℂ)
    (hY : ∀ s s', ι (AnnulusFree.gadgetValue (B := B) G ![0, 0] sort ![Sum.inl s, Sum.inl s']) =
      Y (P.rowClass s) (P.rowClass s')) :
    annConst ι P m = (P.rowSize : ℂ) ^ 2 * (P.colSize : ℂ) ^ 2 * (P.order : ℂ) ^ 3 ∧
      AnnulusOf ι P m G (Channel.phi P.core Y) ∧
      (∀ s s', ι (AnnulusFree.gadgetValue (B := B) (reflectedBoundaryGraph G) ![0, 0] sort
        ![Sum.inl s, Sum.inl s']) = Yᵀ (P.rowClass s) (P.rowClass s')) ∧
      AnnulusOf ι P m (reflectedBoundaryGraph G) (Channel.phi P.core Yᵀ) ∧
      Channel.phi P.core Yᵀ = (Channel.phi P.core Y)ᵀ := by
  obtain ⟨-, h1, h2, h3, h4⟩ := lemma_28_2_iv ι P m hm G hD sort Y hY
  refine ⟨?_, h1, h2, h3, h4⟩
  rw [annConst_eq ι P m hm, mul_comm 4, pow_mul, scale_pow_period ι P hroot, one_pow, one_mul]

end SymPlGH.Paper.AnnulusValue
