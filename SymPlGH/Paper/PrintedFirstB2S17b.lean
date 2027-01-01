module

public import SymPlGH.Paper.Section17ShiftsClassMap
public import SymPlGH.Paper.Section17ShiftsBlocks

/-!
# Printed statements of Section 17 on the translations by a moment

* `lemma_17_8_printed`: Lemma 17.8 (translations by a moment).
-/

@[expose] public section

attribute [local simp] Function.swap

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PrintedFirstB2

open SymPlGH.Paper.OddMoment
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Assembly SymPlGH.FiniteType PlanarHom SymPlGH SymPlGH.ChannelProjection
open SymPlGH.Evaluation.Ordinary.TypedRecord (LineLetter lineTransport lineProbeGroup lineProbeCharge
  lineLetterPass)
open scoped Matrix Kronecker

section Translations

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M) {N r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)

include scale hr₀ hrh₀ hW₀ in
/-- **Lemma 17.8 (translations by a moment)**, as printed, on an ordinary sheet with unit diagonal,
scale one and finite type, with an odd residue `r₀` below the period at which a moment does not vanish.
For every moment vector (the state of a line letter `ℓ` on its group of colour wires) the translation
`trl_ℓ` is a linear bijection of the commutant `𝒜′` of the grades (`lineProbeCharge`, acting as
`lineTransport`) that preserves products, adjoints and the inner product of matrices, has finite order,
fixes `I` and satisfies `c (vec X ⊗ t) = t ⊗ vec (trl_ℓ X)`; the translations commute and generate a
finite abelian group. (i) Each translation is the restriction of a class map; a translation whose
moment vector has a nonzero inner product with a vector passed unchanged is the identity, and so is
that of the moment vector of `μ_{r₀}` on the odd wire. (ii) The passages of two colour wires through
one colour wire and through the odd wire map `vec(𝒜′)` beside the wire onto the wire beside
`vec(𝒜′)`, with blocks `P_{a'a}` orthogonal projections whose rows and columns sum to the identity and
`V_{a'a}` partial isometries with initial and final projection `P_{a'a}`. Finally the passage of two
colour wires through every group of colour and odd wires maps `vec(𝒜′)` beside the group onto the
group beside `vec(𝒜′)`, and its entries commute with every translation. -/
theorem lemma_17_8_printed_core :
    -- the translations
    (∀ ℓ : LineLetter N,
      (∀ X : probeComm (liftAtoms L frt),
        ((lineProbeCharge L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X : probeComm (liftAtoms L frt)) :
          Matrix (Fin L.order) (Fin L.order) ℂ) = lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X) ∧
      (∀ X ∈ probeComm (liftAtoms L frt), ∀ Z ∈ probeComm (liftAtoms L frt),
        lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ (X * Z) =
          lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X * lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ Z) ∧
      (∀ X : Matrix (Fin L.order) (Fin L.order) ℂ,
        lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ Xᴴ = (lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X)ᴴ) ∧
      (∀ X ∈ probeComm (liftAtoms L frt), ∀ Z ∈ probeComm (liftAtoms L frt),
        ∑ a, ∑ b, star (lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X a b) *
            lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ Z a b = ∑ a, ∑ b, star (X a b) * Z a b) ∧
      IsOfFinOrder (lineProbeCharge L hdiag scale frt hr₀ hrh₀ hW₀ ℓ) ∧
      lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ 1 = 1 ∧
      (∀ X ∈ probeComm (liftAtoms L frt), ∀ z a' b',
        passVec (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
            (lineLetterPass L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).word)
            (lineLetterPass L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state X (z, (a', b')) =
          (lineLetterPass L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state z *
            lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X a' b')) ∧
    (∀ ℓ ℓ' : LineLetter N, lineProbeCharge L hdiag scale frt hr₀ hrh₀ hW₀ ℓ *
        lineProbeCharge L hdiag scale frt hr₀ hrh₀ hW₀ ℓ' =
      lineProbeCharge L hdiag scale frt hr₀ hrh₀ hW₀ ℓ' * lineProbeCharge L hdiag scale frt hr₀ hrh₀ hW₀ ℓ) ∧
    Finite (lineProbeGroup L hdiag scale frt (N := N) hr₀ hrh₀ hW₀) ∧
    -- (i)
    ((∀ ℓ : LineLetter N,
      ∃ T : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ,
        Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
          (T.submatrix (finTwoArrowEquiv (Fin L.order)) (finTwoArrowEquiv (Fin L.order)))) ∧
        ∀ X ∈ probeComm (liftAtoms L frt),
          T *ᵥ entries X = entries (lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X)) ∧
    (∀ (ℓ : LineLetter N)
         (u : cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
           (lineLetterPass L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).word → ℂ)
         (_hu : ColourPassesUnchanged (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
           (lineLetterPass L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).word) u)
         (_hne : ∑ x, star (u x) * (lineLetterPass L hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state x ≠ 0),
      ∀ X ∈ probeComm (liftAtoms L frt), lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X = X) ∧
    (∀ (ℓ : LineLetter N) (_hℓ : (ℓ.1 : ℕ) + N = r₀) (_hb : ℓ.2 = false),
      ∀ X ∈ probeComm (liftAtoms L frt), lineTransport L hdiag scale frt hr₀ hrh₀ hW₀ ℓ X = X)) ∧
    -- (ii)
    (-- the passages map `vec(𝒜′)` beside the wire onto the wire beside `vec(𝒜′)`
    (∀ ks ∈ [[WireKind.colour], [WireKind.odd]],
      cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) *
          (pinchChannel (liftAtoms L frt) ⊗ₖ
            (groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ)) =
        ((groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ) ⊗ₖ
            pinchChannel (liftAtoms L frt)) *
          cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) ∧
      (∀ w, ((groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ) ⊗ₖ
            pinchChannel (liftAtoms L frt)) *ᵥ w = w →
        ∃ u, (pinchChannel (liftAtoms L frt) ⊗ₖ
            (groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ)) *ᵥ u = u ∧
          cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) *ᵥ u = w)) ∧
    -- the entries through the colour wire keep `𝒜′` and are orthogonal projections
    (∀ a' a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt),
      passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X ∈
        probeComm (liftAtoms L frt)) ∧
    (∀ a' a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt),
      passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a
          (passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X) =
        passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X) ∧
    (∀ a' a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt), ∀ Z ∈ probeComm (liftAtoms L frt),
      ∑ i, ∑ j, star (passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X i j) *
          Z i j =
        ∑ i, ∑ j, star (X i j) *
          passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a Z i j) ∧
    -- rows and columns sum to the identity
    (∀ a' : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt),
      ∑ a : Fin L.order, passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X = X) ∧
    (∀ a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt),
      ∑ a' : Fin L.order, passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X = X) ∧
    -- the entries through the odd wire keep `𝒜′`
    (∀ a' a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt),
      chartPassBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) (V := pair)
        (probeRefChart L hdiag r₀) a' a X ∈ probeComm (liftAtoms L frt)) ∧
    -- `V_a'a* V_a'a = P_a'a`
    (∀ a' a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt), ∀ Z ∈ probeComm (liftAtoms L frt),
      ∑ i, ∑ j, star (chartPassBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) (V := pair)
          (probeRefChart L hdiag r₀) a' a X i j) *
        chartPassBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) (V := pair)
          (probeRefChart L hdiag r₀) a' a Z i j =
      ∑ i, ∑ j, star (passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X i j) *
          Z i j) ∧
    -- `V_a'a` has an adjoint `W` on `𝒜′`, and `V_a'a W = P_a'a`
    (∀ a' a : Fin L.order, ∃ W : Matrix (Fin L.order) (Fin L.order) ℂ → Matrix (Fin L.order) (Fin L.order) ℂ,
      (∀ X ∈ probeComm (liftAtoms L frt), W X ∈ probeComm (liftAtoms L frt)) ∧
      (∀ X ∈ probeComm (liftAtoms L frt), ∀ Z ∈ probeComm (liftAtoms L frt),
        ∑ i, ∑ j, star (chartPassBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) (V := pair)
            (probeRefChart L hdiag r₀) a' a X i j) * Z i j =
          ∑ i, ∑ j, star (X i j) * W Z i j) ∧
      ∀ X ∈ probeComm (liftAtoms L frt),
        chartPassBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) (V := pair)
            (probeRefChart L hdiag r₀) a' a (W X) =
          passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X)) ∧
    -- the passage through a group of colour and odd wires
    (∀ ks : List WireKind,
      cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) *
          (pinchChannel (liftAtoms L frt) ⊗ₖ
            (groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ)) =
        ((groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ) ⊗ₖ
            pinchChannel (liftAtoms L frt)) *
          cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) ∧
      (∀ w, ((groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ) ⊗ₖ
            pinchChannel (liftAtoms L frt)) *ᵥ w = w →
        ∃ u, (pinchChannel (liftAtoms L frt) ⊗ₖ
            (groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ)) *ᵥ u = u ∧
          cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) *ᵥ u = w) ∧
      ∀ g ∈ lineProbeGroup L hdiag scale frt (N := N) hr₀ hrh₀ hW₀, ∀ k k₀ Z,
        g (chartPassBlockₗ L hdiag scale frt (groupChart L hdiag frt (r₀ := r₀) ks) k k₀ Z) =
          chartPassBlockₗ L hdiag scale frt (groupChart L hdiag frt (r₀ := r₀) ks) k k₀ (g Z)) := by
  obtain ⟨tA, tB, tC, tD⟩ := translation_by_moment L hdiag scale frt (N := N) hr₀ hrh₀ hW₀
  exact ⟨tA, tB, tC, ⟨fun ℓ => translation_classMap L hdiag scale frt hr₀ hrh₀ hW₀ ℓ,
    fun ℓ u hu hne => translation_eq_self_of_inner L hdiag scale frt hr₀ hrh₀ hW₀ ℓ u hu hne,
    fun ℓ hℓ hb => translation_ref_eq_self L hdiag scale frt hr₀ hrh₀ hW₀ ℓ hℓ hb⟩,
    shifts_blocks L hdiag scale frt hr₀ hrh₀ hW₀, tD⟩

end Translations

end SymPlGH.Paper.PrintedFirstB2
