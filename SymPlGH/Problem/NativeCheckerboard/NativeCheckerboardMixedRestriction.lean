module

public import SymPlGH.Core.Checkerboard.CheckerboardMixedPassageBlocks
public import SymPlGH.Core.DoubleHadamardNeutralPassage
public import SymPlGH.Problem.Marked.MarkedCheckerboardEncoder
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSourceCable
public import SymPlGH.Problem.Native.NativeSupportedProbePassage

/-!
# Restrict the two-source checkerboard cable on its original cut

The supported passage uses the same occupied chart at the two
physical host sites. Its scalar records the two source crossings,
the two straight rails, the probe identity and the host projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X Z : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X] [Fintype Z]
  {side hostSide : Bool} {colour hostColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}

local notation "Colour" => Fin l ⊕ Fin r
local notation "site" => (fun _ : Fin 1 => hostSide)
local notation "probe" => (fun _ : Fin 1 => side)
local notation "host" => neutralChannelWord hostSide
local notation "singlePin" => singleHostNumbering hostColour
local notation "probePin" => singleHostNumbering colour
local notation "hostPins" => returnAppendPins singlePin singlePin
local notation "fullPins" => physicalChannelNumbering hostColour
local notation "leftPins" => returnAppendPins probePin hostPins
local notation "rightPins" => returnAppendPins hostPins probePin
local notation "K" => physicalPinChart fullPins
local notation "E" => physicalPinChart probePin
local notation "B" => physicalPinChart singlePin
local notation "neutralSite" => (0 : Fin 1 → R.PortCurrent)
local notation "neutral_host" => (0 : Fin 2 → R.PortCurrent)

omit [Fintype I] [DecidableEq I] [Nonempty I] in
/-- The same two-site numbering as the ordered pair of one-site cuts. -/
theorem physicalChannelNumbering_append : fullPins = hostPins := by
  ext p j
  fin_cases j <;> rfl

private theorem orderedProductChart_appendRead {n m : ℕ} {A B₀ U V : Type}
    (a : A ↪ (Fin n → Colour)) (b : B₀ ↪ (Fin m → Colour))
    (J : Matrix (Fin n → Colour) U ℂ) (T : Matrix (Fin m → Colour) V ℂ) :
    (orderedProductChart J T).submatrix (returnAppendPins a b) id =
      J.submatrix a id ⊗ₖ T.submatrix b id := by
  ext p q
  change (J ⊗ₖ T) ((Fin.appendEquiv n m).symm (Fin.appendEquiv n m (a p.1, b p.2))) q = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [Nonempty I] [DecidableEq X] in
private theorem mixedPassage_numbered (V : Matrix (I × I) X ℂ)
    (S : Matrix (X × I) (I × X) ℂ)
    (G : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0) (s : P.field.K)
    (read : G.table.map embed = embed s •
      (orderedProductChart (K * V) E * S * (orderedProductChart E (K * V))ᴴ)) :
    (G.table.submatrix rightPins leftPins).map embed = embed s • transportCodePassage V S := by
  let A := orderedProductChart E (K * V)
  let T := orderedProductChart (K * V) E
  have hostRead : (K * V).submatrix hostPins id = V := by
    rw [← physicalChannelNumbering_append, Matrix.submatrix_mul _ _ _ id id Function.bijective_id,
      physicalPinChart_read, Matrix.submatrix_id_id, Matrix.one_mul]
  have src : A.submatrix leftPins id = (1 : Matrix I I ℂ) ⊗ₖ V := by
    rw [show A = orderedProductChart E (K * V) from rfl, orderedProductChart_appendRead,
      physicalPinChart_read, hostRead]
  have dst : T.submatrix rightPins id = V ⊗ₖ (1 : Matrix I I ℂ) := by
    rw [show T = orderedProductChart (K * V) E from rfl, orderedProductChart_appendRead,
      physicalPinChart_read, hostRead]
  have readCut : (T * S * Aᴴ).submatrix rightPins leftPins =
      (T.submatrix rightPins id) * S * (A.submatrix leftPins id)ᴴ := by
    rw [Matrix.conjTranspose_submatrix]
    change _ = (T.submatrix rightPins (Equiv.refl (X × I))) *
      S.submatrix (Equiv.refl (X × I)) (Equiv.refl (I × X)) * Aᴴ.submatrix (Equiv.refl (I × X)) leftPins
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have numbered := congrArg
    (fun M : Matrix (Fin (2 + 1) → Colour) (Fin (1 + 2) → Colour) ℂ => M.submatrix rightPins leftPins) read
  change (G.table.submatrix rightPins leftPins).map embed =
    embed s • (T * S * Aᴴ).submatrix rightPins leftPins at numbered
  rwa [readCut, dst, src, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at numbered

/-- The invariant support and the passage on exactly its original
physical cuts follow from the two placed source crossings. -/
theorem NativeUniformCodeModel.checkerboard_mixed_source_restriction
    (C : NativeUniformCodeModel R hostSide hostColour embed)
    (control : CheckerboardEncoderControl R hostSide hostColour embed)
    {H₀ H₁ : Matrix I I ℂ} (h₀ : H₀.IsHadamard) (h₁ : H₁.IsHadamard)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (F : Matrix (I × I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (native : NativeAnchoredChannel R host fullPins embed (normalizedGramChannel F mass))
    (absorbs : normalizedGramChannel F mass * C.expectation = normalizedGramChannel F mass)
    (V : Matrix (I × I) X ℂ) (iso : Vᴴ * V = 1)
    (chart : ∀ v, v ∈ krausColumnSpan F ↔ ∃ w : X → ℂ, V *ᵥ w = v)
    (crossing₀ crossing₁ : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe) 0 0)
    (probeIdentity : MarkedRectangularOperator R probe probe 0 0)
    (projector : MarkedRectangularOperator R host host 0 0)
    (s₀ s₁ e q : P.field.Kˣ)
    (read₀ : crossing₀.table.map embed = embed (s₀ : P.field.K) •
      (orderedProductChart B E * checkerboardSourceCrossing H₀ * (orderedProductChart E B)ᴴ))
    (read₁ : crossing₁.table.map embed = embed (s₁ : P.field.K) •
      (orderedProductChart B E * checkerboardSourceCrossing H₁ * (orderedProductChart E B)ᴴ))
    (readE : probeIdentity.table.map embed = embed (e : P.field.K) • (E * Eᴴ))
    (readQ : projector.table.map embed = embed (q : P.field.K) • ((K * V) * (K * V)ᴴ)) :
    let S := mixedProbePassage (checkerboardSourceCrossing H₀) (checkerboardSourceCrossing H₁)
    let own := restrictProbePassage V S
    let t := (control.wireScale : P.field.K)
    (∀ z y, passageBlock S z y * V = V * passageBlock own z y) ∧
      CheckerboardBlockProjections own ∧
      ∃ placed : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe)
          (Fin.append neutralSite neutral_host) (Fin.append neutral_host neutralSite),
        (placed.table.submatrix rightPins leftPins).map embed =
          embed ((t^2 * s₀ * s₁) * ((e : P.field.K) * q)) • transportCodePassage V own := by
  intro S own t
  have edge (a b) := embed.injective ((control.edge a b).trans (control.compatible _).symm)
  have left (i x) := embed.injective ((control.left i x).trans (control.compatible _).symm)
  have right (i x) := embed.injective ((control.right i x).trans (control.compatible _).symm)
  obtain ⟨image,L,readL⟩ := C.checkerboardMixedSourceCable_read h₀ h₁ control.complete finite F positive native
    absorbs colour crossing₀ crossing₁ probeIdentity control.wire (e : P.field.K) t s₀ s₁
    e.ne_zero control.wireScale.ne_zero s₀.ne_zero s₁.ne_zero readE control.readWire read₀ read₁
    control.mirror control.conjugate control.compatible edge left right
  have keeps := mixedProbePassage_restrict_keeps (krausColumnSpan F) V chart
    (checkerboardSourceCrossing H₀) (checkerboardSourceCrossing H₁) image
  have slide := restrictProbePassage_block_slide V iso S keeps
  have blocks := mixedProbePassage_blocks (checkerboardSourceCrossing H₀) (checkerboardSourceCrossing H₁)
    (checkerboardSourceCrossing_blocks h₀) (checkerboardSourceCrossing_blocks h₁)
  refine ⟨slide, blocks.restrictProbe V iso keeps, ?_⟩
  let G := (probeIdentity.neutralParallel projector).series L
  have read := table_nativeSupportedProbePassage K E (physicalPinChart_isometry _)
    (physicalPinChart_isometry _) V S slide probeIdentity projector L embed e q
    (t^2*s₀*s₁) readE readQ readL
  let placed : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe)
      (Fin.append neutralSite neutral_host) (Fin.append neutral_host neutralSite) :=
    G.castWordsAndCurrents rfl rfl
    (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
  refine ⟨placed, ?_⟩
  change (placed.table.submatrix rightPins leftPins).map embed = _
  rw [show placed.table = G.table from table_castWordsAndCurrents _ _ _ _ _]
  exact mixedPassage_numbered V own G _ read

end SymPlGH.TwoSorted
