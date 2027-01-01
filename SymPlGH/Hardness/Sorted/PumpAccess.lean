module

public import SymPlGH.Hardness.Sorted.PumpCompile
public import SymPlGH.Hardness.Sorted.HolantCompress
public import SymPlGH.Hardness.Sorted.PaletteScale
public import SymPlGH.Hardness.Ordinary.AtomRestrict
public import SymPlGH.Bridge.PlanarHomFieldAnswerRecode
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine

/-!
# (Section 28): access for a drawn palette of atoms

Theorem 28.6: the palette `{D, T, T⁺}` on the bit labels has
nonhard plane CSP. The physical palette of a family of physical left signatures is
compiled with a free root (`physPalette_rootedCompile`); with access for the
physical labels, Lemma 31.6 at the level of palettes gives access for the palette
restricted to the colours of the block `l₀` on the ports' shore
(`physPalette_restrictAccess`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Pump

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement Channel SymPlGH.HolantNetwork
open SymPlGH.Hardness.Ordinary SymPlGH.Complexity.Structured SymPlGH.Bridge
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {h : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation} {e : ℕ}
  {pal : ℕ → Set (Cycles.Tensor e)} (P : PumpAtomData host F pal)

/-- With zero charges, tally validity and undirected validity agree. -/
theorem undirectedTally_zero (g : PlanarHom.Complexity.MixedCode) :
    UndirectedTallyPlaneValid (fun _ : Fin P.b => (0 : ℤ)) g ↔
      UndirectedPlaneValid (fun _ : Fin P.b => (0 : ℤ)) g := by
  constructor
  · intro hg
    refine ⟨hg.1, fun v => ?_⟩
    simp [undirectedTally, PlanarHom.Complexity.MixedCode.encodedEdgeCharge]
  · intro hg
    refine ⟨hg.1, fun v => ?_⟩
    simp [listTally, PlanarHom.Complexity.MixedCode.encodedEdgeCharge]

/-- Plane validity with zero charges is closed under probes and components. -/
theorem probeClosed_tallyZero :
    BlockRestriction.ProbeClosed (UndirectedTallyPlaneValid (fun _ : Fin P.b => (0 : ℤ))) P.b
      P.identityLabel := by
  have heq : UndirectedTallyPlaneValid (fun _ : Fin P.b => (0 : ℤ)) =
      UndirectedPlaneValid (fun _ : Fin P.b => (0 : ℤ)) := by
    funext g
    exact propext (undirectedTally_zero P g)
  rw [heq]
  exact probeClosed_undirected (fun _ => 0) P.identityLabel rfl

/-- The value recoding of the physical presentation (its field is `F.K`). -/
def physRecode {m : ℕ} (entries : Fin m → P.PhysEntry) (rc : ℕ) :
    Program F.K (physPresentation P entries rc).K
      (PlanarHom.Complexity.numberFieldEncoding F.planarHomBasis).toFinEncoding
      (valueBitEncoding (physPresentation P entries rc)) :=
  (Program.ofPolytime (physPresentation P entries rc).bitEncoding
      (valueBitEncoding (physPresentation P entries rc)) id
      (coordinates_to_bitized_value_polytime (physPresentation P entries rc))).comp
    (Program.ofPolytime (PlanarHom.Complexity.numberFieldEncoding F.planarHomBasis).toFinEncoding
      (physPresentation P entries rc).bitEncoding (LinearMap.id : F.K →ₗ[ℚ] F.K)
      (PlanarHomFieldAnswerRecode.source_to_presentation_bits F.planarHomBasis
        (physPresentation P entries rc) (LinearMap.id : F.K →ₗ[ℚ] F.K)))

/-- The program computes `x`. -/
theorem physRecode_run {m : ℕ} (entries : Fin m → P.PhysEntry) (rc : ℕ) (x : F.K) :
    (physRecode P entries rc).run x = x := by
  simp only [physRecode, Program.comp_run, Program.ofPolytime_run]
  rfl

/-- The colours of the block, numbered. -/
def PumpAtomData.blockEquiv :
    Fin (Fintype.card P.BlockColour) ≃
      {x : Fin (P.l + P.r) // P.blockOf ((Equiv.refl (Fin (P.l + P.r))) x) = .inl P.l₀} :=
  (Fintype.equivFin P.BlockColour).symm

/-- **Access for the physical palette on the block** (Lemma 31.6 at the level of
palettes), from access for the physical labels. -/
theorem physPalette_restrictAccess
    (access : BinaryPaletteAccessOn (UndirectedTallyPlaneValid (fun _ : Fin P.b => (0 : ℤ))) host F P.M)
    (c₀ : Fin (P.l + P.r)) (hc₀ : P.blockOf c₀ = .inl P.l₀) {m : ℕ} (entries : Fin m → P.PhysEntry) (rc : ℕ) :
    SymPlGH.Hardness.Sorted.AtomPaletteAccess host
      (restrictPresentation (physPresentation P entries rc) P.blockOf (Equiv.refl (Fin (P.l + P.r)))
        (.inl P.l₀) P.blockEquiv) :=
  atomPaletteAccess_restrict host (physPresentation P entries rc) F P.M (RingHom.id F.K)
    (Equiv.refl (Fin (P.l + P.r))) P.blockOf _ (physPalette_rootedCompile P entries rc) access
    P.identityLabel (fun x y => by rw [P.identity]; congr) (probeClosed_tallyZero P) (physRecode P entries rc)
    (physRecode_run P entries rc) (.inl P.l₀) P.blockEquiv c₀ hc₀

end SymPlGH.Hardness.Sorted.Pump
