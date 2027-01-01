module

public import SymPlGH.Core.OldCarrierOppositeTransport
public import SymPlGH.Core.TwoCurrentOppositeNaturality
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardMixedRestriction
public import SymPlGH.Problem.Native.NativeCurrentBankSupport

/-!
# The opposite passage of a transported based current

The same old word and its opposite passage occur on both sides of
the square. On each end, the original pair of marked checkerboard
sources gives the actual passage restricted to the corresponding
carried atom chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {side probeSide : Bool} {colour probeColour : I ↪ (Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ} (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "host" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)
local notation "probe" => (fun _ : Fin 1 => probeSide)
local notation "hostPin" => singleHostNumbering colour
local notation "probePin" => singleHostNumbering probeColour
local notation "pins" => physicalChannelNumbering colour
local notation "leftPins" => returnAppendPins probePin (returnAppendPins hostPin hostPin)
local notation "rightPins" => returnAppendPins (returnAppendPins hostPin hostPin) probePin
local notation "B" => physicalPinChart hostPin
local notation "E" => physicalPinChart probePin
local notation "Φ[" V "]" => leftKrausFactor V (C.codeAtomMatrix.submatrix Prod.swap id)

omit [Nonempty I] in
/-- The original carried current absorbs the common expectation
on the input side. -/
theorem carriedCurrent_absorption (V : Matrix I I ℂ) :
    C.carriedCurrentChannel V * C.expectation = C.carriedCurrentChannel V := by
  have unitary : (1 : Matrix I I ℂ)ᴴ * 1 = 1 := by simp
  have acts (a : Atom) : 1 * C.split.codeAtom a * (1 : Matrix I I ℂ)ᴴ =
      C.split.codeAtom ((Equiv.refl Atom) a) := by simp
  have factor : Φ[(1 : Matrix I I ℂ)] = checkerboardCodeAtomFactor C.split.codeAtom := by
    ext ⟨a,b⟩ g
    change ((1 : Matrix I I ℂ) * C.split.codeAtom g) b a = C.split.codeAtom g b a
    rw [Matrix.one_mul]
  have identity : C.carriedCurrentChannel (1 : Matrix I I ℂ) = C.expectation := by
    change normalizedGramChannel Φ[(1 : Matrix I I ℂ)] 1 = C.expectation
    rw [factor]
    exact (C.split.normalizedGramChannel_codeAtoms C.oneMultiplicity).symm
  simpa only [identity, Matrix.mul_one] using
    C.carriedCurrentChannel_product V 1 (Equiv.refl Atom) unitary acts

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Two physical source cubes give the opposite square for the
same based-current transport. Both occupied opposite passages
come from the original marked crossings and the original current
projectors. Their field scalars retain the two ordered source
multipliers on each end of the transport. -/
theorem nativeBasedCurrentTransport_oppositeSquare
    (control : CheckerboardEncoderControl R side colour embed)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (root : Atom) (V W : Matrix I I ℂ)
    (vIso : Vᴴ * V = 1) (vCoiso : V * Vᴴ = 1)
    (wIso : Wᴴ * W = 1) (wCoiso : W * Wᴴ = 1)
    (input : NativeAnchoredChannel R host pins embed (C.carriedCurrentChannel V))
    (output : NativeAnchoredChannel R host pins embed (C.carriedCurrentChannel W))
    (Q₀ Q₁ : MarkedRectangularOperator R host host 0 0)
    (q₀ q₁ : P.field.Kˣ)
    (readQ₀ : Q₀.table.map embed = embed (q₀ : P.field.K) •
      (C.physicalCarriedAtomChart V root * (C.physicalCarriedAtomChart V root)ᴴ))
    (readQ₁ : Q₁.table.map embed = embed (q₁ : P.field.K) •
      (C.physicalCarriedAtomChart W root * (C.physicalCarriedAtomChart W root)ᴴ))
    (A : Matrix (I × D) (D × I) ℂ) (opposite : Matrix (D × I) (I × D) ℂ)
    (aIso : Aᴴ * A = 1) (aCoiso : A * Aᴴ = 1)
    (aHermitian : ∀ z i, (oldCarrierPassageBlock A z i).IsHermitian)
    (β : Matrix (Atom × D) (D × Atom) ℂ)
    (transport : mixedProbePassage A (oppositeProbePassage A) *
      ((1 : Matrix D D ℂ) ⊗ₖ C.carriedAtomProbeChart V root) =
      (C.carriedAtomProbeChart W root ⊗ₖ (1 : Matrix D D ℂ)) * β)
    {H₀ H₁ K₀ K₁ : Matrix I I ℂ}
    (h₀ : H₀.IsHadamard) (h₁ : H₁.IsHadamard) (k₀ : K₀.IsHadamard) (k₁ : K₁.IsHadamard)
    (first : OldCarrierSourceCube A opposite (checkerboardSourceCrossing H₀) (checkerboardSourceCrossing K₀))
    (second : OldCarrierSourceCube A opposite (checkerboardSourceCrossing H₁) (checkerboardSourceCrossing K₁))
    (G₀ G₁ L₀ L₁ : MarkedRectangularOperator R (Fin.append probe site) (Fin.append site probe) 0 0)
    (probeIdentity : MarkedRectangularOperator R probe probe 0 0)
    (g₀ g₁ s₀ s₁ e : P.field.Kˣ)
    (readG₀ : G₀.table.map embed = embed (g₀ : P.field.K) •
      (orderedProductChart B E * checkerboardSourceCrossing H₀ * (orderedProductChart E B)ᴴ))
    (readG₁ : G₁.table.map embed = embed (g₁ : P.field.K) •
      (orderedProductChart B E * checkerboardSourceCrossing H₁ * (orderedProductChart E B)ᴴ))
    (readL₀ : L₀.table.map embed = embed (s₀ : P.field.K) •
      (orderedProductChart B E * checkerboardSourceCrossing K₀ * (orderedProductChart E B)ᴴ))
    (readL₁ : L₁.table.map embed = embed (s₁ : P.field.K) •
      (orderedProductChart B E * checkerboardSourceCrossing K₁ * (orderedProductChart E B)ᴴ))
    (readE : probeIdentity.table.map embed = embed (e : P.field.K) • (E * Eᴴ)) :
    let J := C.carriedAtomProbeChart V root
    let K := C.carriedAtomProbeChart W root
    let p := restrictProbePassage J (mixedProbePassage
      (checkerboardSourceCrossing K₀) (checkerboardSourceCrossing K₁))
    let q := restrictProbePassage K (mixedProbePassage
      (checkerboardSourceCrossing H₀) (checkerboardSourceCrossing H₁))
    let t := (control.wireScale : P.field.K)
    successiveCarrierPassage q opposite * ((1 : Matrix I I ℂ) ⊗ₖ β) =
      (β ⊗ₖ (1 : Matrix I I ℂ)) * successiveCarrierPassage opposite p ∧
    CheckerboardBlockProjections p ∧ CheckerboardBlockProjections q ∧
    ∃ G L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe)
        (Fin.append 0 0) (Fin.append 0 0),
      (G.table.submatrix rightPins leftPins).map embed =
        embed ((t^2 * s₀ * s₁) * ((e : P.field.K) * q₀)) • transportCodePassage J p ∧
      (L.table.submatrix rightPins leftPins).map embed =
        embed ((t^2 * g₀ * g₁) * ((e : P.field.K) * q₁)) • transportCodePassage K q := by
  intro J K p q t
  have jIso : Jᴴ * J = 1 := C.carriedAtomProbeChart_isometry V vIso vCoiso root
  have kIso : Kᴴ * K = 1 := C.carriedAtomProbeChart_isometry W wIso wCoiso root
  obtain ⟨inputSlide,inputBlocks,G,inputRead⟩ :=
    C.checkerboard_mixed_source_restriction control k₀ k₁ finite Φ[V] Nat.one_pos input
      (C.carriedCurrent_absorption V) J jIso (C.carriedCurrent_fullRank root V vIso vCoiso).2
      L₀ L₁ probeIdentity Q₀ s₀ s₁ e q₀ readL₀ readL₁ readE readQ₀
  obtain ⟨outputSlide,outputBlocks,L,outputRead⟩ :=
    C.checkerboard_mixed_source_restriction control h₀ h₁ finite Φ[W] Nat.one_pos output
      (C.carriedCurrent_absorption W) K kIso (C.carriedCurrent_fullRank root W wIso wCoiso).2
      G₀ G₁ probeIdentity Q₁ g₀ g₁ e q₁ readG₀ readG₁ readE readQ₁
  have source := checkerboardSourceCrossing_unitary h₁
  have target := checkerboardSourceCrossing_unitary k₁
  have ambient := oldCarrierOppositeTransport_raw A opposite _ _ _ _ first second
    aIso aCoiso source.1 source.2 target.1 target.2 aHermitian
    (checkerboardSourceCrossing_block_hermitian H₁) (checkerboardSourceCrossing_block_hermitian K₁)
  exact ⟨twoCurrentTransport_oppositeNaturality _ opposite _ _ J K kIso p q β ambient transport
    (restrictProbePassage_slide J _ inputSlide) (restrictProbePassage_slide K _ outputSlide),
    inputBlocks,outputBlocks,G,L,inputRead,outputRead⟩

end SymPlGH.TwoSorted.NativeUniformCodeModel
