module

public import SymPlGH.Paper.Section14StepsFiveWireCrossing
public import SymPlGH.Even.Direct.BankCodeFamily
public import SymPlGH.Problem.Native.NativeCopyPassageHalfBraid

/-!
# The labels pass the colour wires (Lemma 14.41)

The family of label wires is that of the codes `Q_L = 𝒜_L`, `Q_R = 𝒜_R` and `D_R = 𝕯_c` of the bank of the datum
(`FramedProductData.exists_codeProbes_left`, `FramedProductData.exists_codeProbes_right`): each passes the colour
wire of each side by a realisable passage between label wires (`NativeProbePlacement`: a unitary passage, placed,
carrying the vector `𝟙` of the colour wire across and natural for the copying tensor of the label wire).

* `probePlacements_halfBraid`: two such passages of label wires `A`, `B` through one colour wire satisfy the
  Yang–Baxter relation with every realisable passage `C` of `A` through `B` between label wires, at finite type at
  the five wires `A, B, V, B, A`: the vector `𝟙` of the colour wire is transparent to both (Lemma 13.9).
* `labels_pass_colours`: Lemma 14.41 at the datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsLabelsPass

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator FieldReaderCycle
  SymPlGH.Paper.StepsFiveWire SymPlGH.Record.Direct SymPlGH.Envelope
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding

/-- **Two passages of label wires through one colour wire satisfy the Yang–Baxter relation** with a realisable
passage `C` of `A` through `B` between label wires, at finite type at the five wires. -/
theorem probePlacements_halfBraid (positive : 0 < q) {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb)
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty A] [Nonempty B]
    {a b : ℕ} {pa : Fin a → Bool} {pb : Fin b → Bool}
    {J : Matrix (Fin a → Fin q ⊕ Fin q) A ℂ} {K : Matrix (Fin b → Fin q ⊕ Fin q) B ℂ}
    (VA : NativeProbePlacement D.residuePalette colour emb side pa J)
    (VB : NativeProbePlacement D.residuePalette colour emb side pb K)
    (C : Matrix (B × A) (A × B) ℂ) (ci : Cᴴ * C = 1) (cc : C * Cᴴ = 1)
    (copyCA : MatrixPassNatural (successiveCablePassage C C) C (coordinateCopy (C := A))ᴴ)
    (copyCB : MatrixPassNatural (successiveCablePassage (secondProbeExchange C) (secondProbeExchange C))
      (secondProbeExchange C) (coordinateCopy (C := B))ᴴ)
    (units : ProbeExchangeUnits C)
    (nativeC : C ∈ D.neutralCodeMapBank (Fin.append pa pb) (Fin.append pb pa) (orderedProductChart J K)
      (orderedProductChart K J))
    (finite : (ResidueBoundaryGadget.rays D.residuePalette (operatorContour
      (fiveRailWord pa pb (fun _ : Fin 1 => side)) (fiveRailWord pa pb (fun _ : Fin 1 => side)))).Finite) :
    ProbeHalfBraid C VA.passage VB.passage := by
  have hq : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have live : (fun _ : Fin q => (1 : ℂ)) ≠ 0 := fun h => by
    have := congrFun h ⟨0, positive⟩
    simp at this
  have nativeU : VA.passage ∈ D.neutralCodeMapBank (Fin.append pa (fun _ : Fin 1 => side))
      (Fin.append (fun _ : Fin 1 => side) pa) (orderedProductChart J (physicalPinChart (singleHostNumbering colour)))
      (orderedProductChart (physicalPinChart (singleHostNumbering colour)) J) :=
    ⟨VA.placement, emb VA.placementScale, (map_ne_zero emb).mpr VA.placementLive, VA.placementRead⟩
  have nativeV : VB.passage ∈ D.neutralCodeMapBank (Fin.append pb (fun _ : Fin 1 => side))
      (Fin.append (fun _ : Fin 1 => side) pb) (orderedProductChart K (physicalPinChart (singleHostNumbering colour)))
      (orderedProductChart (physicalPinChart (singleHostNumbering colour)) K) :=
    ⟨VB.placement, emb VB.placementScale, (map_ne_zero emb).mpr VB.placementLive, VB.placementRead⟩
  have copyA : coordinateCopy (C := A) ∈ D.neutralCodeMapBank pa (Fin.append pa pa) J (orderedProductChart J J) :=
    ⟨VA.copy, emb VA.copyScale, (map_ne_zero emb).mpr VA.copyLive, VA.copyRead⟩
  have copyB : coordinateCopy (C := B) ∈ D.neutralCodeMapBank pb (Fin.append pb pb) K (orderedProductChart K K) :=
    ⟨VB.copy, emb VB.copyScale, (map_ne_zero emb).mpr VB.copyLive, VB.copyRead⟩
  have wireA : (1 : Matrix A A ℂ) ∈ D.neutralCodeMapBank pa pa J J :=
    ⟨VA.identity, emb VA.identityScale, (map_ne_zero emb).mpr VA.identityLive, by
      rw [VA.identityRead, Matrix.mul_one]⟩
  have wireB : (1 : Matrix B B ℂ) ∈ D.neutralCodeMapBank pb pb K K :=
    ⟨VB.identity, emb VB.identityScale, (map_ne_zero emb).mpr VB.identityLive, by
      rw [VB.identityRead, Matrix.mul_one]⟩
  exact D.probeHalfBraid_of_nativeCopyPassages VA.chartIso VB.chartIso (physicalPinChart_isometry _) C
    VA.passage VB.passage ci cc VA.coiso VB.coiso copyCA copyCB VA.copyNatural VB.copyNatural units
    (fun _ : Fin q => (1 : ℂ)) live (fun i => by simpa using VA.hostUnit i i) (fun j => by simpa using VB.hostUnit j j)
    nativeC nativeU nativeV copyA copyB wireA wireB (controlWire D c).unit c.mirror c.edge c.left c.right finite

/-- **Lemma 14.41.** At finite type: each wire of the family `Q_L = 𝒜_L`, `Q_R = 𝒜_R`, `D_R = 𝕯_c` passes
the colour wire of each side by a realisable passage between label wires (a `NativeProbePlacement` through the
strand `A_L` and one through `A_R`); and any two passages of wires of the family through one colour wire satisfy the
Yang–Baxter relation with every realisable passage between label wires of the one wire through the other, at finite
type at the five wires. -/
theorem labels_pass_colours (positive : 0 < q) {period phasePeriod : ℕ}
    {QL : NativeUniformCodeModel D.residuePalette false
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
    {QR : NativeUniformCodeModel D.residuePalette true (rightCarryColour q q) D.presentation.field.complexEmbedding}
    (BL : NativeBankShoreData QL) (BR : NativeBankShoreData QR)
    (C : D.RightEntranceCarriers BR.control period phasePeriod)
    [Fintype (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) BR.control.conjugate 2))]
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (sL : PlacedCheckerboardSource D.residuePalette false true
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) (rightCarryColour q q)
      D.presentation.field.complexEmbedding)
    (sR : PlacedCheckerboardSource D.residuePalette true false (rightCarryColour q q)
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding) :
    (Nonempty (NativeProbePlacement D.residuePalette (Function.Embedding.mk Sum.inl Sum.inl_injective)
        D.presentation.field.complexEmbedding false (neutralChannelWord false)
            (QL.physicalCodeAtomProbeChart BL.root)) ∧
      Nonempty (NativeProbePlacement D.residuePalette (Function.Embedding.mk Sum.inl Sum.inl_injective)
        D.presentation.field.complexEmbedding false (neutralChannelWord true) (QR.physicalCodeAtomProbeChart BR.root)) ∧
      Nonempty (NativeProbePlacement D.residuePalette (Function.Embedding.mk Sum.inl Sum.inl_injective)
        D.presentation.field.complexEmbedding false (fun _ : Fin 1 => true) (D.classCodeChart BR C))) ∧
    (Nonempty (NativeProbePlacement D.residuePalette (rightCarryColour q q)
        D.presentation.field.complexEmbedding true (neutralChannelWord true) (QR.physicalCodeAtomProbeChart BR.root)) ∧
      Nonempty (NativeProbePlacement D.residuePalette (rightCarryColour q q)
        D.presentation.field.complexEmbedding true (neutralChannelWord false) (QL.physicalCodeAtomProbeChart BL.root)) ∧
      Nonempty (NativeProbePlacement D.residuePalette (rightCarryColour q q)
        D.presentation.field.complexEmbedding true (fun _ : Fin 1 => true) (D.classCodeChart BR C))) ∧
    ∀ {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q} (_ : CheckerboardEncoderControl D.residuePalette side colour emb)
      {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty A] [Nonempty B]
      {a b : ℕ} {pa : Fin a → Bool} {pb : Fin b → Bool}
      {J : Matrix (Fin a → Fin q ⊕ Fin q) A ℂ} {K : Matrix (Fin b → Fin q ⊕ Fin q) B ℂ}
      (VA : NativeProbePlacement D.residuePalette colour emb side pa J)
      (VB : NativeProbePlacement D.residuePalette colour emb side pb K)
      (S : Matrix (B × A) (A × B) ℂ), Sᴴ * S = 1 → S * Sᴴ = 1 →
      MatrixPassNatural (successiveCablePassage S S) S (coordinateCopy (C := A))ᴴ →
      MatrixPassNatural (successiveCablePassage (secondProbeExchange S) (secondProbeExchange S))
        (secondProbeExchange S) (coordinateCopy (C := B))ᴴ →
      ProbeExchangeUnits S →
      S ∈ D.neutralCodeMapBank (Fin.append pa pb) (Fin.append pb pa) (orderedProductChart J K)
        (orderedProductChart K J) →
      (ResidueBoundaryGadget.rays D.residuePalette (operatorContour
        (fiveRailWord pa pb (fun _ : Fin 1 => side)) (fiveRailWord pa pb (fun _ : Fin 1 => side)))).Finite →
      ProbeHalfBraid S VA.passage VB.passage :=
  ⟨D.exists_codeProbes_left BL BR C fixed sL, D.exists_codeProbes_right BL BR C fixed sR,
    by
      intro side colour c A B _ _ _ _ _ _ a b pa pb J K VA VB S ci cc copyA copyB units nativeS finite
      exact probePlacements_halfBraid D positive c VA VB S ci cc copyA copyB units nativeS finite⟩

end SymPlGH.Paper.StepsLabelsPass
