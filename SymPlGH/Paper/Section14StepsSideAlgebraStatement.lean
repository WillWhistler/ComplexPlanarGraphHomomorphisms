module

public import SymPlGH.Paper.Section14StepsSideAlgebraVectorOwn
public import SymPlGH.Paper.Section14StepsOtherPassageCompressed
public import SymPlGH.Paper.Section14StepsSystemDatum
public import SymPlGH.Paper.Section14StepsSideAlgebraConj

/-!
# Lemma 14.17: the algebra of a side, displacement wires and base vectors (Section 14.6, Step 4)

`Step4Side D V Vo Cs e A` collects the clauses (a) to (g) of Lemma 14.17 for one side, with the colour wire `V` of
the side, the colour wire `Vo` of the other side, the matrix `Cs` that forms the passage of the other colour on the
matrices of `V` (`C` for the left side, `Cᵀ` for the right) and the exponent `e` at which the diagonal is a readout
(`1` for the left side, `-1` for the right side, the exponent `1` of `C`). The displacement wires are the spaces
`𝕄 = W 𝒜` with `W` the unitary of the normal form of a channel (`StepsChannelWire.IsDisplacementWire`).

`lemma_14_17` : at an even datum of two-power period, at finite type at the four legs of the colour wires and at
the neutral channel words of the two sides, both sides satisfy Lemma 14.17; the diagonal is moreover a listed
readout of the left side on the dual of every displacement wire of the left side for the passages formed with the
exponents `1, 1`, and of the right side for the right side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSideAlgebraStatement

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsCommutant SymPlGH.Paper.StepsChannelWire SymPlGH.Paper.StepsDisplacementWireClass
  SymPlGH.Paper.StepsSideAlgebraClauses SymPlGH.Paper.StepsOtherColour SymPlGH.Paper.StepsRuns
  SymPlGH.Paper.StepsOtherPassage SymPlGH.Paper.StepsOtherPassageCompressed SymPlGH.Paper.StepsWireSystem
open scoped Kronecker ComplexConjugate ComplexOrder

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "C" => blockMatrix D

/-- **Lemma 14.17 for one side.** -/
structure Step4Side [Nonempty (Fin q)] (V Vo : FramedWire D (Fin q)) (Cs : Matrix (Fin q) (Fin q) ℂ) (e : ℤ) {r d : ℕ} [NeZero r]
    (A : SideAlgebra (Fin q) r d) : Prop where
  /-- The algebra of the side: it contains the commutant of the fixed space of `Ψ` of every channel, and
  `conj 𝒜 = 𝒜`. -/
  sideAlgebra : IsSideAlgebra D V A
  /-- The least expectation `E_s`, with the family `E_g`, is a channel. -/
  channelE : IsChannel D V A.E
  /-- **(a) The normal form of a channel.** -/
  normalForm : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ), IsChannel D V G →
    ∃ W : Matrix (Fin q) (Fin q) ℂ, W * Wᴴ = 1 ∧ W *ᵥ (fun _ => (1 : ℂ)) = (fun _ => 1) ∧
      (∀ X, kraus G X = ∑ k : Cls A {X | psi G X = X},
        W * Ep A {X | psi G X = X} k * X * Ep A {X | psi G X = X} k * Wᴴ) ∧
      (∀ k l, Ep A {X | psi G X = X} k * Ep A {X | psi G X = X} l =
        if k = l then Ep A {X | psi G X = X} k else 0) ∧
      (∑ k, Ep A {X | psi G X = X} k = 1) ∧ (∀ k, (Ep A {X | psi G X = X} k)ᴴ = Ep A {X | psi G X = X} k) ∧
      (∀ k, ∃ cf, Ep A {X | psi G X = X} k = comb A cf) ∧
      (∀ k, trace (Ep A {X | psi G X = X} k) * (Fintype.card (Cls A {X | psi G X = X}) : ℂ) =
        (Fintype.card (Fin q) : ℂ)) ∧
      (∀ k, Ep A {X | psi G X = X} k *ᵥ (fun _ => (1 : ℂ)) =
        if (Quotient.mk _ 0 : Cls A {X | psi G X = X}) = k then (fun _ => (1 : ℂ)) else (0 : Fin q → ℂ)) ∧
      (∀ (L' : Type) [Fintype L'] [DecidableEq L'] (H : L' → Matrix (Fin q) (Fin q) ℂ),
        (∀ X, kraus H X = kraus G X) →
        Submodule.span ℂ (Set.range H) =
          Submodule.span ℂ (Set.range fun k : Cls A {X | psi G X = X} => W * Ep A {X | psi G X = X} k)) ∧
      (∃ π : Equiv.Perm (Fin r), ∀ g, W * A.E g * Wᴴ = A.E (π g)) ∧ W * A.E 0 * Wᴴ = A.E 0 ∧
      IsChannel D V (StepsCommutant.compFamily A G) ∧
      Submodule.span ℂ (Set.range (StepsCommutant.compFamily A G)) =
        Submodule.span ℂ (Set.range fun g => W * A.E g)
  /-- **(b) The criterion on parts.** -/
  criterion : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ) (v : L → ℂ)
    (W : Matrix (Fin q) (Fin q) ℂ), W * Wᴴ = 1 → W *ᵥ (fun _ => (1 : ℂ)) = (fun _ => 1) →
    (∀ X, kraus G X = ∑ k : Cls A {X | psi G X = X},
      W * Ep A {X | psi G X = X} k * X * Ep A {X | psi G X = X} k * Wᴴ) →
    W * A.E 0 * Wᴴ = A.E 0 →
    (∀ l, (G l)ᴴ *ᵥ (fun _ => (1 : ℂ)) = conj (v l) • (fun _ => (1 : ℂ))) →
    (∀ x z, 0 ≤ critMat G v x z) → (∀ x z, critMat G v x z = 0 → ∀ l, G l x z = 0) →
    critMat G v = W * Ep A {X | psi G X = X} (Quotient.mk _ 0) ∧
      ∃ τ : Equiv.Perm (Fin d), ∀ x a, A.part x ≠ τ (A.part a) → W x a = 0
  /-- **(c) The displacement wires are finitely many.** -/
  finitelyMany : ∃ (k : ℕ) (DL : Fin k → DisplacementWire A), (∀ i, IsDisplacementWire D V (DL i)) ∧
    ∀ M : DisplacementWire A, IsDisplacementWire D V M →
      ∃ i, Submodule.span ℂ (Set.range (basis (DL i))) = Submodule.span ℂ (Set.range (basis M))
  /-- **(c)** The orthogonal projection onto a displacement wire and its base vector are realisable. -/
  projBase : ∀ M : DisplacementWire A, IsDisplacementWire D V M →
    ∃ proj : RealisableOnMatrices V (dispProj M),
      (Matrix.of fun g (_ : Unit) => StepsBaseVector.e₀ g) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool)
        (dispFrame V M proj).word emptyPacketChart (dispFrame V M proj).chart
  /-- **(c)** `𝒜` is a displacement wire. -/
  algebra : IsDisplacementWire D V (StepsDecompositions.DisplacementWire.one A)
  /-- **(c)** The complex conjugate and the dual `𝕄^* = W^* 𝒜` of a displacement wire are displacement wires. -/
  conjDual : ∀ M : DisplacementWire A, IsDisplacementWire D V M →
    IsDisplacementWire D V (StepsClassChannelAt.conjWire sideAlgebra.2 M) ∧
      IsDisplacementWire D V (StepsBaseVectorMap.dualWire M)
  /-- **(d) The matrices of a vector** lie in one displacement wire. -/
  vector : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (Wy : FramedWire D Y) (f : Matrix (Y × Fin q) (Fin q × Y) ℂ),
    RealisablePassage V Wy f → StepsChannelBridge.PassageBlocks (passageBlock f) → ∀ ψ : Y → ℂ, ψ ≠ 0 →
    (Matrix.of fun μ (_ : Unit) => ψ μ) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Wy.word
      emptyPacketChart Wy.chart →
    ∃ M : DisplacementWire A, IsDisplacementWire D V M ∧
      ∀ μ, StepsChannelBridge.vecMatrices (passageBlock f) ψ μ ∈ Submodule.span ℂ (Set.range (basis M))
  /-- **(e) The passage of the own colour.** -/
  ownPassage : ∀ M : DisplacementWire A, IsDisplacementWire D V M → ∀ proj : RealisableOnMatrices V (dispProj M),
    RealisablePassage V (dispFrame V M proj) (StepsFromRight.passM M) ∧
      CheckerboardBlockProjections (StepsFromRight.passM M) ∧
      (∀ z x, StepsDisplacement.pass M z x = 0 ∨ trace (StepsDisplacement.pass M z x) = 1) ∧
      ∀ x cf, StepsDisplacementRuns.dlt x * elt M cf =
        ∑ z, elt M (StepsDisplacement.pass M z x *ᵥ cf) * StepsDisplacementRuns.dlt z
  /-- **(e)** For `𝕄 = 𝒜` the identity matrix `I = ∑_g √d X_g` is transparent to the own passage. -/
  ownTransparent : elt (StepsDecompositions.DisplacementWire.one A) (fun _ => sqd d) = 1 ∧
    ∀ z x, StepsDisplacement.pass (StepsDecompositions.DisplacementWire.one A) z x *ᵥ (fun _ => sqd d) =
      if z = x then (fun _ => sqd d) else (0 : Fin r → ℂ)
  /-- **(f)** For all odd `u, u'` the array `κ^{(u,u')}` carries every displacement wire into itself. -/
  otherCarries : ∀ M : DisplacementWire A, IsDisplacementWire D V M → ∀ u u' : ℤ, Odd u → Odd u' →
    ∀ yh y g, kap Cs u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))
  /-- **(f)** Its compressions are a realisable passage of the other colour. -/
  otherRealisable : ∀ M : DisplacementWire A, IsDisplacementWire D V M → ∀ proj : RealisableOnMatrices V (dispProj M),
    ∀ u u' : ℤ, Odd u → Odd u' → RealisablePassage Vo (dispFrame V M proj) (compressionPass M Cs u u')
  /-- **(f)** With it the wire runs from `u` to `u'`. -/
  runs : ∀ M : DisplacementWire A, IsDisplacementWire D V M → ∀ u u' : ℤ, Odd u → Odd u' →
    RunsFrom Cs (StepsDisplacement.pass M) (compression M Cs u u') u u'
  /-- **(f)** (14.kdiag). -/
  kdiag : ∀ e' : ℤ, Odd e' → ∀ yh y x,
    kap Cs e' e' yh y (Matrix.single x x 1) = ∑ z, coef Cs e' z yh y x • Matrix.single z z 1
  /-- **(f)** (14.kprod). -/
  kprod : ∀ u u' u'' : ℤ, Odd u'' → ∀ yh y (Y₁ Y₂ : Matrix (Fin q) (Fin q) ℂ),
    kap Cs u u' yh y (Y₁ * Y₂) = ∑ y', kap Cs u u'' y' y Y₁ * kap Cs u'' u' yh y' Y₂
  /-- **(g) The law (B1)**, for the passage of the other colour formed with any odd exponents. -/
  lawB1 : ∀ M : DisplacementWire A, IsDisplacementWire D V M → ∀ u u' : ℤ, Odd u → Odd u' → ∀ yh y,
    compression M Cs u u' yh y *ᵥ StepsBaseVector.e₀ = if yh = y then StepsBaseVector.e₀ else 0
  /-- **(g) The law (B2)**, with `c_𝕄 = √d`: `P_{xx}[𝕄] β_𝕄 = √d (1 ⊗ k_x)(cup of 𝕄)`. -/
  lawB2 : ∀ M : DisplacementWire A, ∀ x,
    StepsDisplacement.pass M x x *ᵥ StepsBaseVector.e₀ = sqd d • fun g => conj (basis M g x x)
  /-- **(g)** The diagonal `Z ↦ (Z(x, x))_x` is a readout on `𝕄^*`: it absorbs the own colour, and the other colour,
  formed with the exponents `e, e`, slides through it. -/
  readout : ∀ M : DisplacementWire A, IsDisplacementWire D V M →
    (∀ z x, StepsWireSystem.diagForm (StepsBaseVectorMap.dualWire M) z ᵥ*
        StepsDisplacement.pass (StepsBaseVectorMap.dualWire M) z x =
      if x = z then StepsWireSystem.diagForm (StepsBaseVectorMap.dualWire M) x else 0) ∧
    ∀ yh y, Pp Cs e e yh y * Matrix.of (StepsWireSystem.diagForm (StepsBaseVectorMap.dualWire M)) =
      Matrix.of (StepsWireSystem.diagForm (StepsBaseVectorMap.dualWire M)) *
        compression (StepsBaseVectorMap.dualWire M) Cs e e yh y

variable {D}

section Side

variable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
  (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
variable {period : ℕ} (pp : 0 < period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)

include pp torsion in
/-- **Lemma 14.17 for one side**, from the passage of the other colour: given that for every displacement wire `𝕄`
and odd `u, u'` the array `κ^{(u,u')}` carries `𝕄` into itself and its compressions are realisable for the colour
wire `Vo`, and the Hadamard property of `Cs^{∘u}` at odd `u`, every clause holds. -/
theorem step4Side_of [Nonempty (Fin q)] (Vo : FramedWire D (Fin q)) (Cs : Matrix (Fin q) (Fin q) ℂ) (e : ℤ)
    (he : Odd e) (hadW : ∀ u : ℤ, Odd u → (pw Cs u).IsHadamard)
    (finite : FiniteAt D (controlWire D c).matricesWord) (finiteN : FiniteAt D (neutralChannelWord side))
    {r d : ℕ} [NeZero r] (A : SideAlgebra (Fin q) r d) (hA : IsSideAlgebra D (controlWire D c) A)
    (hE : IsChannel D (controlWire D c) A.E)
    (mem : ∀ M : DisplacementWire A, IsDisplacementWire D (controlWire D c) M → ∀ u u' : ℤ, Odd u → Odd u' →
      ∀ yh y g, kap Cs u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M)))
    (real : ∀ M : DisplacementWire A, IsDisplacementWire D (controlWire D c) M →
      ∀ proj : RealisableOnMatrices (controlWire D c) (dispProj M), ∀ u u' : ℤ, Odd u → Odd u' →
        RealisablePassage Vo (dispFrame (controlWire D c) M proj) (compressionPass M Cs u u')) :
    Step4Side D (controlWire D c) Vo Cs e A := by
  obtain ⟨fin, pb, one, cd⟩ := displacementWires_clause c period pp torsion hE hA.2 finite
  exact
  { sideAlgebra := hA
    channelE := hE
    normalForm := fun L _ _ G hG => normalForm_clause c period pp torsion hA hE finite finiteN hG
    criterion := fun L _ _ G v W hU h1 hform hE0 hv' hnn hvan =>
      criterion_clause v hU h1 hform hE0 hv' hnn hvan
    finitelyMany := fin
    projBase := pb
    algebra := one
    conjDual := cd
    vector := fun Y _ _ Wy f hf blocks ψ hψ0 hψ =>
      vector_clause c period pp torsion hA hE finite Wy hf blocks hψ0 hψ
    ownPassage := fun M _ proj => ownPassage_clause c M proj
    ownTransparent := ⟨elt_one_sqd, pass_one_transparent⟩
    otherCarries := mem
    otherRealisable := real
    runs := fun M hM u u' hu hu' => runsFrom_of_mem M (hadW u hu) (hadW u' hu') (mem M hM u u' hu hu')
    kdiag := fun e' he' yh y x => kap_diag (hadW e' he') yh y x
    kprod := fun u u' u'' hu'' yh y Y₁ Y₂ => kap_mul (hadW u'' hu'') yh y Y₁ Y₂
    lawB1 := fun M hM u u' hu hu' yh y => transparent_of_mem M (hadW u hu) (hadW u' hu') (mem M hM u u' hu hu') yh y
    lawB2 := fun M x => StepsBaseVector.baseVector_readout M x
    readout := fun M hM =>
      ⟨diag_absorbs _, diag_slides_e (hadW e he) _ (mem _ (cd M hM).2 e e he he)⟩ }

end Side

variable {period : ℕ} (even : FramedCyclicPresentation.IsEvenDatum D period)
  (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)

include even leftDivides rightDivides in
/-- **Lemma 14.17 (Step 4: the algebra of a side, displacement wires and base vectors)**, at an even datum of
two-power period, at finite type at the four legs of the colour wires of the two sides and at their neutral channel
words: the left side, with the passage of the right colour formed with `C`, and the right side, with the passage of
the left colour formed with `Cᵀ`, satisfy (a) to (g); and the diagonal is a listed readout on the dual of every
displacement wire, of the left side for the passages formed with the exponents `1, 1`, and of the right side for
those formed with `-1, -1` of `Cᵀ`. -/
theorem lemma_14_17 (positive : 0 < q) [Nonempty (Fin q)] (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    (finiteL : FiniteAt D (controlWire D lc).matricesWord) (finiteR : FiniteAt D (controlWire D rc).matricesWord)
    (finiteNL : FiniteAt D (MarkedRectangularOperator.neutralChannelWord false))
    (finiteNR : FiniteAt D (MarkedRectangularOperator.neutralChannelWord true)) :
    (∃ (r d : ℕ) (_ : NeZero r) (A : SideAlgebra (Fin q) r d),
      Step4Side D (controlWire D lc) (controlWire D rc) C 1 A ∧
      ∀ M : DisplacementWire A, IsDisplacementWire D (controlWire D lc) M →
        IsReadoutL C (dispType (StepsBaseVectorMap.dualWire M) C 1 1)
          (diagForm (StepsBaseVectorMap.dualWire M))) ∧
    (∃ (r d : ℕ) (_ : NeZero r) (A : SideAlgebra (Fin q) r d),
      Step4Side D (controlWire D rc) (controlWire D lc) Cᵀ (-1) A ∧
      ∀ M : DisplacementWire A, IsDisplacementWire D (controlWire D rc) M →
        IsReadoutR C (dispTypeR (StepsBaseVectorMap.dualWire M) C (-1) (-1))
          (diagForm (StepsBaseVectorMap.dualWire M))) := by
  obtain ⟨wide, even2⟩ := StepsSystemDatum.two_le_period_even even leftDivides rightDivides
  obtain ⟨k, hk⟩ := even.entryPower
  have pp : 0 < period := by omega
  have roots : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  have cop : ∀ e : ℤ, Odd e → e.natAbs.Coprime period := fun e he => by
    rw [hk]; exact StepsSystemDatum.odd_coprime_pow he
  have hadW : ∀ e : ℤ, Odd e → (pw C e).IsHadamard := fun e he => pw_isHadamard had pp roots e (cop e he)
  have hadWT : ∀ e : ℤ, Odd e → (pw Cᵀ e).IsHadamard := fun e he => by
    rw [pw_transpose]; exact (hadW e he).transpose
  have om1 : Odd (-1 : ℤ) := ⟨-1, by norm_num⟩
  -- the algebras of the sides
  obtain ⟨rL, dL, nzL, AL, ⟨EL, hEL, commonL, hsopL, -⟩, leastL⟩ :=
    exists_sideAlgebraM D lc period pp torsion finiteNL
  obtain ⟨rR, dR, nzR, AR, ⟨ER, hER, commonR, hsopR, -⟩, leastR⟩ :=
    exists_sideAlgebraM D rc period pp torsion finiteNR
  have chL : IsChannel D (controlWire D lc) AL.E := isChannel_sideE D lc finiteNL AL hEL hsopL
  have chR : IsChannel D (controlWire D rc) AR.E := isChannel_sideE D rc finiteNR AR hER hsopR
  have hAL : IsSideAlgebra D (controlWire D lc) AL :=
    ⟨fun L _ _ G hG => leastL G (hG.toMatrix period pp torsion),
     StepsSideAlgebraConj.sideAlgebra_conj D lc AL hEL commonL hsopL⟩
  have hAR : IsSideAlgebra D (controlWire D rc) AR :=
    ⟨fun L _ _ G hG => leastR G (hG.toMatrix period pp torsion),
     StepsSideAlgebraConj.sideAlgebra_conj D rc AR hER commonR hsopR⟩
  -- the passage of the other colour carries the displacement wires
  have memL : ∀ M : DisplacementWire AL, IsDisplacementWire D (controlWire D lc) M → ∀ u u' : ℤ, Odd u →
      Odd u' → ∀ yh y g, kap C u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M)) :=
    fun M hM u u' hu hu' yh y g => by
      have hS := ((isDisplacementWire_iff chL M).mp hM).realisableOnMatrices period pp torsion
      have hK := StepsDisplacementWires.isMatrixChannel_kapFamilyW_of_sop D pp torsion had positive lc rc pp dvd_rfl
        leftDivides rightDivides torsion (cop u hu) (cop u' hu') (hadW u hu) (hadW u' hu') M hS
      exact StepsOtherPassageChannel.kap_mem_of_normal M (hadW u hu) (hadW u' hu')
        (hK.finitePowerRays_psi period pp torsion finiteL) (leastL _ hK) yh y g
  have memR : ∀ M : DisplacementWire AR, IsDisplacementWire D (controlWire D rc) M → ∀ u u' : ℤ, Odd u →
      Odd u' → ∀ yh y g, kap Cᵀ u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M)) :=
    fun M hM u u' hu hu' yh y g => by
      have hS := ((isDisplacementWire_iff chR M).mp hM).realisableOnMatrices period pp torsion
      have hK := StepsDisplacementWires.isMatrixChannel_kapFamilyW_of_sop_right D pp torsion had positive lc rc pp
        dvd_rfl leftDivides rightDivides torsion (cop u hu) (cop u' hu') (hadWT u hu) (hadWT u' hu') M hS
      exact StepsOtherPassageChannel.kap_mem_of_normal M (hadWT u hu) (hadWT u' hu')
        (hK.finitePowerRays_psi period pp torsion finiteR) (leastR _ hK) yh y g
  have sL := step4Side_of lc pp torsion (controlWire D rc) C 1 odd_one hadW finiteL finiteNL AL hAL chL memL
    (fun M _ proj u u' hu hu' => compressionPass_realisable D positive lc rc pp pp dvd_rfl leftDivides
      rightDivides torsion torsion had (cop u hu) (cop u' hu') M proj)
  have sR := step4Side_of rc pp torsion (controlWire D lc) Cᵀ (-1) om1 hadWT finiteR finiteNR AR hAR chR memR
    (fun M _ proj u u' hu hu' => compressionPass_realisable_right D positive lc rc pp pp dvd_rfl leftDivides
      rightDivides torsion torsion had (cop u hu) (cop u' hu') M proj)
  refine ⟨⟨rL, dL, nzL, AL, sL, fun M hM => ?_⟩, ⟨rR, dR, nzR, AR, sR, fun M hM => ?_⟩⟩
  · exact diag_isReadoutL (hadW 1 odd_one) _ (memL _ (sL.conjDual M hM).2 1 1 odd_one odd_one)
  · exact diag_isReadoutR had (hadWT (-1) om1) _ (memR _ (sR.conjDual M hM).2 (-1) (-1) om1 om1)

end SymPlGH.Paper.StepsSideAlgebraStatement
