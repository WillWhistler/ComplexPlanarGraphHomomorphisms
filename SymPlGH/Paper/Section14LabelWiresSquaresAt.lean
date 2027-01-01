module

public import SymPlGH.Paper.Section14LabelWiresSquares
public import SymPlGH.Paper.Section14StepsSystemDatum
public import SymPlGH.Paper.Section14StepsSquareRangeFinite
public import SymPlGH.Paper.Section14StepsClassPassagesFinite

/-!
# The permutation of the range of the squares (Lemma 14.24 (c), `X = W^{(a)}`)

At an even datum of finite type, for odd `a`, the range of the squares `W^{(a)}` is passed by the wire `𝔻` of the
square classes by `τ^{(a)}` and by the left colour by `L^{(a)}`. Every `c ∈ 𝒱` has exactly one passage `c^{W^{(a)}}`
carried from it through `W^{(a)}` (Step D), the carried passage, which lies in `𝒱`; `c ↦ c^{W^{(a)}}` is a
permutation of `𝒱` sending `c_a` to `c_{a-2}` (`squares_permutation`). Through the dual `W^{(a)∨}`, with the
transposed arrays, every `c ∈ 𝒱` has exactly one carried passage too, the inverse image of `c` under that permutation,
so that the dual sends `c_{a-2}` to `c_a`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LabelWiresSquaresAt

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.CarriedPassage SymPlGH.Paper.StepsCarriedThrough SymPlGH.Paper.LabelWiresSlides
  SymPlGH.Paper.LabelWiresSquares SymPlGH.Paper.LabelWiresFiveWires SymPlGH.Paper.StepsSquareRange
  SymPlGH.Paper.StepsSquareClassWire SymPlGH.TwoSorted.FieldReaderCycle
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The range of the squares permutes `𝒱`** (Lemma 14.24 (c), `X = W^{(a)}`, and its dual). -/
theorem squares_permutation {period : ℕ} (even : FramedCyclicPresentation.IsEvenDatum D period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (positive : 0 < q) (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    (finiteType : ∀ (n : ℕ) (w : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette w).Finite)
    (Q : SquareClasses (blockMatrix D) Cl) (chordR : ChordRows (blockMatrix D) Q.clR)
    (chordC : ChordCols (blockMatrix D) Q.clL) (a : ℤ) (ha : Odd a) :
    let wide := (StepsSystemDatum.two_le_period_even even leftDivides rightDivides).1
    let pp : 0 < period := by omega
    let V := classWire D wide leftDivides rightDivides positive torsion had Q
    let τ := squareTau D Q a
    let g := passL D pp Q a
    let σ := fun c => carriedPassage τ g c
    (∀ c, IsClassPassage D V (controlWire D lc) c →
      IsClassPassage D V (controlWire D lc) (σ c) ∧ Slide τ g c (σ c) ∧ ∀ T, Slide τ g c T → T = σ c) ∧
    Set.BijOn σ {c | IsClassPassage D V (controlWire D lc) c} {c | IsClassPassage D V (controlWire D lc) c} ∧
    σ (Q.cuMat a) = Q.cuMat (a - 2) ∧
    (∀ c, IsClassPassage D V (controlWire D lc) c → ∃ T, IsClassPassage D V (controlWire D lc) T ∧ σ T = c ∧
      Slide (mateMat τ) (mateMat g) c T ∧ ∀ T', Slide (mateMat τ) (mateMat g) c T' → T' = T) ∧
    Slide (mateMat τ) (mateMat g) (Q.cuMat (a - 2)) (Q.cuMat a) := by
  intro wide pp V τ g σ
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have : Nonempty Cl := ⟨Q.clR ⟨0, positive⟩⟩
  obtain ⟨k, hk⟩ := even.entryPower
  have cop : ∀ e : ℤ, Odd e → e.natAbs.Coprime period := fun e he => by
    rw [hk]; exact StepsSystemDatum.odd_coprime_pow he
  have ha2 : Odd (a - 2) := by obtain ⟨j, hj⟩ := ha; exact ⟨j - 1, by omega⟩
  have roots : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  have spec := squareTau_spec D wide leftDivides rightDivides positive torsion had Q lc rc chordR chordC a
    (cop a ha) (cop _ ha2) (finiteType _ _)
  have bf : CheckerboardBlockProjections τ :=
    squareTau_blocks D wide leftDivides rightDivides positive torsion had Q lc rc chordR chordC a (cop a ha)
      (cop _ ha2) (finiteType _ _)
  obtain ⟨-, -, hL, hR, -⟩ := Q.squareRange had pp roots chordR chordC a (cop a ha) (cop _ ha2)
  have bg : CheckerboardBlockProjections g := blocksOfArray (passL_block D positive pp torsion Q a) hL
  have hg : RealisablePassageC (controlWire D lc).toCharged (squareWire D positive lc Q) g :=
    passL_realisable D positive pp leftDivides rightDivides torsion had lc Q a
  have hf : RealisablePassageC V.toCharged (squareWire D positive lc Q) τ := spec.2.2.2
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement period pp torsion
  have selfW := StepsClassChannelDatum.classWire_dualWord D wide leftDivides rightDivides positive torsion had Q
  have selfC := StepsClassChannelDatum.classWire_dualChart D wide leftDivides rightDivides positive torsion had Q
  have copyV := classWire_copy D wide leftDivides rightDivides positive torsion had Q rc
  have copyL := controlWire_copy D lc
  -- the carried passage of every element of `𝒱`
  have carried : ∀ c, IsClassPassage D V (controlWire D lc) c →
      IsClassPassage D V (controlWire D lc) (σ c) ∧ Slide τ g c (σ c) := fun c hc => by
    have fin := carriedFinite_of_realisableC V (controlWire D lc) (squareWire D positive lc Q) copyV copyL
      (classWire_unit D wide leftDivides rightDivides positive torsion had Q rc) (controlWire_ones_neutral D lc) mirror edges left right lc.conjugate
      lc.compatible hf hg hc.realisable (finiteType _ _)
    exact carried_memC D mirror edges left right lc.conjugate lc.compatible hf hg bf bg hc fin
  have unique : ∀ c T, Slide τ g c T → Slide τ g c (σ c) → T = σ c := fun c T h h' => carried_unique bf bg h h'
  have mapsTo : Set.MapsTo σ {c | IsClassPassage D V (controlWire D lc) c}
      {c | IsClassPassage D V (controlWire D lc) c} := fun c hc => (carried c hc).1
  have injOn : Set.InjOn σ {c | IsClassPassage D V (controlWire D lc) c} := by
    intro c hc c' hc' e
    have h1 := (carried c hc).2
    have h2 := (carried c' hc').2
    rw [e] at h1
    exact carried_injective bf bg h1 h2
  have fin𝒱 : {c | IsClassPassage D V (controlWire D lc) c}.Finite :=
    StepsClassPassagesFinite.classPassages_finite V (controlWire D lc) (finiteType _ _)
  have bij := bijOn_of_injOn fin𝒱 mapsTo injOn
  have hcu : IsClassPassage D V (controlWire D lc) (Q.cuMat a) :=
    (labelWire_left D wide leftDivides rightDivides positive torsion had Q pp dvd_rfl torsion lc rc chordR
      (cop a ha)).2
  have runs := (squareRange_wire D positive pp pp dvd_rfl leftDivides rightDivides torsion torsion had lc rc Q
    chordR chordC a (cop a ha) (cop _ ha2)).2.2.2.2.2.2.2.2.2.2 (finiteType _ _)
  have sl := slide_cu D Q pp positive torsion a runs spec.1
  have hσa : σ (Q.cuMat a) = Q.cuMat (a - 2) := (unique _ _ sl (carried _ hcu).2).symm
  have herm_f : ∀ a₁ a₂, (passageBlock τ a₁ a₂)ᴴ = passageBlock τ a₁ a₂ := fun a₁ a₂ => (bf.hermitian a₁ a₂).eq
  have herm_g : ∀ b₁ b₂, (passageBlock g b₁ b₂)ᴴ = passageBlock g b₁ b₂ := fun b₁ b₂ => (bg.hermitian b₁ b₂).eq
  refine ⟨fun c hc => ⟨(carried c hc).1, (carried c hc).2, fun T hT => unique c T hT (carried c hc).2⟩, bij, hσa,
    fun c hc => ?_, ?_⟩
  · obtain ⟨T, hT, e⟩ := bij.surjOn hc
    have hs := (carried T hT).2
    rw [e] at hs
    have hm := slide_mate hs hc.unitary.2 hT.unitary.1 herm_f herm_g
    exact ⟨T, hT, e, hm, fun T' h' => carried_unique (StepsClassStrings.mateMat_blocks bf)
      (StepsClassStrings.mateMat_blocks bg) h' hm⟩
  · have hcu2 : IsClassPassage D V (controlWire D lc) (Q.cuMat (a - 2)) :=
      (labelWire_left D wide leftDivides rightDivides positive torsion had Q pp dvd_rfl torsion lc rc chordR
        (cop _ ha2)).2
    exact slide_mate sl hcu2.unitary.2 hcu.unitary.1 herm_f herm_g
