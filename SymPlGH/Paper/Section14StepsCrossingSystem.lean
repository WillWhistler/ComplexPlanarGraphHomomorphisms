module

public import SymPlGH.Paper.Section14StepsCrossingStrings
public import SymPlGH.Paper.Section14StepsCrossingRightDisp
public import SymPlGH.Paper.Section14StepsCrossingSquaresAt
public import SymPlGH.Paper.Section14StepsCrossingSide
public import SymPlGH.Paper.Section14StepsDisplacementType
public import SymPlGH.Paper.Section14StepsDisplacementTypeRight
public import SymPlGH.Paper.Section14StepsOtherPassageRealisable
public import SymPlGH.Paper.Section14StepsSquareRangeChord
public import SymPlGH.Even.Direct.EntranceControl
public import SymPlGH.Paper.Section13LabelsPassSideAlgebra
public import SymPlGH.Paper.Section14StepsSideAlgebraChannel

/-!
# A crossing commutes with the passages of the labels (Lemma 14.42)

Let `𝔻` be the wire of the square classes, read under a passage `c` through the left colour wire, with its passage
`c'` through the right colour wire. A wire type of the system is a string of factors: a range of the squares
`W^{(a)}`, a displacement wire of either side (its other colour passing it by the compressions of the array formed
with two exponents), or the dual of one of these. For each factor the crossings are (`CrossingWire.runs`):

* `W^{(a)}` (`squareFactor`): `𝔻` read under `c` passes it by `τ^{(a)}` and is read under the carried passage
  `c^X` (Step E) on the other side; the right colour passage `c'` is carried into itself (`crossing_right_squares`);
* a displacement wire `𝕄` of the left side (`LeftDispFactor`): `𝔻` read under `c` passes it by the compression of
  `ĉ` and is read under `c` again (`crossing_displacement_own`); `c'` is carried into itself
  (`crossing_right_leftDisplacement_kap`);
* a displacement wire `ℕ` of the right side (`RightDispFactor`): `𝔻` passes it by the compression of the passage
  induced by `c'`; `c` is carried into itself (`crossing_right_leftDisplacement_kap`, sides exchanged) and so is
  `c'` (`crossing_displacement_own`).

`crossing_system` (**Lemma 14.42**): for every wire type `X` of the system, every crossing `(c, d, f)` of `X`
satisfies `F_{B𝔻} (c ⊗ 1) = (1 ⊗ d) F_{𝔻B}` for the left colour and `F_{B𝔻} (c' ⊗ 1) = (1 ⊗ c') F_{𝔻B}` for the
right colour, where `d = c^X` is the composite of the carried passages along the string (inverted at a dual).
The algebras of the two sides are covered at every wire their colour passes (`AlgebraCrossing`, from Corollary
13.8(a) for the algebra of a side); `crossing_system_datum` states both in the printed setting.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false


namespace SymPlGH.Paper.StepsCrossingSystem

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.CarriedPassage SymPlGH.Paper.StepsCarriedThrough
  SymPlGH.Paper.StepsCrossingLabels SymPlGH.Paper.StepsCrossingStrings SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsClassChannel SymPlGH.Paper.StepsClassChannelAt
  SymPlGH.Paper.StepsOtherPassage SymPlGH.Paper.StepsCrossingRight SymPlGH.Paper.StepsCrossingRightDisp
  SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsRuns
open scoped Kronecker

section Generic

variable {ι Λ : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

theorem cbp_ofArray {X : Type} [Fintype X] [DecidableEq X] {L : ι → ι → Matrix X X ℂ} (hA : PassageArray L) :
    CheckerboardBlockProjections (ofArray L) :=
  ⟨fun a x => hA.herm a x, fun a x z => hA.row a x z, fun x a c => hA.col a c x, hA.rowSum, hA.colSum⟩

/-- **A factor passed by `𝔻` with a fixed passage `τ`**, `𝔻` read under `c` on the one side and under the carried
passage `c^X` on the other, for every passage `c` between label wires at finite type of the five wires. -/
def carriedFactor {X : Type} [Fintype X] [DecidableEq X] (τ : Matrix (X × Λ) (Λ × X) ℂ)
    (gL gR : Matrix (X × ι) (ι × X) ℂ) : CrossingWire ι Λ where
  X := X
  gL := gL
  gR := gR
  runs := {t | ∃ c, IsLabelPassage c ∧ CarriedFinite τ gL c ∧ t = (c, carriedPassage τ gL c, τ)}

theorem carriedFactor_holds [Nonempty ι] [Nonempty Λ] {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {τ : Matrix (X × Λ) (Λ × X) ℂ} {gL gR : Matrix (X × ι) (ι × X) ℂ} (hτ : CheckerboardBlockProjections τ)
    (hL : CheckerboardBlockProjections gL) (hR : CheckerboardBlockProjections gR) {c' : Matrix (ι × Λ) (Λ × ι) ℂ}
    (right : TypedReferenceNatural (successiveCablePassage τ gR) (successiveCablePassage gR τ) c' c') :
    (carriedFactor τ gL gR).Crosses c' := by
  refine ⟨hL.hermitian, hR.hermitian, ?_⟩
  rintro t ⟨c, hc, fin, rfl⟩
  obtain ⟨lab, slide, -⟩ := crossing_carried hτ hL hc fin
  exact ⟨hτ.hermitian, hc, lab, slide, right⟩

end Generic

section Displacement

variable {ι Λ : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ] [Nonempty ι] [Nonempty Λ]

/-- **A displacement wire of the left side as a factor**: the left colour passes `𝕄` by its own passage
(14.chart), the right colour by the compressions of `κ` formed with `u, u'`; `𝔻` read under `c` passes `𝕄` by
the compression of `ĉ` (Step C), for every `c` of the set `𝒱` (a passage between label wires whose blocks and
exchanged blocks are orthogonal projections, fixing `𝟙`, with `ĉ` carrying `𝕄` into itself) at finite type of the
five wires. -/
structure LeftDispFactor (ι Λ : Type) [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    (c' : Matrix (ι × Λ) (Λ × ι) ℂ) where
  r : ℕ
  [nz : NeZero r]
  d : ℕ
  A : SideAlgebra ι r d
  M : DisplacementWire A
  C : Matrix ι ι ℂ
  u : ℤ
  u' : ℤ
  hu : (pw C u).IsHadamard
  hu' : (pw C u').IsHadamard
  hmem : ∀ yh y g, StepsOtherColour.kap C u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))

attribute [instance] LeftDispFactor.nz

namespace LeftDispFactor

variable {c' : Matrix (ι × Λ) (Λ × ι) ℂ} (F : LeftDispFactor ι Λ c')

/-- The passage of `𝔻` read under `c` through `𝕄`: the compression of `ĉ`. -/
def passD (c : Matrix (ι × Λ) (Λ × ι) ℂ) : Matrix (Fin F.r × Λ) (Λ × Fin F.r) ℂ :=
  dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis F.M)

/-- The colour passages of `𝕄`: the own passage and the compressions of `κ`. -/
def gL : Matrix (Fin F.r × ι) (ι × Fin F.r) ℂ := ofArray (StepsDisplacement.pass F.M)

def gR : Matrix (Fin F.r × ι) (ι × Fin F.r) ℂ := ofArray (compression F.M F.C F.u F.u')

/-- The set `𝒱` at `𝕄`, with finite type of the five wires for the right colour. -/
def InClassSet (c : Matrix (ι × Λ) (Λ × ι) ℂ) : Prop :=
  IsLabelPassage c ∧ CheckerboardBlockProjections c ∧ CheckerboardBlockProjections (secondProbeExchange c) ∧
    (∀ J' J, passageBlock c J' J *ᵥ (fun _ => (1 : ℂ)) = if J' = J then (fun _ => (1 : ℂ)) else (0 : ι → ℂ)) ∧
    (∀ z x g, chat (passageBlock c) z x (basis F.M g) ∈ Submodule.span ℂ (Set.range (basis F.M))) ∧
    CarriedFinite (F.passD c) F.gR c'

/-- The factor: `𝔻` read under `c` is read under `c` on the other side. -/
def wire : CrossingWire ι Λ where
  X := Fin F.r
  gL := F.gL
  gR := F.gR
  runs := {t | ∃ c, F.InClassSet c ∧ t = (c, c, F.passD c)}

theorem toWireType_wire : F.wire.toWireType = StepsWireSystem.dispType F.M F.C F.u F.u' := rfl

theorem crosses (hc' : IsLabelPassage c') : F.wire.Crosses c' := by
  have hgL : CheckerboardBlockProjections F.gL := cbp_ofArray (StepsWireSystem.passageArray_pass F.M)
  have hgR : CheckerboardBlockProjections F.gR :=
    cbp_ofArray (StepsWireSystem.passageArray_compression F.M F.hu F.hu' F.hmem)
  refine ⟨hgL.hermitian, hgR.hermitian, ?_⟩
  rintro t ⟨c, ⟨hc, hb, hx, hones, mem, fin⟩, rfl⟩
  refine ⟨(compress_induced_blocks F.M hb mem).hermitian, hc, hc, ?_, ?_⟩
  · exact crossing_displacement_own F.M hb hx mem (g := F.gL) (fun _ _ => rfl)
  · exact (crossing_right_leftDisplacement_kap F.M hb hones mem F.hu F.hu' F.hmem hgR (fun _ _ => rfl) hc' fin).2

end LeftDispFactor

/-- **A displacement wire of the right side as a factor**: the right colour passes `ℕ` by its own passage, the
left colour by the compressions of the array of `C'` formed with `u, u'` (`C' = Cᵀ`, Lemma 14.16 for `Cᵀ`); `𝔻`
passes `ℕ` by the compression of the passage induced by `c'` (Step C), which does not depend on `c`; `c` runs over
the passages between label wires at finite type of the five wires. -/
structure RightDispFactor (ι Λ : Type) [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    (c' : Matrix (ι × Λ) (Λ × ι) ℂ) where
  r : ℕ
  [nz : NeZero r]
  d : ℕ
  A : SideAlgebra ι r d
  N : DisplacementWire A
  C : Matrix ι ι ℂ
  u : ℤ
  u' : ℤ
  hu : (pw C u).IsHadamard
  hu' : (pw C u').IsHadamard
  hmem : ∀ yh y g, StepsOtherColour.kap C u u' yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))
  hb : CheckerboardBlockProjections c'
  hx : CheckerboardBlockProjections (secondProbeExchange c')
  hones : ∀ J' J, passageBlock c' J' J *ᵥ (fun _ => (1 : ℂ)) = if J' = J then (fun _ => (1 : ℂ)) else (0 : ι → ℂ)
  mem : ∀ z x g, chat (passageBlock c') z x (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))

attribute [instance] RightDispFactor.nz

namespace RightDispFactor

variable {c' : Matrix (ι × Λ) (Λ × ι) ℂ} (F : RightDispFactor ι Λ c')

/-- The passage of `𝔻` through `ℕ`: the compression of the passage induced by `c'`. -/
def passD : Matrix (Fin F.r × Λ) (Λ × Fin F.r) ℂ :=
  dispCompress (inducedPass (passageBlock c')) (StepsDisplacementFrame.dispBasis F.N)

def gL : Matrix (Fin F.r × ι) (ι × Fin F.r) ℂ := ofArray (compression F.N F.C F.u F.u')

def gR : Matrix (Fin F.r × ι) (ι × Fin F.r) ℂ := ofArray (StepsDisplacement.pass F.N)

/-- The factor: `𝔻` read under `c` is read under `c` on the other side. -/
def wire : CrossingWire ι Λ where
  X := Fin F.r
  gL := F.gL
  gR := F.gR
  runs := {t | ∃ c, IsLabelPassage c ∧ CarriedFinite F.passD F.gL c ∧ t = (c, c, F.passD)}

theorem toWireType_wire (C₀ : Matrix ι ι ℂ) (hC : F.C = C₀ᵀ) :
    F.wire.toWireType = StepsWireSystem.dispTypeR F.N C₀ F.u F.u' := by
  simp only [CrossingWire.toWireType, wire, gL, gR, StepsWireSystem.dispTypeR, ← hC]
  rfl

theorem crosses : F.wire.Crosses c' := by
  have hgL : CheckerboardBlockProjections F.gL :=
    cbp_ofArray (StepsWireSystem.passageArray_compression F.N F.hu F.hu' F.hmem)
  have hgR : CheckerboardBlockProjections F.gR := cbp_ofArray (StepsWireSystem.passageArray_pass F.N)
  refine ⟨hgL.hermitian, hgR.hermitian, ?_⟩
  rintro t ⟨c, hc, fin, rfl⟩
  refine ⟨(compress_induced_blocks F.N F.hb F.mem).hermitian, hc, hc, ?_, ?_⟩
  · exact (crossing_right_leftDisplacement_kap F.N F.hb F.hones F.mem F.hu F.hu' F.hmem hgL (fun _ _ => rfl) hc
      fin).2
  · exact crossing_displacement_own F.N F.hb F.hx F.mem (g := F.gR) (fun _ _ => rfl)

end RightDispFactor

end Displacement

section Datum

open SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsSquareClassWire
  SymPlGH.Paper.StepsCrossingSquaresAt FieldReaderCycle

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]
variable {period : ℕ} (wide : 2 ≤ period) (leftDivides : D.residuePalette.leftOrder ∣ period)
  (rightDivides : D.residuePalette.rightOrder ∣ period) (positive : 0 < q)
  (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
  (Q : SquareClasses (blockMatrix D) Cl)
  (lctrl : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩
    D.presentation.field.complexEmbedding)
  (rctrl : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q)
    D.presentation.field.complexEmbedding)
  (chordR : ChordRows (blockMatrix D) Q.clR) (chordC : ChordCols (blockMatrix D) Q.clL)
  (finite : (ResidueBoundaryGadget.rays D.residuePalette
    (operatorContour (fun _ : Fin 1 => true) (fun _ : Fin 1 => true))).Finite)
  (finiteW : (ResidueBoundaryGadget.rays D.residuePalette
    (operatorContour (squareWire D positive lctrl Q).matrices.word (squareWire D positive lctrl Q).matrices.word)).Finite)
  (finiteD : (ResidueBoundaryGadget.rays D.residuePalette
    (operatorContour (Fin.append (classWire D wide leftDivides rightDivides positive torsion had Q).word
      (classWire D wide leftDivides rightDivides positive torsion had Q).word)
      (Fin.append (classWire D wide leftDivides rightDivides positive torsion had Q).word
        (classWire D wide leftDivides rightDivides positive torsion had Q).word))).Finite)
  (periodPositive : 0 < period)

/-- **The range of the squares `W^{(a)}` as a factor**: `𝔻` passes it by `τ^{(a)}`, the colours by `L^{(a)}` and
`R^{(a)}`. -/
def squareFactor (a : ℤ) : CrossingWire (Fin q) Cl :=
  carriedFactor (squareTau D Q a) (passL D periodPositive Q a) (passR D periodPositive Q a)

include wide leftDivides rightDivides positive torsion had lctrl rctrl chordC finiteW in
/-- `c' = (R^𝔻)^*` is a passage between label wires. -/
theorem isLabelPassage_RD : IsLabelPassage (RDmat D Q)ᴴ := by
  obtain ⟨-, -, -, -, -, -, hclass⟩ :=
    labelWire_right D wide leftDivides rightDivides positive torsion had Q lctrl rctrl chordC finiteW
  exact isLabelPassage_of_class D hclass

include wide leftDivides rightDivides positive torsion had lctrl rctrl chordR chordC finite finiteW finiteD in
/-- **The relation holds at `W^{(a)}`**: for the left colour from `c` to `c^{W^{(a)}}`, for the right colour from
`c'` to `c'` (rigidity at four legs of `𝔻`). -/
theorem squareFactor_holds (a : ℤ) (cop : a.natAbs.Coprime period) (cop' : (a - 2).natAbs.Coprime period)
    (fin : CarriedFinite (squareTau D Q a) (passR D periodPositive Q a) (RDmat D Q)ᴴ) :
    (squareFactor D Q periodPositive a).Crosses (RDmat D Q)ᴴ := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have : Nonempty Cl := ⟨Q.clR ⟨0, positive⟩⟩
  have roots : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  obtain ⟨-, -, hL, hR, -⟩ := Q.squareRange had periodPositive roots chordR chordC a cop cop'
  have hτ := squareTau_blocks D wide leftDivides rightDivides positive torsion had Q lctrl rctrl chordR chordC a cop
    cop' finite
  have bL := blocks_of_array (passL_block D positive periodPositive torsion Q a) hL
  have bR := blocks_of_array (passR_block D positive periodPositive torsion Q a) hR
  have lS := isLabelPassage_RD D wide leftDivides rightDivides positive torsion had Q lctrl rctrl chordC finiteW
  have e := crossing_right_squares D wide leftDivides rightDivides positive torsion had Q lctrl rctrl chordR chordC a
    cop cop' finite finiteW finiteD periodPositive fin
  obtain ⟨-, slide⟩ := carried_exists hτ bR lS fin
  rw [e] at slide
  exact carriedFactor_holds hτ bL bR slide

open SymPlGH.Paper.StepsClassChannelDatum SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsChannelWire in
/-- **A displacement wire of the left side at the datum**: `𝕄 = W 𝒜` read off a channel whose map is that of
`W E_g`, on the left colour wire, with the right colour passing it by the compressions of `κ` formed with exponents `u, u'` prime to the period
(odd), which carry `𝕄` into itself (Lemma 14.17 (f)).
`𝔻` read under any `c ∈ 𝒱` (a class passage through the left colour wire) passes it by the compression of `ĉ`,
at finite type of the five wires for the right colour. -/
structure DatumLeftDisp where
  r : ℕ
  [nz : NeZero r]
  d : ℕ
  A : SideAlgebra (Fin q) r d
  M : DisplacementWire A
  u : ℤ
  u' : ℤ
  cop : u.natAbs.Coprime period
  cop' : u'.natAbs.Coprime period
  proj : RealisableOnMatrices (controlWire D lctrl) (StepsDisplacementFrame.dispProj M)
  L : Type
  [finL : Fintype L]
  [decL : DecidableEq L]
  G : L → Matrix (Fin q) (Fin q) ℂ
  hG : IsChannel D (controlWire D lctrl) G
  hk : ∀ X, kraus G X = kraus (fun g => M.W * A.E g) X
  hA : IsSideAlgebra D (controlWire D lctrl) A
  finA : FiniteAt D (controlWire D lctrl).matricesWord

attribute [instance] DatumLeftDisp.nz DatumLeftDisp.finL DatumLeftDisp.decL

include torsion in
theorem roots_of_torsion : ∀ x y, blockMatrix D x y ^ period = 1 := fun x y => by
  simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]

open SymPlGH.Paper.StepsOtherPassageRealisable in
include positive leftDivides rightDivides torsion had rctrl in
/-- The generic factor of a datum displacement wire of the left side, `C` the Hadamard block: `C^{∘u}`, `C^{∘u'}`
are Hadamard and `κ^{(u,u')}` carries `𝕄` into itself (Lemma 14.17 (f)). -/
def DatumLeftDisp.factor (F : DatumLeftDisp (period := period) D lctrl) (c' : Matrix (Fin q × Cl) (Cl × Fin q) ℂ) :
    LeftDispFactor (Fin q) Cl c' :=
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have roots := roots_of_torsion D torsion
  have hU := pw_isHadamard had periodPositive roots F.u F.cop
  have hU' := pw_isHadamard had periodPositive roots F.u' F.cop'
  ⟨F.r, F.d, F.A, F.M, blockMatrix D, F.u, F.u', hU, hU',
    kap_mem_left D positive lctrl rctrl periodPositive periodPositive dvd_rfl leftDivides rightDivides torsion
      torsion had F.finA F.cop F.cop' hU hU' F.hA F.M F.hG F.hk⟩

/-- The wire of a datum displacement wire of the left side: the crossings at the class passages `c ∈ 𝒱`. -/
def DatumLeftDisp.wire (F : DatumLeftDisp (period := period) D lctrl) : CrossingWire (Fin q) Cl :=
  ((F.factor D leftDivides rightDivides positive torsion had lctrl rctrl periodPositive (RDmat D Q)ᴴ).wire).withRuns
    {t | ∃ c, IsClassPassage D
    (classWire D wide leftDivides rightDivides positive torsion had Q) (controlWire D lctrl) c ∧
    CarriedFinite ((F.factor D leftDivides rightDivides positive torsion had lctrl rctrl periodPositive
      (RDmat D Q)ᴴ).passD c)
      (F.factor D leftDivides rightDivides positive torsion had lctrl rctrl periodPositive (RDmat D Q)ᴴ).gR
      (RDmat D Q)ᴴ ∧
    t = (c, c, (F.factor D leftDivides rightDivides positive torsion had lctrl rctrl periodPositive
      (RDmat D Q)ᴴ).passD c)}

open SymPlGH.Paper.StepsClassChannelDatum in
include rctrl chordC finiteW in
theorem DatumLeftDisp.crosses (F : DatumLeftDisp (period := period) D lctrl) :
    (F.wire D wide leftDivides rightDivides positive torsion had Q lctrl rctrl periodPositive).Crosses
      (RDmat D Q)ᴴ := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have : Nonempty Cl := ⟨Q.clR ⟨0, positive⟩⟩
  have lS := isLabelPassage_RD D wide leftDivides rightDivides positive torsion had Q lctrl rctrl chordC finiteW
  refine CrossingWire.holds_withRuns ((F.factor D leftDivides rightDivides positive torsion had lctrl rctrl
    periodPositive (RDmat D Q)ᴴ).crosses lS) ?_
  rintro t ⟨c, hc, fin, rfl⟩
  obtain ⟨mem, -, -⟩ := classPassage_through_displacementWire D wide leftDivides rightDivides positive torsion had Q
    lctrl hc F.finA F.hA F.M F.proj F.hG F.hk
  exact ⟨c, ⟨isLabelPassage_of_class D hc, hc.copyLabels, hc.copyColours, classPassage_ones D hc, mem, fin⟩, rfl⟩

open SymPlGH.Paper.StepsClassChannelDatum SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsChannelWire in
/-- **A displacement wire of the right side at the datum**: `ℕ = W 𝒜` read off a channel whose map is that of
`W E_g`, on the right colour wire, with the left colour passing it by the compressions of the array of `Cᵀ`
formed with exponents `u, u'` prime to the period (Lemma 14.17 (f), the right side). `𝔻` passes it by the compression of the passage induced by `c' = (R^𝔻)^*`. -/
structure DatumRightDisp where
  r : ℕ
  [nz : NeZero r]
  d : ℕ
  A : SideAlgebra (Fin q) r d
  N : DisplacementWire A
  u : ℤ
  u' : ℤ
  cop : u.natAbs.Coprime period
  cop' : u'.natAbs.Coprime period
  proj : RealisableOnMatrices (controlWire D rctrl) (StepsDisplacementFrame.dispProj N)
  L : Type
  [finL : Fintype L]
  [decL : DecidableEq L]
  G : L → Matrix (Fin q) (Fin q) ℂ
  hG : IsChannel D (controlWire D rctrl) G
  hk : ∀ X, kraus G X = kraus (fun g => N.W * A.E g) X
  hA : IsSideAlgebra D (controlWire D rctrl) A
  finA : FiniteAt D (controlWire D rctrl).matricesWord

attribute [instance] DatumRightDisp.nz DatumRightDisp.finL DatumRightDisp.decL

open SymPlGH.Paper.StepsClassChannelDatum in
include wide leftDivides rightDivides positive torsion had lctrl chordC finiteW in
/-- The generic factor of a datum displacement wire of the right side: Step C (ii) and Step A (iii) supply the
facts on `c'`. -/
def DatumRightDisp.factor (F : DatumRightDisp (period := period) D rctrl) : RightDispFactor (Fin q) Cl (RDmat D Q)ᴴ :=
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have hcl := (labelWire_right D wide leftDivides rightDivides positive torsion had Q lctrl rctrl chordC
    finiteW).2.2.2.2.2.2
  have roots := roots_of_torsion D torsion
  have rootsT : ∀ x y, (blockMatrix D)ᵀ x y ^ period = 1 := fun x y => roots y x
  have hU := pw_isHadamard had.transpose periodPositive rootsT F.u F.cop
  have hU' := pw_isHadamard had.transpose periodPositive rootsT F.u' F.cop'
  ⟨F.r, F.d, F.A, F.N, (blockMatrix D)ᵀ, F.u, F.u', hU, hU',
    SymPlGH.Paper.StepsOtherPassageRealisable.kap_mem_right D positive lctrl rctrl periodPositive periodPositive
      dvd_rfl leftDivides rightDivides torsion torsion had F.finA F.cop F.cop' hU hU' F.hA F.N F.hG F.hk,
    hcl.copyLabels, hcl.copyColours,
    classPassage_ones D hcl,
    (classPassage_through_rightDisplacementWire D wide leftDivides rightDivides positive torsion had Q lctrl rctrl
      chordC finiteW F.finA F.hA F.N F.proj F.hG F.hk).1⟩

/-- **The factors of the system**: ranges of the squares `W^{(a)}` (with `a`, `a - 2` prime to the period and finite
type of the five wires for the right colour), and displacement wires of either side. -/
inductive SystemFactor where
  | square (a : ℤ) (cop : a.natAbs.Coprime period) (cop' : (a - 2).natAbs.Coprime period)
      (fin : CarriedFinite (squareTau D Q a) (passR D periodPositive Q a) (RDmat D Q)ᴴ)
  | left (F : DatumLeftDisp (period := period) D lctrl)
  | right (F : DatumRightDisp (period := period) D rctrl)

/-- The wire of a factor. -/
def SystemFactor.wire : SystemFactor D Q lctrl rctrl periodPositive → CrossingWire (Fin q) Cl
  | .square a _ _ _ => squareFactor D Q periodPositive a
  | .left F => F.wire D wide leftDivides rightDivides positive torsion had Q lctrl rctrl periodPositive
  | .right F => (F.factor D wide leftDivides rightDivides positive torsion had Q lctrl rctrl chordC finiteW
      periodPositive).wire

include wide leftDivides rightDivides positive torsion had lctrl rctrl chordR chordC finite finiteW finiteD in
/-- **Lemma 14.42 (a crossing commutes with the passages of the labels).** Let `whm` have finite type. For every
wire type `X` of the system, a string of factors `W^{(a)}`, displacement wires of either side and their duals, and
every crossing of `X` — `𝔻` read under `c` passing `X` by its passage `f` (the composite of the passages of the
factors, the transposed arrays at a dual) and read under `d` on the other side — the passage of the colour through
`X` commutes with the passages of `𝔻` through the colour wire and through `X`:
`F_{B𝔻} (c ⊗ 1) = (1 ⊗ d) F_{𝔻B}` for the left colour, `𝔻_c` on the one side being `𝔻_{d}`, `d = c^X`, on the
other; and `F_{B𝔻} (c' ⊗ 1) = (1 ⊗ c') F_{𝔻B}` for the right colour. The colour passages of `X` are those of the
wire type of the string (`CrossingWire.toWireType_string`, `_dual`). -/
theorem crossing_system (e : WireExpr (SystemFactor D Q lctrl rctrl periodPositive)) :
    (e.eval (SystemFactor.wire D wide leftDivides rightDivides positive torsion had Q lctrl rctrl chordC finiteW
      periodPositive)).Crosses (RDmat D Q)ᴴ := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have : Nonempty Cl := ⟨Q.clR ⟨0, positive⟩⟩
  have lS := isLabelPassage_RD D wide leftDivides rightDivides positive torsion had Q lctrl rctrl chordC finiteW
  refine holds_eval lS (fun k => ?_) e
  cases k with
  | square a cop cop' fin =>
    exact squareFactor_holds D wide leftDivides rightDivides positive torsion had Q lctrl rctrl chordR chordC finite
      finiteW finiteD periodPositive a cop cop' fin
  | left F =>
    exact DatumLeftDisp.crosses D wide leftDivides rightDivides positive torsion had Q lctrl rctrl chordC finiteW
      periodPositive F
  | right F => exact RightDispFactor.crosses _

/-- **Lemma 14.42 for the algebra of a side, at every wire the colour passes**: `𝒜` passes `X` by the restriction
`P` of `T^X`, and `P^*` commutes with the passages of the colour of the side through `X 𝒜` and `𝒜 X`; when `X`
runs from `1` to `1` and `κ^{(1,1)}` carries `𝒜` into itself, with those of the other colour, for any matrix `C`
of the other colour; and for the Hadamard block `Cₒ` of the other colour, at which `κ^{(1,1)}` carries `𝒜` into
itself (Lemma 14.17 (f)), with those of the other colour whenever `X` runs from `1` to `1`. -/
def AlgebraCrossing {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    (Co : Matrix (Fin q) (Fin q) ℂ) : Prop :=
  ∀ {r d : ℕ} [NeZero r] (A : SideAlgebra (Fin q) r d), StepsLabelsPassSide.IsAlgebraOfSide D c A →
    ∀ {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {b' : ℕ} {u' : Fin b' → Bool}
      {p' : Fin b' → D.residuePalette.PortCurrent}
      {A₀ : NativePacketCut D.residuePalette P.field.complexEmbedding u' p' X}
      (W : LabelPacketPassage A₀ side (controlWire D c).chart),
    ∃ Pm : Matrix (X × Fin r) (Fin r × X) ℂ,
      (StepsBothLegs.bothLegs W.operator *
          (StepsDisplacementFrame.dispBasis (StepsTransport.algWire A) ⊗ₖ (1 : Matrix X X ℂ)) =
        ((1 : Matrix X X ℂ) ⊗ₖ StepsDisplacementFrame.dispBasis (StepsTransport.algWire A)) * Pm ∧
        Pm * Pmᴴ = 1) ∧
      (∀ z x, (∑ x', StepsDisplacement.pass (StepsTransport.algWire A) x' x ⊗ₖ passageBlock W.operator z x') *
          Pmᴴ = Pmᴴ * ∑ x', passageBlock W.operator x' x ⊗ₖ StepsDisplacement.pass (StepsTransport.algWire A) z x') ∧
      (∀ (C : Matrix (Fin q) (Fin q) ℂ) (Rr : Fin q → Fin q → Matrix X X ℂ),
        SymPlGH.Paper.StepsChannelBridge.PassageBlocks Rr → RunsFrom C (passageBlock W.operator) Rr 1 1 →
        (∀ yh y g, StepsOtherColour.kap C 1 1 yh y (basis (StepsTransport.algWire A) g) ∈
          Submodule.span ℂ (Set.range (basis (StepsTransport.algWire A)))) →
        ∀ y yh, (∑ y', compression (StepsTransport.algWire A) C 1 1 y' y ⊗ₖ Rr yh y') * Pmᴴ =
          Pmᴴ * ∑ y', Rr y' y ⊗ₖ compression (StepsTransport.algWire A) C 1 1 yh y') ∧
      ∀ (Rr : Fin q → Fin q → Matrix X X ℂ),
        SymPlGH.Paper.StepsChannelBridge.PassageBlocks Rr → RunsFrom Co (passageBlock W.operator) Rr 1 1 →
        ∀ y yh, (∑ y', compression (StepsTransport.algWire A) Co 1 1 y' y ⊗ₖ Rr yh y') * Pmᴴ =
          Pmᴴ * ∑ y', Rr y' y ⊗ₖ compression (StepsTransport.algWire A) Co 1 1 yh y'

include wide leftDivides rightDivides positive torsion had finite finiteD in
/-- **Lemma 14.42 at the datum, in the printed setting.** Let the field have a conjugation compatible with complex
conjugation, and let `whm` have finite type: at two neutral terminals of either side (the chord test, Lemma 9.8),
at the four legs of each colour wire, and at the five wires. Then there are encoder controls of both sides such
that, at finite type of `W`:

* for every wire type `X` of the system and every crossing of `X`, the passage of the colour through `X` commutes
  with the passages of `𝔻` through the colour wire and through `X`, `𝔻_c` on the one side being `𝔻_{c^X}` on the
  other (`crossing_system`);
* the algebra of either side passes every wire `X` that its colour passes by a realisable passage, and the inverse
  of that passage commutes with the passages of the colour through `X 𝒜` and `𝒜 X`, and, when `X` runs from `1`
  to `1`, with those of the other colour, `C` for the left side and `Cᵀ` for the right (`AlgebraCrossing`). -/
theorem crossing_system_datum (conjugate : D.presentation.field.K →+* D.presentation.field.K)
    (compatible : ∀ z, D.presentation.field.complexEmbedding (conjugate z) =
      star (D.presentation.field.complexEmbedding z))
    (finiteRows : (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => false)).Finite)
    (finiteCols : (ResidueBoundaryGadget.rays D.residuePalette (fun _ : Fin 2 => true)).Finite)
    (finiteL : FiniteAt D (neutralChannelWord false)) (finiteR : FiniteAt D (neutralChannelWord true)) :
    ∃ (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩
        D.presentation.field.complexEmbedding)
      (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q)
        D.presentation.field.complexEmbedding),
      (∀ (fW : (ResidueBoundaryGadget.rays D.residuePalette
          (operatorContour (squareWire D positive lc Q).matrices.word
            (squareWire D positive lc Q).matrices.word)).Finite)
        (e : WireExpr (SystemFactor D Q lc rc periodPositive)),
        (e.eval (SystemFactor.wire D wide leftDivides rightDivides positive torsion had Q lc rc
          (chordCols_of_finite D Q had periodPositive (roots_of_torsion D torsion) leftDivides rightDivides
            finiteCols) fW periodPositive)).Crosses (RDmat D Q)ᴴ) ∧
      AlgebraCrossing D lc (blockMatrix D) ∧ AlgebraCrossing D rc (blockMatrix D)ᵀ := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  obtain ⟨⟨lc⟩, ⟨rc⟩⟩ := D.exists_controls positive period periodPositive torsion had conjugate compatible
  refine ⟨lc, rc, fun fW e => ?_, ?_, ?_⟩
  · exact crossing_system D wide leftDivides rightDivides positive torsion had Q lc rc
      (chordRows_of_finite D Q had periodPositive (roots_of_torsion D torsion) leftDivides rightDivides finiteRows)
      (chordCols_of_finite D Q had periodPositive (roots_of_torsion D torsion) leftDivides rightDivides finiteCols)
      finite fW finiteD periodPositive e
  · intro r d _ A hA X _ _ _ b' u' p' A₀ W
    obtain ⟨Pm, h1, h2, h3⟩ := StepsLabelsPassSide.crossing_algebra_of_passage D lc hA period periodPositive torsion
      ⟨conjugate, compatible⟩ finiteL W
    obtain ⟨E, hE, least, Dm, one, e, hAE⟩ := hA
    exact ⟨Pm, h1, h2, h3, fun Rr hR hRuns => h3 _ Rr hR hRuns
      (StepsFiveWire.kap_mem_algWire_left D positive lc rc periodPositive leftDivides rightDivides torsion had
        finiteL A hE least Dm one e hAE)⟩
  · intro r d _ A hA X _ _ _ b' u' p' A₀ W
    obtain ⟨Pm, h1, h2, h3⟩ := StepsLabelsPassSide.crossing_algebra_of_passage D rc hA period periodPositive torsion
      ⟨conjugate, compatible⟩ finiteR W
    obtain ⟨E, hE, least, Dm, one, e, hAE⟩ := hA
    exact ⟨Pm, h1, h2, h3, fun Rr hR hRuns => h3 _ Rr hR hRuns
      (StepsFiveWire.kap_mem_algWire_right D positive lc rc periodPositive leftDivides rightDivides torsion had
        finiteR A hE least Dm one e hAE)⟩

end Datum

end SymPlGH.Paper.StepsCrossingSystem
