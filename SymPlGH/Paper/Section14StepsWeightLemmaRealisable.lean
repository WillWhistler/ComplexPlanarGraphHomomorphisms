module

public import SymPlGH.Paper.Section14StepsWeightLemmaWires
public import SymPlGH.Paper.Section14StepsChargedChannel
public import SymPlGH.Evaluation.Odd.Record.PaletteMates
public import SymPlGH.Decision.Spaces.Pair.RangeIsometry

/-!
# Lemma 14.18 with its realisable projection and its realisable isometry (Section 14.6)

The family `(conj V_y)` of a weight is the turn of the adjoint of the Stinespring isometry of the weight: the map
`e_y ↦ n conj V_y` from the colour wire of the side of the weight, at the degree of the terminal `y`, to the
matrices of the colour wire of the other side is realisable. In the basis of the displacement wire `𝕄̂_f` it is a
nonzero multiple of the isometry `J`; so `J` is realisable, and `P_Y = J^* J` is realisable.

* `turn_realisable` : the turn `(1 ⊗ S^*)(cup ⊗ 1)` of the adjoint of a realisable map `S : V → V ⊗ K`.
* `isoJ_scaledMem` : a map `J` into a displacement wire whose columns are nonzero multiples of the columns of the
  turn is realisable up to a nonzero scalar.
* `proj_realisable` : the projection `J^* J` is realisable.
* `rangeC` : the range of a realisable projection on a charged wire, as a charged wire.
* `weight_lemma_right_realisable` (**Lemma 14.18**, right side), `weight_lemma_left_realisable` (left side),
  `lemma_14_18` (both sides): the space `𝕐_f ∋ f` with its realisable projection `P_Y` commuting with every
  `P^{(a,b)}_{zx}`, the displacement wire `𝕄̂_f`, and the realisable isometry `J : 𝕐_f → 𝕄̂_f` with (14.Jleft) and
  the matched vectors `J(P_Y e_y)`.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsWeightLemmaRealisable

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.StepsEntranceBoxes SymPlGH.Paper.StepsDisplacement
  SymPlGH.Paper.StepsDisplacementFrame
open scoped Kronecker ComplexConjugate

section Generic

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "emb" => D.presentation.field.complexEmbedding

/-- **The turn of the adjoint of a realisable map** `S : V → V ⊗ K` is realisable from `K` to `V^∨ ⊗ V`: the map
`(1 ⊗ S^*)(cup ⊗ 1)`, with the entries `conj S((p, y), x)` at `((p, x), y)`. -/
theorem turn_realisable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) {ι L : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype L] [DecidableEq L] (V : ChargedWire D ι) (K : ChargedWire D L)
    {S : Matrix (ι × L) ι ℂ} (hS : RealisableC V (prodC V K) S) :
    RealisableC K (prodC V.dual V) (Matrix.of fun (p : ι × ι) (y : L) => star (S (p.1, y) p.2)) := by
  have cup0 := V.dual.cupS_holds
  have cup : (Matrix.of fun (μ : ι × ι) (_ : Unit) => if μ.1 = μ.2 then (1 : ℂ) else 0) ∈
      D.residuePalette.currentCodeMapBank Fin.elim0
      (prodC V.dual V).word Fin.elim0 (prodC V.dual V).cur emptyPacketChart (prodC V.dual V).chart := by
    have h := D.residuePalette.currentCodeMapBank_series (by
        rw [V.dual.matrices.iso]
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) cup0
      (RealisableC.prod (realisableC_id V.dual) (realisableC_dualDual V))
    rw [one_kronecker_one, Matrix.one_mul] at h
    convert h using 1
    ext ⟨x, y⟩ u
    simp [coordinateCupColumn]
  have I := StepsWeightChannel.insertLeft_current K.unit cup
  have I' := D.residuePalette.currentCodeMapBank_assocOutputRight I
  have Sa := D.residuePalette.currentCodeMapBank_adjoint c.mirror c.edge c.left c.right c.conjugate c.compatible hS
  have Q := D.residuePalette.currentCodeMapBank_parallel V.dual.unit Sa
  have T := D.residuePalette.currentCodeMapBank_series
    (by rw [orderedProductChart_isometry _ _ V.dual.iso (orderedProductChart_isometry _ _ V.iso K.iso)]
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) I' Q
  unfold RealisableC
  convert T using 1
  · rfl
  ext ⟨p, x⟩ y
  simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.submatrix_apply, Matrix.one_apply,
    conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, id]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **The range of a realisable projection on a charged wire** is a charged wire: the chart `K.chart * U` for an
isometry `U` with `U U^*` realisable. -/
def rangeC {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (K : ChargedWire D X)
    (U : Matrix X Y ℂ) (iso : Uᴴ * U = 1) (proj : RealisableC K K (U * Uᴴ)) : ChargedWire D Y where
  len := K.len
  word := K.word
  cur := K.cur
  chart := K.chart * U
  iso := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc K.chartᴴ, K.iso, Matrix.one_mul, iso]
  unit := D.residuePalette.currentCodeMapBank_rangeWire proj

/-- **The projection `J^* J` of a realisable map** `J` (up to a nonzero scalar) is realisable, when it is a nonzero
projection. -/
theorem proj_realisable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (K : ChargedWire D X) (F : ChargedWire D Y) {J : Matrix Y X ℂ}
    (hJ : ∃ k : ℂ, k ≠ 0 ∧ RealisableC K F (k • J)) (idem : Jᴴ * J * (Jᴴ * J) = Jᴴ * J) (ne : Jᴴ * J ≠ 0) :
    RealisableC K K (Jᴴ * J) := by
  have h1 : J ∈ D.residuePalette.ScaledMem K.word F.word K.cur F.cur K.chart F.chart := hJ
  have h2 := ResiduePalette.scaledMem_adjoint
    (fun hm => D.residuePalette.currentCodeMapBank_adjoint c.mirror c.edge c.left c.right c.conjugate c.compatible hm)
    h1
  have h3 := ResiduePalette.scaledMem_series F.iso h1 h2
  exact ResiduePalette.currentCodeMapBank_of_scaled_idem K.iso h3 idem ne

/-- **A realisable map restricted to the range of a realisable projection** is realisable from the range wire. -/
theorem restrict_realisable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] (K : ChargedWire D X) (F : ChargedWire D Y) (U : Matrix X Z ℂ) (iso : Uᴴ * U = 1)
    (proj : RealisableC K K (U * Uᴴ)) {J : Matrix Y X ℂ} (hJ : ∃ k : ℂ, k ≠ 0 ∧ RealisableC K F (k • J)) :
    ∃ k : ℂ, k ≠ 0 ∧ RealisableC (rangeC K U iso proj) F (k • (J * U)) := by
  have h1 : J ∈ D.residuePalette.ScaledMem K.word F.word K.cur F.cur K.chart F.chart := hJ
  exact ResiduePalette.scaledMem_rangeIn K.iso proj h1

end Generic

section Wire

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding

/-- **The isometry into a displacement wire is realisable**: for a realisable map `S : V → V ⊗ K` at a colour wire
`V` and a map `J` from `K` to the displacement wire `𝕄` whose column `y` is, in the basis of `𝕄`, `κ` times the
matrix `(p, x) ↦ conj S((p, y), x)` (`κ ≠ 0`), a nonzero multiple of `J` is a realisable map from `K` to the framed
wire `𝕄`. -/
theorem isoJ_realisable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) [Nonempty (Fin q)] {r d : ℕ} [NeZero r]
    {A : SideAlgebra (Fin q) r d} (N : DisplacementWire A)
    (proj : RealisableOnMatrices (controlWire D c) (dispProj N)) {L : Type} [Fintype L] [DecidableEq L]
    (K : ChargedWire D L) {S : Matrix (Fin q × L) (Fin q) ℂ}
    (hS : RealisableC (controlWire D c).toCharged (prodC (controlWire D c).toCharged K) S)
    {J : Matrix (Fin r) L ℂ} {κ : ℂ} (hκ : κ ≠ 0)
    (hcol : ∀ y, elt N (fun g => J g y) = κ • Matrix.of fun p x => star (S (p, y) x)) :
    ∃ k : ℂ, k ≠ 0 ∧ RealisableC K (dispFrameC (controlWire D c) N proj) (k • J) := by
  have T := turn_realisable c _ K hS
  unfold RealisableC at T
  have z : (prodC (controlWire D c).toCharged.dual (controlWire D c).toCharged).cur = 0 := by
    change Fin.append (fun i : Fin (controlWire D c).len =>
      -(0 : Fin (controlWire D c).len → D.residuePalette.PortCurrent) i.rev)
      (0 : Fin (controlWire D c).len → D.residuePalette.PortCurrent) = 0
    simp only [Pi.zero_apply, neg_zero]
    exact StepsWeightWireKap.appendZero
  have hch : (prodC (controlWire D c).toCharged.dual (controlWire D c).toCharged).chart =
      (controlWire D c).matricesChart := by
    change orderedProductChart (reverseDualProbeChart (controlWire D c).chart) (controlWire D c).chart =
      orderedProductChart (controlWire D c).chart (reverseDualProbeChart (controlWire D c).chart)
    rw [show reverseDualProbeChart (controlWire D c).chart = (controlWire D c).chart from controlWire_dualChart D c]
  rw [z, hch] at T
  obtain ⟨G, s, hs, hG⟩ := T
  have key : dispBasis N * J = κ • Matrix.of fun (p : Fin q × Fin q) (y : L) => star (S (p.1, y) p.2) := by
    ext ⟨p, x⟩ y
    have h := congrFun (congrFun (hcol y) p) x
    rw [StepsDisplacementRuns.elt_apply] at h
    simp only [Matrix.mul_apply, dispBasis, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
    rw [← h]
    exact Finset.sum_congr rfl fun g _ => mul_comm _ _
  refine ⟨κ⁻¹, inv_ne_zero hκ, G, s, hs, hG.trans ?_⟩
  congr 1
  change _ = (controlWire D c).matricesChart * dispBasis N * (κ⁻¹ • J) * K.chartᴴ
  rw [Matrix.mul_assoc (controlWire D c).matricesChart, Matrix.mul_smul, key, smul_smul, inv_mul_cancel₀ hκ,
    one_smul]
  rfl

end Wire

section Datum

open SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsCommutant
  SymPlGH.Paper.StepsOtherPassage SymPlGH.Paper.StepsOtherColour SymPlGH.Paper.StepsWeight

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "C" => blockMatrix D
local notation "nn" => (Fintype.card (Fin q) : ℂ)

/-- **Lemma 14.18, right side**: for a weight `f ≠ 0` of the right side, a product of right fields at the degree
`a - b` whose conjugate is a product of right fields, and the algebra `𝒜` of the left side: the projection `P_Y`
onto a space `𝕐_f ∋ f`, realisable on the right colour wire at the degree `b - a` of the terminal of the weight
(`chargedRight`) and commuting with every `P^{(a,b)}_{zx}`; a displacement wire `𝕄̂_f` of the left side (a wire
of a channel on the matrices, carried into itself by the passage of the right colour formed with `a, b`, with its
realisable projection); and a map `J` with `J^* J = P_Y` and `J P_Y = J`, a nonzero multiple of which is a
realisable map into the framed wire `𝕄̂_f`, with (14.Jleft) `P_{zx}[𝕄̂_f] J = J P_Y P^{(a,b)}_{zx} P_Y` and the
vectors `J(P_Y e_y)` matched at `y`. The space `𝕐_f` is a wire: the range of an isometry `U` with `U U^* = P_Y`,
whose charged wire has the chart `chart · U`, and `J U : 𝕐_f → 𝕄̂_f` is a realisable isometry. -/
theorem weight_lemma_right_realisable [Nonempty (Fin q)] {period : ℕ} (periodPositive : 0 < period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {phasePeriod : ℕ} (phasePositive : 0 < phasePeriod) (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (finite : FiniteAt D (controlWire D lc).matricesWord)
    (finiteN : FiniteAt D (MarkedRectangularOperator.neutralChannelWord false))
    {a b : ℤ} (ha : a.natAbs.Coprime phasePeriod) (hb : b.natAbs.Coprime phasePeriod)
    (hA : (pw C a).IsHadamard) (hB : (pw C b).IsHadamard)
    {f : Fin q → ℂ} (hf : f ≠ 0) (marks conjMarks : List (Fin D.presentation.rightFields.length))
    (hfm : ∀ y, emb (gradedProductTable D.presentation.rightFields marks y) = f y)
    (hf' : ∀ y, emb (gradedProductTable D.presentation.rightFields conjMarks y) = star (f y))
    (grade : (((marks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((a - b : ℤ) : ZMod D.residuePalette.rightOrder))
    (grade' : (((conjMarks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.rightOrder))
    {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}
    (hleast : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
      IsMatrixChannel D (controlWire D lc) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb A cf)
    (hE : IsChannel D (controlWire D lc) A.E) :
    ∃ (PYm : Matrix (Fin q) (Fin q) ℂ) (N : DisplacementWire A) (J : Matrix (Fin r) (Fin q) ℂ)
      (proj : RealisableOnMatrices (controlWire D lc) (dispProj N)),
      RealisableOnMatrices (controlWire D lc) (sop (fun g => N.W * A.E g)) ∧
      (∀ yh y g, kap C a b yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) ∧
      PYmᴴ = PYm ∧ PYm * PYm = PYm ∧ PYm *ᵥ f = f ∧
      RealisableC (StepsWeightChannel.chargedRight D periodPositive torsion had leftDivides rightDivides lc hA hB)
        (StepsWeightChannel.chargedRight D periodPositive torsion had leftDivides rightDivides lc hA hB) PYm ∧
      (∀ z x, PYm * SymPlGH.Paper.StepsSquareRange.Pab C a b z x =
        SymPlGH.Paper.StepsSquareRange.Pab C a b z x * PYm) ∧
      Jᴴ * J = PYm ∧ J * PYm = J ∧
      (∃ k : ℂ, k ≠ 0 ∧ RealisableC
        (StepsWeightChannel.chargedRight D periodPositive torsion had leftDivides rightDivides lc hA hB)
        (dispFrameC (controlWire D lc) N proj) (k • J)) ∧
      (∀ z x, StepsDisplacement.pass N z x * J = J * (PYm * SymPlGH.Paper.StepsSquareRange.Pab C a b z x * PYm)) ∧
      (∀ y, Matched (compression N C a b) (J *ᵥ (PYm *ᵥ Pi.single y 1)) y) ∧
      (∃ c : ℂ, c ≠ 0 ∧ ∀ y, elt N (fun g => J g y) = c • (Vm (pw C a) (pw C b) f y).map conj) ∧
      ∃ (s : ℕ) (U : Matrix (Fin q) (Fin s) ℂ) (iso : Uᴴ * U = 1)
        (projU : RealisableC (StepsWeightChannel.chargedRight D periodPositive torsion had leftDivides rightDivides
          lc hA hB) (StepsWeightChannel.chargedRight D periodPositive torsion had leftDivides rightDivides lc hA hB)
          (U * Uᴴ)),
        U * Uᴴ = PYm ∧ (J * U)ᴴ * (J * U) = 1 ∧
        ∃ k : ℂ, k ≠ 0 ∧ RealisableC (rangeC (StepsWeightChannel.chargedRight D periodPositive torsion had
          leftDivides rightDivides lc hA hB) U iso projU) (dispFrameC (controlWire D lc) N proj) (k • (J * U)) := by
  obtain ⟨PYm, N, J, hsop, hkap, proj, hPH, hPI, hPf, hcomm, hJJ, hJl, hmatch, c, hc, hcol⟩ :=
    StepsWeightLemmaWires.weight_lemma_right D periodPositive torsion had (Fin.pos_iff_nonempty.mpr inferInstance)
      lc rc phasePositive dvd leftDivides rightDivides phaseTorsion finite finiteN ha hb hA hB hf marks conjMarks
      hfm hf' grade grade' hleast hE
  set Kr := StepsWeightChannel.chargedRight D periodPositive torsion had leftDivides rightDivides lc hA hB
  have hS : RealisableC (controlWire D lc).toCharged (prodC (controlWire D lc).toCharged Kr)
      (StepsWeightChannel.stineW D a b f) :=
    StepsWeightChannel.stineW_bank D periodPositive torsion had leftDivides rightDivides lc rc a b conjMarks hf'
      grade'
  have hn : nn ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hJ := isoJ_realisable D lc N proj Kr hS (κ := c / nn) (div_ne_zero hc hn) fun y => by
    rw [hcol y]
    ext p x
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
      StepsWeightChannel.stineW_eq, star_mul', star_natCast, Complex.star_def]
    field_simp
  have hne : PYm ≠ 0 := fun h0 => hf (by rw [← hPf, h0, Matrix.zero_mulVec])
  have hP : RealisableC Kr Kr PYm := by
    have h := proj_realisable lc Kr (dispFrameC (controlWire D lc) N proj) hJ (by rw [hJJ, hPI]) (by rw [hJJ]; exact hne)
    rwa [hJJ] at h
  have hJP := StepsCompression.J_mul_P hPH hPI hJJ
  obtain ⟨s, U, hU1, hU2⟩ := SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection PYm hPH hPI
  have projU : RealisableC Kr Kr (U * Uᴴ) := by rw [hU2]; exact hP
  refine ⟨PYm, N, J, proj, hsop, hkap, hPH, hPI, hPf, hP, hcomm, hJJ, hJP, hJ, hJl, hmatch, ⟨c, hc, hcol⟩,
    s, U, hU1, projU, hU2, ?_, restrict_realisable Kr _ U hU1 projU hJ⟩
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJJ, ← hU2, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hU1, Matrix.one_mul, hU1]

/-- **Lemma 14.18, left side**: for a weight `f ≠ 0` of the left side, a product of left fields at the degree
`a - b` whose conjugate is a product of left fields, formed with `Cᵀ`, and the algebra `𝒜` of the right side: the
projection `P_Y` onto a space `𝕐_f ∋ f`, realisable on the left colour wire at the degree `b - a` of the terminal
of the weight (`chargedLeft`) and commuting with every `P^{(a,b)}_{zx}`; a displacement wire `𝕄̂_f` of the right side (a wire
of a channel on the matrices, carried into itself by the passage of the left colour formed with `a, b`, with its
realisable projection); and a map `J` with `J^* J = P_Y` and `J P_Y = J`, a nonzero multiple of which is a
realisable map into the framed wire `𝕄̂_f`, with (14.Jleft) `P_{zx}[𝕄̂_f] J = J P_Y P^{(a,b)}_{zx} P_Y` and the
vectors `J(P_Y e_y)` matched at `x`. The space `𝕐_f` is a wire: the range of an isometry `U` with `U U^* = P_Y`,
whose charged wire has the chart `chart · U`, and `J U : 𝕐_f → 𝕄̂_f` is a realisable isometry. -/
theorem weight_lemma_left_realisable [Nonempty (Fin q)] {period : ℕ} (periodPositive : 0 < period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {phasePeriod : ℕ} (phasePositive : 0 < phasePeriod) (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (finite : FiniteAt D (controlWire D rc).matricesWord)
    (finiteN : FiniteAt D (MarkedRectangularOperator.neutralChannelWord true))
    {a b : ℤ} (ha : a.natAbs.Coprime phasePeriod) (hb : b.natAbs.Coprime phasePeriod)
    (hA : (pw Cᵀ a).IsHadamard) (hB : (pw Cᵀ b).IsHadamard)
    {f : Fin q → ℂ} (hf : f ≠ 0) (marks conjMarks : List (Fin D.presentation.leftFields.length))
    (hfm : ∀ x, emb (gradedProductTable D.presentation.leftFields marks x) = f x)
    (hf' : ∀ x, emb (gradedProductTable D.presentation.leftFields conjMarks x) = star (f x))
    (grade : (((marks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((a - b : ℤ) : ZMod D.residuePalette.leftOrder))
    (grade' : (((conjMarks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.leftOrder))
    {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}
    (hleast : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
      IsMatrixChannel D (controlWire D rc) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb A cf)
    (hE : IsChannel D (controlWire D rc) A.E) :
    ∃ (PYm : Matrix (Fin q) (Fin q) ℂ) (N : DisplacementWire A) (J : Matrix (Fin r) (Fin q) ℂ)
      (proj : RealisableOnMatrices (controlWire D rc) (dispProj N)),
      RealisableOnMatrices (controlWire D rc) (sop (fun g => N.W * A.E g)) ∧
      (∀ yh y g, kap Cᵀ a b yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) ∧
      PYmᴴ = PYm ∧ PYm * PYm = PYm ∧ PYm *ᵥ f = f ∧
      RealisableC (StepsWeightChannelLeft.chargedLeft D periodPositive torsion had leftDivides rightDivides lc hA hB)
        (StepsWeightChannelLeft.chargedLeft D periodPositive torsion had leftDivides rightDivides lc hA hB) PYm ∧
      (∀ z x, PYm * SymPlGH.Paper.StepsSquareRange.Pab Cᵀ a b z x =
        SymPlGH.Paper.StepsSquareRange.Pab Cᵀ a b z x * PYm) ∧
      Jᴴ * J = PYm ∧ J * PYm = J ∧
      (∃ k : ℂ, k ≠ 0 ∧ RealisableC
        (StepsWeightChannelLeft.chargedLeft D periodPositive torsion had leftDivides rightDivides lc hA hB)
        (dispFrameC (controlWire D rc) N proj) (k • J)) ∧
      (∀ z x, StepsDisplacement.pass N z x * J = J * (PYm * SymPlGH.Paper.StepsSquareRange.Pab Cᵀ a b z x * PYm)) ∧
      (∀ x, Matched (compression N Cᵀ a b) (J *ᵥ (PYm *ᵥ Pi.single x 1)) x) ∧
      (∃ c : ℂ, c ≠ 0 ∧ ∀ x, elt N (fun g => J g x) = c • (Vm (pw Cᵀ a) (pw Cᵀ b) f x).map conj) ∧
      ∃ (s : ℕ) (U : Matrix (Fin q) (Fin s) ℂ) (iso : Uᴴ * U = 1)
        (projU : RealisableC (StepsWeightChannelLeft.chargedLeft D periodPositive torsion had leftDivides rightDivides
          lc hA hB) (StepsWeightChannelLeft.chargedLeft D periodPositive torsion had leftDivides rightDivides lc hA hB)
          (U * Uᴴ)),
        U * Uᴴ = PYm ∧ (J * U)ᴴ * (J * U) = 1 ∧
        ∃ k : ℂ, k ≠ 0 ∧ RealisableC (rangeC (StepsWeightChannelLeft.chargedLeft D periodPositive torsion had
          leftDivides rightDivides lc hA hB) U iso projU) (dispFrameC (controlWire D rc) N proj) (k • (J * U)) := by
  obtain ⟨PYm, N, J, hsop, hkap, proj, hPH, hPI, hPf, hcomm, hJJ, hJl, hmatch, c, hc, hcol⟩ :=
    StepsWeightLemmaWires.weight_lemma_left D periodPositive torsion had (Fin.pos_iff_nonempty.mpr inferInstance)
      lc rc phasePositive dvd leftDivides rightDivides phaseTorsion finite finiteN ha hb hA hB hf marks conjMarks
      hfm hf' grade grade' hleast hE
  set Kl := StepsWeightChannelLeft.chargedLeft D periodPositive torsion had leftDivides rightDivides lc hA hB
  have hS : RealisableC (controlWire D rc).toCharged (prodC (controlWire D rc).toCharged Kl)
      (StepsWeightChannelLeft.stineWL D a b f) :=
    StepsWeightChannelLeft.stineWL_bank D periodPositive torsion had leftDivides rightDivides lc rc a b conjMarks hf'
      grade'
  have hn : nn ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hJ := isoJ_realisable D rc N proj Kl hS (κ := c / nn) (div_ne_zero hc hn) fun y => by
    rw [hcol y]
    ext p x
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
      StepsWeightChannelLeft.stineWL_eq, star_mul', star_natCast, Complex.star_def]
    field_simp
  have hne : PYm ≠ 0 := fun h0 => hf (by rw [← hPf, h0, Matrix.zero_mulVec])
  have hP : RealisableC Kl Kl PYm := by
    have h := proj_realisable rc Kl (dispFrameC (controlWire D rc) N proj) hJ (by rw [hJJ, hPI]) (by rw [hJJ]; exact hne)
    rwa [hJJ] at h
  have hJP := StepsCompression.J_mul_P hPH hPI hJJ
  obtain ⟨s, U, hU1, hU2⟩ := SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection PYm hPH hPI
  have projU : RealisableC Kl Kl (U * Uᴴ) := by rw [hU2]; exact hP
  refine ⟨PYm, N, J, proj, hsop, hkap, hPH, hPI, hPf, hP, hcomm, hJJ, hJP, hJ, hJl, hmatch, ⟨c, hc, hcol⟩,
    s, U, hU1, projU, hU2, ?_, restrict_realisable Kl _ U hU1 projU hJ⟩
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJJ, ← hU2, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hU1, Matrix.one_mul, hU1]


set_option linter.unusedVariables false in
/-- **Lemma 14.18** (Step 5: every weight is read off a displacement wire), both sides: the right side
(`weight_lemma_right_realisable`) and the left side, formed with `Cᵀ` (`weight_lemma_left_realisable`). -/
theorem lemma_14_18 [Nonempty (Fin q)] {period : ℕ} (periodPositive : 0 < period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {phasePeriod : ℕ} (phasePositive : 0 < phasePeriod) (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1) :
    (∀
      (finite : FiniteAt D (controlWire D lc).matricesWord)
      (finiteN : FiniteAt D (MarkedRectangularOperator.neutralChannelWord false))
      {a b : ℤ} (ha : a.natAbs.Coprime phasePeriod) (hb : b.natAbs.Coprime phasePeriod)
      (hA : (pw C a).IsHadamard) (hB : (pw C b).IsHadamard)
      {f : Fin q → ℂ} (hf : f ≠ 0) (marks conjMarks : List (Fin D.presentation.rightFields.length))
      (hfm : ∀ y, emb (gradedProductTable D.presentation.rightFields marks y) = f y)
      (hf' : ∀ y, emb (gradedProductTable D.presentation.rightFields conjMarks y) = star (f y))
      (grade : (((marks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
        ((a - b : ℤ) : ZMod D.residuePalette.rightOrder))
      (grade' : (((conjMarks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
        ((b - a : ℤ) : ZMod D.residuePalette.rightOrder))
      {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}
      (hleast : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
        IsMatrixChannel D (controlWire D lc) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb A cf)
      (hE : IsChannel D (controlWire D lc) A.E),
      ∃ (PYm : Matrix (Fin q) (Fin q) ℂ) (N : DisplacementWire A) (J : Matrix (Fin r) (Fin q) ℂ)
        (proj : RealisableOnMatrices (controlWire D lc) (dispProj N)),
        RealisableOnMatrices (controlWire D lc) (sop (fun g => N.W * A.E g)) ∧
        (∀ yh y g, kap C a b yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) ∧
        PYmᴴ = PYm ∧ PYm * PYm = PYm ∧ PYm *ᵥ f = f ∧
        RealisableC (StepsWeightChannel.chargedRight D periodPositive torsion had leftDivides rightDivides lc hA hB)
          (StepsWeightChannel.chargedRight D periodPositive torsion had leftDivides rightDivides lc hA hB) PYm ∧
        (∀ z x, PYm * SymPlGH.Paper.StepsSquareRange.Pab C a b z x =
          SymPlGH.Paper.StepsSquareRange.Pab C a b z x * PYm) ∧
        Jᴴ * J = PYm ∧ J * PYm = J ∧
        (∃ k : ℂ, k ≠ 0 ∧ RealisableC
          (StepsWeightChannel.chargedRight D periodPositive torsion had leftDivides rightDivides lc hA hB)
          (dispFrameC (controlWire D lc) N proj) (k • J)) ∧
        (∀ z x, StepsDisplacement.pass N z x * J = J * (PYm * SymPlGH.Paper.StepsSquareRange.Pab C a b z x * PYm)) ∧
        (∀ y, Matched (compression N C a b) (J *ᵥ (PYm *ᵥ Pi.single y 1)) y) ∧
        (∃ c : ℂ, c ≠ 0 ∧ ∀ y, elt N (fun g => J g y) = c • (Vm (pw C a) (pw C b) f y).map conj) ∧
        ∃ (s : ℕ) (U : Matrix (Fin q) (Fin s) ℂ) (iso : Uᴴ * U = 1)
          (projU : RealisableC (StepsWeightChannel.chargedRight D periodPositive torsion had leftDivides rightDivides
            lc hA hB) (StepsWeightChannel.chargedRight D periodPositive torsion had leftDivides rightDivides lc hA hB)
            (U * Uᴴ)),
          U * Uᴴ = PYm ∧ (J * U)ᴴ * (J * U) = 1 ∧
          ∃ k : ℂ, k ≠ 0 ∧ RealisableC (rangeC (StepsWeightChannel.chargedRight D periodPositive torsion had
            leftDivides rightDivides lc hA hB) U iso projU) (dispFrameC (controlWire D lc) N proj) (k • (J * U))) ∧
    (∀
      (finite : FiniteAt D (controlWire D rc).matricesWord)
      (finiteN : FiniteAt D (MarkedRectangularOperator.neutralChannelWord true))
      {a b : ℤ} (ha : a.natAbs.Coprime phasePeriod) (hb : b.natAbs.Coprime phasePeriod)
      (hA : (pw Cᵀ a).IsHadamard) (hB : (pw Cᵀ b).IsHadamard)
      {f : Fin q → ℂ} (hf : f ≠ 0) (marks conjMarks : List (Fin D.presentation.leftFields.length))
      (hfm : ∀ x, emb (gradedProductTable D.presentation.leftFields marks x) = f x)
      (hf' : ∀ x, emb (gradedProductTable D.presentation.leftFields conjMarks x) = star (f x))
      (grade : (((marks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
        ((a - b : ℤ) : ZMod D.residuePalette.leftOrder))
      (grade' : (((conjMarks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
        ((b - a : ℤ) : ZMod D.residuePalette.leftOrder))
      {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}
      (hleast : ∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix (Fin q) (Fin q) ℂ),
        IsMatrixChannel D (controlWire D rc) G → ∀ Y ∈ comm {X | psi G X = X}, ∃ cf, Y = comb A cf)
      (hE : IsChannel D (controlWire D rc) A.E),
      ∃ (PYm : Matrix (Fin q) (Fin q) ℂ) (N : DisplacementWire A) (J : Matrix (Fin r) (Fin q) ℂ)
        (proj : RealisableOnMatrices (controlWire D rc) (dispProj N)),
        RealisableOnMatrices (controlWire D rc) (sop (fun g => N.W * A.E g)) ∧
        (∀ yh y g, kap Cᵀ a b yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) ∧
        PYmᴴ = PYm ∧ PYm * PYm = PYm ∧ PYm *ᵥ f = f ∧
        RealisableC (StepsWeightChannelLeft.chargedLeft D periodPositive torsion had leftDivides rightDivides lc hA hB)
          (StepsWeightChannelLeft.chargedLeft D periodPositive torsion had leftDivides rightDivides lc hA hB) PYm ∧
        (∀ z x, PYm * SymPlGH.Paper.StepsSquareRange.Pab Cᵀ a b z x =
          SymPlGH.Paper.StepsSquareRange.Pab Cᵀ a b z x * PYm) ∧
        Jᴴ * J = PYm ∧ J * PYm = J ∧
        (∃ k : ℂ, k ≠ 0 ∧ RealisableC
          (StepsWeightChannelLeft.chargedLeft D periodPositive torsion had leftDivides rightDivides lc hA hB)
          (dispFrameC (controlWire D rc) N proj) (k • J)) ∧
        (∀ z x, StepsDisplacement.pass N z x * J = J * (PYm * SymPlGH.Paper.StepsSquareRange.Pab Cᵀ a b z x * PYm)) ∧
        (∀ x, Matched (compression N Cᵀ a b) (J *ᵥ (PYm *ᵥ Pi.single x 1)) x) ∧
        (∃ c : ℂ, c ≠ 0 ∧ ∀ x, elt N (fun g => J g x) = c • (Vm (pw Cᵀ a) (pw Cᵀ b) f x).map conj) ∧
        ∃ (s : ℕ) (U : Matrix (Fin q) (Fin s) ℂ) (iso : Uᴴ * U = 1)
          (projU : RealisableC (StepsWeightChannelLeft.chargedLeft D periodPositive torsion had leftDivides rightDivides
            lc hA hB) (StepsWeightChannelLeft.chargedLeft D periodPositive torsion had leftDivides rightDivides lc hA hB)
            (U * Uᴴ)),
          U * Uᴴ = PYm ∧ (J * U)ᴴ * (J * U) = 1 ∧
          ∃ k : ℂ, k ≠ 0 ∧ RealisableC (rangeC (StepsWeightChannelLeft.chargedLeft D periodPositive torsion had
            leftDivides rightDivides lc hA hB) U iso projU) (dispFrameC (controlWire D rc) N proj) (k • (J * U))) :=
  ⟨fun finite finiteN {a b} ha hb hA hB {f} hf marks conjMarks hfm hf' grade grade' {r d} _ {A} hleast hE =>
    weight_lemma_right_realisable D periodPositive torsion had lc rc phasePositive dvd leftDivides rightDivides
      phaseTorsion finite finiteN ha hb hA hB hf marks conjMarks hfm hf' grade grade' hleast hE,
   fun finite finiteN {a b} ha hb hA hB {f} hf marks conjMarks hfm hf' grade grade' {r d} _ {A} hleast hE =>
    weight_lemma_left_realisable D periodPositive torsion had lc rc phasePositive dvd leftDivides rightDivides
      phaseTorsion finite finiteN ha hb hA hB hf marks conjMarks hfm hf' grade grade' hleast hE⟩

end Datum

end SymPlGH.Paper.StepsWeightLemmaRealisable

