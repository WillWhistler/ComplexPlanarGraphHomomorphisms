module

public import SymPlGH.Paper.Section14StepsFiveWirePassages
public import SymPlGH.Problem.Native.NativePoweredSourcePath
public import SymPlGH.Problem.CurrentMatrixHostCube
public import SymPlGH.Problem.Checkerboard.CheckerboardPacketEndTables
public import SymPlGH.Problem.NativeRight.NativeRightFineHostPayments
public import SymPlGH.Problem.NativeRight.NativeRightCarryChart
public import SymPlGH.Core.Checkerboard.CheckerboardRankOnePassages
public import SymPlGH.Core.ProbeCopyBlocks

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passages of the colours through the matrices of a wire, and the crossing of the colours

* `blocks_unitary`: an array of orthogonal projections with sum `1` in every row and column (the entries of
  a passage, Lemma 13.4) is the array of a unitary.
* `induced_blocks`: the induced passage on the matrices of a wire is again such an array
  (`induced_eq_sum`: `L̂_{zx} = ∑_{x'} L_{x'x} ⊗ L_{x'z}^T`), and the identity matrix is transparent to it
  (`induced_one`).
* `crossing_eq`: the passage of `C^{∘a}` between the colour wires is the source crossing of `C^{∘a}`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFiveWire

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsRuns
open scoped Kronecker

section Blocks

variable {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]

/-- **The entries of a passage determine a unitary.** -/
theorem blocks_unitary {p : Matrix (X × A) (A × X) ℂ} (hb : CheckerboardBlockProjections p) :
    p * pᴴ = 1 ∧ pᴴ * p = 1 := by
  constructor
  · ext ⟨ξ, a⟩ ⟨ξ', a'⟩
    have h : ∑ b, passageBlock p a b * passageBlock p a' b = if a = a' then 1 else 0 := by
      simp_rw [hb.columnProduct]
      split_ifs with e
      · exact hb.rowSum a
      · simp
    have e := congrFun (congrFun h ξ) ξ'
    simp only [Matrix.sum_apply, Matrix.mul_apply] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
    have herm : ∀ b η, star (p (ξ', a') (b, η)) = passageBlock p a' b η ξ' := fun b η => by
      have := congrFun (congrFun (hb.hermitian a' b) η) ξ'
      simpa [passageBlock, conjTranspose_apply] using this
    simp_rw [herm]
    rw [show (∑ b, ∑ η, p (ξ, a) (b, η) * passageBlock p a' b η ξ') =
        ∑ b, ∑ η, passageBlock p a b ξ η * passageBlock p a' b η ξ' from rfl, e]
    by_cases h1 : a = a' <;> by_cases h2 : ξ = ξ' <;> simp [h1, h2, Matrix.one_apply]
  · ext ⟨b, η⟩ ⟨b', η'⟩
    have h : ∑ a, passageBlock p a b * passageBlock p a b' = if b = b' then 1 else 0 := by
      simp_rw [hb.rowProduct]
      split_ifs with e
      · exact hb.columnSum b
      · simp
    have e := congrFun (congrFun h η) η'
    simp only [Matrix.sum_apply, Matrix.mul_apply] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
    have herm : ∀ ξ a, star (p (ξ, a) (b, η)) = passageBlock p a b η ξ := fun ξ a => by
      have := congrFun (congrFun (hb.hermitian a b) η) ξ
      simpa [passageBlock, conjTranspose_apply] using this
    simp_rw [herm]
    rw [Finset.sum_comm]
    rw [show (∑ a, ∑ ξ, passageBlock p a b η ξ * p (ξ, a) (b', η')) =
        ∑ a, ∑ ξ, passageBlock p a b η ξ * passageBlock p a b' ξ η' from rfl, e]
    by_cases h1 : b = b' <;> by_cases h2 : η = η' <;> simp [h1, h2, Matrix.one_apply]

theorem sum_kron {κ : Type} [Fintype κ] (F : κ → Matrix X X ℂ) (B : Matrix X X ℂ) :
    (∑ k, F k) ⊗ₖ B = ∑ k, F k ⊗ₖ B := by
  ext i j; simp [Matrix.sum_apply, kronecker_apply, Finset.sum_mul]

theorem kron_sum {κ : Type} [Fintype κ] (B : Matrix X X ℂ) (F : κ → Matrix X X ℂ) :
    B ⊗ₖ (∑ k, F k) = ∑ k, B ⊗ₖ F k := by
  ext i j; simp [Matrix.sum_apply, kronecker_apply, Finset.mul_sum]

/-- The induced passage as a sum of Kronecker products: `L̂_{zx} = ∑_{x'} L_{x'x} ⊗ L_{x'z}^T`. -/
theorem induced_eq_sum (L : A → A → Matrix X X ℂ) (z x : A) :
    induced L z x = ∑ x', L x' x ⊗ₖ (L x' z)ᵀ := by
  ext ⟨ξ, η⟩ ⟨ξ', η'⟩
  simp [induced, Matrix.sum_apply, kronecker_apply, transpose_apply]

/-- **The induced passage on the matrices is a passage**: its entries are orthogonal projections with sum
`1` in every row and column. -/
theorem induced_blocks {f : Matrix (X × A) (A × X) ℂ} (hb : CheckerboardBlockProjections f) :
    CheckerboardBlockProjections (inducedPass (passageBlock f)) := by
  have pb : ∀ z x, passageBlock (inducedPass (passageBlock f)) z x =
      ∑ x', passageBlock f x' x ⊗ₖ (passageBlock f x' z)ᵀ := fun z x => by
    rw [passageBlock_inducedPass, induced_eq_sum]
  have herm : ∀ a b, (passageBlock f a b)ᴴ = passageBlock f a b := fun a b => hb.hermitian a b
  refine ⟨fun z x => ?_, fun z x x' => ?_, fun x z z' => ?_, fun z => ?_, fun x => ?_⟩
  · rw [pb]
    unfold IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [conjTranspose_kronecker, herm]
    congr 1
    ext i j
    have := congrFun (congrFun (herm a z) i) j
    simp only [conjTranspose_apply, transpose_apply] at this ⊢
    rw [← this, star_star]
  · rw [pb, pb, Finset.sum_mul_sum]
    simp_rw [← mul_kronecker_mul, ← transpose_mul]
    have e : ∀ a b, (passageBlock f a x * passageBlock f b x') ⊗ₖ (passageBlock f b z * passageBlock f a z)ᵀ =
        if a = b then (if x = x' then passageBlock f a x ⊗ₖ (passageBlock f a z)ᵀ else 0) else 0 := fun a b => by
      rw [hb.columnProduct z b a]
      by_cases h : a = b
      · subst h; simp only [ite_true]; rw [hb.rowProduct]; split_ifs <;> simp
      · simp [h, Ne.symm h]
    simp_rw [e]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split_ifs <;> simp
  · rw [pb, pb, Finset.sum_mul_sum]
    simp_rw [← mul_kronecker_mul, ← transpose_mul]
    have e : ∀ a b, (passageBlock f a x * passageBlock f b x) ⊗ₖ (passageBlock f b z' * passageBlock f a z)ᵀ =
        if a = b then (if z = z' then passageBlock f a x ⊗ₖ (passageBlock f a z)ᵀ else 0) else 0 := fun a b => by
      rw [hb.columnProduct x a b]
      by_cases h : a = b
      · subst h
        simp only [ite_true]
        rw [hb.rowProduct]
        by_cases h' : z = z'
        · subst h'; simp
        · simp [h', Ne.symm h']
      · simp [h]
    simp_rw [e]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split_ifs <;> simp
  · simp_rw [pb]
    rw [Finset.sum_comm]
    simp_rw [← sum_kron, hb.rowSum]
    rw [← kron_sum, ← transpose_sum, hb.columnSum, transpose_one, one_kronecker_one]
  · simp_rw [pb]
    rw [Finset.sum_comm]
    have : ∀ a, ∑ z, passageBlock f a x ⊗ₖ (passageBlock f a z)ᵀ = passageBlock f a x ⊗ₖ (1 : Matrix X X ℂ) :=
      fun a => by rw [← kron_sum, ← transpose_sum, hb.rowSum, transpose_one]
    simp_rw [this]
    rw [← sum_kron, hb.columnSum, one_kronecker_one]

/-- **The identity matrix is transparent to the induced passage.** -/
theorem induced_one {f : Matrix (X × A) (A × X) ℂ} (hb : CheckerboardBlockProjections f) (x : A) :
    passageBlock (inducedPass (passageBlock f)) x x *ᵥ vec (1 : Matrix X X ℂ) = vec 1 := by
  rw [passageBlock_inducedPass, induced_mulVec]
  congr 1
  simp only [inducedOp, Matrix.mul_one]
  simp_rw [hb.columnProduct x, ite_true]
  exact hb.columnSum x

end Blocks

section Datum

open SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "site[" s "]" => (fun _ : Fin 1 => s)

/-- **The Hadamard matrix of the datum**, `C(x, y)` = the entry of the block read in `ℂ`. -/
def blockMatrix : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun x y => emb (D.presentation.block x y)

/-- The colour wire of a side from its encoder control (its identity is the wire of the control). -/
def controlWire {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) : FramedWire D (Fin q) :=
  colourWire side colour ⟨c.wire, emb (c.wireScale : D.presentation.field.K),
    (map_ne_zero emb).mpr c.wireScale.ne_zero, by simpa only [Matrix.mul_one] using c.table_map_wireProjection⟩

theorem controlWire_dualWord {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) :
    (controlWire D c).dualWord = (controlWire D c).word := by
  funext i; fin_cases i; rfl

theorem controlWire_dualChart {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) :
    (controlWire D c).dualChart = (controlWire D c).chart :=
  reverseDualProbeChart_oneSite _ fun p i => by
    simp only [colourWire, controlWire, physicalPinChart, Matrix.of_apply]
    split_ifs <;> simp

private theorem append_zero_one_one :
    Fin.append (0 : Fin 1 → D.residuePalette.PortCurrent) (0 : Fin 1 → D.residuePalette.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

theorem controlWire_copy {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) :
    coordinateCopy (C := Fin q) ∈ D.neutralCodeMapBank site[side] (Fin.append site[side] site[side])
      (controlWire D c).chart (orderedProductChart (controlWire D c).chart (controlWire D c).chart) :=
  ⟨c.paidHostCopy.placed.castWordsAndCurrents rfl rfl rfl (append_zero_one_one D),
    emb (c.paidHostCopy.scale : D.presentation.field.K), (map_ne_zero emb).mpr c.paidHostCopy.scale.ne_zero, by
      rw [table_castWordsAndCurrents, c.paidHostCopy.read]
      simp [NativePacketCut.multiplier, CheckerboardEncoderControl.hostPacketCut, NativePacketCut.tensor]
      rfl⟩

/-- **The adjoint of the copying tensor of a colour wire is realisable.** -/
theorem controlWire_copyAdj {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) :
    (coordinateCopy (C := Fin q))ᴴ ∈ D.neutralCodeMapBank (Fin.append site[side] site[side]) site[side]
      (orderedProductChart (controlWire D c).chart (controlWire D c).chart) (controlWire D c).chart :=
  D.neutralCodeMapBank_adjoint c.mirror c.edge c.left c.right (controlWire_copy D c)

/-- The passage of `C^{∘a}` is the source crossing of `C^{∘a}`. -/
theorem crossing_eq (a : ℤ) : crossing (blockMatrix D) a = checkerboardSourceCrossing (pw (blockMatrix D) a) := by
  ext ⟨z, yh⟩ ⟨y, x⟩
  simp only [crossing, coef, checkerboardSourceCrossing, Matrix.of_apply, checkerboardEncoderPhase_apply,
    star_mul', RCLike.star_def, Complex.conj_conj]
  ring

/-- An exponent prime to the phase period, read modulo the period, is a unit of the source menu, and
the entrywise power at it is that at the integer exponent. -/
theorem exists_sourceUnit {period phasePeriod : ℕ} (periodPositive : 0 < period) (dvd : phasePeriod ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1) {a : ℤ} (ha : a.natAbs.Coprime phasePeriod) :
    ∃ u : NativeSourceUnit period phasePeriod,
      leftPowerSourceMatrix emb u.val.val = pw (blockMatrix D) a := by
  have pp : (0 : ℤ) < period := by exact_mod_cast periodPositive
  have nonneg : 0 ≤ a % period := Int.emod_nonneg a pp.ne'
  have lt : a % period < period := Int.emod_lt_of_pos a pp
  refine ⟨⟨⟨(a % period).toNat, by omega⟩, ?_⟩, ?_⟩
  · have g1 : Int.gcd (a % period) phasePeriod = Int.gcd a phasePeriod := by
      rw [← Int.gcd_emod, Int.emod_emod_of_dvd a (Int.natCast_dvd_natCast.mpr dvd), Int.gcd_emod]
    have g2 : Int.gcd a phasePeriod = 1 := by
      rw [Int.gcd, Int.natAbs_natCast]; exact ha
    have g3 : Int.gcd (a % period) phasePeriod = Nat.gcd (a % period).toNat phasePeriod := by
      rw [Int.gcd, Int.natAbs_natCast]
      congr 1
      omega
    show Nat.Coprime (a % period).toNat phasePeriod
    unfold Nat.Coprime
    rw [← g3, g1, g2]
  · ext x y
    simp only [leftPowerSourceMatrix, leftPowerRows, Matrix.of_apply, pw_apply, blockMatrix, map_pow]
    set c := emb (D.presentation.block x y)
    have hc : c ^ period = 1 := by simp only [c]; rw [← map_pow, torsion, map_one]
    have c0 : c ≠ 0 := by rintro h; rw [h, zero_pow periodPositive.ne'] at hc; exact zero_ne_one hc
    rw [← zpow_natCast, Int.toNat_of_nonneg nonneg]
    conv_rhs => rw [← Int.mul_ediv_add_emod a period]
    rw [zpow_add₀ c0, _root_.zpow_mul, zpow_natCast, hc, _root_.one_zpow, one_mul]

/-- **Lemma 14.14 (Step 1).** Let the datum have finite type at the five wires `A, B, X ⊗ X^∨, B, A`
(the colour wires of the two sides and the matrices of `X`), and let `X` be a wire with realisable
passages `L`, `R` of the left and the right colour (arrays of orthogonal projections with sum `1` in every
row and column). Let `a` be prime to the order of the entries, and `b` an integer. If there are vectors
`p_z` matched at the left colours `z`, `q_ŷ` matched at the right colours `ŷ`, with `⟨q_ŷ, p_z⟩ ≠ 0` and
(14.calib), then `X` runs from `a` to `b`. -/
theorem runsFrom_of_realisable (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb)
    {period phasePeriod : ℕ} (periodPositive : 0 < period) (phasePositive : 0 < phasePeriod)
    (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (hadamard : (blockMatrix D).IsHadamard)
    {X : Type} [Fintype X] [DecidableEq X] (W : FramedWire D X) {fL fR : Matrix (X × Fin q) (Fin q × X) ℂ}
    (hL : RealisablePassage (controlWire D lc) W fL) (bL : CheckerboardBlockProjections fL)
    (hR : RealisablePassage (controlWire D rc) W fR) (bR : CheckerboardBlockProjections fR)
    {a b : ℤ} (ha : a.natAbs.Coprime phasePeriod) {p qv : Fin q → X → ℂ}
    (mp : ∀ z, Matched (passageBlock fL) (p z) z) (mq : ∀ yh, Matched (passageBlock fR) (qv yh) yh)
    (live : ∀ z yh, star (qv yh) ⬝ᵥ p z ≠ 0)
    (calib : Calibrated (blockMatrix D) a b (passageBlock fL) (passageBlock fR) p qv)
    (finite : FiniteAt D (fiveRailWord site[true] site[false] W.matricesWord)) :
    RunsFrom (blockMatrix D) (passageBlock fL) (passageBlock fR) a b := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · intro z yh y x; ext i; exact isEmptyElim i
  refine runsFrom_of_matched ?_ (fun i j => bR.hermitian i j) mp mq live calib
  apply fiveWireHost_of_probeHalfBraid
  obtain ⟨u, hu⟩ := exists_sourceUnit D periodPositive dvd torsion ha
  let src := placedNativeSourceUnit lc positive phasePositive leftDivides rightDivides torsion phaseTorsion
    hadamard u
  have hm : src.matrix = pw (blockMatrix D) a := hu
  rw [crossing_eq, ← hm]
  have hadS : src.matrix.IsHadamard := src.hadamard
  obtain ⟨ci, cc⟩ := checkerboardSourceCrossing_unitary hadS
  have blocksC := checkerboardSourceCrossing_blocks hadS
  have blocksC' := checkerboardSourceCrossing_blocks hadS.transpose
  have copyCA := (matrixPassNatural_copyProduct_iff _).mpr blocksC.rowProduct
  have copyCB : MatrixPassNatural (successiveCablePassage (secondProbeExchange (checkerboardSourceCrossing src.matrix))
      (secondProbeExchange (checkerboardSourceCrossing src.matrix))) (secondProbeExchange (checkerboardSourceCrossing src.matrix))
      (coordinateCopy (C := Fin q))ᴴ := by
    rw [secondProbeExchange_checkerboardSourceCrossing]
    exact (matrixPassNatural_copyProduct_iff _).mpr blocksC'.rowProduct
  have bU := induced_blocks bR
  have bV := induced_blocks bL
  have nativeC : checkerboardSourceCrossing src.matrix ∈ D.neutralCodeMapBank (Fin.append site[true] site[false])
      (Fin.append site[false] site[true]) (orderedProductChart (controlWire D rc).chart (controlWire D lc).chart)
      (orderedProductChart (controlWire D lc).chart (controlWire D rc).chart) :=
    ⟨src.placed, emb (src.scale : D.presentation.field.K), (map_ne_zero emb).mpr src.scale.ne_zero, src.read⟩
  exact D.probeHalfBraid_of_nativeCopyPassages (controlWire D rc).iso (controlWire D lc).iso W.matrices.iso
    (checkerboardSourceCrossing src.matrix) (inducedPass (passageBlock fR)) (inducedPass (passageBlock fL))
    ci cc (blocks_unitary bU).1 (blocks_unitary bV).1 copyCA copyCB
    ((matrixPassNatural_copyProduct_iff _).mpr bU.rowProduct)
    ((matrixPassNatural_copyProduct_iff _).mpr bV.rowProduct)
    (checkerboardSourceCrossing_exchangeUnits hadS) (vec (1 : Matrix X X ℂ))
    (by
      obtain ⟨ξ⟩ := hX
      intro h
      have := congrFun h (ξ, ξ)
      simp [vec] at this)
    (induced_one bR) (induced_one bL) nativeC
    (realisablePassage_induced (controlWire_dualWord D rc) (controlWire_dualChart D rc) hR)
    (realisablePassage_induced (controlWire_dualWord D lc) (controlWire_dualChart D lc) hL)
    (controlWire_copy D rc) (controlWire_copy D lc) (controlWire D rc).unit (controlWire D lc).unit
    W.matrices.unit lc.mirror lc.edge lc.left lc.right finite

end Datum

end SymPlGH.Paper.StepsFiveWire
