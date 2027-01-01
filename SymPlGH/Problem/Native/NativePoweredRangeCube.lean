module

public import SymPlGH.Core.PoweredSourceRestrictedBlocks
public import SymPlGH.Problem.CurrentDoubledHostCube
public import SymPlGH.Problem.Native.NativePoweredRangePair
public import SymPlGH.Problem.Native.NativePoweredSourceCrossing
public import SymPlGH.Problem.NativeRight.NativeRightPowerLeftPassage
public import SymPlGH.Problem.NativeRight.NativeRightPowerRightPassage

/-!
# The prescribed source cube on the original marked power range

The two placed crossings use the same right range chart and
its exact fielded projector. The doubled host gives the cube
at the first source. The ratio calibration changes precisely
its output source on the undoubled carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {q period copies : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (chart : FieldReaderClassChart conj (rightPowerConjugateRows (P := D.presentation) conj copies) q)
  [Fintype (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) conj copies))]

local notation "palette" => D.residuePalette
local notation "read" => D.presentation.field.complexEmbedding
local notation "site[" s "]" => (fun _ : Fin 1 => s)
local notation "cur[" z "]" => (fun _ : Fin 1 => z)
local notation "leftSite" => site[false]
local notation "rightSite" => site[true]
local notation "H" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "zeroCur" => (0 : Fin 1 → D.residuePalette.PortCurrent)
local notation "twoZero" => Fin.append zeroCur zeroCur
local notation "negCur" => (-(copies : D.residuePalette.PortCurrent))
local notation "hostWord" => Fin.append rightSite rightSite
local notation "return_word" => fiveRailWord rightSite leftSite hostWord
local notation "Power[" k "]" => leftPowerSourceMatrix read k
local notation "Id[" X "]" => (1 : Matrix X X ℂ)
local notation "Class" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) conj copies)

/-- The prescribed power-range cube follows from the ratio support
alternatives and whole finite type on the original five-rail cut.
Both crossings are constructed in the original marked field. -/
theorem checkerboardSourceCube_of_markedPowerRange
    (a b : Fin period) (source : a.val ≡ copies + b.val [MOD period]) (positive : 0 < q)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (unit : ∀ i j, star (read (D.presentation.block i j)) * read (D.presentation.block i j) = 1)
    (aHadamard : (Power[a.val]).IsHadamard) (bHadamard : (Power[b.val]).IsHadamard)
    (ratio :
      let J := fieldClassInclusion chart read
      let I := ((Real.sqrt ((q : ℝ) * (chart.width : ℝ)) : ℂ)⁻¹) • (Power[copies] * J)
      PoweredRangeRatioSupports (Power[a.val]) (Power[b.val]) J I)
    (wireL : MarkedRectangularOperator palette leftSite leftSite zeroCur zeroCur)
    (wireR : MarkedRectangularOperator palette rightSite rightSite zeroCur zeroCur)
    (l r : D.presentation.field.K) (lLive : l ≠ 0) (rLive : r ≠ 0)
    (readL : wireL.table.map read = read l • (H * Hᴴ))
    (readR : wireR.table.map read = read r • (K * Kᴴ))
    (copyL : coordinateCopy (C := Fin q) ∈ D.currentCodeMapBank leftSite (Fin.append leftSite leftSite)
      zeroCur twoZero H (orderedProductChart H H))
    (copyR : coordinateCopy (C := Fin q) ∈ D.currentCodeMapBank rightSite (Fin.append rightSite rightSite)
      zeroCur twoZero K (orderedProductChart K K))
    (mirror : MarkedMirrorPlacement palette)
    (edge : ∀ i j, D.presentation.block i j ^ (mirror.period-1) = conj (D.presentation.block i j))
    (left : ∀ m i, D.presentation.leftFields.get (mirror.leftLabel m) i = conj (D.presentation.leftFields.get m i))
    (right : ∀ m j, D.presentation.rightFields.get (mirror.rightLabel m) j = conj (D.presentation.rightFields.get m j))
    (compatible : ∀ z, read (conj z) = star (read z))
    (finite : (ResidueBoundaryGadget.rays palette (operatorContour return_word return_word)).Finite) :
    let L := rightPowerLeftMatrix read conj chart a b
    let Q := rightPowerRightMatrix read conj chart a b
    successiveCablePassage L Q * (checkerboardSourceCrossing (Power[a.val]) ⊗ₖ Id[Class]) =
      (Id[Class] ⊗ₖ checkerboardSourceCrossing (Power[b.val])) * successiveCablePassage Q L := by
  intro L Q
  let J := fieldClassInclusion chart read
  let U := K * J
  let s := (Real.sqrt ((q : ℝ) * (chart.width : ℝ)) : ℂ)
  let I := s⁻¹ • (Power[copies] * J)
  let mass := (q : D.presentation.field.K) * (chart.width : D.presentation.field.K)
  let den := (q : D.presentation.field.K)^2 * (chart.width : D.presentation.field.K)
  let _ : Nonempty (Fin q) := ⟨⟨0,positive⟩⟩
  let _ : Nonempty Class := ⟨fieldReaderClass (rightPowerConjugateRows (P := D.presentation) conj copies)
      (⟨0, positive⟩ : Fin q)⟩
  have gradeR : negCur.2 = (b.val : ZMod D.residuePalette.rightOrder) - (a.val : ZMod D.residuePalette.rightOrder) := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (source.of_dvd rightDivides)
    change (a.val : ZMod D.residuePalette.rightOrder) = (copies+b.val : ℕ) at h
    change -(copies : ZMod D.residuePalette.rightOrder) = _
    rw [h,Nat.cast_add]
    abel
  have gradeL : negCur.1 = (b.val : ZMod D.residuePalette.leftOrder) - (a.val : ZMod D.residuePalette.leftOrder) := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (source.of_dvd leftDivides)
    change (a.val : ZMod D.residuePalette.leftOrder) = (copies+b.val : ℕ) at h
    change -(copies : ZMod D.residuePalette.leftOrder) = _
    rw [h,Nat.cast_add]
    abel
  have qLive : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have widthLive : (chart.width : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr chart.width_pos.ne'
  have fieldQ : (q : D.presentation.field.K) ≠ 0 := by
    apply (map_ne_zero read).mp
    rwa [map_natCast]
  have fieldWidth : (chart.width : D.presentation.field.K) ≠ 0 := by
    apply (map_ne_zero read).mp
    rwa [map_natCast]
  have mass_live : mass ≠ 0 := mul_ne_zero fieldQ fieldWidth
  have denLive : den ≠ 0 := mul_ne_zero (pow_ne_zero _ fieldQ) fieldWidth
  have rangeRead : PoweredRangePassageReads (Power[a.val]) (Power[b.val]) (Power[copies]) J chart.width L Q := by
    refine ⟨?_,?_⟩
    · intro k z
      simpa only [Fintype.card_fin] using rightPowerLeftMatrix_block read conj chart a b k z
    · intro l w
      simpa only [Fintype.card_fin] using rightPowerRightMatrix_block read conj chart a b l w
  obtain ⟨jIso,iIso,rightSupport,leftSupport,rightGram,leftGram⟩ :=
    rightPowerSourceMatrix_rangePair read conj chart compatible positive
  have scale : s*s = (q : ℂ) * (chart.width : ℂ) := by
    change (Real.sqrt _ : ℂ) * (Real.sqrt _ : ℂ) = _
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_natCast]
  have blocks := powered_range_block_projections aHadamard bHadamard J I chart.width s (Complex.conj_ofReal _)
    (by simpa only [Fintype.card_fin] using scale) rfl jIso iIso ratio rangeRead
  have leftPaid : (mass*l) * (q : D.presentation.field.K) * (l*mass) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero mass_live lLive) fieldQ) (mul_ne_zero lLive mass_live)
  have rightPaid : (mass*r) * (r*mass) * den ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero mass_live rLive) (mul_ne_zero rLive mass_live)) denLive
  have nativeL : L ∈ D.currentCodeMapBank (Fin.append leftSite rightSite) (Fin.append rightSite leftSite)
      (Fin.append zeroCur cur[negCur]) (Fin.append cur[negCur] zeroCur) (orderedProductChart H U)
          (orderedProductChart U H) :=
    ⟨placedRightPowerLeftPassage wireL a b leftDivides rightDivides gradeR mirror,
      (mass*l) * (q : D.presentation.field.K) * (l*mass),leftPaid,
      placedRightPowerLeftPassage_table read conj chart wireL a b positive leftDivides rightDivides gradeR mirror
        compatible edge left right torsion unit l readL⟩
  have nativeR : Q ∈ D.currentCodeMapBank hostWord hostWord
      (Fin.append zeroCur cur[negCur]) (Fin.append cur[negCur] zeroCur) (orderedProductChart K U)
          (orderedProductChart U K) :=
    ⟨placedRightPowerRightPassage wireR a b leftDivides rightDivides gradeL mirror,
      (mass*r) * (r*mass) * den,rightPaid,
      placedRightPowerRightPassage_table read conj chart wireR a b positive leftDivides rightDivides gradeL mirror
        compatible edge left right torsion unit r readR⟩
  have e (i j) := (congrArg read (edge i j)).trans (compatible _)
  have eL (m i) := (congrArg read (left m i)).trans (compatible _)
  have eR (m j) := (congrArg read (right m j)).trans (compatible _)
  have exchange : checkerboardSourceCrossing (Power[a.val]) ∈ D.currentCodeMapBank
      (Fin.append rightSite leftSite) (Fin.append leftSite rightSite) twoZero twoZero
      (orderedProductChart K H) (orderedProductChart H K) :=
    ⟨placedPoweredSourceCrossing a leftDivides rightDivides mirror,(q : D.presentation.field.K),fieldQ,
      table_map_placedPoweredSourceCrossing read a positive leftDivides rightDivides mirror e eL eR torsion unit⟩
  have idL : Id[Fin q] ∈ D.currentCodeMapBank leftSite leftSite zeroCur zeroCur H H :=
    ⟨wireL,l,lLive,by simpa only [Matrix.mul_one] using readL⟩
  have idR : Id[Fin q] ∈ D.currentCodeMapBank rightSite rightSite zeroCur zeroCur K K :=
    ⟨wireR,r,rLive,by simpa only [Matrix.mul_one] using readR⟩
  have idHost : Id[Class] ∈ D.currentCodeMapBank rightSite rightSite cur[negCur] cur[negCur] U U :=
    ⟨rightPowerGram palette copies mirror,mass,mass_live,by
      simpa only [Matrix.mul_one] using rightPowerGram_fullTable read conj compatible mirror edge left right copies
          chart⟩
  have kIso := physicalPinChart_isometry (controlEmbedding q q)
  have hIso := physicalPinChart_isometry (leftColourEmbedding q q)
  have uIso : Uᴴ * U = 1 := by
    change (K*J)ᴴ * (K*J) = _
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Jᴴ, ← Matrix.mul_assoc Kᴴ, kIso, Matrix.one_mul, jIso]
  have real {X Y : Type} [DecidableEq Y] (f : X ↪ Y) : (physicalPinChart f).map star = physicalPinChart f := by
    ext i j
    change star (if i = f j then (1 : ℂ) else 0) = (if i = f j then 1 else 0)
    by_cases equal : i = f j <;> simp [equal]
  have host := D.checkerboardMatrixHostCube_of_markedOneSitePassages kIso hIso uIso (real _) (real _) aHadamard
    blocks.1 blocks.2 exchange nativeR nativeL copyR copyL idR idL idHost mirror e eL eR conj compatible finite
  have quotient (i j : Fin q) : Power[a.val] i j = Power[copies] i j * Power[b.val] i j := by
    change read (D.presentation.block i j ^ a.val) = _
    change _ = read (D.presentation.block i j ^ copies) * read (D.presentation.block i j ^ b.val)
    rw [← map_mul,← pow_add,pow_eq_pow_of_modEq source (torsion i j)]
  have powerUnit (i j : Fin q) : star (Power[copies] i j) * Power[copies] i j = 1 := by
    change star (read (D.presentation.block i j ^ copies)) * read (D.presentation.block i j ^ copies) = _
    rw [map_pow,star_pow,← mul_pow,unit,one_pow]
  let classicalEq : DecidableEq (Fin q) := fun i j => Classical.propDecidable (i = j)
  have decideEq : instDecidableEqFin q = classicalEq := Subsingleton.elim _ _
  have sourceHadamard (M : Matrix (Fin q) (Fin q) ℂ)
      (h : @Matrix.IsHadamard (Fin q) ℂ _ (instDecidableEqFin q) _ _ M) :
      @Matrix.IsHadamard (Fin q) ℂ _ classicalEq _ _ M :=
    Eq.mp (congrArg (fun eq => @Matrix.IsHadamard (Fin q) ℂ _ eq _ _ M) decideEq) h
  have sourceBlocks (M : Matrix (Class × Fin q) (Fin q × Class) ℂ)
      (h : @CheckerboardBlockProjections (Fin q) Class _ (instDecidableEqFin q) _ _ M) :
      @CheckerboardBlockProjections (Fin q) Class _ classicalEq _ _ M :=
    Eq.mp (congrArg (fun eq => @CheckerboardBlockProjections (Fin q) Class _ eq _ _ M) decideEq) h
  have sameCrossing (M : Matrix (Fin q) (Fin q) ℂ) :
      @checkerboardSourceCrossing (Fin q) _ (instDecidableEqFin q) ℂ _ _ M =
      @checkerboardSourceCrossing (Fin q) _ classicalEq ℂ _ _ M :=
    congrArg (fun eq => @checkerboardSourceCrossing (Fin q) _ eq ℂ _ _ M) decideEq
  rw [sameCrossing (Power[a.val])] at host
  have cube := checkerboardSourceCube_of_poweredRanges (Power[a.val]) (Power[b.val]) (Power[copies]) J I chart.width L Q
    (by simpa only [Fintype.card_fin] using qLive) widthLive
    (sourceHadamard _ aHadamard) (sourceHadamard _ bHadamard) quotient powerUnit jIso
    rightSupport leftSupport (by simpa only [Fintype.card_fin] using rightGram)
    (by simpa only [Fintype.card_fin] using leftGram) ratio rangeRead
    (sourceBlocks L blocks.1) (sourceBlocks Q blocks.2) host
  rw [← sameCrossing (Power[a.val]), ← sameCrossing (Power[b.val])] at cube
  exact cube

end SymPlGH.TwoSorted.FramedProductData
