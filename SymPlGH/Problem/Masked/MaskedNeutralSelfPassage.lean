module

public import SymPlGH.Core.JointTransparentCablePoint
public import SymPlGH.Problem.Masked.MaskedNeutralOriginalPlacement
public import SymPlGH.Problem.Marked.MarkedFiniteProjectionTransport
public import SymPlGH.Problem.Marked.MarkedCodeProjectionFan
public import SymPlGH.Problem.Masked.MaskedNeutralCode
public import SymPlGH.Problem.Masked.MaskedNeutralCopy

/-!
# The placed neutral passage preserves the class projection

The same actual projector supplies the range on the host strand and
the identity on the code strand. Its transport has a placed partial
trace, so finite ray type applies to the normalized complex matrix.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

private theorem uniformProbe_unitFlip {A X : Type*}
    [Fintype A] [DecidableEq A] [Fintype X]
    (T : Matrix (A × X) (X × A) ℂ)
    (unit : MatrixPassNatural unitCarrierPassage T (Matrix.of fun (_ : X) (_ : Unit) => 1))
    (v : A → ℂ) :
    T *ᵥ (fun i => (1 : ℂ) * v i.2) = fun o => v o.1 * 1 := by
  have block := (matrixPassNatural_unitPoint_iff T _).mp unit
  have sums (x : X) (a b : A) : (∑ i : X, T (a,x) (i,b)) = (1 : Matrix A A ℂ) a b := by
    have entry := congrFun (congrFun (block x) a) b
    simpa only [Matrix.of_apply,one_smul,Matrix.sum_apply,passageBlock] using entry
  funext ⟨a,x⟩
  rw [Matrix.mulVec_apply,dotProduct,Fintype.sum_prod_type]
  simp only [one_mul,mul_one]
  rw [Finset.sum_comm]
  change (∑ b : A, ∑ i : X, T (a,x) (i,b) * v b) = v a
  simp only [← Finset.sum_mul,sums,Matrix.one_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S : Finset (Fin q)}

local notation "read" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b))
abbrev MaskedNeutralSelfPassage.site : Fin 1 → Bool := fun _ => true
open MaskedNeutralSelfPassage
/-- Helper `rightColour` of this file. -/
abbrev maskedNeutralSelfPassageRightColour : Fin q ↪ (Fin q ⊕ Fin q) := ⟨Sum.inr,Sum.inr_injective⟩
/-- The numbering of the pins. -/
abbrev selfPassagePins := singleHostNumbering (maskedNeutralSelfPassageRightColour (q := q))
/-- The pin chart of the pins. -/
abbrev selfPassageRightChart := physicalPinChart (selfPassagePins (q := q))
local notation "K" => selfPassageRightChart (q := q)

private theorem pins_complete (x : Fin 1 → Fin q ⊕ Fin q)
    (side : ∀ j, shoreSide (x j) = site j) : x ∈ Set.range (selfPassagePins (q := q)) := by
  apply singleHostNumbering_complete maskedNeutralSelfPassageRightColour _ x side
  intro i side
  cases i with
  | inl a => cases side
  | inr b => exact ⟨b,rfl⟩

variable (C : MaskedHadamardClassNumbering
  (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b)) S)

abbrev MaskedNeutralSelfPassage.Classes := Fin (Fintype.card (Fin q) / S.card)
local notation "J" => C.classInclusion
local notation "Pe" => (J * Jᴴ)

theorem mean_neutral (M : PlacedClassMean R read S) : M.projector.HasNeutralPorts := by
  intro i
  simpa only [ResiduePalette.CurrentNeutral,ite_true] using M.neutral i

/-- Read the placed class mean as a neutral operator at the original right site. -/
def PlacedClassMean.rectangular (M : PlacedClassMean R read S) :
    UniformNeutralMarkedOperator R true 1 1 :=
  .ofUniformContour M.projector (mean_neutral M)

/-- The physical mean is the orthogonal projection onto the numbered class code,
with its original field scale. -/
theorem PlacedClassMean.rectangular_table (M : PlacedClassMean R read S) :
    M.rectangular.table.map read = read (M.scalar⁻¹) • (K * Pe * Kᴴ) := by
  refine M.rectangular.table_map_numberedSupport selfPassagePins selfPassagePins pins_complete pins_complete
    read Pe (M.scalar⁻¹) ?_
  ext a b
  have ordered : Fin.append (selfPassagePins b ∘ Fin.rev) (selfPassagePins a) =
      fun i => Sum.inr ((![b,a] : Fin 2 → Fin q) i) := by
    funext i
    fin_cases i <;> rfl
  have entry := M.read b a
  have symmetry : balancedClassMean H S b a = balancedClassMean H S a b := by
    simp only [C.projection,eq_comm]
  change read (M.rectangular.table (selfPassagePins a) (selfPassagePins b)) = read (M.scalar⁻¹) * Pe a b
  have table := UniformNeutralMarkedOperator.table_ofUniformContour
    (a := 1) (b := 1) M.projector (mean_neutral M) (selfPassagePins a) (selfPassagePins b)
  calc
    _ = read (M.projector.tensor (Fin.append (selfPassagePins b ∘ Fin.rev) (selfPassagePins a))) := congrArg read table
    _ = _ := by rw [ordered,C.classInclusion_range,← symmetry,← entry,← map_mul,
      inv_mul_cancel_left₀ M.scalarLive]

private theorem projection_fixes_unit : Pe *ᵥ (fun _ => 1) = fun _ => 1 := by
  let s := hadamardClassScale S
  have live : s ≠ 0 := by
    let _ : Nonempty S := ⟨C.anchor⟩
    have square := hadamardClassScale_mul_self (D := S)
    intro zero
    rw [show hadamardClassScale S = 0 from zero,zero_mul] at square
    exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) square.symm
  have uniform : J *ᵥ (fun _ => 1) = s • (fun _ : Fin q => 1) := by
    funext a
    change (∑ x, C.classInclusion a x * (1 : ℂ)) = s * 1
    simp only [C.classInclusion_apply, mul_one]
    rw [Finset.sum_eq_single (C.column a).1]
    · simp [s]
    · intro x _ off
      simp only [show (C.column a).1 ≠ x from Ne.symm off,ite_false]
    · simp
  have fixed : Pe *ᵥ (J *ᵥ (fun _ => 1)) = J *ᵥ (fun _ => 1) := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,C.classInclusion_isometry,Matrix.mul_one]
  rw [uniform,Matrix.mulVec_smul] at fixed
  exact (smul_right_injective (M := Fin q → ℂ) live) fixed

private theorem neutralCarrier_unitFlip (support : BalancedClassSupport H S)
    (v : Classes (q := q) (S := S) → ℂ) :
    C.neutralPassage *ᵥ (fun i => v i.1 * 1) = fun o => 1 * v o.2 := by
  funext ⟨a,j⟩
  have entry := congrFun (uniformProbe_unitFlip (secondProbeExchange C.neutralPassage)
    (C.neutralPassage_hostUnitNatural support) v) (j,a)
  simp only [Matrix.mulVec_apply,dotProduct,Fintype.sum_prod_type,one_mul,mul_one,
    secondProbeExchange] at entry ⊢
  rw [Finset.sum_comm]
  exact entry

/-- The class mean is the original neutral identity of the
selected class space. -/
theorem PlacedClassMean.identity_mem_currentBank (A : PlacedClassMean R read S) :
    let W := K * J
    (1 : Matrix (Classes (q := q) (S := S)) (Classes (q := q) (S := S)) ℂ) ∈
      R.currentCodeMapBank site site 0 0 W W := by
  intro W
  refine ⟨A.rectangular,A.scalar⁻¹,inv_ne_zero A.scalarLive,?_⟩
  rw [Matrix.mul_one,PlacedClassMean.rectangular_table C A,show W = K*J from rfl,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Read the actual neutral rectangle on the two original
orders of the class code and the uncompressed carrier. -/
theorem PlacedNeutralClassRectangle.mem_currentBank
    (G : PlacedNeutralClassRectangle (P := P) (S := S) C R) :
    let W := K * J
    C.neutralPassage ∈ R.currentCodeMapBank (Fin.append site site) (Fin.append site site)
      (Fin.append 0 0) (Fin.append 0 0) (orderedProductChart W K) (orderedProductChart K W) := by
  intro W
  have word : (fun _ : Fin 2 => true) = Fin.append site site := by
    funext i
    fin_cases i <;> rfl
  have currents : (0 : Fin 2 → R.PortCurrent) =
      Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) := by
    funext i
    fin_cases i <;> rfl
  let op := G.operator.castWordsAndCurrents word word currents currents
  refine ⟨op,G.scalar⁻¹,inv_ne_zero G.scalarLive,?_⟩
  rw [show op.table = G.operator.table from table_castWordsAndCurrents G.operator word word currents currents]
  exact G.table_map_supported

/-- The neutral passage preserves any paid host projection
that fixes the original uniform carrier state. -/
theorem PlacedNeutralClassRectangle.commutes_paidRange
    (G : PlacedNeutralClassRectangle (P := P) (S := S) C R) (A : PlacedClassMean R read S)
    (F : MaskedDoubleHadamardForm C) (hadamard : Matrix.IsHadamard H)
    (support : BalancedClassSupport H S) (Q : Matrix (Fin q) (Fin q) ℂ)
    (adj : Q.IsHermitian) (projector : IsIdempotentElem Q)
    (anchor : Q *ᵥ (fun _ => 1) = fun _ => 1)
    (nativeQ : Q ∈ R.currentCodeMapBank site site 0 0 K K)
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, read (P.block x y ^ (M.period-1)) = star (read (P.block x y)))
    (left : ∀ m x, read (P.leftFields.get (M.leftLabel m) x) = star (read (P.leftFields.get m x)))
    (right : ∀ m y, read (P.rightFields.get (M.rightLabel m) y) = star (read (P.rightFields.get m y)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour site site)).Finite) :
    C.neutralPassage * ((1 : Matrix (Classes (q := q) (S := S)) (Classes (q := q) (S := S)) ℂ) ⊗ₖ Q) =
      (Q ⊗ₖ (1 : Matrix (Classes (q := q) (S := S)) (Classes (q := q) (S := S)) ℂ)) * C.neutralPassage := by
  let X := Classes (q := q) (S := S)
  let _ : Nonempty X := ⟨C.referenceClass⟩
  let W : Matrix (Fin 1 → Fin q ⊕ Fin q) X ℂ := K * J
  have kIso := physicalPinChart_isometry (selfPassagePins (q := q))
  have jIso : Wᴴ * W = 1 := by
    rw [show W = K * J from rfl,Matrix.conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc Kᴴ,kIso,Matrix.one_mul,C.classInclusion_isometry]
  have hostLive : (fun _ : Fin q => (1 : ℂ)) ≠ 0 := fun zero =>
    one_ne_zero (congrFun zero C.anchor.val)
  have codeLive : (fun _ : X => (1 : ℂ)) ≠ 0 := fun zero =>
    one_ne_zero (congrFun zero C.referenceClass)
  exact R.commutes_projection_of_finiteMarkedRays 0 kIso jIso Q C.neutralPassage
    (C.neutralPassage_unitary F hadamard support).1 adj projector _ _ hostLive codeLive anchor
    (neutralCarrier_unitFlip C support)
    (uniformProbe_unitFlip C.neutralPassage (C.neutralPassage_codeUnitNatural F hadamard support))
    nativeQ (A.identity_mem_currentBank C) (G.mem_currentBank C) M edge left right finite

/-- Both unit flips and the actual finite-ray marginal identify the
transported projection with the same class projection on the output. -/
theorem PlacedNeutralClassRectangle.commutes_classProjection
    (G : PlacedNeutralClassRectangle (P := P) (S := S) C R) (A : PlacedClassMean R read S)
    (F : MaskedDoubleHadamardForm C) (hadamard : Matrix.IsHadamard H)
    (support : BalancedClassSupport H S)
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, read (P.block x y ^ (M.period-1)) = star (read (P.block x y)))
    (left : ∀ m x, read (P.leftFields.get (M.leftLabel m) x) = star (read (P.leftFields.get m x)))
    (right : ∀ m y, read (P.rightFields.get (M.rightLabel m) y) = star (read (P.rightFields.get m y)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour site site)).Finite) :
    C.neutralPassage * ((1 : Matrix (Classes (q := q) (S := S)) (Classes (q := q) (S := S)) ℂ) ⊗ₖ Pe) =
      (Pe ⊗ₖ (1 : Matrix (Classes (q := q) (S := S)) (Classes (q := q) (S := S)) ℂ)) * C.neutralPassage := by
  have projector : IsIdempotentElem Pe := by
    change (J*Jᴴ)*(J*Jᴴ) = J*Jᴴ
    calc
      _ = J * ((Jᴴ*J) * Jᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [C.classInclusion_isometry,Matrix.one_mul]
  have adj : Matrix.IsHermitian Pe := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have nativeQ : Pe ∈ R.currentCodeMapBank site site 0 0 K K :=
    ⟨A.rectangular,A.scalar⁻¹,inv_ne_zero A.scalarLive,PlacedClassMean.rectangular_table C A⟩
  exact G.commutes_paidRange C A F hadamard support Pe adj projector (projection_fixes_unit C)
    nativeQ M edge left right finite

/-- The self-passage in the occupied class chart. -/
abbrev MaskedHadamardClassNumbering.classSelfPassage :=
  restrictBetweenCurrentCharts J J C.neutralPassage

/-- Projection preservation identifies the two ordered class cuts and
gives both the unitary self-passage and the restriction of its mate. -/
theorem MaskedHadamardClassNumbering.classSelfPassage_of_commutation
    (F : MaskedDoubleHadamardForm C) (hadamard : Matrix.IsHadamard H)
    (support : BalancedClassSupport H S)
    (slide : C.neutralPassage * ((1 : Matrix (Classes (q := q) (S := S)) (Classes (q := q) (S := S)) ℂ) ⊗ₖ Pe) =
      (Pe ⊗ₖ (1 : Matrix (Classes (q := q) (S := S)) (Classes (q := q) (S := S)) ℂ)) * C.neutralPassage) :
    let Id : Matrix (Classes (q := q) (S := S)) (Classes (q := q) (S := S)) ℂ := 1
    let B := C.classSelfPassage
    C.neutralPassage * (Id ⊗ₖ J) = (J ⊗ₖ Id) * B ∧
      Bᴴ * B = 1 ∧ B * Bᴴ = 1 ∧
      C.neutralPassageᴴ * (J ⊗ₖ Id) = (Id ⊗ₖ J) * Bᴴ := by
  intro Id B
  let L := Id ⊗ₖ J
  let M := J ⊗ₖ Id
  have pL : (Id ⊗ₖ Pe) * L = L := by
    dsimp only [L]
    rw [← Matrix.mul_kronecker_mul,show Id*Id = Id from Matrix.one_mul Id,
      Matrix.mul_assoc,C.classInclusion_isometry,Matrix.mul_one]
  have pM : M * Mᴴ = Pe ⊗ₖ Id := by
    dsimp only [M]
    rw [Matrix.conjTranspose_kronecker,show Idᴴ = Id from Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,show Id*Id = Id from Matrix.one_mul Id]
  have moved : (M * Mᴴ) * (C.neutralPassage * L) = C.neutralPassage * L := by
    rw [pM,← Matrix.mul_assoc,← slide,Matrix.mul_assoc,pL]
  have range (x : Classes (q := q) (S := S) × Classes (q := q) (S := S) → ℂ) :
      ∃ y, C.neutralPassage *ᵥ (L *ᵥ x) = M *ᵥ y := by
    refine ⟨(Mᴴ * (C.neutralPassage * L)) *ᵥ x,?_⟩
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← Matrix.mul_assoc,moved]
  exact restrictBetweenCurrentCharts_unitary J J C.classInclusion_isometry C.classInclusion_isometry
    C.neutralPassage (C.neutralPassage_unitary F hadamard support).1 range

private theorem orderedProductChart_mul {U V X Y : Type*} [Fintype U] [Fintype V]
    (A : Matrix (Fin 1 → Fin q ⊕ Fin q) U ℂ)
    (B : Matrix (Fin 1 → Fin q ⊕ Fin q) V ℂ)
    (E : Matrix U X ℂ) (F : Matrix V Y ℂ) :
    orderedProductChart (A*E) (B*F) = orderedProductChart A B * (E ⊗ₖ F) := by
  unfold orderedProductChart
  rw [Matrix.mul_kronecker_mul,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  rfl

/-- An original placed class projection at both input ports turns the
neutral passage into the self-passage on the two occupied class charts. -/
theorem PlacedNeutralClassRectangle.exists_placed_classSelfPassage
    (G : PlacedNeutralClassRectangle (P := P) (S := S) C R) (A : PlacedClassMean R read S)
    (F : MaskedDoubleHadamardForm C) (hadamard : Matrix.IsHadamard H) (support : BalancedClassSupport H S)
    (slide : C.neutralPassage * ((1 : Matrix (Classes (q := q) (S := S)) (Classes (q := q) (S := S)) ℂ) ⊗ₖ Pe) =
      (Pe ⊗ₖ (1 : Matrix (Classes (q := q) (S := S)) (Classes (q := q) (S := S)) ℂ)) * C.neutralPassage) :
    let V := orderedProductChart (K*J) (K*J)
    ∃ B : UniformNeutralMarkedOperator R true 2 2,
      B.table.map read = read (G.scalar⁻¹ * (A.scalar⁻¹ * A.scalar⁻¹)) •
        (V * C.classSelfPassage * Vᴴ) := by
  intro V
  let X := Classes (q := q) (S := S)
  let Id : Matrix X X ℂ := 1
  let W : Matrix (Fin 1 → Fin q ⊕ Fin q) X ℂ := K * J
  let L := orderedProductChart W K
  let M := orderedProductChart K W
  let Q := A.rectangular
  let Q₂ := UniformNeutralMarkedOperator.parallel Q Q
  have qRead : Q.table.map read = read (A.scalar⁻¹) • (W * Wᴴ) := by
    rw [PlacedClassMean.rectangular_table C A,show W = K*J from rfl,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have tableQ₂ : Q₂.table = (MarkedRectangularOperator.parallel Q Q).table := by
    ext x y
    obtain ⟨⟨a,b⟩,rfl⟩ := (Fin.appendEquiv 1 1).surjective x
    obtain ⟨⟨c,d⟩,rfl⟩ := (Fin.appendEquiv 1 1).surjective y
    change Q₂.table (Fin.append a b) (Fin.append c d) = _
    exact (UniformNeutralMarkedOperator.table_parallel Q Q c d a b).trans
      (MarkedRectangularOperator.table_parallel Q Q c d a b).symm
  have both : Q₂.table.map read = read (A.scalar⁻¹ * A.scalar⁻¹) • (V * Vᴴ) := by
    rw [tableQ₂]
    exact table_map_parallel_projection Q Q read W W A.scalar⁻¹ A.scalar⁻¹ qRead qRead
  have kIso : Kᴴ * K = 1 := physicalPinChart_isometry (selfPassagePins (q := q))
  have jIso : Wᴴ * W = 1 := by
    calc
      _ = Jᴴ * ((Kᴴ * K) * J) := by
        change (K * J)ᴴ * (K * J) = _
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [kIso,Matrix.one_mul,C.classInclusion_isometry]
  have lIso : Lᴴ * L = 1 := orderedProductChart_isometry W K jIso kIso
  have input : V = L * (Id ⊗ₖ J) := by
    simpa only [Id,Matrix.mul_one] using orderedProductChart_mul W K Id J
  have output : V = M * (J ⊗ₖ Id) := by
    simpa only [Id,Matrix.mul_one] using orderedProductChart_mul K W J Id
  have action : G.operator.table.map read * L = read (G.scalar⁻¹) • (M*C.neutralPassage) :=
    G.operator.table_map_onChart_of_supported read L M C.neutralPassage G.scalar⁻¹ lIso G.table_map_supported
  have moved := (C.classSelfPassage_of_commutation F hadamard support slide).1
  have onV : G.operator.table.map read * V = read (G.scalar⁻¹) • (V*C.classSelfPassage) := by
    conv_lhs => rw [input,← Matrix.mul_assoc,action,Matrix.smul_mul,Matrix.mul_assoc,moved,
      ← Matrix.mul_assoc,← output]
  refine ⟨Q₂.series G.operator,?_⟩
  rw [table_map_series,both,Matrix.mul_smul,← Matrix.mul_assoc,onV,Matrix.smul_mul,
    smul_smul,← map_mul,mul_comm]

/-- An actual self-passage through a normalized class code. The
coefficient-field normalization and both Gram laws are retained. -/
structure PlacedClassSelfPassage (R : ResiduePalette P)
    (C : MaskedHadamardClassNumbering (Matrix.of fun a b : Fin q => P.field.complexEmbedding (P.block a b)) S) where
  operator : UniformNeutralMarkedOperator R true 2 2
  scalar : P.field.K
  scalarLive : scalar ≠ 0
  readback :
    let V := orderedProductChart (K * C.classInclusion) (K * C.classInclusion)
    operator.table.map read = read scalar • (V * C.classSelfPassage * Vᴴ)
  isometry : C.classSelfPassageᴴ * C.classSelfPassage = 1
  coisometry : C.classSelfPassage * C.classSelfPassageᴴ = 1

/-- Finite rays on the original two-port word give the actual
unitary self-passage through the class of the placed mask. -/
theorem PlacedNeutralClassRectangle.nonempty_classSelfPassage_of_frt
    (A : PlacedMaskedHadamardForm R read S) (G : PlacedNeutralClassRectangle A.numbering R)
    (hadamard : Matrix.IsHadamard H)
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, read (P.block x y ^ (M.period-1)) = star (read (P.block x y)))
    (left : ∀ m x, read (P.leftFields.get (M.leftLabel m) x) = star (read (P.leftFields.get m x)))
    (right : ∀ m y, read (P.rightFields.get (M.rightLabel m) y) = star (read (P.rightFields.get m y)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour site site)).Finite) :
    Nonempty (PlacedClassSelfPassage R A.numbering) := by
  let mean := A.classMean
  have slide := G.commutes_classProjection A.numbering mean A.form hadamard A.classSupport M edge left right finite
  obtain ⟨op,table⟩ := G.exists_placed_classSelfPassage A.numbering mean A.form hadamard A.classSupport slide
  obtain ⟨_,iso,coiso,_⟩ := A.numbering.classSelfPassage_of_commutation A.form hadamard A.classSupport slide
  exact ⟨⟨op,_,mul_ne_zero (inv_ne_zero G.scalarLive)
    (mul_ne_zero (inv_ne_zero mean.scalarLive) (inv_ne_zero mean.scalarLive)),table,iso,coiso⟩⟩

end SymPlGH.TwoSorted
