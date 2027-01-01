module

public import SymPlGH.Problem.Masked.MaskedDoubleFinePassage
public import SymPlGH.Problem.Masked.MaskedOwnFinePassage
public import SymPlGH.Problem.Marked.MarkedRectangularConjugation
public import SymPlGH.Problem.Native.NativeMatrixProbeHalfBraid

/-!
# Pay the four-cycle on both original fine shores

The two projectors restrict the same marked graph. Conjugating
the matching edge and mark labels reads the cycle in the orientation
of the fine host multiplication.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Classical Matrix Kronecker

namespace ResiduePalette

variable {l r a b : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {X Y : Type} [Fintype X] [Fintype Y]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) X ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) Y ℂ}

local notation "emb" => P.field.complexEmbedding
local notation "χ" => starRingEnd ℂ

/-- Conjugate a paid map and both of its occupied charts, keeping
the literal boundary order and the conjugated field scale. -/
theorem currentCodeMapBank_conjugate (M : MarkedMirrorPlacement R)
    (conj : P.field.K →+* P.field.K) (keep : ∀ a, emb (conj a) = star (emb a))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    {T : Matrix Y X ℂ} (paid : T ∈ R.currentCodeMapBank u v p q J K) :
    T.map χ ∈ R.currentCodeMapBank u v (-p) (-q) (J.map χ) (K.map χ) := by
  obtain ⟨G,s,live,read⟩ := paid
  refine ⟨G.conjugate M,conj s,(map_ne_zero conj).mpr live,?_⟩
  have h : (G.conjugate M).table.map emb = (G.table.map emb).map χ := by
    rw [G.table_conjugate M conj (fun i j => (emb).injective ((edge i j).trans (keep _).symm))
      (fun i j => (emb).injective ((left i j).trans (keep _).symm))
      (fun i j => (emb).injective ((right i j).trans (keep _).symm))]
    ext i j
    exact keep _
  rw [h, read, Matrix.map_smulₛₗ χ χ _ (map_mul χ _), keep, Matrix.map_mul, Matrix.map_mul,
    Matrix.conjTranspose_map χ (fun _ => rfl)]
  rfl

end ResiduePalette

namespace SymmetricCycleRead

local notation "χ" => starRingEnd ℂ

private theorem blocks_conjugate {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {T : Matrix (B × A) (A × B) ℂ} (blocks : CheckerboardBlockProjections T) :
    CheckerboardBlockProjections (T.map χ) := by
  have adjoint {X Y : Type} (P : Matrix X Y ℂ) : (P.map χ)ᴴ = Pᴴ.map χ :=
    (Matrix.conjTranspose_map χ (fun _ => rfl)).symm
  have identity {X : Type} [DecidableEq X] : (1 : Matrix X X ℂ).map χ = 1 :=
    Matrix.map_one χ (map_zero χ) (map_one χ)
  apply checkerboardBlockProjections_of_unitary_blocks
  · rw [adjoint, ← Matrix.map_mul, blocks.unitary.1, identity]
  · rw [adjoint, ← Matrix.map_mul, blocks.unitary.2, identity]
  · intro a b
    change ((passageBlock T a b).map χ)ᴴ = (passageBlock T a b).map χ
    rw [adjoint, (blocks.hermitian a b).eq]
  · intro a b
    change (passageBlock T a b).map χ * (passageBlock T a b).map χ = (passageBlock T a b).map χ
    rw [← Matrix.map_mul, (blocks.idempotent a b).eq]

private theorem map_productChart {X Y : Type} {l r n m : ℕ}
    (J : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ) (K : Matrix (Fin m → Fin l ⊕ Fin r) Y ℂ) :
    (orderedProductChart J K).map χ = orderedProductChart (J.map χ) (K.map χ) := by
  ext a ⟨x,y⟩
  exact star_mul' _ _

/-- The two normalized class indicators and the physical numbering are real. -/
theorem finePhysicalChart_real {q : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)} (C : MaskedHadamardClassNumbering H S)
    (f : Fin q ↪ A) :
    let J := physicalPinChart f * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row id
    J.map χ = J := by
  intro J
  let K := (hadamardClassIncidence : Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix C.row id
  have pin : (physicalPinChart f).map χ = physicalPinChart f := by
    ext a i
    simp [physicalPinChart, apply_ite]
  have real : K.map χ = K := by
    ext i s
    let t := hadamardClassScale (Fin (Fintype.card (Fin q) / S.card))
    change star (if (C.row i).2 = s then t else 0) = if (C.row i).2 = s then t else 0
    split <;> simp only [t, hadamardClassScale_adjoint, star_zero]
  change (physicalPinChart f * K).map χ = _
  rw [Matrix.map_mul, pin, real]

end SymmetricCycleRead

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {S T : Finset (Fin q)}

local notation "emb" => P.field.complexEmbedding
local notation "H" => (Matrix.of fun i j : Fin q => P.field.complexEmbedding (P.block i j))
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "ls" => (fun _ : Fin 1 => false)
local notation "rs" => (fun _ : Fin 1 => true)
local notation "zero" => (0 : Fin 1 → R.PortCurrent)

variable {C : MaskedHadamardClassNumbering (Matrix.of fun i j : Fin q => P.field.complexEmbedding (P.block i j)) S}
  {D : MaskedHadamardClassNumbering (Matrix.of fun i j : Fin q =>
      P.transpose.field.complexEmbedding (P.transpose.block i j)) T}

/-- Insert the original fine projections on the two shores of the
same full cycle. This changes neither of the occupied colour numberings. -/
theorem PlacedFineClassProjection.paid_doubleFineFourCycle
    (QL : PlacedFineClassProjection R C) (QR : PlacedFineClassProjection R.transpose D)
    (F : MaskedDoubleHadamardForm C) (G : MaskedDoubleHadamardForm D)
    (hadamard : Matrix.IsHadamard H) (M : MarkedMirrorPlacement R)
    (power : ∀ a b, P.block a b ^ M.period = 1)
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (wire : (1 : Matrix (Fin q) (Fin q) ℂ) ∈ R.currentCodeMapBank rs rs zero zero K K) :
    let JL := L * C.fineInclusion
    let JR := K * D.fineInclusion
    doubleFineFourCycle C D ∈ R.currentCodeMapBank (Fin.append ls rs) (Fin.append rs ls)
      (Fin.append zero zero) (Fin.append zero zero) (orderedProductChart JL JR) (orderedProductChart JR JL) := by
  intro JL JR
  let W := F.fineFourCycle
  have fineWire : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank ls ls zero zero JL JL :=
    ⟨QL.rectangular,QL.scalar⁻¹,inv_ne_zero QL.scalarLive,by simpa only [Matrix.mul_one] using QL.rectangular_table⟩
  have iso : JLᴴ * JL = 1 := by
    rw [show JL = L * C.fineInclusion from rfl, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Lᴴ L, physicalPinChart_isometry, Matrix.one_mul, C.fineInclusion_isometry]
  have actual := QL.paid_fineFourCycle F hadamard M power edge wire
  have proj := QR.right_mem_currentBank
  have restricted := R.currentCodeMapBank_restrictCarrier iso (physicalPinChart_isometry (controlEmbedding q q))
    D.fineInclusion W fineWire proj actual
  have lRead : doubleFineFourCycle C D = restrictProbePassage D.fineInclusion W :=
    (doubleFineFourCycle_blocks F G hadamard).1
  rw [lRead, restrictProbePassage_eq_compression, Matrix.mul_assoc]
  exact restricted

/-- The fine host twist has the opposite edge powers to the
fine self-passage cycle. Its two COPY laws use the original fine coordinates. -/
theorem PlacedFineClassProjection.exists_paidFineHostTwist
    (QL : PlacedFineClassProjection R C) (QR : PlacedFineClassProjection R.transpose D)
    (F : MaskedDoubleHadamardForm C) (G : MaskedDoubleHadamardForm D)
    (hadamard : Matrix.IsHadamard H) (M : MarkedMirrorPlacement R)
    (power : ∀ a b, P.block a b ^ M.period = 1)
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (conj : P.field.K →+* P.field.K) (keep : ∀ a, emb (conj a) = star (emb a))
    (wire : (1 : Matrix (Fin q) (Fin q) ℂ) ∈ R.currentCodeMapBank rs rs zero zero K K) :
    let JL := L * C.fineInclusion
    let JR := K * D.fineInclusion
    ∃ X : NativeProbeExchange R emb ls rs JL JR,
      X.exchange = (doubleFineFourCycle C D).map (starRingEnd ℂ) ∧
      CheckerboardBlockProjections X.exchange ∧ CheckerboardBlockProjections (secondProbeExchange X.exchange) := by
  intro JL JR
  let τ := (doubleFineFourCycle C D).map (starRingEnd ℂ)
  have lReal : JL.map (starRingEnd ℂ) = JL := SymmetricCycleRead.finePhysicalChart_real C (leftColourEmbedding q q)
  have rReal : JR.map (starRingEnd ℂ) = JR := SymmetricCycleRead.finePhysicalChart_real D (controlEmbedding q q)
  have raw := QL.paid_doubleFineFourCycle QR F G hadamard M power edge wire
  have actual := R.currentCodeMapBank_conjugate M conj keep edge left right raw
  have neutral : Fin.append zero zero = (0 : Fin 2 → R.PortCurrent) := by funext i; fin_cases i <;> rfl
  have paid : τ ∈ R.currentCodeMapBank (Fin.append ls rs) (Fin.append rs ls) 0 0
      (orderedProductChart JL JR) (orderedProductChart JR JL) := by
    change τ ∈ R.currentCodeMapBank (Fin.append ls rs) (Fin.append rs ls)
      (-Fin.append zero zero) (-Fin.append zero zero)
      ((orderedProductChart JL JR).map (starRingEnd ℂ)) ((orderedProductChart JR JL).map (starRingEnd ℂ)) at actual
    simpa only [SymmetricCycleRead.map_productChart, lReal, rReal, neutral, neg_zero] using actual
  obtain ⟨B,s,live,read⟩ := paid
  have laws := (doubleFineFourCycle_blocks F G hadamard).2
  have tLaws : CheckerboardBlockProjections τ := SymmetricCycleRead.blocks_conjugate laws.1
  have tBack : CheckerboardBlockProjections (secondProbeExchange τ) := SymmetricCycleRead.blocks_conjugate laws.2
  have units : ProbeExchangeUnits τ := by
    constructor
    · intro a b c
      simpa only [Matrix.sum_apply, Matrix.one_apply, passageBlock] using congrFun₂ (tLaws.rowSum b) a c
    · intro a b c
      simpa only [Matrix.sum_apply, Matrix.one_apply, passageBlock, secondProbeExchange,
        Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk] using congrFun₂ (tBack.rowSum a) b c
  exact ⟨⟨τ,tLaws.unitary.1,tLaws.unitary.2,(matrixPassNatural_copyProduct_iff _).mpr tLaws.rowProduct,
    (matrixPassNatural_copyProduct_iff _).mpr tBack.rowProduct,units,B,s,live,read⟩,rfl,tLaws,tBack⟩

end SymPlGH.TwoSorted
