module

public import SymPlGH.Problem.Placed.PlacedQrimFourCycle
public import SymPlGH.Problem.Paid.PaidQrimRowCarrier

/-!
# The placed crossing on the issued bilateral payment bank

The column code is read at the issued opposite label, and the row
return and row code retain their original paid labels. A common
field period pays both the square and the later component bridge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity (numberFieldEncoding)
open PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation SymPlGH.Reduction.Exact
open SymPlGH.Core
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- Use the already issued row and opposite-column labels, with the two
physical widths obtained from the original zero-free nonhard presentation.
The normalized row carrier joins the same bank used by the placed crossing.
The quotient crossing is the corresponding clause of the ratio-first atlas. -/
theorem exists_placedQrimCrossing_atBank
    (L : D.PaidQuotientPump tag) (Y : D.PaidQuotientPump (1-tag))
    (keep : Fin L.payment.count ↪ Fin Y.payment.count)
    (retained : ∀ i, Y.payment.tables (keep i) = L.payment.tables i ∧
      Y.payment.policy (keep i) = L.payment.policy i)
    (a : Fin q) (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (nonhard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (diagonal : ∀ i, 0 < L.real_table i i) (twins : Setoid (Fin q))
    (twinRead : ∀ i j, L.real_table i = L.real_table j ↔ twins.r i j)
    (κ : F.Kˣ) (period : ℕ) (positive : 0 < period)
    (torsion : ∀ i j, (D.core i j / (κ : F.K)) ^ period = 1)
    (H : Matrix (Fin q) (Fin q) ℂ) (unitary : H.IsHadamard)
    (normal : ∀ i j, H i j = F.complexEmbedding (D.orientedCore tag i j / (κ : F.K)))
    (crossing : ∀ a i b j, classFourCycle H twins (hadamardColumnDual H unitary twins) a i b j =
      if twins.r a b ∧ (hadamardColumnDual H unitary twins).r i j then (q : ℂ)^2 else 0)
    (row column : Fin Y.payment.count)
    (rowAt : Y.payment.policy row tag tag) (columnAt : Y.payment.policy column (1-tag) (1-tag))
    (rowRead : ∀ i j : Dom tag, Y.payment.tables row i.val j.val =
      if twins.r (D.quotientClass i.val) (D.quotientClass j.val) then 1 else 0)
    (columnRead : ∀ i j : Dom (1-tag), Y.payment.tables column i.val j.val =
      if (hadamardColumnDual H unitary twins).r (D.quotientClass i.val) (D.quotientClass j.val) then 1 else 0) :
    ∃ (left_width right_width carrierWidth : ℕ), 0 < left_width ∧ 0 < right_width ∧ 0 < carrierWidth ∧
      let h := D.period * period
      let paid := Y.payment
      let carrier : Matrix (Fin (l+r)) (Fin (l+r)) F.K := fun i j => paid.tables row i j / (carrierWidth : F.K)
      let policy (s t : Fin 2) := s = tag ∧ t = tag
      let R : Matrix (Dom tag) (Dom tag) F.K := fun i j => paid.tables (keep L.payment.selected) i.val j.val
      let P : Matrix (Dom tag) (Dom tag) F.K := fun i j => carrier i.val j.val
      let price := (κ : F.K) ^ (2*h) * ((left_width : F.K) * (right_width : F.K)) ^ 2 * (q : F.K) ^ 2
      price ≠ 0 ∧ P * R = R ∧ R * P = R ∧
      Nonempty (DomainProductQuery F.planarHomBasis (appendOne paid.tables carrier)
        (fun i : Fin 0 => i.elim0) (fun _ => 1) (crossDomains l r) (appendOne paid.policy policy) emptyPolicies
        SymPlGH.GHStatement.publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
        (value D.originalPresentation.symmetricBlockPresentation)) ∧
      Nonempty (OrderedBoundaryDrawing (qrimCrossingGraph h)) ∧
      (∀ e, paid.policy (qrimCrossingLabels paid.original row column h e)
        (qrimCrossingSort tag ((qrimCrossingGraph h).src e))
        (qrimCrossingSort tag ((qrimCrossingGraph h).dst e))) ∧
      (∀ x : Dom tag, ∀ y : Dom (1-tag), paid.tables paid.original x.val y.val ^ h = (κ : F.K) ^ h) ∧
      (∀ a : Dom tag, ∀ i : Dom (1-tag), ∀ b : Dom tag, ∀ j : Dom (1-tag),
        typedBoundaryGraphValue (qrimCrossingGraph h) (paid.tables ∘ qrimCrossingLabels paid.original row column h)
          nativeColourTag (qrimCrossingSort tag) ![i.val,a.val,j.val,b.val] =
          price * paid.tables row a.val b.val * paid.tables column i.val j.val) := by
  let _ : CharZero F.K := F.charZero
  obtain ⟨n,nPos,nRead⟩ := D.exists_uniform_quotientClass_fibres reduced zeroFree a.isLt.pos nonhard tag
  obtain ⟨m,mPos,mRead⟩ := D.exists_uniform_quotientClass_fibres reduced zeroFree a.isLt.pos nonhard (1-tag)
  let bank := Y.payment
  have old : bank.tables (keep L.payment.selected) = L.ambientTable :=
    (retained L.payment.selected).1.trans L.payment.selectedTable
  obtain ⟨w, wPos, _, left, right, carrierPaid⟩ := L.exists_paidQrimRowCarrier a reduced zeroFree nonhard diagonal twins
      twinRead
    bank.tables (fun i : Fin 0 => i.elim0) bank.policy emptyPolicies bank.access row (keep L.payment.selected) rowAt
        rowRead old
  let h := D.period * period
  have hPos : 0 < h := Nat.mul_pos D.period_pos positive
  have divides : D.period ∣ h := ⟨period,rfl⟩
  have roots (i j : Fin q) : (D.orientedCore tag i j / (κ : F.K)) ^ h = 1 := by
    have small : (D.orientedCore tag i j / (κ : F.K)) ^ period = 1 := by
      fin_cases tag
      · exact torsion i j
      · exact torsion j i
    rw [show h = period * D.period from Nat.mul_comm _ _, pow_mul, small,one_pow]
  have native (x y : Fin (l+r)) : bank.tables bank.original x y = D.nativeTable x y :=
    congrFun (congrFun bank.originalTable x) y
  have crossAt : bank.policy bank.original tag (1-tag) := by
    rw [bank.originalPolicy]
    exact otherShore_ne tag
  refine ⟨n,m,w,nPos,mPos,wPos,?_,left,right,carrierPaid,exists_qrimCrossingDrawing h,
    qrimCrossingLabels_placed bank.policy bank.original row column tag h crossAt rowAt columnAt,?_,?_⟩
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ κ.ne_zero)
      (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.mpr nPos.ne') (Nat.cast_ne_zero.mpr mPos.ne'))))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr a.isLt.pos.ne'))
  · intro x y
    rw [native]
    exact D.nativeTable_fullBundle tag κ h divides roots x y
  · intro x i y j
    exact (D.physicalQrimFourCycle_readPlaced bank.tables bank.original row column native tag h x i y j).trans
      (D.physicalQrimFourCycle_eq tag κ h hPos divides roots H normal twins (hadamardColumnDual H unitary twins)
        (bank.tables row) (bank.tables column) rowRead columnRead n m nRead mRead crossing x i y j)

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump
