module

public import SymPlGH.Problem.Paid.PaidQuotientPumpSelection
public import SymPlGH.Problem.RestrictedStationaryHadamard
public import SymPlGH.Problem.Paid.PaidPlacedUnitLevel

@[expose] public section

attribute [local simp] Function.swap

/-!
# The paid P carrier of a Q-rim return edge

Normalize the actual issued row-code mask by its physical fibre
size. The two compositions with the original return are literal
field identities. The normalized projector is appended to the
same typed bank, keeping its unary and binary choices.
-/

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.HomogeneousSourceOrientation PlanarHom.FiniteLanguageAliases PlanarHom.ProductCompatibility
open SymPlGH.Reduction.Exact Matrix
open scoped BigOperators Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

set_option backward.isDefEq.respectTransparency false in
/-- The normalized original P mask is paid by the one entered
mixed bank. Its two exact field products carry the actual old
stationary edge for the Q-rim crossing. -/
theorem exists_paidQrimRowCarrier
    (L : D.PaidQuotientPump tag) (a : Fin q)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (nonhard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (diagonal : ∀ i, 0 < L.real_table i i) (twins : Setoid (Fin q))
    (twinRead : ∀ i j, L.real_table i = L.real_table j ↔ twins.r i j)
    {bt ut : ℕ} (M : Fin bt → Matrix (Fin (l+r)) (Fin (l+r)) F.K) (U : Fin ut → Fin (l+r) → F.K)
    (B : Fin bt → Fin 2 → Fin 2 → Prop) (T : Fin ut → Fin 2 → Prop)
    (paid : DomainProductQuery F.planarHomBasis M U (fun _ => 1) (crossDomains l r) B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (value D.originalPresentation.symmetricBlockPresentation))
    (mask old : Fin bt) (maskPlaced : B mask tag tag)
    (maskRead : ∀ i j : crossDomains l r tag, M mask i.val j.val =
      if twins.r (D.quotientClass i.val) (D.quotientClass j.val) then 1 else 0)
    (old_read : M old = L.ambientTable) :
    ∃ width : ℕ, 0 < width ∧
      (∀ i : crossDomains l r tag, Nat.card {j : crossDomains l r tag //
        twins.r (D.quotientClass i.val) (D.quotientClass j.val)} = width) ∧
      let P : Matrix (Fin (l+r)) (Fin (l+r)) F.K := fun i j => M mask i j / (width : F.K)
      let placed (s t : Fin 2) := s = tag ∧ t = tag
      let Dom := crossDomains l r tag
      let carrier : Matrix Dom Dom F.K := fun i j => P i.val j.val
      let returned : Matrix Dom Dom F.K := fun i j => M old i.val j.val
      carrier * returned = returned ∧ returned * carrier = returned ∧
      Nonempty (DomainProductQuery F.planarHomBasis (appendOne M P) U (fun _ => 1) (crossDomains l r)
        (appendOne B placed) T SymPlGH.GHStatement.publicInputBits.toFinEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding
            (value D.originalPresentation.symmetricBlockPresentation)) := by
  let : CharZero F.K := F.charZero
  let Dom := crossDomains l r tag
  let original (i : Dom) := D.quotientClass i.val
  obtain ⟨ordinary,ordinaryPos,fibres⟩ := D.exists_uniform_quotientClass_fibres reduced zeroFree a.isLt.pos nonhard tag
  have uniform := L.uniformWidths_of_nonhard reduced zeroFree nonhard ordinary ordinaryPos fibres diagonal a
  let width := L.twinWidth a * ordinary
  have twinPos : 0 < L.twinWidth a := by
    let : Nonempty {i // L.real_table a = L.real_table i} := ⟨⟨a,rfl⟩⟩
    exact Nat.card_pos
  have positive : 0 < width := Nat.mul_pos twinPos ordinaryPos
  have widthNZ : (width : F.K) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have count (x : Dom) : Nat.card {j : Dom // twins.r (original x) (original j)} = width := by
    let classOf := Quotient.mk twins
    let indices : {j : Dom // twins.r (original x) (original j)} ≃ {j : Dom // classOf (original j) =
        classOf (original x)} :=
      Equiv.subtypeEquiv (Equiv.refl Dom) (fun j =>
        ⟨fun h => Quotient.sound (twins.symm h),fun h => twins.symm (Quotient.exact h)⟩)
    let oldRows : {k : Fin q // classOf k = classOf (original x)} ≃ {k : Fin q // L.real_table (original x) =
        L.real_table k} :=
      Equiv.subtypeEquiv (Equiv.refl _) (fun k =>
        ⟨fun h => (twinRead _ _).mpr (twins.symm (Quotient.exact h)),
          fun h => Quotient.sound (twins.symm ((twinRead _ _).mp h))⟩)
    rw [Nat.card_congr indices,natCard_composite_fibre original classOf (classOf (original x)) ordinary fibres,
      Nat.card_congr oldRows,uniform.2.2 (original x)]
    rfl
  let P : Matrix (Fin (l+r)) (Fin (l+r)) F.K := fun i j => M mask i j / (width : F.K)
  let placed (s t : Fin 2) := s = tag ∧ t = tag
  let carrier : Matrix Dom Dom F.K := fun i j => P i.val j.val
  let returned : Matrix Dom Dom F.K := fun i j => M old i.val j.val
  have returnedRead (i j : Dom) : returned i j = L.table (original i) (original j) := by
    change M old i.val j.val = _
    rw [old_read,L.pullback]
  have sameRows (i k j : Dom) (related : twins.r (original i) (original k)) : returned i j = returned k j := by
    apply F.complexEmbedding.injective
    rw [returnedRead,returnedRead,L.read,L.read]
    exact congrArg Complex.ofReal (congrFun ((twinRead _ _).mpr related) (original j))
  have left : carrier * returned = returned := by
    ext i j
    change (∑ k : Dom, (M mask i.val k.val / (width : F.K)) * returned k j) = returned i j
    have scan : (∑ k : Dom, M mask i.val k.val * returned k j) = (width : F.K) * returned i j := by
      calc
        _ = ∑ k : Dom, if twins.r (original i) (original k) then returned i j else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [maskRead i k]
          change (if twins.r (original i) (original k) then 1 else 0) * returned k j =
            if twins.r (original i) (original k) then returned i j else 0
          by_cases related : twins.r (original i) (original k)
          · simp only [related,ite_true,one_mul,sameRows i k j related]
          · simp only [related,ite_false,zero_mul]
        _ = _ := by
          rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← Fintype.card_subtype,
            ← Nat.card_eq_fintype_card,count i]
    calc
      _ = (width : F.K)⁻¹ * (∑ k : Dom, M mask i.val k.val * returned k j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by rw [div_eq_mul_inv]; ring)
      _ = _ := by rw [scan,← mul_assoc,inv_mul_cancel₀ widthNZ,one_mul]
  have carrierSym : carrierᵀ = carrier := by
    ext i j
    change M mask j.val i.val / (width : F.K) = M mask i.val j.val / (width : F.K)
    rw [maskRead,maskRead]
    have flip : twins.r (D.quotientClass j.val) (D.quotientClass i.val) ↔
        twins.r (D.quotientClass i.val) (D.quotientClass j.val) := ⟨twins.symm, twins.symm⟩
    simp only [flip]
  have returnedSym : returnedᵀ = returned := by
    ext i j
    change returned j i = returned i j
    apply F.complexEmbedding.injective
    rw [returnedRead,returnedRead,L.read,L.read,L.psd.isHermitian.isSymm.apply]
  have right : returned * carrier = returned := by
    have rev := congrArg Matrix.transpose left
    rw [Matrix.transpose_mul,returnedSym,carrierSym] at rev
    exact rev
  let append := domainBinaryAppendProductStructuredFiniteQuery F.planarHomBasis M U (fun _ => 1)
    (crossDomains l r) B T placed P mask (by rintro s t ⟨rfl,rfl⟩; exact maskPlaced)
    (by intro i j h; simp [P,h])
    (hasProductMaps_const_div (fun p : Fin (l+r) × Fin (l+r) => M mask p.1 p.2) (width : F.K))
  exact ⟨width,positive,count,left,right,⟨paid.comp append⟩⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump
