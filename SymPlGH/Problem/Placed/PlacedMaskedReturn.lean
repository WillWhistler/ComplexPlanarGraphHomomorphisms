module

public import SymPlGH.Problem.Marked.MarkedAppendPortWord
public import SymPlGH.Problem.Native.NativePortMarkWordRead
public import SymPlGH.Problem.Marked.MarkedSeriesJointCoordinate
public import SymPlGH.Problem.Masked.MaskedAnnulusStationarity
public import SymPlGH.Problem.Marked.MarkedSourceBundle
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# The masked return in the original palette

The source and its opposite signed bundle share a marked column.
Substitution of the paid support at that column exhibits the
unnormalized masked Gram on the original two row ports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.ResidueBoundaryGadget
open SymPlGH.TwoSorted.PlacedUnaryPalette (singletonNeutralRight singletonNeutralRightLabel)
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

abbrev PlacedPlacedMaskedReturn.site (b : Bool) : Fin 1 → Bool := fun _ => b
open PlacedPlacedMaskedReturn
abbrev PlacedPlacedMaskedReturn.pin (x : Fin q ⊕ Fin q) : Fin 1 → Fin q ⊕ Fin q := fun _ => x
abbrev PlacedPlacedMaskedReturn.rowWord := operatorContour (site false) (site false)

private def sourceWithNeutralMark (mask : Fin P.rightFields.length) (neutral : R.right_grade mask = 0) :
    MarkedRectangularOperator R (site false) (site true) (fun _ => -1) (fun _ => 1) where
  gadget := (markedSourceTurnTranspose R).gadget.appendPortWord 1 [mask]
  entry i := by
    have off : Fin.castAdd 1 i.rev ≠ (1 : Fin 2) := by fin_cases i; decide
    rw [appendPortWord_current_of_ne _ _ _ off]
    exact (markedSourceTurnTranspose R).entry i
  exit i := by
    have which : Fin.natAdd 1 i = (1 : Fin 2) := by fin_cases i; rfl
    rw [which,appendPortWord_current]
    have zero : markWordCharge R true [mask] = 0 := by
      have sum : (List.map R.right_grade ([mask] : List (Fin P.rightFields.length))).sum = 0 := by
        simp [neutral]
      change ((0, ((List.map R.right_grade ([mask] : List (Fin P.rightFields.length))).sum :
        ZMod R.rightOrder)) : R.PortCurrent) = 0
      rw [sum,Nat.cast_zero]
      rfl
    change R.CurrentNeutral true
      ((markedSourceTurnTranspose R).gadget.portCurrent 1 - markWordCharge R true [mask] - 1)
    rw [zero,sub_zero,← which]
    exact (markedSourceTurnTranspose R).exit i

private theorem sourceWithNeutralMark_table (mask : Fin P.rightFields.length)
    (neutral : R.right_grade mask = 0) (a j : Fin q) :
    (sourceWithNeutralMark (R := R) mask neutral).table (pin (.inr j)) (pin (.inl a)) =
      P.block a j * P.rightFields.get mask j := by
  have read := (markedSourceTurnTranspose R).gadget.appendPortWord_tensor 1 [mask]
    (operatorContour (pin (.inl a)) (pin (.inr j))) (by rfl)
  change (sourceWithNeutralMark (R := R) mask neutral).table (pin (.inr j)) (pin (.inl a)) =
    (markedSourceTurnTranspose R).table (pin (.inr j)) (pin (.inl a)) *
      shoreWordValue P true [mask] ⟨.inr j,rfl⟩ at read
  have source : (markedSourceTurnTranspose R).table (pin (.inr j)) (pin (.inl a)) = P.block a j := by
    have transposed := congrFun (congrFun (markedSourceTurn_table_transpose R) (pin (.inl a))) (pin (.inr j))
    exact transposed.symm.trans (markedSourceTurn_table R a j)
  rw [read,source]
  congr 1
  change P.rightFields.get mask j * 1 = P.rightFields.get mask j
  exact mul_one _

private theorem negativeBundle_current (common : R.rightOrder = R.leftOrder) :
    ((R.leftOrder - 1 : ℕ) : R.PortCurrent) = -1 := by
  have leftZero : (R.leftOrder : ZMod R.leftOrder) = 0 := ZMod.natCast_self _
  have rightZero : (R.leftOrder : ZMod R.rightOrder) = 0 := by rw [← common,ZMod.natCast_self]
  have positive := Nat.succ_le_of_lt R.leftPositive
  apply Prod.ext
  · change ((R.leftOrder - 1 : ℕ) : ZMod R.leftOrder) = -1
    rw [Nat.cast_sub positive,leftZero,Nat.cast_one,zero_sub]
  · change ((R.leftOrder - 1 : ℕ) : ZMod R.rightOrder) = -1
    rw [Nat.cast_sub positive,rightZero,Nat.cast_one,zero_sub]

private def negativeBundle (common : R.rightOrder = R.leftOrder) :
    MarkedRectangularOperator R (site true) (site false) (fun _ => 1) (fun _ => -1) :=
  (markedSourceTurnBundle R (R.leftOrder-1)).castWordsAndCurrents rfl rfl
    (funext fun _ => by rw [negativeBundle_current common,neg_neg])
    (funext fun _ => negativeBundle_current common)

private def maskedReturn (common : R.rightOrder = R.leftOrder)
    (mask : Fin P.rightFields.length) (neutral : R.right_grade mask = 0) :
    MarkedRectangularOperator R (site false) (site false) (fun _ => -1) (fun _ => -1) :=
  (sourceWithNeutralMark (R := R) mask neutral).series (negativeBundle common)

private theorem maskedReturn_table (common : R.rightOrder = R.leftOrder)
    (mask : Fin P.rightFields.length) (neutral : R.right_grade mask = 0) (a b : Fin q) :
    (maskedReturn common mask neutral).table (pin (.inl b)) (pin (.inl a)) =
      ∑ j : Fin q, P.block b j ^ (R.leftOrder-1) * (P.block a j * P.rightFields.get mask j) := by
  unfold maskedReturn
  rw [table_series_sumAtTypedJoint _ _ 0]
  apply Finset.sum_congr rfl
  intro j _
  have only : (Finset.univ.filter (fun mid : Fin 1 → Fin q ⊕ Fin q =>
      mid 0 = Sum.inr j)) = {pin (.inr j)} := by
    ext mid
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun h => funext fun i => (congrArg mid (Subsingleton.elim i 0)).trans h,
      fun h => congrFun h 0⟩
  simp only [ite_true,only,Finset.sum_singleton,sourceWithNeutralMark_table]
  rw [negativeBundle,table_castWordsAndCurrents,markedSourceTurnBundle_table]

/-- A characteristic mask substituted at the common vertex gives a
row return with one exact coefficient-field scale. -/
structure PlacedMaskedReturn (R : ResiduePalette P) (S : Finset (Fin q)) where
  gadget : ResidueBoundaryGadget R rowWord
  scale : P.field.K
  scaleLive : scale ≠ 0
  readback : ∀ a b, P.field.complexEmbedding (scale⁻¹ *
      gadget.tensor (operatorContour (pin (.inl a)) (pin (.inl b)))) =
    ∑ j ∈ S, P.field.complexEmbedding (P.block a j) * star (P.field.complexEmbedding (P.block b j))

set_option backward.isDefEq.respectTransparency false in
/-- The period bundles and the actual paid unary realize the masked
Gram in the same field and palette as the source. -/
theorem nonempty_placedMaskedReturn
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (table : Fin q → P.field.K) (placed : PlacedUnaryField R true 0 (table ∘ rightUnaryIndex))
    (S : Finset (Fin q))
    (support : ∀ j, P.field.complexEmbedding (table j) = if j ∈ S then 1 else 0) :
    Nonempty (PlacedMaskedReturn R S) := by
  let A := singletonNeutralRight table placed
  let label := singletonNeutralRightLabel table placed
  let U := maskedReturn (R := A.residuePalette) common label rfl
  let scale := PlacedUnaryPalette.OpenInput.totalScale A U.gadget
  have live : scale ≠ 0 := PlacedUnaryPalette.OpenInput.totalScale_ne_zero A U.gadget
  let embed := P.field.complexEmbedding
  refine ⟨⟨PlacedUnaryPalette.OpenInput.assemble A U.gadget,scale,live,?_⟩⟩
  intro a b
  rw [PlacedUnaryPalette.OpenInput.assemble_tensor]
  change embed (scale⁻¹ * (scale * (show P.field.K from U.table (pin (.inl b)) (pin (.inl a))))) = _
  rw [inv_mul_cancel_left₀ live]
  have raw := maskedReturn_table (R := A.residuePalette) common label rfl a b
  change (show P.field.K from U.table (pin (.inl b)) (pin (.inl a))) =
    ∑ j : Fin q, P.block b j ^ (R.leftOrder-1) * (P.block a j * table j) at raw
  first | rw [raw,map_sum] | (rw [raw]; dsimp only; rw [map_sum])
  calc
    _ = ∑ j : Fin q, if j ∈ S then embed (P.block a j) * star (embed (P.block b j)) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      have power : embed (P.block b j) ^ R.leftOrder = 1 := by rw [← map_pow,periodic,map_one]
      have conjRead := (SymPlGH.GHStatement.finiteOrderPhase_conjugate_eq_power _
        R.leftOrder R.leftPositive power).symm
      rw [map_mul,map_mul,map_pow,conjRead,support]
      by_cases active : j ∈ S <;> simp [active,mul_comm]
    _ = _ := by
      rw [← Finset.sum_filter,show Finset.univ.filter (· ∈ S) = S from Finset.ext (by simp)]

end SymPlGH.TwoSorted
