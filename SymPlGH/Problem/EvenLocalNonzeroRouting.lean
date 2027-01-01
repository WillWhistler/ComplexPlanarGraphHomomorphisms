module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryLiveOddLeaf
public import SymPlGH.Problem.FramedEvenEvaluator

/-!
# Route the local marked language through its nonzero even components
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)

private theorem even_of_noLiveOdd (absent : ¬ HasLocalLiveOddPlacement R) (x : ResidueInput R)
    (live : ¬ x.val.HasZeroMarkState) : FieldedEvenLaw R x.val := by
  refine ⟨x.property,?_⟩
  intro v
  rcases v with v | v
  · apply Nat.not_odd_iff_even.mp
    intro odd
    apply absent
    refine Or.inl ⟨_,odd,x.val.leftMarks v,x.property.1 v,?_⟩
    intro zero
    apply live
    exact Or.inl ⟨v,fun c => (gradedProductTable_apply ..).symm.trans (congrFun zero c)⟩
  · apply Nat.not_odd_iff_even.mp
    intro odd
    apply absent
    refine Or.inr ⟨_,odd,x.val.rightMarks v,x.property.2 v,?_⟩
    intro zero
    apply live
    exact Or.inr ⟨v,fun c => (gradedProductTable_apply ..).symm.trans (congrFun zero c)⟩

abbrev EvenLocalNonzeroRouting.V := valueBitEncoding P.field.toValueCodecPresentation
open EvenLocalNonzeroRouting
abbrev RBits := residueInputBits R
private abbrev dead (x : ResidueInput R) := x.val.HasZeroMarkState
private abbrev supported (x : ResidueInput R) := ¬ dead R x

private def zeroTest : Program (ResidueInput R) Bool (RBits R) boolBitEncoding :=
  (fieldedZeroStateProgram P).restrictInput

private theorem zeroTest_exact (x : ResidueInput R) : (zeroTest R).run x = true ↔ dead R x :=
  fieldedZeroStateProgram_exact x.val

private theorem dead_or_supported (x : ResidueInput R) : dead R x ∨ supported R x := Classical.em _

private def eitherSite :=
  checkerboardTaggedProgram (Program.identity (RBits R)) (zeroTest R) (dead R) (supported R)
    (zeroTest_exact R) (dead_or_supported R)

private theorem eitherSite_atZero (x : ResidueInput R) (zero : dead R x) : (eitherSite R).run x = .inl ⟨x,zero⟩ :=
  checkerboardTaggedProgram_run_inl (Program.identity (RBits R)) (zeroTest R) (dead R) (supported R)
    (zeroTest_exact R) (dead_or_supported R) x ((zeroTest_exact R x).mpr zero)

private theorem eitherSite_atLive (x : ResidueInput R) (live : supported R x) : (eitherSite R).run x = .inr ⟨x,live⟩ :=
  checkerboardTaggedProgram_run_inr (Program.identity (RBits R)) (zeroTest R) (dead R) (supported R)
    (zeroTest_exact R) (dead_or_supported R) x (fun flag => live ((zeroTest_exact R x).mp flag))

private def toEven (absent : ¬ HasLocalLiveOddPlacement R) :
    Program (Subtype (supported R)) (FieldedEvenInput R) ((RBits R).restrict (supported R)) (fieldedEvenInputBits R) :=
  ((Program.eraseSubtype (fieldedInputBits P) R.Law).comp (Program.eraseSubtype (RBits R) (supported R))).certifyOutput
    (fun x => even_of_noLiveOdd R absent x.val x.property)

private def onNonzero (absent : ¬ HasLocalLiveOddPlacement R)
    (solve : Program (FieldedEvenInput R) P.field.K (fieldedEvenInputBits R) V) :
    Program (ResidueInput R) P.field.K (RBits R) V :=
  (twoWaySumProgram (constant ((RBits R).restrict (dead R)) V 0) (solve.comp (toEven R absent))).comp (eitherSite R)

/-- A legal odd-degree input in the even local language has a zero
mark state. The costed test supplies zero there and passes each live
original instance on to the connected even evaluator. -/
theorem residueValue_polytime_of_nonzero_even (absent : ¬ HasLocalLiveOddPlacement R)
    (solve : PolytimeComputable (fieldedNonzeroConnectedInputBits R) V
      (fun x => fieldedValue P x.val.val.val.val)) :
    PolytimeComputable (RBits R) V (residueValue R) := by
  let evenValue (x : FieldedEvenInput R) := fieldedValue P x.val
  let even := Program.ofPolytime (fieldedEvenInputBits R) V evenValue
    (fieldedEvenValue_polytime_of_nonzero_connected R solve)
  let solver := onNonzero R absent even
  have correct (x : ResidueInput R) : solver.run x = residueValue R x := by
    change (twoWaySumProgram (constant ((RBits R).restrict (dead R)) V 0)
      (even.comp (toEven R absent))).run ((eitherSite R).run x) = residueValue R x
    by_cases zero : dead R x
    · rw [eitherSite_atZero R x zero,twoWaySumProgram_run_inl,constant_run]
      exact (fieldedValue_eq_zero_of_zeroMarkState x.val zero).symm
    · rw [eitherSite_atLive R x zero,twoWaySumProgram_run_inr,Program.comp_run]
      rfl
  rw [← funext correct]
  exact solver.polytime

end SymPlGH.Record

namespace SymPlGH.TwoSorted

/-- The even local alternative can be read directly from its two orders
and its odd-word vanishing laws. -/
theorem not_hasLocalLiveOddPlacement_of_even_orders {q : ℕ} {P : Presentation q q}
    (R : ResiduePalette P) (left : Even R.leftOrder) (right : Even R.rightOrder)
    (leftZero : ∀ word, Odd (word.map R.left_grade).sum → gradedProductTable P.leftFields word = 0)
    (rightZero : ∀ word, Odd (word.map R.right_grade).sum → gradedProductTable P.rightFields word = 0) :
    ¬ HasLocalLiveOddPlacement R := by
  rintro (⟨degree,odd,word,law,live⟩ | ⟨degree,odd,word,law,live⟩)
  · have parity := law.of_dvd (even_iff_two_dvd.mp left)
    exact live (leftZero word (Nat.odd_iff.mpr (Eq.trans parity (Nat.odd_iff.mp odd))))
  · have parity := law.of_dvd (even_iff_two_dvd.mp right)
    exact live (rightZero word (Nat.odd_iff.mpr (Eq.trans parity (Nat.odd_iff.mp odd))))

/-- No degree law or grade is changed when the two original orders
already divide the common entry period. -/
theorem ResiduePalette.phaseLoosened_eq_of_orders_dvd {l r : ℕ} {P : Presentation l r}
    (R : ResiduePalette P) {period : ℕ} (left : R.leftOrder ∣ period) (right : R.rightOrder ∣ period) :
    R.phaseLoosened period = R := by
  rcases R with ⟨lOrder,rOrder,lp,rp,L,R,Llt,Rlt⟩
  have left_grade : (fun i => L i % lOrder) = L := funext fun i => Nat.mod_eq_of_lt (Llt i)
  have right_grade : (fun i => R i % rOrder) = R := funext fun i => Nat.mod_eq_of_lt (Rlt i)
  simp [ResiduePalette.phaseLoosened,Nat.gcd_eq_left left,Nat.gcd_eq_left right,left_grade,right_grade]

namespace TwinPhaseCompletionData

open SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.GHStatement SymPlGH.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {F L : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
  {embed : F.K →ₐ[ℚ] L.K}
  (frame : FramedProductData (D.normalizedCompletedPresentation.coefficientExtend embed.toRingHom)
    (D.normalizedCompletedPalette.coefficientExtend embed.toRingHom))

abbrev V_evenLocalNonzeroRouting (X : ExactFieldPresentation) := valueBitEncoding X.toValueCodecPresentation
local notation "Original" => D.originalPresentation.symmetricBlockPresentation

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
