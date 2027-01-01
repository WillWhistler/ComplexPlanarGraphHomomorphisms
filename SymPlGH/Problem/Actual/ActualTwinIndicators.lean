module

public import SymPlGH.Problem.Flat.FlatTwinGram
public import SymPlGH.Problem.Binary.BinaryGraphColourEquiv
public import SymPlGH.Problem.Native.NativeOrientedBoundary
public import SymPlGH.Problem.Graph.GraphBinaryFramePropagation

/-!
# Actual same-shore twin indicators

One row Gram uses the original block and a positive parallel
bundle in the opposite direction. A positive power of the Gram
cancels its physical twin phases.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement PlanarHom
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

@[simp] theorem nativeColourTag_left (x : Fin l) :
    nativeColourTag (Fin.castAdd r x) = 0 := by simp [nativeColourTag]

@[simp] theorem nativeColourTag_right (x : Fin r) :
    nativeColourTag (Fin.natAdd l x) = 1 := by simp [nativeColourTag]

/-- The native oriented table at sort `0`, between left colour `x` and right colour `y`, is the
    entry `(x, y)` of the original presentation block. -/
theorem nativeOrientedTable_left_right (x : Fin l) (y : Fin r) :
    D.nativeOrientedTable 0 (Fin.castAdd r x) (Fin.natAdd l y) =
      D.originalPresentation.block x y := by
  have tags : nativeColourTag (Fin.castAdd r x) = 0 ∧
      nativeColourTag (Fin.natAdd l y) = (1:Fin 2) - 0 := by simp
  rw [nativeOrientedTable,ite_eq_left tags]
  exact symmetricBlock_left_right D.originalPresentation.block x y

private theorem nativeOrientedTable_right_left (x : Fin r) (y : Fin l) :
    D.nativeOrientedTable 1 (Fin.natAdd l x) (Fin.castAdd r y) =
      D.originalPresentation.block y x := by
  have tags : nativeColourTag (Fin.natAdd l x) = 1 ∧
      nativeColourTag (Fin.castAdd r y) = (1:Fin 2) - 1 := by simp
  rw [nativeOrientedTable,ite_eq_left tags]
  exact symmetricBlock_right_left D.originalPresentation.block y x

/-- Zero off the left shore, this table identifies the core class
and leaves the two physical colours otherwise independent. -/
def leftNativeTwinIndicator : Matrix (Fin (l+r)) (Fin (l+r)) F.K :=
  Matrix.of fun x y =>
    Fin.addCases (fun a : Fin l => Fin.addCases (fun b : Fin l =>
      if D.leftClass a = D.leftClass b then 1 else 0) (fun _ : Fin r => 0) y)
      (fun _ : Fin r => 0) x

private theorem actual_with_divided_scale {C K : Type} [Fintype C] [Field K]
    {tables : Set (Matrix C C K)} {A : Matrix C C K} (u : Kˣ)
    (actual : PlanarBinaryGraphValue tables ((u : K) • A)) :
    PlanarBinaryGraphValue tables A := by
  obtain ⟨V,E,_,_,G,plane,W,labels,c,exactValue⟩ := actual
  refine ⟨V,E,inferInstance,inferInstance,G,plane,W,labels,u⁻¹*c,?_⟩
  calc
    A = ((↑(u⁻¹) : K) • ((u : K) • A)) := by
      rw [smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]
    _ = ((↑(u⁻¹*c) : K) • TwoTerminal.coloredSignature G W (fun _ => 1)) := by
      rw [exactValue,smul_smul,Units.val_mul]

/-- A same-class test retaining the two physical endpoint phases
of the oriented Gram. -/
def leftNativePhasedTwin (exponent : ℕ) : Matrix (Fin (l+r)) (Fin (l+r)) F.K :=
  Matrix.of fun x y =>
    Fin.addCases (fun a : Fin l => Fin.addCases (fun b : Fin l =>
      if D.leftClass a = D.leftClass b then D.leftPhase a * D.leftPhase b ^ exponent else 0)
      (fun _ : Fin r => 0) y) (fun _ : Fin r => 0) x

/-- The row Gram gives the phase-decorated twin test up to one
nonzero normalization. -/
theorem leftNativePhasedTwin_actual (multiplicity scale : F.K)
    (multiplicityLive : multiplicity ≠ 0) (scaleLive : scale ≠ 0)
    (exponent : ℕ) (exponentPos : 0 < exponent)
    (rightUnit : ∀ b, D.rightPhase b ^ (exponent+1) = 1)
    (balanced : ∀ j : Fin d, (∑ b : Fin r with D.rightClass b = j, (1 : F.K)) = multiplicity)
    (orthogonal : ∀ i i' : Fin c,
      (∑ j : Fin d, D.core i j * D.core i' j ^ exponent) = if i = i' then scale else 0) :
    PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) (D.leftNativePhasedTwin exponent) := by
  let outgoing := D.nativeOrientedTable 0
  let incoming := D.nativeOrientedTable 1
  let gram := outgoing * (Matrix.of fun x y => incoming x y ^ exponent)
  have outgoingActual : PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) outgoing :=
    .of_label _ _ ⟨0,rfl⟩
  have incomingActual : PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) incoming :=
    .of_label _ _ ⟨1,rfl⟩
  have gramActual : PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) gram :=
    outgoingActual.mul (incomingActual.pointwise_pow exponent exponentPos)
  have outgoingLeftZero (x y : Fin l) :
      outgoing (Fin.castAdd r x) (Fin.castAdd r y) = 0 := by
    by_contra live
    have support := (D.nativeOrientedTable_support 0 _ _ live).2
    simp at support
  have gramLeft (x y : Fin l) :
      gram (Fin.castAdd r x) (Fin.castAdd r y) =
        D.leftPhase x * D.leftPhase y ^ exponent *
          (if D.leftClass x = D.leftClass y then multiplicity * scale else 0) := by
    simp only [gram,Matrix.mul_apply]
    rw [Fin.sum_univ_add]
    simp only [outgoingLeftZero,zero_mul,Finset.sum_const_zero,zero_add,outgoing,incoming,
      Matrix.of_apply,nativeOrientedTable_left_right,nativeOrientedTable_right_left]
    exact phasedBlock_poweredRowGram D.leftClass D.rightClass D.core D.leftPhase D.rightPhase
      multiplicity scale exponent rightUnit balanced orthogonal x y
  have gramWrongLeft (x : Fin r) (y : Fin (l+r)) : gram (Fin.natAdd l x) y = 0 := by
    simp only [gram,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro b _
    have gone : outgoing (Fin.natAdd l x) b = 0 := by
      by_contra live
      have support := (D.nativeOrientedTable_support 0 _ _ live).1
      simp at support
    rw [gone,zero_mul]
  have gramWrongRight (x : Fin (l+r)) (y : Fin r) : gram x (Fin.natAdd l y) = 0 := by
    simp only [gram,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro b _
    have gone : incoming b (Fin.natAdd l y) = 0 := by
      by_contra live
      have support := (D.nativeOrientedTable_support 1 _ _ live).2
      simp at support
    simp only [Matrix.of_apply,gone,zero_pow exponentPos.ne',mul_zero]
  have same : gram = (multiplicity * scale) • D.leftNativePhasedTwin exponent := by
    ext x y
    refine Fin.addCases (fun x : Fin l => ?_) (fun x : Fin r => ?_) x
    · refine Fin.addCases (fun y : Fin l => ?_) (fun y : Fin r => ?_) y
      · simp only [gramLeft,Matrix.smul_apply,smul_eq_mul,leftNativePhasedTwin,
          Matrix.of_apply,Fin.addCases_left]
        by_cases twin : D.leftClass x = D.leftClass y
        · simp only [ite_eq_left twin]
          ac_rfl
        · simp only [ite_eq_right twin,mul_zero]
      · simp only [gramWrongRight,leftNativePhasedTwin,Matrix.of_apply,Fin.addCases_left,
          Fin.addCases_right,Matrix.smul_apply,smul_eq_mul,mul_zero]
    · simp only [gramWrongLeft,leftNativePhasedTwin,Matrix.of_apply,Fin.addCases_right,
        Matrix.smul_apply,smul_eq_mul,mul_zero]
  apply actual_with_divided_scale (Units.mk0 (multiplicity * scale) (mul_ne_zero multiplicityLive scaleLive))
  rw [Units.val_mk0,← same]
  exact gramActual

/-- For a row-orthogonal core with balanced opposite fibres, the
left twin indicator is an actual two-terminal graph value, up to a
nonzero scalar. Each edge of the graph uses an original oriented
block table. -/
theorem leftNativeTwinIndicator_actual (multiplicity scale : F.K)
    (multiplicityLive : multiplicity ≠ 0) (scaleLive : scale ≠ 0)
    (exponent : ℕ) (exponentPos : 0 < exponent)
    (rightUnit : ∀ b, D.rightPhase b ^ (exponent+1) = 1)
    (balanced : ∀ j : Fin d, (∑ b : Fin r with D.rightClass b = j, (1 : F.K)) = multiplicity)
    (orthogonal : ∀ i i' : Fin c,
      (∑ j : Fin d, D.core i j * D.core i' j ^ exponent) = if i = i' then scale else 0) :
    PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) D.leftNativeTwinIndicator := by
  have actual := D.leftNativePhasedTwin_actual multiplicity scale multiplicityLive scaleLive
    exponent exponentPos rightUnit balanced orthogonal
  have same : (Matrix.of fun x y => D.leftNativePhasedTwin exponent x y ^ D.period) =
      D.leftNativeTwinIndicator := by
    ext x y
    refine Fin.addCases (fun x : Fin l => ?_) (fun x : Fin r => ?_) x
    · refine Fin.addCases (fun y : Fin l => ?_) (fun y : Fin r => ?_) y
      · simp only [Matrix.of_apply,leftNativePhasedTwin,leftNativeTwinIndicator,Fin.addCases_left]
        have phase : (D.leftPhase y ^ exponent) ^ D.period = 1 := by
          rw [← pow_mul,Nat.mul_comm exponent D.period,pow_mul,D.leftPhase_pow,one_pow]
        by_cases twins : D.leftClass x = D.leftClass y
        · simp only [ite_eq_left twins,mul_pow,D.leftPhase_pow,phase,mul_one]
        · simp only [ite_eq_right twins,zero_pow D.period_pos.ne']
      · simp only [leftNativePhasedTwin,leftNativeTwinIndicator,Matrix.of_apply,Fin.addCases_left,
          Fin.addCases_right,zero_pow D.period_pos.ne']
    · simp only [leftNativePhasedTwin,leftNativeTwinIndicator,Matrix.of_apply,Fin.addCases_right,
        zero_pow D.period_pos.ne']
  exact same ▸ actual.pointwise_pow D.period D.period_pos

/-- The same-class test on the original right physical shore. -/
def rightNativeTwinIndicator : Matrix (Fin (l+r)) (Fin (l+r)) F.K :=
  Matrix.of fun x y =>
    Fin.addCases (fun _ : Fin l => 0) (fun a : Fin r =>
      Fin.addCases (fun _ : Fin l => 0) (fun b : Fin r => if D.rightClass a = D.rightClass b then 1 else 0) y) x

/-- The completion data with the two shores exchanged. -/
def shoreExchanged : TwinPhaseCompletionData F r l d c where
  leftClass := D.rightClass
  rightClass := D.leftClass
  core := fun j i => D.core i j
  leftPhase := D.rightPhase
  rightPhase := D.leftPhase
  period := D.period
  period_pos := D.period_pos
  leftPhase_pow := D.rightPhase_pow
  rightPhase_pow := D.leftPhase_pow
  couponExponent := D.couponExponent

/-- The colours `Fin (l + r)` reordered as `Fin (r + l)`. -/
def exchangeColours : Fin (l+r) ≃ Fin (r+l) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin l) (Fin r))).trans finSumFinEquiv

@[simp] theorem exchangeColours_left (a : Fin l) :
    exchangeColours (Fin.castAdd r a) = Fin.natAdd r a := by
  change exchangeColours (finSumFinEquiv (Sum.inl a)) = _
  simp [exchangeColours]

@[simp] theorem exchangeColours_right (a : Fin r) :
    exchangeColours (Fin.natAdd l a) = Fin.castAdd l a := by
  change exchangeColours (finSumFinEquiv (Sum.inr a)) = _
  simp [exchangeColours]

private theorem exchangeColours_tag (x : Fin (l+r)) :
    nativeColourTag (exchangeColours x) = 1 - nativeColourTag x := by
  refine Fin.addCases (fun _ : Fin l => ?_) (fun _ : Fin r => ?_) x <;> simp

private theorem shoreExchanged_entry (x y : Fin (l+r)) :
    D.shoreExchanged.nativeTable (exchangeColours x) (exchangeColours y) = D.nativeTable x y := by
  let transpose (j : Fin r) (i : Fin l) := D.originalPresentation.block i j
  have block : D.shoreExchanged.originalPresentation.block = transpose := by
    funext j i
    simp only [transpose,shoreExchanged,originalPresentation,phasedPresentation,phasedBlock]
    ac_rfl
  change symmetricBlock D.shoreExchanged.originalPresentation.block (exchangeColours x) (exchangeColours y) =
    symmetricBlock D.originalPresentation.block x y
  rw [block]
  refine Fin.addCases (fun a : Fin l => ?_) (fun a : Fin r => ?_) x
  · refine Fin.addCases (fun b : Fin l => ?_) (fun b : Fin r => ?_) y
    · rw [exchangeColours_left,exchangeColours_left]
      exact (symmetricBlock_right_right transpose a b).trans
        (symmetricBlock_left_left D.originalPresentation.block a b).symm
    · rw [exchangeColours_left,exchangeColours_right]
      exact (symmetricBlock_right_left transpose b a).trans
        (symmetricBlock_left_right D.originalPresentation.block a b).symm
  · refine Fin.addCases (fun b : Fin l => ?_) (fun b : Fin r => ?_) y
    · rw [exchangeColours_right,exchangeColours_left]
      exact (symmetricBlock_left_right transpose a b).trans
        (symmetricBlock_right_left D.originalPresentation.block b a).symm
    · rw [exchangeColours_right,exchangeColours_right]
      exact (symmetricBlock_left_left transpose a b).trans
        (symmetricBlock_right_right D.originalPresentation.block a b).symm

/-- After exchanging the shores, the oriented table at sort `s`, reindexed by the colour exchange,
    is the original oriented table at sort `1 - s`. -/
theorem shoreExchanged_orientedTable (s : Fin 2) :
    (D.shoreExchanged.nativeOrientedTable s).submatrix exchangeColours exchangeColours =
      D.nativeOrientedTable (1-s) := by
  have shift (a t : Fin 2) : 1 - a = t ↔ a = 1-t := by
    constructor <;> intro h <;> simpa using congrArg (fun x : Fin 2 => 1-x) h
  ext x y
  simp only [Matrix.submatrix_apply,nativeOrientedTable,exchangeColours_tag,shift,shoreExchanged_entry]

private theorem shoreExchanged_twinIndicator :
    D.shoreExchanged.leftNativeTwinIndicator.submatrix exchangeColours exchangeColours =
      D.rightNativeTwinIndicator := by
  ext x y
  refine Fin.addCases (fun _ : Fin l => ?_) (fun _ : Fin r => ?_) x <;>
    refine Fin.addCases (fun _ : Fin l => ?_) (fun _ : Fin r => ?_) y <;>
      simp [leftNativeTwinIndicator,rightNativeTwinIndicator,shoreExchanged]
  rfl

/-- The column Gram gives the analogous actual indicator on the
right shore, with its own uniform opposite multiplicity. -/
theorem rightNativeTwinIndicator_actual (multiplicity scale : F.K)
    (multiplicityLive : multiplicity ≠ 0) (scaleLive : scale ≠ 0)
    (exponent : ℕ) (exponentPos : 0 < exponent)
    (leftUnit : ∀ a, D.leftPhase a ^ (exponent+1) = 1)
    (balanced : ∀ i : Fin c, (∑ a : Fin l with D.leftClass a = i, (1 : F.K)) = multiplicity)
    (orthogonal : ∀ j j' : Fin d,
      (∑ i : Fin c, D.core i j * D.core i j' ^ exponent) = if j = j' then scale else 0) :
    PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) D.rightNativeTwinIndicator := by
  have left := D.shoreExchanged.leftNativeTwinIndicator_actual multiplicity scale
    multiplicityLive scaleLive exponent exponentPos leftUnit balanced orthogonal
  have moved := left.reindexColours exchangeColours (Set.range D.nativeOrientedTable) (by
    rintro _ ⟨s,rfl⟩
    rw [D.shoreExchanged_orientedTable s]
    exact ⟨1-s,rfl⟩)
  rw [D.shoreExchanged_twinIndicator] at moved
  exact moved

end SymPlGH.TwoSorted.TwinPhaseCompletionData
