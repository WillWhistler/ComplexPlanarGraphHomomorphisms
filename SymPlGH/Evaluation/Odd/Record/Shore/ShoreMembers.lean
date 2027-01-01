module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShorePositions
public import SymPlGH.Evaluation.Odd.Chains.ShoreWords
public import SymPlGH.Evaluation.Odd.Structure.ShoreActions
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreRangeActual
public import SymPlGH.Evaluation.Odd.Typed.PaletteBank
public import SymPlGH.Evaluation.Odd.Structure.OuterCodeInputs
public import SymPlGH.Evaluation.Odd.Record.CompressionScalars

/-!
# The coordinate maps of the charged letters as exact bank members (Section 15)

Section 15 (the natural maps of the palette at the charged letters are actual), Section 15 (the
coordinate products of the charge objects add their charges; the bent strand on `(s, u)`, `(s, -u)`; the all-ones
state at charge zero), Theorem 15.22.

The coupons of `Typed/ChargeCoupons` are palette maps up to complex scalars. The scalars of their marked operators are
powers of `q` or placement scales, elements of the field, so the maps themselves are members of the exact bank at the
pin charts of their words:

* `mem_bank_of_readTable_read`: a matrix whose field multiple is the table of a marked operator is a member;
* `productMat_mem_pin`, `cupMat_mem_pin`, `unitState_mem_pin`: the coordinate product, the bent strand and the
  all-ones state;
* `currentCodeMapBank_read_smul`, `frameAct_read_smul`: the bank and the actual class of a frame bank of palette frame
  data are closed under the nonzero scalars of the field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Generic

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **A matrix whose nonzero field multiple is the table of a marked operator is a member** at the pin charts. -/
theorem mem_bank_of_readTable_read {X Y : Word (Letter R)} (G : Op X Y) {N : Mat (fun _ : Letter R => q) X Y}
    {t : P.field.K} (live : t ≠ 0)
    (h : readTable P.field.complexEmbedding G = P.field.complexEmbedding t • N) :
    N ∈ R.currentCodeMapBank (shores X) (shores Y) (currents X) (currents Y) (wordPinChart X) (wordPinChart Y) :=
  currentCodeMapBank_of_smul_read R live
    (mem_bank_of_readTable G (typedChart_wordPinChart X) (typedChart_wordPinChart Y) (wordPinChart_typed X)
      (wordPinChart_typed Y) h)

/-- For positive `q`, the cast of `q` into the field is nonzero. -/
theorem natCast_ne_zero_field (positive : 0 < q) : (q : P.field.K) ≠ 0 := by
  intro h
  have := congrArg P.field.complexEmbedding h
  rw [map_natCast, map_zero] at this
  exact (Nat.cast_ne_zero.mpr positive.ne') this

/-- **The coordinate product** `(s, a) (s, b) → (s, a + b)` is a member at the pin charts (Section 15). -/
theorem productMat_mem_pin (T : ThetaData R P.field.complexEmbedding) (s : Bool) (a b : R.PortCurrent) :
    (Matrix.of fun z xy => if xy.1 = z ∧ xy.2 = z then (1 : ℂ) else 0 :
        Mat (fun _ : Letter R => q) (.tensor (.letter (s, a)) (.letter (s, b))) (.letter (s, a + b))) ∈
      R.currentCodeMapBank (shores (.tensor (.letter (s, a)) (.letter (s, b)))) (shores (.letter (s, a + b)))
        (currents (.tensor (.letter (s, a)) (.letter (s, b)))) (currents (.letter (s, a + b)))
        (wordPinChart (.tensor (.letter (s, a)) (.letter (s, b)))) (wordPinChart (.letter (s, a + b))) := by
  obtain ⟨A, m, readA⟩ := exists_letterWire P.field.complexEmbedding T s a
  obtain ⟨B, n, readB⟩ := exists_letterWire P.field.complexEmbedding T s b
  let C : Op (.tensor (.letter (s, a)) (.letter (s, b))) (.letter (s, a + b)) :=
    (productCore A B).castWordsAndCurrents (shores_tensor (.letter (s, a)) (.letter (s, b))).symm rfl
      (currents_tensor (.letter (s, a)) (.letter (s, b))).symm rfl
  have key : C.table = (productCore A B).table :=
    MarkedRectangularOperator.table_castWordsAndCurrents _ _ _ _ _
  have live : ((q : P.field.K) ^ m * (q : P.field.K) ^ n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (natCast_ne_zero_field T.colours))
      (pow_ne_zero _ (natCast_ne_zero_field T.colours))
  refine mem_bank_of_readTable_read C live ?_
  have ht : P.field.complexEmbedding ((q : P.field.K) ^ m * (q : P.field.K) ^ n) = (q : ℂ) ^ m * (q : ℂ) ^ n := by
    rw [map_mul, map_pow, map_pow, map_natCast]
  rw [ht]
  funext z xy
  obtain ⟨x, y⟩ := xy
  have h := congrFun (congrFun key (Typed.colours (.letter (s, a + b)) z))
    (Typed.colours (.tensor (.letter (s, a)) (.letter (s, b))) (x, y))
  change P.field.complexEmbedding (C.table _ _) = _
  rw [h, colours_tensor]
  change P.field.complexEmbedding ((productCore A B).table (fun _ => shoreColour s z)
    (Fin.append (fun _ => shoreColour s x) (fun _ => shoreColour s y))) = _
  rw [table_productCore, map_mul, readA, readB]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hx : z = x
  · subst hx
    by_cases hy : z = y
    · subst hy
      simp
    · simp [hy, Ne.symm hy]
  · simp [hx, Ne.symm hx]

/-- **The bent strand** `Σ_y e_y ⊗ e_y` on the letters `(s, u)`, `(s, -u)` is a member at the pin charts. -/
theorem cupMat_mem_pin (T : ThetaData R P.field.complexEmbedding) (s : Bool) (u : R.PortCurrent) :
    (Matrix.of fun yy _ => if yy.1 = yy.2 then (1 : ℂ) else 0 :
        Mat (fun _ : Letter R => q) .empty (.tensor (.letter (s, u)) (.letter (s, -u)))) ∈
      R.currentCodeMapBank (shores (.empty : Word (Letter R))) (shores (.tensor (.letter (s, u)) (.letter (s, -u))))
        (currents (.empty : Word (Letter R))) (currents (.tensor (.letter (s, u)) (.letter (s, -u))))
        (wordPinChart .empty) (wordPinChart (.tensor (.letter (s, u)) (.letter (s, -u)))) := by
  obtain ⟨G, m, read⟩ := exists_letterWire P.field.complexEmbedding T s u
  let C : Op (.empty : Word (Letter R)) (.tensor (.letter (s, u)) (.letter (s, -u))) :=
    G.bendInput.castWordsAndCurrents (funext fun i => i.elim0)
      (shores_tensor (.letter (s, u)) (.letter (s, -u))).symm
      (funext fun i => i.elim0) (currents_tensor (.letter (s, u)) (.letter (s, -u))).symm
  have key : C.table = G.bendInput.table := MarkedRectangularOperator.table_castWordsAndCurrents _ _ _ _ _
  have live : ((q : P.field.K) ^ m) ≠ 0 := pow_ne_zero _ (natCast_ne_zero_field T.colours)
  refine mem_bank_of_readTable_read C live ?_
  have ht : P.field.complexEmbedding ((q : P.field.K) ^ m) = (q : ℂ) ^ m := by
    rw [map_pow, map_natCast]
  rw [ht]
  funext yy x
  obtain ⟨y₁, y₂⟩ := yy
  have h := congrFun (congrFun key (Typed.colours (.tensor (.letter (s, u)) (.letter (s, -u))) (y₁, y₂)))
    (Typed.colours (.empty : Word (Letter R)) x)
  change P.field.complexEmbedding (C.table _ _) = _
  rw [h, colours_tensor, show Typed.colours (.empty : Word (Letter R)) x = Fin.elim0 from funext fun i => i.elim0]
  change P.field.complexEmbedding (G.bendInput.table (Fin.append (fun _ => shoreColour s y₁)
    ((fun _ => shoreColour s y₂) ∘ Fin.rev)) Fin.elim0) = _
  rw [MarkedRectangularOperator.table_bendInput, read]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- **The all-ones state on a letter of current zero on its shore** is a member at the pin charts. -/
theorem unitState_mem_pin (s : Bool) {c : R.PortCurrent} (hc : R.CurrentNeutral s c) :
    (Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ) : Mat (fun _ : Letter R => q) .empty (.letter (s, c))) ∈
      R.currentCodeMapBank (shores (.empty : Word (Letter R))) (shores (.letter (s, c)))
        (currents (.empty : Word (Letter R))) (currents (.letter (s, c)))
        (wordPinChart .empty) (wordPinChart (.letter (s, c))) := by
  let A := PlacedUnaryField.ofWord R s []
  have neutral : R.CurrentNeutral s (A.gadget.portCurrent 0 - c) := by
    have h := A.compensated
    cases s
    · rw [ResidueBoundaryGadget.unaryCurrent_left] at h
      simp only [EffectiveProduct.markGrade, List.map_nil, List.sum_nil, Nat.cast_zero] at h
      change (A.gadget.portCurrent 0 - c).1 = 0
      have hc' : c.1 = 0 := hc
      rw [Prod.fst_sub, hc', sub_zero]
      exact neg_eq_zero.mp h
    · rw [ResidueBoundaryGadget.unaryCurrent_right] at h
      simp only [EffectiveProduct.markGrade, List.map_nil, List.sum_nil, Nat.cast_zero] at h
      change (A.gadget.portCurrent 0 - c).2 = 0
      have hc' : c.2 = 0 := hc
      rw [Prod.snd_sub, hc', sub_zero]
      exact neg_eq_zero.mp h
  refine mem_bank_of_readTable_read (stateOp A.gadget c neutral) A.scaleLive ?_
  funext y x
  rw [readTable_stateOp]
  have r := A.read ⟨shoreColour s y, shoreSide_shoreColour s y⟩
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  change P.field.complexEmbedding (A.gadget.tensor (fun _ => (⟨shoreColour s y, shoreSide_shoreColour s y⟩ :
    UnmarkedUnary.Colour q q s).val)) = _
  rw [r, map_mul]
  simp [A, PlacedUnaryField.ofWord, shoreWordValue]

/-- **The bank is closed under the nonzero scalars of the field.** -/
theorem currentCodeMapBank_read_smul {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent}
    {p' : Fin b → R.PortCurrent} {I J : Type} [Fintype I] [Fintype J] {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ}
    {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ} {M : Matrix J I ℂ} {t : P.field.K} (live : t ≠ 0)
    (h : M ∈ R.currentCodeMapBank u v p p' A B) :
    P.field.complexEmbedding t • M ∈ R.currentCodeMapBank u v p p' A B := by
  obtain ⟨G, s, hs, table⟩ := h
  refine ⟨G, s * t⁻¹, mul_ne_zero hs (inv_ne_zero live), ?_⟩
  have ht : P.field.complexEmbedding t ≠ 0 := (map_ne_zero _).mpr live
  rw [table, Matrix.mul_smul, Matrix.smul_mul, smul_smul, map_mul, map_inv₀, mul_assoc, inv_mul_cancel₀ ht,
    mul_one]

end Generic

section Frame

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

/-- **The actual class of a frame bank is closed under the scalars for which the bank is.** -/
theorem frameAct_smul_mem (B : FrameBank (sort := sort) (Y := Y) P) {c : ℂ}
    (hB : ∀ {u v : Word L} {M}, M ∈ B.mem u v → c • M ∈ B.mem u v) {u v : Word L}
    {f : @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ u v}
    (hf : f ∈ (Fine.frameAct R hV hp P pass B).actual) : c • f ∈ (Fine.frameAct R hV hp P pass B).actual := by
  obtain ⟨g, ⟨hgb, M, hM, rM, rfl⟩, ef⟩ := hf
  have hbim : OpenedCarrierData.IsBimMat (Fine.wordData R hV hp P pass u) (Fine.wordData R hV hp P pass v)
      (c • FrameBank.cmp (R := R) M) := isBimMat_smul hgb c
  refine ⟨c • FrameBank.cmp (R := R) M, ⟨hbim, c • M, hB hM, ?_, ?_⟩, ?_⟩
  · unfold FrameBank.Regular
    rw [Matrix.smul_mul, Matrix.mul_smul, rM]
  · unfold FrameBank.cmp
    rw [Matrix.mul_smul, Matrix.smul_mul]
  · change Fine.wordTransport R hV hp P pass (c • f.hom) = _
    have e : Fine.wordTransport R hV hp P pass (c • f.hom) = c • Fine.wordTransport R hV hp P pass f.hom := by
      unfold Fine.wordTransport
      rw [CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul]
    rw [e, ef]
    exact (cmpHom_smul hgb c).symm

end Frame

end SymPlGH.Evaluation.Odd.Record
