module

public import SymPlGH.Evaluation.Odd.Fine.FineFrameBank
public import SymPlGH.Evaluation.Odd.Fine.SeedNatural

@[expose] public section

attribute [local simp] Function.swap

/-!
# Arrows of the opened code in the point class of an opened bank (Section 15)

See Section 15.

An arrow of the balanced word category is in the point class of an opened bank when its transport to
the openings of the word carriers is the compression of a bank member (`mem_bankPointClass_of_cmp`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains.ReadWords SymPlGH.Even.Record
open scoped Kronecker
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Typed

section Merge

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- **The merges of a code summed over its copies are the counit of the points** (Lemma 15.16): the
coordinate idempotents of a point over the slots of its sort sum to the unit. -/
theorem onesRow_mul_codeMergeMat (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s₀ : σ) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CodeFamily.Carrier.onesRow (Fin (F.slotCount sort s₀))) *
        codeMergeMat R s₀ =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CodeFamily.Carrier.onesRow (F.X s₀) := by
  ext ⟨k', ⟨⟩⟩ ⟨k₂, x⟩
  have h := congrFun (congrFun (SymPlGH.Even.Record.sum_slotIdem R full s₀ x) k') k₂
  rw [Matrix.sum_apply] at h
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.onesRow, Matrix.of_apply, codeMergeMat, mul_one, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [h, Matrix.one_apply]

/-- If `A B a = W` for all `a` and `∑ B a C a = 1`, then `W ∑ C a` recovers `A`. -/
theorem mul_sum_of_resolution {ι m n o : Type} [Fintype ι] [Fintype n] [Fintype o] [DecidableEq o]
    (A : Matrix m o ℂ) (B : ι → Matrix o n ℂ) (C : ι → Matrix n o ℂ) (W : Matrix m n ℂ)
    (hB : ∀ a, A * B a = W) (hc : ∑ a, B a * C a = 1) : W * ∑ a, C a = A := by
  rw [Matrix.mul_sum]
  have e : ∀ a, W * C a = A * (B a * C a) := fun a => by rw [← hB a, Matrix.mul_assoc]
  simp only [e]
  rw [← Matrix.mul_sum, hc, Matrix.mul_one]

end Merge

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable {d : FineCodeData X CR CL} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {k : ℕ} {R : d.codeFamily.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ)}

/-- **An arrow whose transport is the compression of a bank member is in the point class.** -/
theorem mem_bankPointClass_of_cmp (B : OpenedBank R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass))
    (p : Bool) {Xw Yw : BalObj (openedLetters (d.codeLetters R hV hp pass))} (f : Xw ⟶ Yw)
    {m : Matrix (Fin k × wordTy (d.codeTy sort) Yw.word) (Fin k × wordTy (d.codeTy sort) Xw.word) ℂ}
    (hm : m ∈ B.mem Xw.word Yw.word)
    (e : wordTransport R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass)
        ((d.codeWordIso R hV hp pass Xw.word).inv ≫ (show Xw.bo ⟶ Yw.bo from f) ≫
          (d.codeWordIso R hV hp pass Yw.word).hom) =
      OpenedCarrierData.cmpHom m (B.bim hm)) :
    (d.bankPointClass R hV hp pass B p).mem f := by
  refine ⟨1, InducedCategory.homMk ((d.codeWordIso R hV hp pass Xw.word).inv ≫
    (show Xw.bo ⟶ Yw.bo from f) ≫ (d.codeWordIso R hV hp pass Yw.word).hom), ⟨m, hm, e⟩, ?_⟩
  rw [one_smul]
  change f = (d.codeWordIso R hV hp pass Xw.word).hom ≫ ((d.codeWordIso R hV hp pass Xw.word).inv ≫
    (show Xw.bo ⟶ Yw.bo from f) ≫ (d.codeWordIso R hV hp pass Yw.word).hom) ≫
      (d.codeWordIso R hV hp pass Yw.word).inv
  simp

variable (d) in
/-- **The strand cup on the pair word** at the pair chart: the identity of a real neutral chart bent. -/
theorem strandCup_mem (b : Bool) :
    (coordinateCupColumn : Matrix (FineProbeLabel S T b × FineProbeLabel S T b) Unit ℂ) ∈
      X.palette.currentCodeMapBank Fin.elim0 (neutralChannelWord (d.F.shore b)) Fin.elim0 0
        emptyPacketChart (orderedProductChart (d.F.chart b) (d.F.chart b)) := by
  have := d.nonempty b
  have cup := X.palette.currentCodeMapBank_bendIdentity (d.F.chart b) (d.F.wire b)
  have e1 : Fin.append (0 : Fin 1 → X.palette.PortCurrent) (fun i => -(0 : Fin 1 → X.palette.PortCurrent) i.rev) =
      0 := by
    rw [← zeroAppend_currents 1 1]
    congr 1
    funext i
    simp
  have e2 : bentCupInclusion (d.F.chart b) = orderedProductChart (d.F.chart b) (d.F.chart b) := by
    rw [PortPlacement.bentCupInclusion_eq]
    congr 1
    ext z x
    have hz : z ∘ Fin.rev = z := funext fun i => congrArg z (Subsingleton.elim _ _)
    simp only [reverseDualProbeChart, Matrix.of_apply, hz]
    exact d.real b z x
  rw [e1, e2] at cup
  exact cup

variable (d) in
/-- **The counit of the points of a code at its atom chart** is a member up to the atom length: the
strand cap after the atom chart (all atoms have the same trace). -/
theorem onesRow_port_mem (b : Bool) :
    CodeFamily.Carrier.onesRow (Fin (d.s b)) ∈ X.palette.ScaledMem (neutralChannelWord (d.F.shore b))
      Fin.elim0 0 Fin.elim0 (orderedProductChart (d.F.chart b) (d.F.chart b) * d.B b) emptyPacketChart := by
  have cap := X.adjoint_closed (d.strandCup_mem b)
  have h := X.palette.currentCodeMapBank_series (by convert d.pairChart_iso b) (d.code_enter b) cap
  set α := (d.D b).atomColumnLength (d.root b) with hα
  have αLive : α ≠ 0 := (d.D b).atomColumnLength_ne_zero (d.root b)
  have sq : α * α = ((d.D b).size (d.root b) : ℂ) := by
    change (Real.sqrt ((d.D b).size (d.root b) : ℝ) : ℂ) * (Real.sqrt ((d.D b).size (d.root b) : ℝ) : ℂ) = _
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have e : (coordinateCupColumn : Matrix (FineProbeLabel S T b × FineProbeLabel S T b) Unit ℂ)ᴴ * d.B b =
      α • CodeFamily.Carrier.onesRow (Fin (d.s b)) := by
    ext ⟨⟩ a
    have tr : ∑ i, (d.D b).codeAtom a i i = ((d.D b).size (d.root b) : ℂ) := by
      have t := (d.D b).codeAtom_trace a
      rw [d.one b a, mul_one, d.sizes b a (d.root b)] at t
      exact t
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, coordinateCupColumn,
      Matrix.of_apply, B, SplitExpectationModel.uniformAtomChart, SplitExpectationModel.atomColumnMatrix,
      Matrix.smul_apply, smul_eq_mul, CodeFamily.Carrier.onesRow, mul_one]
    simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum, tr, ← sq, ← mul_assoc, inv_mul_cancel₀ αLive, one_mul]
  rw [e] at h
  exact ⟨α, αLive, h⟩

variable (d) in
/-- The counit of the points of a code at its word chart, up to the atom length. -/
theorem onesRow_word_mem (b : Bool) :
    CodeFamily.Carrier.onesRow (Fin (d.s b)) ∈ X.palette.ScaledMem (shores (d.codePl b).word)
      (shores (.empty : Word (Letter X.palette))) (currents (d.codePl b).word)
      (currents (.empty : Word (Letter X.palette))) (d.codePl b).wordChart (emptyChart q) := by
  have h := ResiduePalette.scaledMem_recastCuts (d.onesRow_port_mem b) (d.codePl b).len_word rfl
    (u' := shores (d.codePl b).word) (v' := shores (.empty : Word (Letter X.palette)))
    (p' := currents (d.codePl b).word) (q' := currents (.empty : Word (Letter X.palette)))
    (A' := (d.codePl b).wordChart) (B' := emptyChart q)
    (d.codePl b).shores_word.symm (funext fun i => i.elim0) (d.codePl b).currents_word.symm
    (funext fun i => i.elim0) (Equiv.refl _) (Equiv.refl _) rfl rfl
  exact h

variable (d R hV hp pass) in
/-- **The counit of the copies is a member of the opened bank of the fine strand** (Lemma 15.16): through
the merges it is the counit of the points of the line, the strand cap after the atom chart. -/
theorem counitMat_mem (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (p : Bool) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CodeFamily.Carrier.onesRow (Fin (d.codeFamily.slotCount sort p)) :
      Matrix (Fin k × wordTy (d.codeTy sort) .empty) (Fin k × wordTy (d.codeTy sort) (.letter (.inr p))) ℂ) ∈
      (d.fineOpenedBank R hV hp pass full).mem (.letter (.inr p)) .empty := by
  have hN : OpenedCarrierData.IsBimMat
      (wordData R hV hp d.lineCar (d.line_word_pass R hV hp pass full) (.letter (.inr p)))
      (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p)))
      (codeMergeMat R p) :=
    ⟨fun A hA => codeMergeMat_left R p hA, fun T _ => codeMergeMat_right R p T⟩
  have hm : OpenedCarrierData.IsBimMat
      (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p)))
      (wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) .empty)
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CodeFamily.Carrier.onesRow (Fin (d.codeFamily.slotCount sort p))) :=
    OpenedCarrierData.isBimMat_opening (passNatural_of_hom R hV hp
      (CodeFamily.Carrier.hom_counit _ fun _ => carrierRowUnit_literal) _ _)
  have e := onesRow_mul_codeMergeMat R full p
  have u := (codeMergeMat_unitary R full p).2
  have key : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CodeFamily.Carrier.onesRow (Fin (d.codeFamily.slotCount sort p))) =
      (1 : Matrix (Fin k × Unit) (Fin k × Unit) ℂ)ᴴ *
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CodeFamily.Carrier.onesRow (Fin (d.codeFamily.slotCount sort p))) *
          codeMergeMat R p) * (codeMergeMat R p)ᴴ := by
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_assoc, u, Matrix.mul_one]
  have hc := e.trans (FrameBank.cmp_one_kron (R := R) (CodeFamily.Carrier.onesRow (Fin (d.s p)))).symm
  have hw := ResiduePalette.scaledMem_parallel
    (ResiduePalette.scaledMem_of_mem (d.lineData.frame_wire sort)) (d.onesRow_word_mem p)
  exact ⟨((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CodeFamily.Carrier.onesRow (Fin (d.codeFamily.slotCount sort p))) *
      codeMergeMat R p,
    ⟨hN.comp hm, (1 : Matrix (d.codeFamily.Tup sort) (d.codeFamily.Tup sort) ℂ) ⊗ₖ
      CodeFamily.Carrier.onesRow (Fin (d.s p)), hw, FrameBank.regular_one_kron (R := R) _, hc⟩, key⟩

variable (d R hV hp pass) in
/-- **The counit of the opened code is in the point class of the opened bank of the fine strand.** -/
theorem counit_act (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (p : Bool) :
    (d.bankPointClass R hV hp pass (d.fineOpenedBank R hV hp pass full) p).mem
      (copiesCounit (d.codeDagger R hV hp pass) (d.codePos R hV hp pass p)) := by
  refine mem_bankPointClass_of_cmp _ p _ (d.counitMat_mem R hV hp pass full p) ?_
  have i1 : d.codeWordIso R hV hp pass (.letter (.inr p)) = Iso.refl _ := rfl
  have i2 : d.codeWordIso R hV hp pass .empty = Iso.refl _ := rfl
  erw [i1, i2]
  simp only [wordTransport, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
  have hseed : ∀ a, position R hV hp (Fin (d.codeFamily.slotCount sort p)) a ≫
      OpenedCarrierData.cmpHom _ ((d.fineOpenedBank R hV hp pass full).bim (d.counitMat_mem R hV hp pass full p)) =
      (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) .empty).hom := by
    intro a
    have e1 : CodeFamily.Carrier.onesRow (Fin (d.codeFamily.slotCount sort p)) *
        posVec (Fin (d.codeFamily.slotCount sort p)) a = (1 : Matrix Unit Unit ℂ) := by
      ext ⟨⟩ ⟨⟩
      simp [CodeFamily.Carrier.onesRow, posVec, Matrix.mul_apply]
    have hw' := compPass_unitC_passesLiterally R hV hp (d.code_word_pass R hV hp pass .empty)
    rw [← e1] at hw'
    have h := OpenedCarrierData.seed_comp_cmpHom
      (D₁ := wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p)))
      (D₂ := wordData R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) .empty)
      (copies_passesLiterally R hV hp _ (posVec _ a)) (CodeFamily.Carrier.onesRow _)
      ((d.fineOpenedBank R hV hp pass full).bim (d.counitMat_mem R hV hp pass full p)) hw'
    refine h.trans ?_
    apply BimCat.mat_injective
    change Fine.unitColumns _ _ (OpenedCarrierData.seedVec _ _) = Fine.unitColumns _ _ (OpenedCarrierData.seedVec _ _)
    congr 2
  have hc := congrArg BimCat.mat (position_complete R hV hp (Fin (d.codeFamily.slotCount sort p)))
  rw [mat_sum] at hc
  simp only [BimCat.mat_comp] at hc
  have i3 : (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) (.letter (.inr p))).inv = 𝟙 _ := rfl
  erw [i3, Category.id_comp, Category.id_comp, Category.comp_id]
  apply BimCat.mat_injective
  change BimCat.mat (wordIso R hV hp (d.codeCar sort) (d.code_word_pass R hV hp pass) .empty).hom *
    BimCat.mat (∑ a, BimCat.bimMonoidalDagger.adjoint
      (position R hV hp (Fin (d.codeFamily.slotCount sort p)) a)) = _
  rw [mat_sum]
  have hs := fun a => congrArg BimCat.mat (hseed a)
  exact mul_sum_of_resolution _ (fun a => BimCat.mat (position R hV hp (Fin (d.codeFamily.slotCount sort p)) a))
    _ _ (fun a => hs a) hc

variable (d R hV hp pass) in
/-- **The unit sum of the positions is in the point class of the opened bank of the fine strand**: it
is the adjoint of the counit. -/
theorem unitSum_act (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (p : Bool) :
    (d.bankPointClass R hV hp pass (d.fineOpenedBank R hV hp pass full) p).mem
      (∑ a, d.codePos R hV hp pass p a) := by
  have h := bankPointClass_adjoint (d.fineOpenedBank R hV hp pass full) p (d.counit_act R hV hp pass full p)
  convert h using 1
  apply BimCat.mat_injective
  change BimCat.mat (∑ a, d.codePos R hV hp pass p a) =
    (BimCat.mat (∑ a, (d.codeDagger R hV hp pass).adjoint (d.codePos R hV hp pass p a)))ᴴ
  rw [mat_sum, mat_sum, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (Matrix.conjTranspose_conjTranspose _).symm

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
