module

public import SymPlGH.Paper.Section15StepsLegCupFacts
public import SymPlGH.Paper.Section13AdjoiningNumbering

/-!
# Section 15.11: the caps of a leg commute with the two actions of the list algebra

The coarse classes pass the cups of a leg (Lemma 15.32, second remark): the caps of `Vᵛ V` and of
`V Vᵛ` are natural maps of carriers onto the unit, and a natural map of carriers commutes with the right
action of the list algebra on a wire with lists adjoined.

* `adjRight_carrierHom`: `(1 ⊗ f) r(η) = r(η) (1 ⊗ f)` for a natural map `f`.
* `capActs`: the statement `capActs_statement`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section CarrierHom

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The cable of the blocks of two carriers is intertwined by a map that intertwines every block.** -/
theorem cableBlocks_intertwine : ∀ {k : ℕ} {C : Fin k → Type} [∀ i, Fintype (C i)]
    (pP : ∀ i, Matrix (X × C i) (C i × X) ℂ) (pQ : ∀ i, Matrix (Y × C i) (C i × Y) ℂ) (f : Matrix Y X ℂ)
    (_ : ∀ i a b, passageBlock (pQ i) a b * f = f * passageBlock (pP i) a b) (v w : ∀ i, C i),
    SymPlGH.Evaluation.Odd.Opened.cableBlocks pQ v w * f = f * SymPlGH.Evaluation.Odd.Opened.cableBlocks pP v w
  | 0, _, _, pP, pQ, f, _, v, w => by
    simp [SymPlGH.Evaluation.Odd.Opened.cableBlocks]
  | k + 1, C, _, pP, pQ, f, h, v, w => by
    rw [SymPlGH.Evaluation.Odd.Opened.cableBlocks_succ, SymPlGH.Evaluation.Odd.Opened.cableBlocks_succ,
      Matrix.mul_assoc, cableBlocks_intertwine (fun i => pP i.succ) (fun i => pQ i.succ) f (fun i => h i.succ),
      ← Matrix.mul_assoc, h, Matrix.mul_assoc]

/-- **A natural map of carriers commutes with the right action of the list algebra**:
`(1 ⊗ f) r(η) = r(η) (1 ⊗ f)` on wires with lists adjoined. -/
theorem adjRight_carrierHom {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) (P : F.Carrier X)
    (Q : F.Carrier Y) (f : Matrix Y X ℂ) (hf : Carrier.Hom P Q f) (η : F.Tup sort → ℂ) :
    ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ f) * adjRight F sort P η =
      adjRight F sort Q η * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ f) := by
  have hb : F.framePassage Q sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) * F.framePassage P sort :=
    (matrixCarrierNaturality_iff_block (F.framePassage P sort) (F.framePassage Q sort) f).2 fun v w =>
      cableBlocks_intertwine (fun i => P.pass (sort i)) (fun i => Q.pass (sort i)) f
        (fun i a b => hf (sort i) a b) v w
  have uP := CodeFamily.cablePass_unitary (fun i => P.pass (sort i)) (fun i => P.magic (sort i))
  have uQ := CodeFamily.cablePass_unitary (fun i => Q.pass (sort i)) (fun i => Q.magic (sort i))
  have nat : ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ f) * (F.framePassage P sort)ᴴ =
      (F.framePassage Q sort)ᴴ * (f ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) := by
    calc ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ f) * (F.framePassage P sort)ᴴ
        = (F.framePassage Q sort)ᴴ * (F.framePassage Q sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ f)) *
            (F.framePassage P sort)ᴴ := by
          rw [← Matrix.mul_assoc, uQ.2, Matrix.one_mul]
      _ = (F.framePassage Q sort)ᴴ * (f ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) := by
          rw [hb, Matrix.mul_assoc, Matrix.mul_assoc, uP.1, Matrix.mul_one]
  exact SymPlGH.Paper.AdjoiningNumbering.rightActM_carrierMap (F.frameMul sort) _ _ f nat η

theorem adjLeft_kron_comm {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) (f : Matrix Y X ℂ)
    (η : F.Tup sort → ℂ) :
    ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ f) * adjLeft (Y := X) F sort η =
      adjLeft (Y := Y) F sort η * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ f) := by
  rw [adjLeft, adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]

end CarrierHom

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- The cap of `Vᵛ V` on the string `Vᵛ V ∅`. -/
def legCapVec (q : ℕ) : Matrix Unit (Fin q × (Fin q × Unit)) ℂ :=
  Matrix.of fun _ t => if t.1 = t.2.1 then 1 else 0

theorem legCapVec_eq :
    legCapVec q = (Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) *
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.rightUnitorMat (Fin q)) := by
  ext u ⟨x, y, v⟩
  simp only [legCapVec, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, Carrier.rightUnitorMat, Carrier.onesRow, Matrix.conjTranspose_apply, coordinateCopy,
    one_mul, Prod.mk.injEq]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : x = y <;> simp [h, eq_comm]

theorem cap_eq (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool) :
    cap M sort = (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) _ ℂ) ⊗ₖ legCapVec q := by
  ext ⟨z, u⟩ ⟨z', t⟩
  simp only [cap, cupMap, insertVec, legCupVec, legCapVec, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply, id]
  erw [Matrix.kroneckerMap_apply]
  by_cases h : z' = z
  · subst h; simp [apply_ite star, Matrix.one_apply]; rfl
  · simp [h, Ne.symm h, Matrix.one_apply]

theorem cap'_eq (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool) :
    cap' M sort = (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) _ ℂ) ⊗ₖ legCapVec q := by
  ext ⟨z, u⟩ ⟨z', t⟩
  simp only [cap', cupMap', insertVec, legCupVec, legCapVec, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply, id]
  erw [Matrix.kroneckerMap_apply]
  by_cases h : z' = z
  · subst h; simp [apply_ite star, Matrix.one_apply]; rfl
  · simp [h, Ne.symm h, Matrix.one_apply]

theorem legCap_hom (M : pair.ShoreMatrices C finite charts) :
    Carrier.Hom ((shoreKindCharts M).strCarrier [false, true]) ((shoreKindCharts M).strCarrier []) (legCapVec q) := by
  rw [legCapVec_eq]
  exact (Carrier.Hom.kron (Carrier.Hom.id M.Lv) (Carrier.hom_rightUnitor M.L1)).comp M.cap_hom

theorem legCap'_hom (M : pair.ShoreMatrices C finite charts) :
    Carrier.Hom ((shoreKindCharts M).strCarrier [true, false]) ((shoreKindCharts M).strCarrier []) (legCapVec q) := by
  have h := M.cup_hom.adjoint
  rw [conjTranspose_mul, conjTranspose_conjTranspose] at h
  rw [legCapVec_eq]
  exact (Carrier.Hom.kron (Carrier.Hom.id M.L1) (Carrier.hom_rightUnitor M.Lv)).comp h

/-- **The caps of a leg commute with the two actions of the list algebra** (the coarse classes pass the
cups of a leg, Lemma 15.32, second remark). -/
theorem capActs (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool) :
    capActs_statement M sort := by
  refine ⟨fun η => ⟨?_, ?_⟩, fun η => ⟨?_, ?_⟩⟩
  · rw [cap_eq]; exact adjLeft_kron_comm sort _ η
  · rw [cap_eq]; exact adjRight_carrierHom sort _ _ _ (legCap_hom M) η
  · rw [cap'_eq]; exact adjLeft_kron_comm sort _ η
  · rw [cap'_eq]; exact adjRight_carrierHom sort _ _ _ (legCap'_hom M) η

end SymPlGH.Paper.Section15Steps
