module

public import SymPlGH.Paper.Section15StepsBundlesStringPassAppend
public import SymPlGH.Paper.Section15BundlesPairLegsSuccessive
public import SymPlGH.Paper.Section15BundlesKeptPassages
public import SymPlGH.Paper.Section15BundlesHostStrings
public import SymPlGH.Evaluation.Odd.Codes.PassReindex

/-!
# Section 15.11, Lemma 15.57: the passage of a bundle through a string of legs, leg by leg

By (L1) the passage `R̲_{X,b T}` of the bundle through a string with a first leg `b` is the successive passage through
the leg and then the rest of the string (`bundlePass_cons`). So, for a family of passages through the legs of the
letters `W`, `Wᵛ` of the cell, the cable of the passages through the charged letters of a list is the passage through
its string of legs, on the coordinates of the string (`listCable_wireKept_of_cons`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Cons

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  (hM : MixedLiteral (shoreFamily M)) {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ} {Xo : Type}
  [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}
  (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)

include hM in
/-- **The bundle passes a string with a first leg by the leg and then the rest** (Lemma 15.57, by (L1)). -/
theorem bundlePass_cons (hL1 : rule_L1 Y) (b : Bool) (T : List Bool) :
    bundlePass Y (b :: T) =
      successiveCarrierPassage (reindexCarrierPassage (legEquiv b) (bundlePass Y [b])) (bundlePass Y T) := by
  show bundlePass Y ([b] ++ T) = _
  rw [bundlePass_append hM Y hL1 [b] T, successiveCarrierPassage_eq_kron]
  ext ⟨⟨x, t⟩, u⟩ ⟨u', ⟨x', t'⟩⟩
  simp only [bundleAppendPass, submatrix_apply, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, reindexCarrierPassage, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, legEquiv,
    Equiv.coe_fn_mk, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, strAppendEquiv, Equiv.trans_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  rfl

include hM in
/-- **The bundle passes the empty string by the exchange** (Lemma 15.57, by (L1)): the passage is a unitary
idempotent. -/
theorem bundlePass_nil (hL1 : rule_L1 Y) :
    bundlePass Y [] = coordinateCodeExchange (D := Y.Λ.L) (X := strType q []) := by
  set A : Matrix Y.Λ.L Y.Λ.L ℂ := Matrix.of fun h h' => bundlePass Y [] ((), h) (h', ())
  have happ := bundlePass_append hM Y hL1 [] []
  have hAA : A * A = A := by
    ext h h'
    have e := congrFun (congrFun happ ((), h)) (h', ())
    change bundlePass Y [] ((), h) (h', ()) = _ at e
    simp only [bundleAppendPass, submatrix_apply, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, strAppendEquiv,
      Fintype.sum_unique] at e
    have hu : ∀ (a b : Unit), (a = b) = True := fun _ _ => by simp
    simp only [hu, ite_true, one_mul, mul_one] at e
    simp only [A, Matrix.mul_apply, Matrix.of_apply]
    rw [e]
    refine Finset.sum_congr rfl fun x _ => ?_
    rfl
  have hU := (bundlePass_unitary hM Y []).1
  have hAu : Aᴴ * A = 1 := by
    ext h h'
    have e := congrFun (congrFun hU (h, ())) (h', ())
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_unique, Prod.mk.injEq, and_true] at e
    simp only [A, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    exact e
  have h1 : A = 1 := by
    calc A = (Aᴴ * A) * A := by rw [hAu, Matrix.one_mul]
      _ = Aᴴ * (A * A) := Matrix.mul_assoc _ _ _
      _ = 1 := by rw [hAA, hAu]
  ext ⟨⟨⟩, h⟩ ⟨h', ⟨⟩⟩
  have e := congrFun (congrFun h1 h) h'
  simp only [A, Matrix.of_apply] at e
  rw [e]
  simp [coordinateCodeExchange, Matrix.one_apply]

end Cons

section Lists

variable {q period : ℕ} {H : Type} [Fintype H] [DecidableEq H]

theorem reindexCarrierPassage_refl {A U : Type} (p : Matrix (A × U) (U × A) ℂ) :
    reindexCarrierPassage (Equiv.refl A) p = p := by
  ext ⟨a, u⟩ ⟨u', a'⟩
  rfl

/-- **The cable through the charged letters of a list of the cell is the passage through its string of legs**, when
the passage through a letter is the passage through its leg and the passage through a string is made leg by leg. -/
theorem listCable_wireKept_of_cons (Q : Fin (Charged.dLetters period) → Matrix (Fin q × H) (H × Fin q) ℂ)
    (Rb : ∀ T : List Bool, Matrix (strType q T × H) (H × strType q T) ℂ)
    (hQ : ∀ b, Q (shoreDLetter period (wireLetter b)) = reindexCarrierPassage (legEquiv (!b)) (Rb [!b]))
    (hcons : ∀ b T, Rb (b :: T) = successiveCarrierPassage (reindexCarrierPassage (legEquiv b) (Rb [b])) (Rb T))
    (hnil : Rb [] = coordinateCodeExchange (D := H) (X := strType q [])) :
    ∀ l : List Bool, listCable Q (wireKept period l) =
      reindexCarrierPassage (keptStrEquiv (q := q) period l).symm (Rb (cellLegs l))
  | [] => by
    show (coordinateCodeExchange : Matrix (Unit × H) (H × Unit) ℂ) =
      reindexCarrierPassage (Equiv.refl Unit).symm (Rb [])
    rw [hnil]
    rfl
  | b :: l => by
    show successiveCarrierPassage (Q (shoreDLetter period (wireLetter b))) (listCable Q (wireKept period l)) = _
    rw [hQ, listCable_wireKept_of_cons Q Rb hQ hcons hnil l]
    show _ = reindexCarrierPassage (keptStrEquiv period (b :: l)).symm (Rb ((!b) :: cellLegs l))
    rw [hcons (!b) (cellLegs l), ← reindexCarrierPassage_refl (reindexCarrierPassage (legEquiv (!b)) (Rb [!b])),
      successiveCarrierPassage_reindexCarriers]
    rfl

end Lists

end SymPlGH.Paper.Section15Steps
