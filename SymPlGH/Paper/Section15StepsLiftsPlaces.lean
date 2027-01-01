module

public import SymPlGH.Paper.Section15StepsLiftsCrossLaws

/-!
# Section 15.11, Lemma 15.45 (10a): realisable central projections act alike on the two sides of a lift

* `cableBlocks_unitC`, `adjRight_nil`: on the empty string the right action of `𝒩` is the right
  multiplication.
* `listLeft_eq_listRight_of_central`: a central element multiplies alike from the two sides.
* `listAction_balance_left_inverse`: the action map `𝒩 ⊗ X → X`, `η ⊗ x ↦ l(η) x`, is a left inverse
  of `x ↦ B (𝟙 ⊗ x)`, `B` the product over `𝒩`.
* `lift_places`: the first statement of Lemma 15.45, from (L4) and `R_{X,∅}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Opened (cableBlocks cableBlocks_succ)
open SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Algebra

variable {F : CodeFamily Bool}

/-- **The cable of the unit carrier is trivial**: its blocks are `[a = c]`. -/
theorem cableBlocks_unitC : ∀ {k : ℕ} (s : Fin k → Bool) (a c : ∀ i, F.X (s i)),
    cableBlocks (fun i => (CodeFamily.Carrier.unitC F).pass (s i)) a c = if a = c then 1 else 0
  | 0, s, a, c => by
    have : a = c := funext fun i => i.elim0
    simp [cableBlocks, this]
  | k + 1, s, a, c => by
    rw [cableBlocks_succ, CodeFamily.Carrier.unitC_block,
      cableBlocks_unitC (fun i : Fin k => s i.succ) (fun i : Fin k => a i.succ) (fun i : Fin k => c i.succ)]
    have e : a = c ↔ a 0 = c 0 ∧ (fun i : Fin k => a i.succ) = fun i : Fin k => c i.succ := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        exact congrFun ht j
    by_cases h0 : a 0 = c 0 <;> by_cases ht : (fun i : Fin k => a i.succ) = fun i : Fin k => c i.succ <;>
      simp [e, h0, ht]

variable {N : ℕ} (sort : Fin N → Bool)

/-- **On the empty string the right action is the right multiplication.** -/
theorem adjRight_unitC (η : F.Tup sort → ℂ) :
    adjRight F sort (CodeFamily.Carrier.unitC F) η = listRight F sort η ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
  ext ⟨g, u⟩ ⟨g', u'⟩
  have hu : u = u' := Subsingleton.elim _ _
  subst hu
  simp only [adjRight, rightActM, Matrix.of_apply, Matrix.conjTranspose_apply, CodeFamily.framePassage,
    Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, listRight, rightMulM]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  rw [Finset.sum_eq_single s]
  · change star (cableBlocks (fun i => (CodeFamily.Carrier.unitC F).pass (sort i)) s s u u) * η s = η s
    rw [cableBlocks_unitC]; simp
  · intro b _ hb
    change star (cableBlocks (fun i => (CodeFamily.Carrier.unitC F).pass (sort i)) b s u u) * η b = 0
    rw [cableBlocks_unitC]; simp [hb]
  · simp

/-- **A central element multiplies alike from the two sides.** -/
theorem listLeft_eq_listRight_of_central (y : F.Tup sort → ℂ)
    (hy : ∀ η, F.frameProd sort y η = F.frameProd sort η y) : listLeft F sort y = listRight F sort y := by
  refine leftMulM_eq_rightMulM _ _ fun k b => ?_
  have h := congrFun (hy (Pi.single b 1)) k
  simp only [CodeFamily.frameProd, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ite_mul, zero_mul] at h
  rw [Finset.sum_comm] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

variable {L : Type} [Fintype L] [DecidableEq L]

/-- The insertion `x ↦ 𝟙 ⊗ x` of `X` into `𝒩 ⊗ X`. -/
def onesFirst : Matrix (F.Tup sort × L) L ℂ := Matrix.of fun p x => if p.2 = x then 1 else 0

/-- The insertion `x ↦ x ⊗ 𝟙` of `X` into `X ⊗ 𝒩`. -/
def onesSecond : Matrix (L × F.Tup sort) L ℂ := Matrix.of fun p x => if p.1 = x then 1 else 0

/-- The action map `𝒩 ⊗ X → X`, `η ⊗ x ↦ l(η) x`. -/
def actionMap (l : (F.Tup sort → ℂ) → Matrix L L ℂ) : Matrix L (F.Tup sort × L) ℂ :=
  Matrix.of fun x p => l (Pi.single p.1 1) x p.2

theorem kron_one_onesFirst (A : Matrix L L ℂ) :
    ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ A) * onesFirst sort = onesFirst sort * A := by
  ext ⟨g, x⟩ x'
  simp [onesFirst, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem kron_one_onesSecond (A : Matrix L L ℂ) :
    (A ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) * onesSecond sort = onesSecond sort * A := by
  ext ⟨x, g⟩ x'
  simp [onesSecond, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem listRight_single_rowSum (a g : F.Tup sort) :
    ∑ g', listRight F sort (Pi.single a 1) g g' = if g = a then 1 else 0 := by
  simp only [listRight, rightMulM, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact F.frame_unit_mul sort g a

theorem actionMap_kron_onesFirst (l : (F.Tup sort → ℂ) → Matrix L L ℂ) (a b : F.Tup sort) :
    actionMap sort l * (listRight F sort (Pi.single a 1) ⊗ₖ l (Pi.single b 1)) * onesFirst sort =
      l (Pi.single a 1) * l (Pi.single b 1) := by
  ext x x'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [onesFirst, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, actionMap, Matrix.of_apply, Matrix.kroneckerMap_apply]
  have e : ∀ g2 y, ∑ g, l (Pi.single g2 1) x y * (listRight F sort (Pi.single a 1) g2 g * l (Pi.single b 1) y x') =
      l (Pi.single g2 1) x y * l (Pi.single b 1) y x' * if g2 = a then 1 else 0 := by
    intro g2 y
    rw [← listRight_single_rowSum sort a g2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_comm, Finset.sum_eq_single a]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [e]; simp
  · intro g2 _ hg
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [e]; simp [hg]
  · simp

/-- **The action map is a left inverse of `x ↦ B (𝟙 ⊗ x)`.** -/
theorem listAction_balance_left_inverse (l : (F.Tup sort → ℂ) → Matrix L L ℂ) (hl : IsLeftActionOf sort l) :
    actionMap sort l * balanceWith sort (listRight F sort) l * onesFirst sort = 1 := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    actionMap_kron_onesFirst]
  have e : ∀ p : F.Tup sort × F.Tup sort, l (Pi.single p.1 1) * l (Pi.single p.2 1) =
      ∑ z, F.frameMul sort z p • l (Pi.single z 1) := by
    intro p
    rw [← hl.mul, frameProd_single, hl.expand]
  simp only [e, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, coUnit_prod, one_smul]
  rw [← hl.unit, hl.expand (F.frameUnit sort)]
  simp [CodeFamily.frameUnit]

end Algebra


section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}

theorem emptyIns_iso :
    (emptyIns (M := M) (sort := sort) (q := q))ᴴ * emptyIns (M := M) (sort := sort) (q := q) = 1 := by
  ext η η'
  simp only [emptyIns, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, Matrix.one_apply]
  have hc : Fintype.card (strType q []) = 1 := Fintype.card_unit
  by_cases h : η = η' <;> simp [h, eq_comm, hc]

/-- **Lemma 15.45, first statement: every realisable central projection acts in the same way from the
left and from the right on the lift**, by the projection rule (L4) for the empty string, where the
passage `R_{X,∅}` is the identity of `X^♮`. -/
theorem lift_places {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLift (pc := pc) Xo cX) (hL4 : rule_L4 Y) (hR0 : liftPassage_empty_statement Y)
    (y : CodeFamily.Tup (shoreFamily M) sort → ℂ) (hy : RealisableCentralProjection M sort y) :
    Y.Λ.bim.l y = Y.Λ.bim.r y := by
  obtain ⟨hcen, hidem, -, hreal⟩ := hy
  obtain ⟨-, -, hRl, hRr, -⟩ := Y.isPass []
  set R := Y.R [] with hRdef
  set ι := emptyIns (M := M) (sort := sort) (q := q) with hι
  set l := Y.Λ.bim.l
  set r := Y.Λ.bim.r
  have hLR := listLeft_eq_listRight_of_central sort y hcen
  have hEr : adjLeft (Y := strType q []) (shoreFamily M) sort y =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) y := by
    change listLeft (shoreFamily M) sort y ⊗ₖ (1 : Matrix Unit Unit ℂ) =
      adjRight (shoreFamily M) sort (CodeFamily.Carrier.unitC (shoreFamily M)) y
    rw [adjRight_unitC, hLR]
  have hrel : relRule Y [] (adjLeft (Y := strType q []) (shoreFamily M) sort y) := by
    refine hL4 [] _ hreal ?_ fun η => ⟨?_, adjLeft_adjRight_comm _ _ _ _ _⟩
    · rw [← adjLeft_mul, hidem]
    · rw [← adjLeft_mul, ← adjLeft_mul, hcen η]
  have hrel' : (adjLeft (Y := strType q []) (shoreFamily M) sort y ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * R =
      R * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) y) := by
    rw [← hEr]; exact hrel.symm
  have hRl' : R * (l y ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [])
      (CodeFamily.Tup (shoreFamily M) sort × strType q []) ℂ)) =
      (adjLeft (Y := strType q []) (shoreFamily M) sort y ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * R := hRl y
  have hRr' : R * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) y) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [])
        (CodeFamily.Tup (shoreFamily M) sort × strType q []) ℂ) ⊗ₖ r y) * R := hRr y
  have hW : R * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ι) * onesSecond (F := shoreFamily M) (L := Y.Λ.L) sort * l y =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [])
        (CodeFamily.Tup (shoreFamily M) sort × strType q []) ℂ) ⊗ₖ r y) *
        (R * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ι) * onesSecond (F := shoreFamily M) (L := Y.Λ.L) sort) := by
    rw [Matrix.mul_assoc, ← kron_one_onesSecond, ← Matrix.mul_assoc, Matrix.mul_assoc R,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      show l y ⊗ₖ ι = (l y ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [])
        (CodeFamily.Tup (shoreFamily M) sort × strType q []) ℂ)) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ι) by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
      ← Matrix.mul_assoc, hRl', hrel', hRr']
    simp only [Matrix.mul_assoc]
  have h0 : R * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ ι) * onesSecond (F := shoreFamily M) (L := Y.Λ.L) sort =
      (ι ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) l * onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort :=
    hR0
  rw [h0] at hW
  have hcomm : ∀ η, r y * l η = l η * r y := fun η => (Y.Λ.bim.comm η y).symm
  have hW' : (ι ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) l *
      onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort * l y =
      (ι ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) l *
      onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort * r y := by
    rw [hW, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      show ι ⊗ₖ r y = (ι ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) (CodeFamily.Tup (shoreFamily M) sort) ℂ) ⊗ₖ r y) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      Matrix.mul_assoc _ ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort) (CodeFamily.Tup (shoreFamily M) sort) ℂ) ⊗ₖ r y),
      balanceWith_commute_right hcomm, Matrix.mul_assoc, Matrix.mul_assoc, kron_one_onesFirst]
    simp only [Matrix.mul_assoc]
  have hV : (actionMap (F := shoreFamily M) sort l * (ιᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ))) *
      ((ι ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) l * onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ιᴴ ⊗ₖ _), ← Matrix.mul_assoc (ιᴴ ⊗ₖ _), ← Matrix.mul_kronecker_mul,
      emptyIns_iso, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_mul, ← Matrix.mul_assoc]
    exact listAction_balance_left_inverse sort l Y.Λ.bim.isLeftActionOf
  calc l y = (actionMap (F := shoreFamily M) sort l * (ιᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ))) *
        ((ι ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) l *
          onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort) * l y := by rw [hV, Matrix.one_mul]
    _ = (actionMap (F := shoreFamily M) sort l * (ιᴴ ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ))) *
        ((ι ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) l *
          onesFirst (F := shoreFamily M) (L := Y.Λ.L) sort) * r y := by rw [Matrix.mul_assoc _ _ (l y), hW', ← Matrix.mul_assoc]
    _ = r y := by rw [hV, Matrix.one_mul]

end Shores

end SymPlGH.Paper.Section15Steps
