module

public import SymPlGH.Paper.Section15StepsNumberingsLemma
public import SymPlGH.Paper.Section15StepsLiftsReadout
public import SymPlGH.Paper.Section15StepsLiftsRuleL3Concrete
public import SymPlGH.Paper.Section15StepsLiftsYBConcrete
public import SymPlGH.Paper.Section15StepsLiftsInverseConcreteFinal
public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsConcrete

/-!
# Section 15.11, Lemma 15.60 in full: every statement of Steps 7 to 11 for the restrictions to the numberings

With `P_T = P ⊗ 1` the projection onto the numberings on `𝒩 ⊗ T` and `P_X = l(p)` its action on a lift, the
restriction of a relation of Steps 7 to 11 is the relation with the projection inserted on every free boundary.
Since every map of those steps commutes with the projection, the restriction of each side is a map between the
restricted boundaries (`Pout A = A Pin`), and the two restricted sides agree:

* `rule_L1_numbered`, `rule_L1_numbered_of`: (L1) for the restrictions;
* `rule_L2_numbered`, `rule_L2_numbered_of`: (L2) for the restrictions: the lift of a map of `𝔉₀` and of its adjoint
  carries `P_X` to `P_{X'}`, and the restricted passages commute with the restricted lift;
* `rule_L3_numbered`, `rule_L3_numbered_of`: (L3) for the restrictions: `P_X p_c X^♮ = P p_c 𝒩 ⊗ X`;
* `liftSymm_numbered`, `liftSymm_numbered_of`: (15.liftsymm) for the restrictions;
* `liftYB_numbered`, `liftYB_numbered_of`: (15.liftyb) for the restrictions;
* `numPlace_mul_numTheta`, `numberings_summand_cut`: **the term of the sum at `c`, cut by the place `p_c`, is
  `P p_c 𝒩 ⊗ X`, the object itself** ((L3) for the bundle at the place of `𝒪`);
* `liftYB_eq`, `liftYB_restricted`, `liftYB_restricted_of`: the Yang–Baxter relation and its restriction;
* `numberings_lemma_full`: **Lemma 15.60**, all its parts conjoined;
* `numberings_relations_hold`, `numberings_lemma_full'`: at the passages of Lemma 15.39, under the hypotheses of
  Lemmas 15.48 and 15.49, the restrictions of (L1), (L2), (15.liftsymm) and (15.liftyb) hold.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Codes (slotPoint)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Reindex

/-- `A ⊗ 1_{B × C} = ((A ⊗ 1_B) ⊗ 1_C)` read through the associativity of the product. -/
theorem kron_one_prod_eq {A A' B C : Type} [DecidableEq B] [DecidableEq C] (X : Matrix A A' ℂ) :
    X ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ) =
      ((X ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix C C ℂ)).submatrix (Equiv.prodAssoc A B C).symm
        (Equiv.prodAssoc A' B C).symm := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hb : b = b' <;> by_cases hc : c = c' <;> simp [hb, hc]

end Reindex

section Slots

variable {F : CodeFamily Bool} {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ} (R : F.SlotResolution sort k)

theorem slotRight_mul_ne {c c' : F.Pt} (i : Fin (n + 2)) (h : c ≠ c') : R.slotRight c i * R.slotRight c' i = 0 := by
  rw [R.slotRight_mul_slotRight, R.compSlotImage_mul_slot, if_neg (Ne.symm h)]
  ext a b
  simp [mul_insertRightUnit_apply]

/-- **The place projection of the numberings cuts `Θ_c` to the labels of the place**:
`(p_c ⊗ 1) Θ_c = p_c ⊗ l(e_{(a, b)})`. -/
theorem numPlace_mul_numTheta (hM : MixedLiteral F) {L : Type} [Fintype L] [DecidableEq L]
    (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L) (a : F.X false) (b : F.X true)
    (l r : Fin (n + 2)) :
    (numPlace R a b l r ⊗ₖ (1 : Matrix L L ℂ)) * numTheta R B l r = numPlace R a b l r ⊗ₖ B.l (bundlePoint a b) := by
  have term : ∀ (a' : F.X false) (b' : F.X true),
      (numPlace R a b l r ⊗ₖ (1 : Matrix L L ℂ)) *
          ((R.slotRight ⟨true, b'⟩ r * R.slotRight ⟨false, a'⟩ l) ⊗ₖ B.l (bundlePoint a' b')) =
        if a' = a ∧ b' = b then numPlace R a b l r ⊗ₖ B.l (bundlePoint a b) else 0 := by
    intro a' b'
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    by_cases h : a' = a ∧ b' = b
    · obtain ⟨rfl, rfl⟩ := h
      rw [if_pos ⟨rfl, rfl⟩]
      have hi := numPlace_idem R hM a' b' l r
      unfold numPlace at hi ⊢
      rw [hi]
    · rw [if_neg h]
      have hm : numPlace R a b l r * (R.slotRight ⟨true, b'⟩ r * R.slotRight ⟨false, a'⟩ l) =
          R.slotRight ⟨true, b⟩ r * R.slotRight ⟨true, b'⟩ r *
            (R.slotRight ⟨false, a⟩ l * R.slotRight ⟨false, a'⟩ l) := by
        unfold numPlace
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.slotRight ⟨false, a⟩ l), slotRight_comm_mixed R hM a b' l r]
        simp only [Matrix.mul_assoc]
      rw [hm]
      by_cases ha : a' = a
      · have hb : b' ≠ b := fun hb => h ⟨ha, hb⟩
        have hne : (⟨true, b⟩ : F.Pt) ≠ ⟨true, b'⟩ := fun e => hb (eq_of_heq (Sigma.mk.inj_iff.mp e).2).symm
        rw [slotRight_mul_ne R r hne, Matrix.zero_mul, Matrix.zero_kronecker]
      · have hne : (⟨false, a⟩ : F.Pt) ≠ ⟨false, a'⟩ := fun e => ha (eq_of_heq (Sigma.mk.inj_iff.mp e).2).symm
        rw [slotRight_mul_ne R l hne, Matrix.mul_zero, Matrix.zero_kronecker]
  rw [numTheta, Matrix.mul_sum]
  simp only [Matrix.mul_sum, term]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb; simp [hb]
    · simp
  · intro a' _ ha
    exact Finset.sum_eq_zero fun b' _ => by simp [ha]
  · simp

end Slots

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

section Relations

variable {M} {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ} (R : (shoreFamily M).SlotResolution sort k)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Fo" => shoreFamily M

/-- The passage of a lift commutes with the projections: `(P_T ⊗ 1) R_{X,T} = R_{X,T} (P_X ⊗ 1)`. -/
theorem liftPassage_numProj_left {pc : G → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (halike : Y.Λ.bim.l (numUnit R) = Y.Λ.bim.r (numUnit R))
    (T : List Bool) :
    ((numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T =
      Y.R T * (Y.Λ.bim.l (numUnit R) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
  obtain ⟨h1, h2⟩ := liftPassage_numUnit R Y.Λ T (Y.isPass T) halike
  rw [← h2, h1]

/-- The product `X^♮ ⊗_𝒩 (𝒩 ⊗ T) ⊗_𝒩 (𝒩 ⊗ T')` commutes with the projection `P_X ⊗ 1`. -/
theorem liftDom_numProj {pc : G → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (T T' : List Bool) :
    (Y.Λ.bim.l (numUnit R) ⊗ₖ (1 : Matrix ((G × strType q T) × (G × strType q T'))
        ((G × strType q T) × (G × strType q T')) ℂ)) * liftDom Y T T' =
      liftDom Y T T' * (Y.Λ.bim.l (numUnit R) ⊗ₖ (1 : Matrix ((G × strType q T) × (G × strType q T'))
        ((G × strType q T) × (G × strType q T')) ℂ)) := by
  set PY := Y.Λ.bim.l (numUnit R)
  have hb := balanceWith_commute_left (sort := sort) (rX := Y.Λ.bim.r) (lX' := adjLeft (Y := strType q T) Fo sort)
    (A := PY) (fun η => Y.Λ.bim.comm (numUnit R) η)
  have hk := kron_one_prod_eq (B := G × strType q T) (C := G × strType q T') PY
  have h1 : (PY ⊗ₖ (1 : Matrix ((G × strType q T) × (G × strType q T')) ((G × strType q T) × (G × strType q T')) ℂ)) *
      (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) Fo sort) ⊗ₖ
        (1 : Matrix (G × strType q T') (G × strType q T') ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm =
      (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) Fo sort) ⊗ₖ
        (1 : Matrix (G × strType q T') (G × strType q T') ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm *
      (PY ⊗ₖ (1 : Matrix ((G × strType q T) × (G × strType q T')) ((G × strType q T) × (G × strType q T')) ℂ)) := by
    rw [hk, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, hb, Matrix.one_mul]
  have h2 : (PY ⊗ₖ (1 : Matrix ((G × strType q T) × (G × strType q T')) ((G × strType q T) × (G × strType q T')) ℂ)) *
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ balanceWith sort (adjRight Fo sort ((shoreKindCharts M).strCarrier T))
        (adjLeft (Y := strType q T') Fo sort)) =
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ balanceWith sort (adjRight Fo sort ((shoreKindCharts M).strCarrier T))
        (adjLeft (Y := strType q T') Fo sort)) *
      (PY ⊗ₖ (1 : Matrix ((G × strType q T) × (G × strType q T')) ((G × strType q T) × (G × strType q T')) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  unfold liftDom
  rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, Matrix.mul_assoc]

/-- **(L1) for the restrictions to the numberings**: with `P_{T T'} ⊗ 1` on the target and `P_X ⊗ 1` on the source,
the two sides of (L1) agree after restriction, and each restricted side is the side followed and preceded by the
projection. -/
def rule_L1_numbered {pc : G → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) : Prop :=
  ∀ T T' : List Bool,
    let Pout := (numProj R ⊗ₖ (1 : Matrix (strType q (T ++ T')) (strType q (T ++ T')) ℂ)) ⊗ₖ
      (1 : Matrix Y.Λ.L Y.Λ.L ℂ)
    let Pin := Y.Λ.bim.l (numUnit R) ⊗ₖ (1 : Matrix ((G × strType q T) × (G × strType q T'))
      ((G × strType q T) × (G × strType q T')) ℂ)
    let lhs := (strConcat (shoreKindCharts M) sort T T' ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix id
        (Equiv.prodAssoc (G × strType q T) (G × strType q T') Y.Λ.L).symm *
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Y.R T').submatrix id
        (Equiv.prodAssoc (G × strType q T) Y.Λ.L (G × strType q T')) *
      (Y.R T ⊗ₖ (1 : Matrix (G × strType q T') (G × strType q T') ℂ)).submatrix id
        (Equiv.prodAssoc Y.Λ.L (G × strType q T) (G × strType q T')).symm *
      liftDom Y T T'
    let rhs := Y.R (T ++ T') * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ strConcat (shoreKindCharts M) sort T T') *
      liftDom Y T T'
    Pout * lhs = Pout * rhs ∧ Pout * rhs = rhs * Pin ∧ Pout * lhs = lhs * Pin ∧ lhs * Pin = rhs * Pin

theorem rule_L1_numbered_of {pc : G → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (hL1 : rule_L1 Y)
    (halike : Y.Λ.bim.l (numUnit R) = Y.Λ.bim.r (numUnit R)) : rule_L1_numbered R Y := by
  intro T T'
  have e := hL1 T T'
  have hR := liftPassage_numProj_left R Y halike (T ++ T')
  have hD := liftDom_numProj R Y T T'
  have hc : (Y.Λ.bim.l (numUnit R) ⊗ₖ (1 : Matrix (G × strType q (T ++ T')) (G × strType q (T ++ T')) ℂ)) *
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ strConcat (shoreKindCharts M) sort T T') =
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ strConcat (shoreKindCharts M) sort T T') *
      (Y.Λ.bim.l (numUnit R) ⊗ₖ (1 : Matrix ((G × strType q T) × (G × strType q T'))
        ((G × strType q T) × (G × strType q T')) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have hrhs : ((numProj R ⊗ₖ (1 : Matrix (strType q (T ++ T')) (strType q (T ++ T')) ℂ)) ⊗ₖ
      (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
      (Y.R (T ++ T') * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ strConcat (shoreKindCharts M) sort T T') * liftDom Y T T') =
      Y.R (T ++ T') * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ strConcat (shoreKindCharts M) sort T T') * liftDom Y T T' *
      (Y.Λ.bim.l (numUnit R) ⊗ₖ (1 : Matrix ((G × strType q T) × (G × strType q T'))
        ((G × strType q T) × (G × strType q T')) ℂ)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hR, Matrix.mul_assoc (Y.R (T ++ T')), hc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ (liftDom Y T T'), hD, ← Matrix.mul_assoc]
  simp only
  rw [e]
  exact ⟨rfl, hrhs, hrhs, rfl⟩

/-- **(L2) for the restrictions to the numberings**: the lift `f^♮` of every map of `𝔉₀`, and the lift of its
adjoint, carries the projection `P_X` to `P_{X'}`; restricted, it commutes with the passages through every string. -/
def rule_L2_numbered {pc : G → ℂ} {d : FineCodeData M.X S.charts.right S.charts.left}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {X X' : GradeZeroRange M d sort pc FP} (Y : Lifted X) (Y' : Lifted X') : Prop :=
  ∀ f fl, F0Map X X' f → IsLiftOf Y Y' f fl →
    fl * Y.Λ.bim.l (numUnit R) = Y'.Λ.bim.l (numUnit R) * fl ∧
    flᴴ * Y'.Λ.bim.l (numUnit R) = Y.Λ.bim.l (numUnit R) * flᴴ ∧
    ∀ T : List Bool,
      ((numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) *
          (Y'.R T * (fl ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) =
        ((numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) *
          (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ fl) * Y.R T) ∧
      ((numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) *
          (Y'.R T * (fl ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) =
        Y'.R T * (fl ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
          (Y.Λ.bim.l (numUnit R) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))

theorem rule_L2_numbered_of {pc : G → ℂ} {d : FineCodeData M.X S.charts.right S.charts.left}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {X X' : GradeZeroRange M d sort pc FP} (Y : Lifted X) (Y' : Lifted X') (hL2 : rule_L2 Y Y')
    (halike' : Y'.Λ.bim.l (numUnit R) = Y'.Λ.bim.r (numUnit R)) : rule_L2_numbered R Y Y' := by
  intro f fl hf hfl
  have hc := (hfl.1 (numUnit R)).1
  have hadj := hL2.2.1 f fl hf hfl
  refine ⟨hc, (hadj.1 (numUnit R)).1, fun T => ⟨?_, ?_⟩⟩
  · rw [hL2.2.2 f fl hf hfl T]
  · rw [← Matrix.mul_assoc, liftPassage_numProj_left R Y' halike' T, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, ← hc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **(L3) for the restrictions to the numberings**: the place acts alike on the restriction of the lift, and the
restriction `W (P ⊗ 1)` of the identification `W` of (L3) identifies `P_X p_c X^♮` with `P p_c 𝒩 ⊗ X`, carrying the
left actions. -/
def rule_L3_numbered {pc : G → ℂ} {d : FineCodeData M.X S.charts.right S.charts.left}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {X : GradeZeroRange M d sort pc FP} (Y : Lifted X) : Prop :=
  Y.Λ.bim.l (numUnit R) * Y.Λ.bim.l pc = Y.Λ.bim.l (numUnit R) * Y.Λ.bim.r pc ∧
  ∃ W : Matrix Y.Λ.L (G × X.Xo) ℂ,
    (W * (numProj R ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)))ᴴ * (W * (numProj R ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ))) =
      (numProj R * listLeft Fo sort pc) ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) ∧
    (W * (numProj R ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ))) * (W * (numProj R ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)))ᴴ =
      Y.Λ.bim.l (numUnit R) * Y.Λ.bim.l pc ∧
    ∀ η, (W * (numProj R ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ))) * (listLeft Fo sort η ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) =
      Y.Λ.bim.l η * (W * (numProj R ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)))

theorem rule_L3_numbered_of {pc : G → ℂ} {d : FineCodeData M.X S.charts.right S.charts.left}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {X : GradeZeroRange M d sort pc FP} (Y : Lifted X)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (hL3 : rule_L3 Y FPc) : rule_L3_numbered R Y := by
  obtain ⟨-, -, hpc, W, h1, h2, h3, -⟩ := hL3
  have hWP : W * (numProj R ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) = Y.Λ.bim.l (numUnit R) * W := by
    rw [← listLeft_numUnit R]; exact h3 (numUnit R)
  have hPh : (numProj R ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ))ᴴ = numProj R ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) :=
    numProj_kron_herm R
  refine ⟨by rw [hpc], W, ?_, ?_, fun η => ?_⟩
  · rw [Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, h1, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, ← numProj_listLeft_comm, ← Matrix.mul_assoc,
      numProj_idem]
  · rw [Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc, ← Matrix.mul_assoc (numProj R ⊗ₖ _), numProj_kron_idem,
      ← Matrix.mul_assoc, hWP, Matrix.mul_assoc, h2]
  · have hk : (listLeft Fo sort η * numProj R) ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) =
        (listLeft Fo sort η ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * (numProj R ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, numProj_listLeft_comm, hk, ← Matrix.mul_assoc,
      h3, Matrix.mul_assoc]

/-- **(15.liftsymm) for the restrictions to the numberings**: `c_{Y,X} c_{X,Y} = 1` on `X^♮ ⊗_𝒩 Y^♮`, with the
projection on both boundaries; the restriction is a map between the restricted boundaries. -/
def liftSymm_numbered {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (BA : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) A)
    (BB : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) B)
    (c' : Matrix (A × B) (B × A) ℂ) (c : Matrix (B × A) (A × B) ℂ) : Prop :=
  (BA.l (numUnit R) ⊗ₖ (1 : Matrix B B ℂ)) * (c' * c) =
      (BA.l (numUnit R) ⊗ₖ (1 : Matrix B B ℂ)) * balanceWith sort BA.r BB.l ∧
    (BA.l (numUnit R) ⊗ₖ (1 : Matrix B B ℂ)) * (c' * c) = c' * c * (BA.l (numUnit R) ⊗ₖ (1 : Matrix B B ℂ))

theorem liftSymm_numbered_of {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (BA : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) A)
    (BB : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) B)
    (c' : Matrix (A × B) (B × A) ℂ) (c : Matrix (B × A) (A × B) ℂ)
    (h : c' * c = balanceWith sort BA.r BB.l) : liftSymm_numbered R BA BB c' c := by
  have hb := balanceWith_commute_left (sort := sort) (rX := BA.r) (lX' := BB.l) (A := BA.l (numUnit R))
    (fun η => BA.comm (numUnit R) η)
  rw [liftSymm_numbered, h]
  exact ⟨rfl, hb⟩

/-- **(15.liftyb) for the restrictions to the numberings**: with `P_T ⊗ 1` on the target and `P_X ⊗ 1` on the
source, the two sides of the Yang–Baxter relation agree after restriction, and each restricted side is a map between
the restricted boundaries. -/
def liftYB_numbered {pc pc' : G → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY)
    (c : Matrix (Y₂.Λ.L × Y₁.Λ.L) (Y₁.Λ.L × Y₂.Λ.L) ℂ) (T : List Bool) : Prop :=
  let A := Y₁.Λ.L
  let B := Y₂.Λ.L
  let S := G × strType q T
  let dom : Matrix (A × (B × S)) (A × (B × S)) ℂ :=
    (balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix S S ℂ)).submatrix
        (Equiv.prodAssoc A B S).symm (Equiv.prodAssoc A B S).symm *
      ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort Y₂.Λ.bim.r (adjLeft (Y := strType q T) Fo sort))
  let lhs := (Y₂.R T ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc S B A).symm id *
      ((1 : Matrix B B ℂ) ⊗ₖ Y₁.R T).submatrix (Equiv.prodAssoc B S A) (Equiv.prodAssoc B A S) *
      (c ⊗ₖ (1 : Matrix S S ℂ)).submatrix id (Equiv.prodAssoc A B S).symm * dom
  let rhs := ((1 : Matrix S S ℂ) ⊗ₖ c) *
      (Y₁.R T ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc S A B).symm (Equiv.prodAssoc A S B).symm *
      ((1 : Matrix A A ℂ) ⊗ₖ Y₂.R T) * dom
  let Pout := (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ (1 : Matrix (B × A) (B × A) ℂ)
  let Pin := Y₁.Λ.bim.l (numUnit R) ⊗ₖ (1 : Matrix (B × S) (B × S) ℂ)
  lhs = rhs → Pout * lhs = Pout * rhs ∧ Pout * rhs = rhs * Pin ∧ Pout * lhs = lhs * Pin ∧ lhs * Pin = rhs * Pin

theorem liftYB_numbered_of {pc pc' : G → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Yo]
    [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY)
    (halike : Y₁.Λ.bim.l (numUnit R) = Y₁.Λ.bim.r (numUnit R))
    (c : Matrix (Y₂.Λ.L × Y₁.Λ.L) (Y₁.Λ.L × Y₂.Λ.L) ℂ) (T : List Bool) : liftYB_numbered R Y₁ Y₂ c T := by
  unfold liftYB_numbered
  intro A B S dom lhs rhs Pout Pin e
  set P1 := Y₁.Λ.bim.l (numUnit R) with hP1
  set PT := numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ) with hPT
  have hR1 := liftPassage_numProj_left R Y₁ halike T
  -- through `1 ⊗ c`
  have s1 : (PT ⊗ₖ (1 : Matrix (B × A) (B × A) ℂ)) * ((1 : Matrix S S ℂ) ⊗ₖ c) =
      ((1 : Matrix S S ℂ) ⊗ₖ c) * (PT ⊗ₖ (1 : Matrix (A × B) (A × B) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  -- through `R_{X,T} ⊗ 1`
  have s2 : (PT ⊗ₖ (1 : Matrix (A × B) (A × B) ℂ)) *
      (Y₁.R T ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc S A B).symm (Equiv.prodAssoc A S B).symm =
      (Y₁.R T ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc S A B).symm (Equiv.prodAssoc A S B).symm *
      (P1 ⊗ₖ (1 : Matrix (S × B) (S × B) ℂ)) := by
    rw [kron_one_prod_eq (B := A) (C := B) PT, kron_one_prod_eq (B := S) (C := B) P1, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hR1, Matrix.one_mul]
  -- through `1 ⊗ R_{Y,T}`
  have s3 : (P1 ⊗ₖ (1 : Matrix (S × B) (S × B) ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ Y₂.R T) =
      ((1 : Matrix A A ℂ) ⊗ₖ Y₂.R T) * (P1 ⊗ₖ (1 : Matrix (B × S) (B × S) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  -- through the product over `𝒩`
  have hb := balanceWith_commute_left (sort := sort) (rX := Y₁.Λ.bim.r) (lX' := Y₂.Λ.bim.l) (A := P1)
    (fun η => Y₁.Λ.bim.comm (numUnit R) η)
  have s4a : (P1 ⊗ₖ (1 : Matrix (B × S) (B × S) ℂ)) *
      (balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix S S ℂ)).submatrix
        (Equiv.prodAssoc A B S).symm (Equiv.prodAssoc A B S).symm =
      (balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix S S ℂ)).submatrix
        (Equiv.prodAssoc A B S).symm (Equiv.prodAssoc A B S).symm * (P1 ⊗ₖ (1 : Matrix (B × S) (B × S) ℂ)) := by
    rw [kron_one_prod_eq (B := B) (C := S) P1, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hb, Matrix.one_mul]
  have s4b : (P1 ⊗ₖ (1 : Matrix (B × S) (B × S) ℂ)) *
      ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort Y₂.Λ.bim.r (adjLeft (Y := strType q T) Fo sort)) =
      ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort Y₂.Λ.bim.r (adjLeft (Y := strType q T) Fo sort)) *
        (P1 ⊗ₖ (1 : Matrix (B × S) (B × S) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have hrhs : (PT ⊗ₖ (1 : Matrix (B × A) (B × A) ℂ)) *
      (((1 : Matrix S S ℂ) ⊗ₖ c) *
        (Y₁.R T ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc S A B).symm (Equiv.prodAssoc A S B).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ Y₂.R T) *
        ((balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix S S ℂ)).submatrix
          (Equiv.prodAssoc A B S).symm (Equiv.prodAssoc A B S).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort Y₂.Λ.bim.r (adjLeft (Y := strType q T) Fo sort)))) =
      ((1 : Matrix S S ℂ) ⊗ₖ c) *
        (Y₁.R T ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc S A B).symm (Equiv.prodAssoc A S B).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ Y₂.R T) *
        ((balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix S S ℂ)).submatrix
          (Equiv.prodAssoc A B S).symm (Equiv.prodAssoc A B S).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort Y₂.Λ.bim.r (adjLeft (Y := strType q T) Fo sort))) *
      (P1 ⊗ₖ (1 : Matrix (B × S) (B × S) ℂ)) := by
    simp only [← Matrix.mul_assoc]
    rw [s1, Matrix.mul_assoc _ (PT ⊗ₖ _), s2, ← Matrix.mul_assoc, Matrix.mul_assoc _ (P1 ⊗ₖ _), s3,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ (P1 ⊗ₖ _), s4a, ← Matrix.mul_assoc, Matrix.mul_assoc _ (P1 ⊗ₖ _), s4b,
      ← Matrix.mul_assoc]
  refine ⟨by rw [e], hrhs, by rw [e]; exact hrhs, by rw [e]⟩

/-- **The Yang–Baxter relation (15.liftyb)** of the lifts `Y₁`, `Y₂` with a string `T`, for a passage `c`. -/
def liftYB_eq {pc pc' : G → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY)
    (c : Matrix (Y₂.Λ.L × Y₁.Λ.L) (Y₁.Λ.L × Y₂.Λ.L) ℂ) (T : List Bool) : Prop :=
  let A := Y₁.Λ.L
  let B := Y₂.Λ.L
  let S := G × strType q T
  let dom : Matrix (A × (B × S)) (A × (B × S)) ℂ :=
    (balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix S S ℂ)).submatrix
        (Equiv.prodAssoc A B S).symm (Equiv.prodAssoc A B S).symm *
      ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort Y₂.Λ.bim.r (adjLeft (Y := strType q T) Fo sort))
  (Y₂.R T ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc S B A).symm id *
      ((1 : Matrix B B ℂ) ⊗ₖ Y₁.R T).submatrix (Equiv.prodAssoc B S A) (Equiv.prodAssoc B A S) *
      (c ⊗ₖ (1 : Matrix S S ℂ)).submatrix id (Equiv.prodAssoc A B S).symm * dom =
    ((1 : Matrix S S ℂ) ⊗ₖ c) *
      (Y₁.R T ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc S A B).symm (Equiv.prodAssoc A S B).symm *
      ((1 : Matrix A A ℂ) ⊗ₖ Y₂.R T) * dom

/-- **The restriction of the Yang–Baxter relation to the numberings**: with `P_T ⊗ 1` on the target and `P_X ⊗ 1` on
the source the two sides agree, and each restricted side is a map between the restricted boundaries. -/
def liftYB_restricted {pc pc' : G → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY)
    (c : Matrix (Y₂.Λ.L × Y₁.Λ.L) (Y₁.Λ.L × Y₂.Λ.L) ℂ) (T : List Bool) : Prop :=
  let A := Y₁.Λ.L
  let B := Y₂.Λ.L
  let S := G × strType q T
  let dom : Matrix (A × (B × S)) (A × (B × S)) ℂ :=
    (balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix S S ℂ)).submatrix
        (Equiv.prodAssoc A B S).symm (Equiv.prodAssoc A B S).symm *
      ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort Y₂.Λ.bim.r (adjLeft (Y := strType q T) Fo sort))
  let lhs := (Y₂.R T ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc S B A).symm id *
      ((1 : Matrix B B ℂ) ⊗ₖ Y₁.R T).submatrix (Equiv.prodAssoc B S A) (Equiv.prodAssoc B A S) *
      (c ⊗ₖ (1 : Matrix S S ℂ)).submatrix id (Equiv.prodAssoc A B S).symm * dom
  let rhs := ((1 : Matrix S S ℂ) ⊗ₖ c) *
      (Y₁.R T ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc S A B).symm (Equiv.prodAssoc A S B).symm *
      ((1 : Matrix A A ℂ) ⊗ₖ Y₂.R T) * dom
  let Pout := (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) ⊗ₖ (1 : Matrix (B × A) (B × A) ℂ)
  let Pin := Y₁.Λ.bim.l (numUnit R) ⊗ₖ (1 : Matrix (B × S) (B × S) ℂ)
  Pout * lhs = Pout * rhs ∧ Pout * rhs = rhs * Pin ∧ Pout * lhs = lhs * Pin ∧ lhs * Pin = rhs * Pin

theorem liftYB_restricted_of {pc pc' : G → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Yo]
    [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    {cY : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Yo) (Yo × (G × strType q (padded T))) ℂ}
    (Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY)
    (halike : Y₁.Λ.bim.l (numUnit R) = Y₁.Λ.bim.r (numUnit R))
    (c : Matrix (Y₂.Λ.L × Y₁.Λ.L) (Y₁.Λ.L × Y₂.Λ.L) ℂ) (T : List Bool) (e : liftYB_eq Y₁ Y₂ c T) :
    liftYB_restricted R Y₁ Y₂ c T :=
  liftYB_numbered_of R Y₁ Y₂ halike c T e

end Relations

section Cut

variable {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

include lxfer in
/-- **Lemma 15.60: the term of the sum at a place, cut by the place, is the object itself.** For numberings, at the
place `c = (𝔩, 𝔯)` of the distinguished classes `a`, `b`, the cut of the part `Θ_c (𝒩 ⊗ X̲)` by the place projection
`p_c` of the numberings is `p_c 𝒩 ⊗ p X̲`, `p` the place of `𝒪`, and `p X̲ = p 𝒪 ⊗ X` by the identification `W` of
(L3) for the bundle at the place of `𝒪`; so the term `J_c (P_{X_c} X^♮_c)` of the sum, cut by `p_c`, is
`p_c 𝒩 ⊗ X`. -/
theorem numberings_summand_cut {n : ℕ} (sort : Fin (n + 2) → Bool) {k : ℕ}
    (R : (shoreFamily M).SlotResolution sort k) (a : (shoreFamily M).X false) (b : (shoreFamily M).X true)
    (ha : HEq a S.charts.left.referenceClass) (hb : HEq b S.charts.right.referenceClass) :
    bundlePoint a b = pc ∧
    (∀ l r : Fin (n + 2),
      (numPlace R a b l r ⊗ₖ (1 : Matrix B.L B.L ℂ)) * numTheta R (partBim M xfer roots conj keep positive d B) l r =
        numPlace R a b l r ⊗ₖ (partBim M xfer roots conj keep positive d B).l pc) ∧
    (∀ (l r : Fin (n + 2)) (hl : sort l = false) (hr : sort r = true)
      (Wc : NumberedPart (L := B.L) (partBim M xfer roots conj keep positive d B) l r hl hr),
      (numPlace R a b l r ⊗ₖ (1 : Matrix B.L B.L ℂ)) * (Wc.J R * (Wc.J R)ᴴ) =
        numPlace R a b l r ⊗ₖ (partBim M xfer roots conj keep positive d B).l pc) ∧
    ∃ W : Matrix B.L ((shoreFamily M).Tup bundleSort × B.X.Xo) ℂ,
      Wᴴ * W = listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix B.X.Xo B.X.Xo ℂ) ∧
      W * Wᴴ = (partBim M xfer roots conj keep positive d B).l pc ∧
      ∀ η, W * (listLeft (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix B.X.Xo B.X.Xo ℂ)) =
        (partBim M xfer roots conj keep positive d B).l η * W := by
  have hM : MixedLiteral (shoreFamily M) := shoreFamily_mixedLiteral M
  have hpt : bundlePoint a b = pc := isPlace_bundle_unique M ⟨0, 1, rfl, rfl, a, b, ha, hb, rfl⟩ hpc
  have hcut : ∀ l r : Fin (n + 2),
      (numPlace R a b l r ⊗ₖ (1 : Matrix B.L B.L ℂ)) * numTheta R (partBim M xfer roots conj keep positive d B) l r =
        numPlace R a b l r ⊗ₖ (partBim M xfer roots conj keep positive d B).l pc := fun l r => by
    rw [numPlace_mul_numTheta R hM, hpt]
  obtain ⟨-, -, -, W, h1, h2, h3, -⟩ := Corner.bothSides_rule_L3 M lxfer xfer roots conj keep positive d hpc B.base
  exact ⟨hpt, hcut, fun l r hl hr Wc => by rw [Wc.J_range]; exact hcut l r, W, h1, h2, h3⟩

end Cut

section Full

/-- The statement of Lemma 15.60 in full (`numberings_lemma_full`). -/
def numberings_lemma_full_statement {n : ℕ} (sort : Fin (n + 2) → Bool) {k : ℕ}
    (R : (shoreFamily M).SlotResolution sort k) {pc₀ : (shoreFamily M).Tup bundleSort → ℂ}
    {hpc₀ : IsPlace M bundleSort pc₀}
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc₀) : Prop :=
    -- the restriction, (L4) and (L5)
    (listLeft (shoreFamily M) sort (numUnit R) = numProj R ∧ listRight (shoreFamily M) sort (numUnit R) = numProj R) ∧
    (∀ (Y : Type) [Fintype Y] [DecidableEq Y] (Pc : (shoreFamily M).Carrier Y),
      adjLeft (Y := Y) (shoreFamily M) sort (numUnit R) = numProj R ⊗ₖ (1 : Matrix Y Y ℂ) ∧
        adjRight (shoreFamily M) sort Pc (numUnit R) = numProj R ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
    -- every statement of Steps 7 to 11 for the restrictions, at every place
    (∀ (pc : (shoreFamily M).Tup sort → ℂ) (hpc : IsPlace M sort pc)
      (X : GradeZeroRange M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
      (Y : Lifted X) (m : ℕ) (ρ : Matrix ((shoreFamily M).Tup sort × strType q (realPow m)) Y.Λ.L ℂ) (ν : ℝ),
      IsRealisation Y m ρ ν →
        (rule_L1 Y → rule_L1_numbered R Y) ∧
        (∀ (X' : GradeZeroRange M d sort pc
            (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
          (Y' : Lifted X') (m' : ℕ) (ρ' : Matrix ((shoreFamily M).Tup sort × strType q (realPow m')) Y'.Λ.L ℂ)
          (ν' : ℝ), IsRealisation Y' m' ρ' ν' → rule_L2 Y Y' → rule_L2_numbered R Y Y') ∧
        rule_L3_numbered R Y ∧
        (∀ {pc' : (shoreFamily M).Tup sort → ℂ} {Yo : Type} [Fintype Yo] [DecidableEq Yo]
          {cY : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sort × strType q (padded T)) × Yo)
            (Yo × ((shoreFamily M).Tup sort × strType q (padded T))) ℂ}
          (Y₂ : PlaceLift (M := M) (sort := sort) (pc := pc') Yo cY)
          (c' : Matrix (Y.Λ.L × Y₂.Λ.L) (Y₂.Λ.L × Y.Λ.L) ℂ) (c : Matrix (Y₂.Λ.L × Y.Λ.L) (Y.Λ.L × Y₂.Λ.L) ℂ),
          (c' * c = balanceWith sort Y.Λ.bim.r Y₂.Λ.bim.l → liftSymm_numbered R Y.Λ.bim Y₂.Λ.bim c' c) ∧
          ∀ T, liftYB_numbered R Y Y₂ c T)) ∧
    -- the restriction, the maps, the passages, (L4) and (L5)
    (∀ (pc : (shoreFamily M).Tup sort → ℂ) (hpc : IsPlace M sort pc)
      (X : GradeZeroRange M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
      (Y : Lifted X) (m : ℕ) (ρ : Matrix ((shoreFamily M).Tup sort × strType q (realPow m)) Y.Λ.L ℂ) (ν : ℝ),
      IsRealisation Y m ρ ν →
      (Y.Λ.bim.l (numUnit R) = Y.Λ.bim.r (numUnit R) ∧
        Y.Λ.bim.l (numUnit R) * Y.Λ.bim.l (numUnit R) = Y.Λ.bim.l (numUnit R) ∧
        (Y.Λ.bim.l (numUnit R))ᴴ = Y.Λ.bim.l (numUnit R)) ∧
      (∀ (T : List Bool) (Fm : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ),
        (shoreKindCharts M).Realisable sort T T Fm → ActsCommute M sort T T Fm →
        Fm * (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) *
            (Fm * (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) =
          Fm * (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) →
        relRule Y T (Fm * (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)))) ∧
      (∀ (T T' : List Bool)
        (Fm : Matrix ((shoreFamily M).Tup sort × strType q T') ((shoreFamily M).Tup sort × strType q T) ℂ)
        (g : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort) ℂ),
        (shoreKindCharts M).Realisable sort T T' Fm → ActsCommute M sort T T' Fm →
        (numProj R ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) * g = g → g * numProj R = g →
        (∀ η, numProj R *ᵥ η = η →
          g * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * g) →
        (∀ η, numProj R *ᵥ η = η → g * listRight (shoreFamily M) sort η =
          adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * g) →
        Fm * g ≠ 0 → LiftPassesUnchangedAt Y T g (numUnit R) → LiftPassesUnchangedAt Y T' (Fm * g) (numUnit R) →
        anchorRule Y T T' ((numProj R ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)) * Fm) ∧
          anchorRule Y T' T ((numProj R ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)) * Fm)ᴴ)) ∧
    -- the sum over the places
    (∀ (a : (shoreFamily M).X false) (b : (shoreFamily M).X true),
      ∑ l ∈ Finset.univ.filter (fun l => sort l = false), ∑ r ∈ Finset.univ.filter (fun r => sort r = true),
        numPlace R a b l r = 1) ∧
    (∀ (a : (shoreFamily M).X false) (b : (shoreFamily M).X true) l r l' r', (l, r) ≠ (l', r') →
      numPlace R a b l r * numPlace R a b l' r' = 0) ∧
    (∃ Wf : ∀ (l r : Fin (n + 2)) (hl : sort l = false) (hr : sort r = true),
        NumberedPart (L := B.L) (partBim M xfer roots conj keep positive d B) l r hl hr,
      (∀ l r hl hr, ((Wf l r hl hr).J R)ᴴ * (Wf l r hl hr).J R = (Wf l r hl hr).bim.l (numUnit R) ∧
        (Wf l r hl hr).J R * ((Wf l r hl hr).J R)ᴴ = numTheta R (partBim M xfer roots conj keep positive d B) l r) ∧
      (∀ l r hl hr l' r' hl' hr', (l, r) ≠ (l', r') → ((Wf l r hl hr).J R)ᴴ * (Wf l' r' hl' hr').J R = 0) ∧
      ∑ l ∈ Finset.univ.filter (fun l => sort l = false), ∑ r ∈ Finset.univ.filter (fun r => sort r = true),
        (if hl : sort l = false then if hr : sort r = true then
          (Wf l r hl hr).J R * ((Wf l r hl hr).J R)ᴴ else 0 else 0) = 1) ∧
    -- the term at each place, cut by the place, is the object
    (∀ (a : (shoreFamily M).X false) (b : (shoreFamily M).X true),
      HEq a S.charts.left.referenceClass → HEq b S.charts.right.referenceClass →
      ∀ (l r : Fin (n + 2)) (hl : sort l = false) (hr : sort r = true)
        (Wc : NumberedPart (L := B.L) (partBim M xfer roots conj keep positive d B) l r hl hr),
        (numPlace R a b l r ⊗ₖ (1 : Matrix B.L B.L ℂ)) * (Wc.J R * (Wc.J R)ᴴ) =
          numPlace R a b l r ⊗ₖ (partBim M xfer roots conj keep positive d B).l pc₀) ∧
    (∃ W : Matrix B.L ((shoreFamily M).Tup bundleSort × B.X.Xo) ℂ,
      Wᴴ * W = listLeft (shoreFamily M) bundleSort pc₀ ⊗ₖ (1 : Matrix B.X.Xo B.X.Xo ℂ) ∧
      W * Wᴴ = (partBim M xfer roots conj keep positive d B).l pc₀ ∧
      ∀ η, W * (listLeft (shoreFamily M) bundleSort η ⊗ₖ (1 : Matrix B.X.Xo B.X.Xo ℂ)) =
        (partBim M xfer roots conj keep positive d B).l η * W)

include lxfer in
/-- **Lemma 15.60 ((11e) Numberings), in full.** The projection onto the numberings acts alike from the left and from
the right on every bimodule of Steps 7 to 11 and commutes with every map of those steps (`numberings_restriction`);
so every statement of those steps holds for the restrictions to the numberings: (L1), (L2), (L3), (15.liftsymm),
(15.liftyb) for the restrictions with the projection on every free boundary, and (L4), (L5) for the restrictions
(`numberings_restriction`). For numberings the place projections are orthogonal with the sum `1`, and
`𝒩 ⊗ X̲ = ⊕_c X^♮_c` (`numberings_bundle_sum`), the term at `c` cut by `p_c` being `p_c 𝒩 ⊗ X`
(`numberings_summand_cut`). -/
theorem numberings_lemma_full {n : ℕ} (sort : Fin (n + 2) → Bool) {k : ℕ}
    (R : (shoreFamily M).SlotResolution sort k) {pc₀ : (shoreFamily M).Tup bundleSort → ℂ}
    {hpc₀ : IsPlace M bundleSort pc₀}
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc₀)
    (full : Fintype.card (shoreFamily M).Pt = n + 2) :
    numberings_lemma_full_statement M xfer roots conj keep positive d sort R B := by
  unfold numberings_lemma_full_statement
  obtain ⟨hA, hW, -, hlift⟩ := numberings_restriction M lxfer xfer roots conj keep positive d sort R
  obtain ⟨hP, -, -, -, -, Wf, hJ, hJo, hJs⟩ := numberings_bundle_sum M xfer roots conj keep positive d B sort R full
  obtain ⟨l0, r0, hl0, hr0, a1, b1, ha1, hb1, -⟩ := id hpc₀
  let a0 : (shoreFamily M).X false := cast (congrArg (shoreFamily M).X hl0) a1
  let b0 : (shoreFamily M).X true := cast (congrArg (shoreFamily M).X hr0) b1
  have ha0 : HEq a0 S.charts.left.referenceClass := (cast_heq _ _).trans ha1
  have hb0 : HEq b0 S.charts.right.referenceClass := (cast_heq _ _).trans hb1
  obtain ⟨-, -, -, Wo, ho⟩ := numberings_summand_cut M lxfer xfer roots conj keep positive d B sort R a0 b0 ha0 hb0
  refine ⟨hA, hW, ?_, ?_, fun a b => (hP a b).2.2, fun a b => (hP a b).2.1,
    ⟨Wf, fun l r hl hr => ⟨(hJ l r hl hr).1, (hJ l r hl hr).2.1⟩, hJo, hJs⟩,
    fun a b ha hb => (numberings_summand_cut M lxfer xfer roots conj keep positive d B sort R a b ha hb).2.2.1,
    Wo, ho⟩
  · intro pc hpc X Y m ρ ν hρ
    have hal := (lift_numUnit_alike R Y hρ).1
    refine ⟨fun hL1 => rule_L1_numbered_of R Y hL1 hal, fun X' Y' m' ρ' ν' hρ' hL2 =>
      rule_L2_numbered_of R Y Y' hL2 (lift_numUnit_alike R Y' hρ').1,
      rule_L3_numbered_of R Y (Corner.bothSides_rule_L3 M lxfer xfer roots conj keep positive d hpc Y),
      fun Y₂ c' c => ⟨liftSymm_numbered_of R Y.Λ.bim Y₂.Λ.bim c' c, fun T => liftYB_numbered_of R Y Y₂ hal c T⟩⟩
  · intro pc hpc X Y m ρ ν hρ
    obtain ⟨h1, -, -, h4, h5⟩ := hlift pc hpc X Y m ρ ν hρ
    exact ⟨h1, h4, h5⟩

end Full

section Discharged

variable (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (Corner.stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (Corner.p1C M) (Corner.colCut M))

include lxfer hR hC in
/-- **Lemma 15.60: the restrictions of (L1), (L2), (15.liftsymm) and (15.liftyb) hold** at the passages of
Lemma 15.39, under the hypotheses of Lemmas 15.48 and 15.49: for the lift `Y` of every object of grade zero with a
realisation, (L1) for the restrictions; with the lift `Y'` of every other object at the same place with a
realisation, (L2) for the restrictions; and with the lift `Y₂` of every object at every place `c'`, the passages
`c_{X,Y}`, `c_{Y,X}` read through the realisations read out of the strings, (15.liftsymm) and, for every string `T`,
(15.liftyb), each with its restriction to the numberings. -/
theorem numberings_relations_hold {n : ℕ} (sort : Fin (n + 2) → Bool) {k : ℕ}
    (R : (shoreFamily M).SlotResolution sort k) :
    ∀ (pc : (shoreFamily M).Tup sort → ℂ) (hpc : IsPlace M sort pc)
      (X : GradeZeroRange M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
      (Y : Lifted X) (m : ℕ) (ρ : Matrix ((shoreFamily M).Tup sort × strType q (realPow m)) Y.Λ.L ℂ) (ν : ℝ),
      IsRealisation Y m ρ ν →
        rule_L1_numbered R Y ∧
        (∀ (X' : GradeZeroRange M d sort pc
            (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
          (Y' : Lifted X') (m' : ℕ) (ρ' : Matrix ((shoreFamily M).Tup sort × strType q (realPow m')) Y'.Λ.L ℂ)
          (ν' : ℝ), IsRealisation Y' m' ρ' ν' → rule_L2_numbered R Y Y') ∧
        ∀ (pc' : (shoreFamily M).Tup sort → ℂ) (hpc' : IsPlace M sort pc')
          (X' : GradeZeroRange M d sort pc'
            (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)))
          (Y₂ : Lifted X'),
          let c := liftCross Y Y₂ (wordLen X'.word)
            (realOf (placeReadout M d sort pc' (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
            (placeScale pair X'.word)
          let c' := liftCross Y₂ Y (wordLen X.word)
            (realOf (placeReadout M d sort pc (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc)) Y)
            (placeScale pair X.word)
          (c' * c = balanceWith sort Y.Λ.bim.r Y₂.Λ.bim.l ∧ liftSymm_numbered R Y.Λ.bim Y₂.Λ.bim c' c) ∧
          ∀ T : List Bool, liftYB_eq Y Y₂ c T ∧ liftYB_restricted R Y Y₂ c T := by
  intro pc hpc X Y m ρ ν hρ
  have hal := (lift_numUnit_alike R Y hρ).1
  refine ⟨rule_L1_numbered_of R Y (Corner.bothSides_rule_L1 M xfer roots conj keep positive d hR hC hpc Y) hal,
    fun X' Y' m' ρ' ν' hρ' => rule_L2_numbered_of R Y Y'
      (Corner.bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc Y Y') (lift_numUnit_alike R Y' hρ').1,
    ?_⟩
  intro pc' hpc' X' Y₂ c c'
  have hex := Corner.bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc
  have hex' := Corner.bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc'
  have hrd := Corner.bothSides_stringReadout M xfer roots conj keep positive d hpc hex.2
  have hrd' := Corner.bothSides_stringReadout M xfer roots conj keep positive d hpc' hex'.2
  have hsymm : c' * c = balanceWith sort Y.Λ.bim.r Y₂.Λ.bim.l :=
    Corner.bothSides_liftCross_inverse M xfer roots conj keep positive d hR hC lxfer hpc hpc' Y Y₂ hpc hpc' hrd hrd'
  obtain ⟨Yw⟩ := hex'.2 X'.word
  obtain ⟨il, hil⟩ := isLiftOf_incl_exists xfer conj keep hpc' Y₂ Yw
  have hrng := Corner.bothSides_realisation_range M xfer roots conj keep positive d hpc' hR hC Y₂ Yw il hpc' hrd' hil
  refine ⟨⟨hsymm, liftSymm_numbered_of R Y.Λ.bim Y₂.Λ.bim c' c hsymm⟩, fun T => ?_⟩
  have hyb : liftYB_eq Y Y₂ c T :=
    Corner.bothSides_liftYB M xfer roots conj keep positive d hR hC lxfer hpc hpc' Y Y₂ hrng.2.1 T
  exact ⟨hyb, liftYB_restricted_of R Y Y₂ hal c T hyb⟩

include lxfer hR hC in
/-- **Lemma 15.60 ((11e) Numberings), in full, with the restricted relations discharged**: `numberings_lemma_full`
together with `numberings_relations_hold`, under the hypotheses of Lemmas 15.48 and 15.49. -/
theorem numberings_lemma_full'_core {n : ℕ} (sort : Fin (n + 2) → Bool) {k : ℕ}
    (R : (shoreFamily M).SlotResolution sort k) {pc₀ : (shoreFamily M).Tup bundleSort → ℂ}
    {hpc₀ : IsPlace M bundleSort pc₀}
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc₀)
    (full : Fintype.card (shoreFamily M).Pt = n + 2) :
    (numberings_lemma_full_statement M xfer roots conj keep positive d sort R B) ∧
    ∀ (pc : (shoreFamily M).Tup sort → ℂ) (hpc : IsPlace M sort pc)
      (X : GradeZeroRange M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
      (Y : Lifted X) (m : ℕ) (ρ : Matrix ((shoreFamily M).Tup sort × strType q (realPow m)) Y.Λ.L ℂ) (ν : ℝ),
      IsRealisation Y m ρ ν →
        rule_L1_numbered R Y ∧
        (∀ (X' : GradeZeroRange M d sort pc
            (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
          (Y' : Lifted X') (m' : ℕ) (ρ' : Matrix ((shoreFamily M).Tup sort × strType q (realPow m')) Y'.Λ.L ℂ)
          (ν' : ℝ), IsRealisation Y' m' ρ' ν' → rule_L2_numbered R Y Y') ∧
        ∀ (pc' : (shoreFamily M).Tup sort → ℂ) (hpc' : IsPlace M sort pc')
          (X' : GradeZeroRange M d sort pc'
            (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T)))
          (Y₂ : Lifted X'),
          let c := liftCross Y Y₂ (wordLen X'.word)
            (realOf (placeReadout M d sort pc' (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
            (placeScale pair X'.word)
          let c' := liftCross Y₂ Y (wordLen X.word)
            (realOf (placeReadout M d sort pc (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc)) Y)
            (placeScale pair X.word)
          (c' * c = balanceWith sort Y.Λ.bim.r Y₂.Λ.bim.l ∧ liftSymm_numbered R Y.Λ.bim Y₂.Λ.bim c' c) ∧
          ∀ T : List Bool, liftYB_eq Y Y₂ c T ∧ liftYB_restricted R Y Y₂ c T :=
  ⟨numberings_lemma_full M lxfer xfer roots conj keep positive d sort R B full,
    numberings_relations_hold M lxfer xfer roots conj keep positive d hR hC sort R⟩

end Discharged

end SymPlGH.Paper.Section15Steps
