module

public import SymPlGH.Paper.Section15StepsStringPassagesProofInduction
public import SymPlGH.Paper.Section15StepsSeedTransparent
public import SymPlGH.Paper.Section15StepsStringsAppend

/-!
# Section 15.11, Lemma 15.38 (7g): the gluing map with the vector of the transfer wire inserted

The vector `w̃_𝒥 = l(p) r(p) (𝟙 ⊗ 𝟙 ⊗ 𝟙)` of the transfer wire (7e) acts as `q ⊗_𝒩 q`: inserted between
`S^p` and `S'^p`, the gluing map becomes the concatenation,
`Θ_{S,S'} (x ⊗ w̃_𝒥 ⊗ x') = ε_{S,S'} (x ⊗ x')`. The cuts by `p` of `w̃_𝒥` are absorbed by `x` and `x'`
(the balance and the right action of the concatenation), the function `𝟙` on the letters `A A` is
transparent for the passages of the coarse classes (the coordinate copy carries it to the cup of
`V ⊗ Vᵛ`), so inserting it is a natural map, and the contraction then multiplies the letters of `S` and `S'`
by `𝟙`.

* `AL_ones_transparent`: `𝟙` is transparent for every passage through `A`.
* `onesIns`, `onesIns_hom`: `x ↦ x ⊗ 𝟙` is a natural map of carriers.
* `concatGen_insOne`, `concatGen_hom_left`: the concatenation with the unit, and its naturality.
* `transferInsert`: the insertion of `w̃_𝒥`; `gluing_transferInsert`: `Θ (1 ⊗ w̃_𝒥 ⊗ 1) = ε (R ⊗ R)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {X X' J Y : Type} [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]

/-- **The concatenation in coordinates**: `ε(z ⊗ v)(g, x, y) = (r(v(·, y)) z)(g, x)`. -/
theorem concatGen_mulVec_tensorVec (P : F.Carrier X) (z : F.Tup sort × X → ℂ) (v : F.Tup sort × Y → ℂ)
    (g : F.Tup sort) (x : X) (y : Y) :
    (concatGen sort P (Y := Y) *ᵥ Evaluation.Frames.tensorVec z v) (g, (x, y)) =
      (adjRight F sort P (fun a => v (a, y)) *ᵥ z) (g, x) := by
  rw [(isRightActionOf_adjRight (sort := sort) P).expand (fun a => v (a, y)), concatGen_eq_submatrix]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, concatSplitGen_apply, genSplit,
    Equiv.prodAssoc_symm_apply, Fintype.sum_prod_type, Evaluation.Frames.tensorVec, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The insertion `x ↦ x ⊗ 𝟙`. -/
def onesIns : Matrix (X × J) X ℂ := Matrix.of fun a x => if a.1 = x then 1 else 0

theorem onesIns_mulVec (u : X → ℂ) : onesIns (X := X) (J := J) *ᵥ u = Evaluation.Frames.tensorVec u (fun _ => 1) := by
  funext ⟨x, j⟩
  simp [onesIns, Matrix.mulVec, dotProduct, Evaluation.Frames.tensorVec]

/-- **Inserting a transparent `𝟙` is a natural map of carriers.** -/
theorem onesIns_hom (P : F.Carrier X) (Q : F.Carrier J) (hQ : ∀ s, Transparent (Q.pass s) (fun _ => 1)) :
    Carrier.Hom P (P.tensor Q) (onesIns (X := X) (J := J)) := by
  intro s a c
  refine Matrix.ext_of_mulVec_single fun x => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, onesIns_mulVec, onesIns_mulVec, Carrier.tensor_pass,
    passageBlock_successiveCarrierPassage, Matrix.sum_mulVec]
  simp only [kronecker_mulVec_tensorVec' _ _ _ (fun _ : J => (1 : ℂ)), hQ s a]
  rw [Finset.sum_eq_single a]
  · simp
  · intro g _ hg
    rw [if_neg (Ne.symm hg)]
    funext p; simp [Evaluation.Frames.tensorVec]
  · simp

/-- **The concatenation with the unit list and `𝟙`** inserts `𝟙`. -/
theorem concatGen_unit_mulVec (P : F.Carrier X) (z : F.Tup sort × X → ℂ) :
    concatGen sort P (Y := J) *ᵥ Evaluation.Frames.tensorVec z (fun _ => 1) =
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ onesIns (X := X) (J := J)) *ᵥ z := by
  funext ⟨g, x, j⟩
  rw [concatGen_mulVec_tensorVec]
  have hu : (fun _ : F.Tup sort => (1 : ℂ)) = F.frameUnit sort := rfl
  rw [hu, (isRightActionOf_adjRight (sort := sort) P).unit, Matrix.one_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, onesIns, Matrix.of_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite,
    mul_one, mul_zero]

/-- **The concatenation is natural in the first carrier.** -/
theorem concatGen_hom_left_mulVec {P : F.Carrier X} {P' : F.Carrier X'} (e : Matrix X' X ℂ)
    (he : Carrier.Hom P P' e) (z : F.Tup sort × X → ℂ) (v : F.Tup sort × Y → ℂ) :
    concatGen sort P' (Y := Y) *ᵥ Evaluation.Frames.tensorVec (((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ e) *ᵥ z) v =
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (e ⊗ₖ (1 : Matrix Y Y ℂ))) *ᵥ
        (concatGen sort P (Y := Y) *ᵥ Evaluation.Frames.tensorVec z v) := by
  have hW : concatGen sort P (Y := Y) *ᵥ Evaluation.Frames.tensorVec z v =
      fun p => (adjRight F sort P (fun a => v (a, p.2.2)) *ᵥ z) (p.1, p.2.1) :=
    funext fun ⟨g, x, y⟩ => concatGen_mulVec_tensorVec sort P z v g x y
  rw [hW]
  funext ⟨g, x', y⟩
  rw [concatGen_mulVec_tensorVec, Matrix.mulVec_mulVec, ← adjRight_carrierHom sort P P' e he, ← Matrix.mulVec_mulVec]
  generalize hA : (fun y2 : Y => adjRight F sort P (fun a => v (a, y2)) *ᵥ z) = A
  have hy : adjRight F sort P (fun a => v (a, y)) *ᵥ z = A y := by rw [← hA]
  have hp : (fun p : F.Tup sort × (X × Y) => (adjRight F sort P (fun a => v (a, p.2.2)) *ᵥ z) (p.1, p.2.1)) =
      fun p => A p.2.2 (p.1, p.2.1) := by rw [← hA]
  rw [hy, hp]
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']

end Generic

section Relabel

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

/-- The regrouping of the coordinates of `S S'` as those of `S` beside `S'`. -/
def appendRelabel (S S' : List Bool) : Matrix (strType q (S ++ S')) (strType q S × strType q S') ℂ :=
  Matrix.of fun y x => if strAppendEquiv S S' y = x then 1 else 0

/-- The concatenation onto `S S'` is the general concatenation read through the regrouping. -/
theorem strConcat_eq_appendRelabel (S S' : List Bool) :
    strConcat K sort S S' =
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ appendRelabel (q := q) S S') *
        concatGen sort (K.strCarrier S) (Y := strType q S') := by
  ext ⟨g, t⟩ ⟨⟨g₁, s₁⟩, ⟨g₂, s₂⟩⟩
  simp only [strConcatTo, concatGen, appendRelabel, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.cast_refl, Equiv.refl_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_one,
    mul_zero, Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun _ _ => ?_
  split_ifs with h <;> simp [h]

end Relabel

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- **The function `𝟙` on the rows is transparent** for every passage of the coarse classes through `A`:
the coordinate copy carries it to the cup of `V ⊗ Vᵛ`. -/
theorem AL_ones_transparent (s : Bool) : Transparent (M.AL.pass s) (fun _ => 1) := by
  have hHom := M.AL_diagL s
  have hmate : M.Lv.pass s = SymPlGH.Paper.StepsDualYB.mate (M.L1.pass s) := (shoreKindCharts M).legMate s
  have hcup := cup_transparent_mate_right (M.L1.magic s)
  have hcopy : (coordinateCopy (C := Fin q) *ᵥ fun _ => (1 : ℂ)) = fun p => SymPlGH.Paper.StepsDualYB.mateCup p () := by
    funext ⟨x, y⟩
    simp only [Matrix.mulVec, dotProduct, coordinateCopy, mul_one, SymPlGH.Paper.StepsDualYB.mateCup,
      Matrix.of_apply, Prod.mk.injEq]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  intro a b
  have e : (passageBlock ((M.L1.tensor M.Lv).pass s) a b * coordinateCopy (C := Fin q)) *ᵥ (fun _ => (1 : ℂ)) =
      (coordinateCopy (C := Fin q) * passageBlock (M.AL.pass s) a b) *ᵥ (fun _ => (1 : ℂ)) := by rw [hHom a b]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcopy, Carrier.tensor_pass, hmate, hcup a b, ← hcopy] at e
  funext x
  have ex := congrFun e (x, x)
  simp only [Matrix.mulVec, dotProduct, coordinateCopy, Prod.mk.injEq, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, and_self] at ex
  split_ifs with h
  · have hc : ∑ x_1, coordinateCopy (C := Fin q) (x, x) x_1 = 1 := by
      rw [Finset.sum_eq_single x] <;> simp [coordinateCopy]; intro y hy h'; exact hy h'.symm
    subst h
    rw [ite_eq_left rfl] at ex
    simpa [Matrix.mulVec, dotProduct, hc] using ex.symm
  · rw [ite_eq_right h] at ex
    simpa [h, Matrix.mulVec, dotProduct] using ex.symm

theorem ALAL_ones_transparent (s : Bool) : Transparent ((M.AL.tensor M.AL).pass s) (fun _ => 1) := by
  have h := transparent_successiveCarrier (AL_ones_transparent M s) (AL_ones_transparent M s)
  rw [Carrier.tensor_pass]
  simpa only [mul_one] using h

variable (k : ℕ) (r : Fin k) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

local notation "XX" => strType q (S₀ ++ [b])
local notation "YY" => strType q (b' :: S₁)
local notation "JJ" => Fin q × Fin q
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass

/-- **The vector `w̃_𝒥 = l(p) r(p) (𝟙 ⊗ 𝟙 ⊗ 𝟙)` of the transfer wire.** -/
abbrev transferSeed : ListTup M k × JJ → ℂ := transferProj M k r *ᵥ fun _ => 1

theorem adjRight_returning (T : List Bool) :
    adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier T) pR *
        returning (shoreKindCharts M) (listR k) pR T = returning (shoreKindCharts M) (listR k) pR T := by
  unfold returning returnProj
  rw [← Matrix.mul_assoc, ← adjLeft_adjRight_comm, Matrix.mul_assoc, ← adjRight_mul, pR_idem M k r]

theorem adjLeft_returning (T : List Bool) :
    adjLeft (Y := strType q T) (OF) (listR k) pR * returning (shoreKindCharts M) (listR k) pR T =
      returning (shoreKindCharts M) (listR k) pR T := by
  unfold returning returnProj
  rw [← Matrix.mul_assoc, ← adjLeft_mul, pR_idem M k r]

/-- **The cuts of a concatenation of strings returning to the place**: `R_{S S'} ε (R_S ⊗ R_{S'}) = ε (R_S ⊗ R_{S'})`. -/
theorem returning_strConcat (S S' : List Bool) :
    returning (shoreKindCharts M) (listR k) pR (S ++ S') * strConcat (shoreKindCharts M) (listR k) S S' *
        (returning (shoreKindCharts M) (listR k) pR S ⊗ₖ returning (shoreKindCharts M) (listR k) pR S') =
      strConcat (shoreKindCharts M) (listR k) S S' *
        (returning (shoreKindCharts M) (listR k) pR S ⊗ₖ returning (shoreKindCharts M) (listR k) pR S') := by
  have hL := strConcat_adjLeft (K := shoreKindCharts M) (sort := listR k) S S' pR
  have hR := strConcat_adjRight (shoreKindCharts M) (listR k) S S' pR
  have hT : returning (shoreKindCharts M) (listR k) pR (S ++ S') =
      adjLeft (OF) (listR k) pR * adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier (S ++ S')) pR := rfl
  rw [hT]
  calc adjLeft (OF) (listR k) pR * adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier (S ++ S')) pR *
        strConcat (shoreKindCharts M) (listR k) S S' *
        (returning (shoreKindCharts M) (listR k) pR S ⊗ₖ returning (shoreKindCharts M) (listR k) pR S')
      = adjLeft (OF) (listR k) pR * (adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier (S ++ S')) pR *
          strConcat (shoreKindCharts M) (listR k) S S') *
          (returning (shoreKindCharts M) (listR k) pR S ⊗ₖ returning (shoreKindCharts M) (listR k) pR S') := by
        rw [Matrix.mul_assoc (adjLeft _ _ _)]
    _ = (adjLeft (OF) (listR k) pR * strConcat (shoreKindCharts M) (listR k) S S') *
          ((1 : Matrix _ _ ℂ) ⊗ₖ adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier S') pR) *
          (returning (shoreKindCharts M) (listR k) pR S ⊗ₖ returning (shoreKindCharts M) (listR k) pR S') := by
        rw [← hR]; simp only [Matrix.mul_assoc]
    _ = strConcat (shoreKindCharts M) (listR k) S S' * ((adjLeft (OF) (listR k) pR ⊗ₖ (1 : Matrix _ _ ℂ)) *
          ((1 : Matrix _ _ ℂ) ⊗ₖ adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier S') pR) *
          (returning (shoreKindCharts M) (listR k) pR S ⊗ₖ returning (shoreKindCharts M) (listR k) pR S')) := by
        rw [← hL]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, adjLeft_returning,
          adjRight_returning]

theorem thetaContract_onesIns :
    thetaContract (q := q) S₀ b b' S₁ * (onesIns (X := XX) (J := JJ) ⊗ₖ (1 : Matrix YY YY ℂ)) =
      appendRelabel (q := q) (S₀ ++ [b]) (b' :: S₁) := by
  ext y ⟨s, s'⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (glueEmb S₀ b b' S₁ y)]
  · rw [thetaContract_eq_emb, if_pos rfl, one_mul]
    simp only [Matrix.kroneckerMap_apply, onesIns, Matrix.of_apply, Matrix.one_apply, appendRelabel, glueEmb,
      Prod.ext_iff]
    by_cases h1 : (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).1 = s <;>
      by_cases h2 : (strAppendEquiv (S₀ ++ [b]) (b' :: S₁) y).2 = s' <;> simp [h1, h2]
  · intro x _ hx
    rw [thetaContract_eq_emb, if_neg hx, zero_mul]
  · simp

theorem concat1_transferSeed (u : ListTup M k × XX → ℂ) :
    concatGen (listR k) ((shoreKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) *ᵥ
        Evaluation.Frames.tensorVec (returning (shoreKindCharts M) (listR k) pR (S₀ ++ [b]) *ᵥ u)
          (transferSeed M k r) =
      ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ onesIns (X := XX) (J := JJ)) *ᵥ
        (returning (shoreKindCharts M) (listR k) pR (S₀ ++ [b]) *ᵥ u) := by
  set PX := (shoreKindCharts M).strCarrier (S₀ ++ [b])
  set u' := returning (shoreKindCharts M) (listR k) pR (S₀ ++ [b]) *ᵥ u with hu'
  have hHom := onesIns_hom PX (M.AL.tensor M.AL) (ALAL_ones_transparent M)
  have hc := adjRight_carrierHom (listR k) PX (PX.tensor (M.AL.tensor M.AL)) _ hHom pR
  have hbal := concatGen_balance (sort := listR k) (Pc := PX) (Y := JJ) pR
  have hadj := concatGen_adjRight (sort := listR k) (Pc := PX) (Y := JJ) (M.AL.tensor M.AL) pR
  have hr : adjRight (OF) (listR k) PX pR *ᵥ u' = u' := by
    rw [hu', Matrix.mulVec_mulVec, adjRight_returning]
  set C1 := concatGen (listR k) PX (Y := JJ)
  set L := adjLeft (Y := JJ) (OF) (listR k) pR
  set R := adjRight (OF) (listR k) (M.AL.tensor M.AL) pR
  set o := (1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ onesIns (X := XX) (J := JJ)
  have hw : transferSeed M k r = L *ᵥ (R *ᵥ fun _ => 1) := by
    rw [transferSeed, Matrix.mulVec_mulVec]; rfl
  have k1 : ∀ (A : Matrix (ListTup M k × JJ) (ListTup M k × JJ) ℂ) (y : ListTup M k × JJ → ℂ),
      Evaluation.Frames.tensorVec u' (A *ᵥ y) =
        ((1 : Matrix (ListTup M k × XX) (ListTup M k × XX) ℂ) ⊗ₖ A) *ᵥ Evaluation.Frames.tensorVec u' y := by
    intro A y; rw [kronecker_mulVec_tensorVec', Matrix.one_mulVec]
  calc C1 *ᵥ Evaluation.Frames.tensorVec u' (transferSeed M k r)
      = (C1 * ((1 : Matrix (ListTup M k × XX) (ListTup M k × XX) ℂ) ⊗ₖ L)) *ᵥ
          Evaluation.Frames.tensorVec u' (R *ᵥ fun _ => 1) := by
        rw [hw, k1, Matrix.mulVec_mulVec]
    _ = C1 *ᵥ ((adjRight (OF) (listR k) PX pR ⊗ₖ (1 : Matrix (ListTup M k × JJ) (ListTup M k × JJ) ℂ)) *ᵥ
          Evaluation.Frames.tensorVec u' (R *ᵥ fun _ => 1)) := by
        rw [hbal, Matrix.mulVec_mulVec]
    _ = (C1 * ((1 : Matrix (ListTup M k × XX) (ListTup M k × XX) ℂ) ⊗ₖ R)) *ᵥ
          Evaluation.Frames.tensorVec u' (fun _ => 1) := by
        rw [kronecker_mulVec_tensorVec', Matrix.one_mulVec, hr, k1, Matrix.mulVec_mulVec]
    _ = adjRight (OF) (listR k) (PX.tensor (M.AL.tensor M.AL)) pR *ᵥ (o *ᵥ u') := by
        rw [hadj, ← Matrix.mulVec_mulVec, concatGen_unit_mulVec]
    _ = o *ᵥ u' := by
        rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hr]

/-- **`Θ_{S,S'} (x ⊗ w̃_𝒥 ⊗ x') = ε_{S,S'} (R x ⊗ R x')`**: the vector of the transfer wire acts as
`q ⊗_𝒩 q` (Lemma 15.38, the junction). -/
theorem gluing_transferSeed_mulVec (u : ListTup M k × XX → ℂ) (v : ListTup M k × YY → ℂ) :
    gluing M k r S₀ b b' S₁ *ᵥ
        Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u (transferSeed M k r)) v =
      strConcat (shoreKindCharts M) (listR k) (S₀ ++ [b]) (b' :: S₁) *ᵥ
        Evaluation.Frames.tensorVec (returning (shoreKindCharts M) (listR k) pR (S₀ ++ [b]) *ᵥ u)
          (returning (shoreKindCharts M) (listR k) pR (b' :: S₁) *ᵥ v) := by
  set PX := (shoreKindCharts M).strCarrier (S₀ ++ [b])
  set RX := returning (shoreKindCharts M) (listR k) pR (S₀ ++ [b])
  set RY := returning (shoreKindCharts M) (listR k) pR (b' :: S₁)
  have hHom := onesIns_hom PX (M.AL.tensor M.AL) (ALAL_ones_transparent M)
  have hJ : transferProj M k r *ᵥ transferSeed M k r = transferSeed M k r := by
    rw [transferSeed, Matrix.mulVec_mulVec, transferProj_idem]
  have hP : glueSourceCut M k r S₀ b b' S₁ *ᵥ
      Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u (transferSeed M k r)) v =
      Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (RX *ᵥ u) (transferSeed M k r)) (RY *ᵥ v) := by
    rw [glueSourceCut, kronecker_mulVec_tensorVec', kronecker_mulVec_tensorVec', hJ]
  have hD : glueD M k S₀ b b' S₁ *
      ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ (onesIns (X := XX) (J := JJ) ⊗ₖ (1 : Matrix YY YY ℂ))) =
      (1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ appendRelabel (q := q) (S₀ ++ [b]) (b' :: S₁) := by
    rw [glueD, ← mul_kronecker_mul, Matrix.one_mul, thetaContract_onesIns]
  have hR := returning_strConcat M k r (S₀ ++ [b]) (b' :: S₁)
  set Rt := returning (shoreKindCharts M) (listR k) pR ((S₀ ++ [b]) ++ (b' :: S₁))
  set C2 := concatGen (listR k) (glueCarrierXJ M S₀ b) (Y := YY)
  set C1 := concatGen (listR k) PX (Y := JJ)
  set o := (1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ onesIns (X := XX) (J := JJ)
  have hC : glueConcat M k S₀ b b' S₁ *ᵥ
      Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (RX *ᵥ u) (transferSeed M k r)) (RY *ᵥ v) =
      ((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ (onesIns (X := XX) (J := JJ) ⊗ₖ (1 : Matrix YY YY ℂ))) *ᵥ
        (concatGen (listR k) PX (Y := YY) *ᵥ Evaluation.Frames.tensorVec (RX *ᵥ u) (RY *ᵥ v)) := by
    rw [glueConcat_eq, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec,
      concat1_transferSeed]
    exact concatGen_hom_left_mulVec (listR k) _ hHom _ _
  calc gluing M k r S₀ b b' S₁ *ᵥ
        Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u (transferSeed M k r)) v
      = Rt *ᵥ (glueD M k S₀ b b' S₁ *ᵥ (glueConcat M k S₀ b b' S₁ *ᵥ (glueSourceCut M k r S₀ b b' S₁ *ᵥ
          Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u (transferSeed M k r)) v))) := by
        rw [gluing_eq_pieces]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]; rfl
    _ = Rt *ᵥ (((1 : Matrix (ListTup M k) (ListTup M k) ℂ) ⊗ₖ appendRelabel (q := q) (S₀ ++ [b]) (b' :: S₁)) *ᵥ
          (concatGen (listR k) PX (Y := YY) *ᵥ Evaluation.Frames.tensorVec (RX *ᵥ u) (RY *ᵥ v))) := by
        rw [hP, hC, Matrix.mulVec_mulVec _ (glueD M k S₀ b b' S₁), hD]
    _ = Rt *ᵥ (strConcat (shoreKindCharts M) (listR k) (S₀ ++ [b]) (b' :: S₁) *ᵥ
          Evaluation.Frames.tensorVec (RX *ᵥ u) (RY *ᵥ v)) := by
        rw [strConcat_eq_appendRelabel, ← Matrix.mulVec_mulVec]
    _ = (Rt * strConcat (shoreKindCharts M) (listR k) (S₀ ++ [b]) (b' :: S₁) * (RX ⊗ₖ RY)) *ᵥ
          Evaluation.Frames.tensorVec u v := by
        rw [← kronecker_mulVec_tensorVec', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = _ := by
        rw [hR, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec']

/-- **The insertion of `w̃_𝒥`** at the middle of `S^p ⊗ 𝒥 ⊗ S'^p`. -/
def transferInsert :
    Matrix (((ListTup M k × XX) × (ListTup M k × JJ)) × (ListTup M k × YY)) ((ListTup M k × XX) × (ListTup M k × YY)) ℂ :=
  Matrix.of fun a c => (if a.1.1 = c.1 then 1 else 0) * transferSeed M k r a.1.2 * (if a.2 = c.2 then 1 else 0)

theorem transferInsert_mulVec_tensorVec (u : ListTup M k × XX → ℂ) (v : ListTup M k × YY → ℂ) :
    transferInsert M k r S₀ b b' S₁ *ᵥ Evaluation.Frames.tensorVec u v =
      Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec u (transferSeed M k r)) v := by
  funext ⟨⟨x, j⟩, y⟩
  simp only [transferInsert, Matrix.mulVec, dotProduct, Matrix.of_apply, Evaluation.Frames.tensorVec]
  rw [Finset.sum_eq_single (x, y)]
  · simp; ring
  · rintro ⟨x', y'⟩ _ h
    by_cases h1 : x = x'
    · have h2 : y ≠ y' := fun h2 => h (by rw [h1, h2])
      simp [h2]
    · simp [h1]
  · simp

/-- **`Θ_{S,S'} (1 ⊗ w̃_𝒥 ⊗ 1) = ε_{S,S'} (R ⊗ R)`.** -/
theorem gluing_transferInsert :
    gluing M k r S₀ b b' S₁ * transferInsert M k r S₀ b b' S₁ =
      strConcat (shoreKindCharts M) (listR k) (S₀ ++ [b]) (b' :: S₁) *
        (returning (shoreKindCharts M) (listR k) pR (S₀ ++ [b]) ⊗ₖ returning (shoreKindCharts M) (listR k) pR (b' :: S₁)) := by
  refine Matrix.ext_of_mulVec_single fun ⟨x, y⟩ => ?_
  have e : (Pi.single (x, y) (1 : ℂ) : (ListTup M k × XX) × (ListTup M k × YY) → ℂ) =
      Evaluation.Frames.tensorVec (Pi.single x 1) (Pi.single y 1) := by
    funext ⟨x', y'⟩
    simp only [Evaluation.Frames.tensorVec, Pi.single_apply, Prod.mk.injEq]
    by_cases h1 : x' = x <;> by_cases h2 : y' = y <;> simp [h1, h2]
  rw [e, ← Matrix.mulVec_mulVec, transferInsert_mulVec_tensorVec, gluing_transferSeed_mulVec,
    ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec']

end Corner

end SymPlGH.Paper.Section15Steps
