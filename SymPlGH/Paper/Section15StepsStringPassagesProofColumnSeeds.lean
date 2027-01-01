module

public import SymPlGH.Paper.Section15StepsStringPassagesProofSeeds
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnTransferInsert

/-!
# Section 15.11, Lemma 15.39 (7g on the other side): the seeds of the mirror strings

The two sides exchanged: the seed `w̃'_T = p ⊗ w̃' ⊗ ⋯` of a mirror string returning to `p = γ_𝔩(e_{rsup})` is not
zero, lies in `T^p`, and is transparent for `c_T`. The seed of a mirror string is transparent for the coarse label
wires, the edge `F_T` carrying it to a nonzero multiple of the seed of the string of legs; for `b b' T` the seed is the
image under `Θ_{b, b' T}` of `w̃'_b ⊗ w̃_𝒥' ⊗ w̃'_{b' T}`, and `Θ` carries transparent vectors to transparent vectors.

* `strSeed_transparentColumn`, `strSeed_neColumn`, `seedCoarseColumn`: the seeds of the mirror strings.
* `strSeed_appendColumn`, `strConcat_stringSeedColumn`: `ε_{S,S'} (w̃'_S ⊗ w̃'_{S'}) = w̃'_{S S'}`.
* `stringSeed_neColumn`, `stringPassAux_seedsColumn`: the seeds of 7g on the other side.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- **The seed of a mirror string is transparent** for the passages through the mirror string: the edge `F_T` is
natural and unitary and carries the mirror seed to a nonzero multiple of the seed `w̃_T`, which is transparent. -/
theorem strSeed_transparentColumn (T : List Bool) (s : Bool) :
    Transparent (((mirrorKindCharts M).strCarrier T).pass s) (mirrorStrSeed M T) := by
  obtain ⟨σ, -, e⟩ := edgeStr_seed M (D := D) T
  have hU := (edgeStr_unitary M (D := D) T).1
  have hom := edgeStr_hom M (D := D) T
  rw [mirror_strCarrier]
  intro a b
  have h := hom s a b
  have ht := strSeed_transparent M T s a b
  calc passageBlock ((mirrorStr M T).pass s) a b *ᵥ mirrorStrSeed M T
      = (edgeStr D T)ᴴ *ᵥ (passageBlock (((shoreKindCharts M).strCarrier T).pass s) a b *ᵥ
          (edgeStr D T *ᵥ mirrorStrSeed M T)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, h, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    _ = if a = b then mirrorStrSeed M T else 0 := by
        rw [e, Matrix.mulVec_smul, ht]
        split_ifs
        · rw [← e, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
        · simp

/-- **The seed of a mirror string is not zero.** -/
theorem strSeed_neColumn (T : List Bool) : mirrorStrSeed M T ≠ 0 := by
  obtain ⟨σ, hσ, e⟩ := edgeStr_seed M (D := D) T
  intro h
  rw [h, Matrix.mulVec_zero] at e
  exact strSeed_ne M T (smul_right_injective _ hσ (e.symm.trans (smul_zero σ).symm))

/-- **The seeds of the mirror strings are transparent for the coarse label wires**: the right action of `η` on
`ξ ⊗ w̃'_T` is `ξ η ⊗ w̃'_T`. -/
theorem seedCoarseColumn {N : ℕ} (sort : Fin N → Bool) (T : List Bool) (ξ η : (OF).Tup sort → ℂ) :
    adjRight (OF) sort ((mirrorKindCharts M).strCarrier T) η *ᵥ (fun z => ξ z.1 * mirrorStrSeed M T z.2) =
      fun z => (OF).frameProd sort ξ η z.1 * mirrorStrSeed M T z.2 := by
  have hh : ∀ (i : Fin N) (a c : (OF).X (sort i)),
      (passageBlock (((mirrorKindCharts M).strCarrier T).pass (sort i)) a c)ᴴ =
        passageBlock (((mirrorKindCharts M).strCarrier T).pass (sort i)) a c :=
    fun i a c => ((((mirrorKindCharts M).strCarrier T).magic (sort i)).hermitian a c).eq
  have hc := cableBlocks_adjoint_transparent (mirrorStrSeed M T)
    (fun i => ((mirrorKindCharts M).strCarrier T).pass (sort i)) hh
    (fun i => strSeed_transparentColumn M T (sort i))
  funext ⟨g, z⟩
  simp only [adjRight, rightActM, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, CodeFamily.frameProd]
  have key : ∀ (s b : CodeFamily.Tup (OF) sort),
      ∑ z', star ((OF).framePassage ((mirrorKindCharts M).strCarrier T) sort (z', b) (s, z)) *
        mirrorStrSeed M T z' = if b = s then mirrorStrSeed M T z else 0 := by
    intro s b
    have e := congrFun (hc b s) z
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] at e
    refine e.trans ?_
    split_ifs <;> rfl
  calc ∑ x, ∑ z', (∑ s, (OF).frameMul sort g (x, s) *
        ∑ b, star ((OF).framePassage ((mirrorKindCharts M).strCarrier T) sort (z', b) (s, z)) * η b) *
          (ξ x * mirrorStrSeed M T z')
      = ∑ x, ∑ s, ∑ b, (OF).frameMul sort g (x, s) * ξ x * η b *
          ∑ z', star ((OF).framePassage ((mirrorKindCharts M).strCarrier T) sort (z', b) (s, z)) *
            mirrorStrSeed M T z' := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z' _ => by ring
    _ = _ := by
        simp only [key, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true]

/-- **The seed of `S S'` is the seed of `S` beside that of `S'`.** -/
theorem strSeed_appendColumn : ∀ (T T' : List Bool) (t : strType q (T ++ T')),
    mirrorStrSeed M (T ++ T') t = mirrorStrSeed M T (strAppendEquiv T T' t).1 * mirrorStrSeed M T' (strAppendEquiv T T' t).2
  | [], T', t => by simp [mirrorStrSeed, strAppendEquiv]; rfl
  | a :: T, T', ⟨y, t⟩ => by
    show _ * mirrorStrSeed M (T ++ T') t =
      mirrorStrSeed M (a :: T) (y, (strAppendEquiv T T' t).1) * mirrorStrSeed M T' (strAppendEquiv T T' t).2
    rw [strSeed_appendColumn T T' t]
    simp only [mirrorStrSeed]
    ring

variable (k : ℕ) (r : Fin k)

local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass

/-- **`ε_{S,S'} (w̃_S ⊗ w̃_{S'}) = w̃_{S S'}`**: the seeds are transparent for the coarse classes. -/
theorem strConcat_stringSeedColumn (T T' : List Bool) :
    strConcat (mirrorKindCharts M) (listL k) T T' *ᵥ
        Evaluation.Frames.tensorVec (stringSeedC M k r T) (stringSeedC M k r T') = stringSeedC M k r (T ++ T') := by
  funext ⟨g, t⟩
  rw [strConcat_eq_appendRelabel, ← Matrix.mulVec_mulVec]
  have hc : ∀ (g' : ListTupC M k) (x : strType q T) (y : strType q T'),
      (concatGen (listL k) ((mirrorKindCharts M).strCarrier T) (Y := strType q T') *ᵥ
        Evaluation.Frames.tensorVec (stringSeedC M k r T) (stringSeedC M k r T')) (g', (x, y)) =
        pR g' * mirrorStrSeed M (T ++ T') ((strAppendEquiv T T').symm (x, y)) := by
    intro g' x y
    rw [concatGen_mulVec_tensorVec]
    have hv : (fun a => stringSeedC M k r T' (a, y)) = mirrorStrSeed M T' y • pR := by
      funext a; simp only [stringSeedC, mirrorSeedAt, Pi.smul_apply, smul_eq_mul]; ring
    have hlin : adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier T) (mirrorStrSeed M T' y • pR) =
        mirrorStrSeed M T' y • adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier T) pR := by
      rw [(isRightActionOf_adjRight (sort := listL k) ((mirrorKindCharts M).strCarrier T)).expand,
        (isRightActionOf_adjRight (sort := listL k) ((mirrorKindCharts M).strCarrier T)).expand pR, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_smul]
    have hs := seedCoarseColumn M (listL k) T pR pR
    rw [hv, hlin, Matrix.smul_mulVec]
    have hseed : stringSeedC M k r T = fun z => pR z.1 * mirrorStrSeed M T z.2 := rfl
    rw [hseed, hs, pR_idemColumn M k r, strSeed_appendColumn, Equiv.apply_symm_apply]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hW : concatGen (listL k) ((mirrorKindCharts M).strCarrier T) (Y := strType q T') *ᵥ
      Evaluation.Frames.tensorVec (stringSeedC M k r T) (stringSeedC M k r T') =
      fun p => pR p.1 * mirrorStrSeed M (T ++ T') ((strAppendEquiv T T').symm p.2) :=
    funext fun ⟨g', x, y⟩ => hc g' x y
  rw [hW]
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, appendRelabel, Matrix.of_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single g (fun x _ hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    if_neg (Ne.symm hx)) (by simp)]
  simp only [if_true]
  rw [Finset.sum_eq_single (strAppendEquiv T T' t).1, Finset.sum_eq_single (strAppendEquiv T T' t).2]
  · rw [if_pos (Prod.ext rfl rfl), Prod.mk.eta, Equiv.symm_apply_apply]
    rfl
  · intro y _ hy
    rw [if_neg (fun h => hy (congrArg Prod.snd h).symm)]
  · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg (fun h => hx (congrArg Prod.fst h).symm)]
  · simp

theorem placeOne_neColumn : ∃ g : ListTupC M k, pR g ≠ 0 := by
  obtain ⟨-, hne, -⟩ := legPass_seedColumn M k r true
  by_contra hall
  push_neg at hall
  exact hne (funext fun z => by simp [stringSeedC, mirrorSeedAt, hall z.1])

/-- **The seed of a string returning to the place is not zero.** -/
theorem stringSeed_neColumn (T : List Bool) : stringSeedC M k r T ≠ 0 := by
  obtain ⟨g, hg⟩ := placeOne_neColumn M k r
  have hs := strSeed_neColumn M T
  intro h
  apply hs
  funext y
  have e := congrFun h (g, y)
  simp only [stringSeedC, mirrorSeedAt, Pi.zero_apply, mul_eq_zero] at e
  rcases e with e | e
  · exact absurd e hg
  · exact e

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r)))
include hfin

/-- **The seeds** (7g): every seed `w̃_T` lies in `T^p`, is not zero, and is transparent for `c_T`. -/
theorem stringPassAux_seedsColumn (hk : 0 < k) : ∀ (T : List Bool) (b : Bool),
    returning (mirrorKindCharts M) (listL k) pR (b :: T) *ᵥ stringSeedC M k r (b :: T) = stringSeedC M k r (b :: T) ∧
      Transparent (stringPassAuxColumn M k r b T) (stringSeedC M k r (b :: T))
  | [], b => ⟨(legPass_seedColumn M k r b).1, (legPass_seedColumn M k r b).2.2⟩
  | b' :: T, b => by
    have ih := stringPassAux_seedsColumn hk T b'
    have ihl := stringPassAux_lawsColumn M k r hfin hk T b'
    have hD : ThetaData (lamRColumn pair ^ 2) (gluingConsColumn M k r b b' T)
        (returning (mirrorKindCharts M) (listL k) pR (b :: b' :: T))
        (gluingSourceGramColumn M k r [] b b' T) (gluingSourceProjColumn M k r [] b b' T) := gluing_thetaDataColumn M k r [] b b' T hk
    have hJ := transferPassC_onRange M k r hfin
    have hJa := transferPass_actionsC M k r hfin
    have hJt := transferPass_lettersC M k r hfin
    have hE := gluingSource_commutesColumn (S₀ := []) (legPass_onRangeColumn M k r b) hJ ihl.onRange
      (fun η a e => (legPass_actionsColumn M k r b η a e).2) (fun η a e => (hJa η a e).1) (fun η a e => (hJa η a e).2)
      ihl.left (legPass_lastColumn M k r b) hJt.1 hJt.2 ihl.first
    have hv := transparent_successiveCarrier (transparent_successiveCarrier (legPass_seedColumn M k r b).2.2
      (transferSeed_transparentC M k r)) ih.2
    have hT := hD.transparent_of_comm hE hv
    have himg : gluingConsColumn M k r b b' T *ᵥ
        Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (stringSeedC M k r [b]) (transferSeedColumn M k r))
          (stringSeedC M k r (b' :: T)) = stringSeedC M k r (b :: b' :: T) := by
      have e := gluing_transferSeed_mulVecColumn M k r [] b b' T (stringSeedC M k r [b]) (stringSeedC M k r (b' :: T))
      have e1 : returning (mirrorKindCharts M) (listL k) pR ([] ++ [b]) *ᵥ stringSeedC M k r [b] =
          stringSeedC M k r [b] := (legPass_seedColumn M k r b).1
      rw [e1, ih.1] at e
      exact e.trans (strConcat_stringSeedColumn M k r [b] (b' :: T))
    refine ⟨?_, ?_⟩
    · rw [← himg, Matrix.mulVec_mulVec, hD.Q_mul]
    · rw [← himg]
      exact hT

end Corner

end SymPlGH.Paper.Section15Steps
