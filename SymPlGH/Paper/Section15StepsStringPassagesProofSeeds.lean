module

public import SymPlGH.Paper.Section15StepsStringPassagesProofTransferInsert
public import SymPlGH.Paper.Section15StepsStringPassagesProofCoarseHom

/-!
# Section 15.11, Lemma 15.38 (7g): the seeds of the strings

The seed `w̃_T = p ⊗ w̃ ⊗ ⋯` of a string returning to the place is not zero, lies in `T^p`, and is
transparent for `c_T`. For `b b' T` it is the image under `Θ_{b, b' T}` of `w̃_b ⊗ w̃_𝒥 ⊗ w̃_{b' T}`
(`gluing_transferSeed_mulVec`, the seeds being transparent for the coarse classes), which is transparent for
the passage through the source; `Θ` carries transparent vectors to transparent vectors.

* `ThetaData.transparent_of_comm`: transparency is carried across `Θ`.
* `strSeed_append`, `strConcat_stringSeed`: `ε_{S,S'} (w̃_S ⊗ w̃_{S'}) = w̃_{S S'}`.
* `stringSeed_ne`, `stringPass_seeds`: the seeds of 7g.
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

namespace ThetaData

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {κ : ℂ} {Θ : Matrix Y X ℂ} {Q : Matrix Y Y ℂ} {E P : Matrix X X ℂ} (h : ThetaData κ Θ Q E P)
include h

/-- **Transparency is carried across `Θ`** when the passage commutes with `E`. -/
theorem transparent_of_comm {c : Matrix (X × D) (D × X) ℂ} (hE : CommutesPass c c E) {v : X → ℂ}
    (hv : Transparent c v) : Transparent (thetaPass κ Θ c) (Θ *ᵥ v) := by
  intro a b
  have hb := (commutesPass_iff_block c c E).1 hE a b
  have e : Θ * passageBlock c a b * Θᴴ * Θ = κ • (Θ * passageBlock c a b) := by
    rw [Matrix.mul_assoc _ Θᴴ, h.iso, Matrix.mul_smul, Matrix.mul_assoc, hb, ← Matrix.mul_assoc, h.mul_E]
  rw [passageBlock_thetaPass, Matrix.smul_mulVec, Matrix.mulVec_mulVec, e, Matrix.smul_mulVec, smul_smul,
    inv_mul_cancel₀ h.ne, one_smul, ← Matrix.mulVec_mulVec, hv a b]
  split_ifs <;> simp

end ThetaData

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

local notation "S" => pair.rightSupport
local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- **The seed of `S S'` is the seed of `S` beside that of `S'`.** -/
theorem strSeed_append : ∀ (T T' : List Bool) (t : strType q (T ++ T')),
    strSeed M (T ++ T') t = strSeed M T (strAppendEquiv T T' t).1 * strSeed M T' (strAppendEquiv T T' t).2
  | [], T', t => by simp [strSeed, strAppendEquiv]; rfl
  | a :: T, T', ⟨y, t⟩ => by
    show _ * strSeed M (T ++ T') t =
      strSeed M (a :: T) (y, (strAppendEquiv T T' t).1) * strSeed M T' (strAppendEquiv T T' t).2
    rw [strSeed_append T T' t]
    simp only [strSeed]
    ring

variable (k : ℕ) (r : Fin k)

local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listR k) r charts.right.referenceClass

/-- **`ε_{S,S'} (w̃_S ⊗ w̃_{S'}) = w̃_{S S'}`**: the seeds are transparent for the coarse classes. -/
theorem strConcat_stringSeed (T T' : List Bool) :
    strConcat (shoreKindCharts M) (listR k) T T' *ᵥ
        Evaluation.Frames.tensorVec (stringSeed M k r T) (stringSeed M k r T') = stringSeed M k r (T ++ T') := by
  funext ⟨g, t⟩
  rw [strConcat_eq_appendRelabel, ← Matrix.mulVec_mulVec]
  have hc : ∀ (g' : ListTup M k) (x : strType q T) (y : strType q T'),
      (concatGen (listR k) ((shoreKindCharts M).strCarrier T) (Y := strType q T') *ᵥ
        Evaluation.Frames.tensorVec (stringSeed M k r T) (stringSeed M k r T')) (g', (x, y)) =
        pR g' * strSeed M (T ++ T') ((strAppendEquiv T T').symm (x, y)) := by
    intro g' x y
    rw [concatGen_mulVec_tensorVec]
    have hv : (fun a => stringSeed M k r T' (a, y)) = strSeed M T' y • pR := by
      funext a; simp only [stringSeed, Pi.smul_apply, smul_eq_mul]; ring
    have hlin : adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier T) (strSeed M T' y • pR) =
        strSeed M T' y • adjRight (OF) (listR k) ((shoreKindCharts M).strCarrier T) pR := by
      rw [(isRightActionOf_adjRight (sort := listR k) ((shoreKindCharts M).strCarrier T)).expand,
        (isRightActionOf_adjRight (sort := listR k) ((shoreKindCharts M).strCarrier T)).expand pR, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_smul]
    have hs := seedCoarse M (listR k) T pR pR
    rw [hv, hlin, Matrix.smul_mulVec]
    have hseed : stringSeed M k r T = fun z => pR z.1 * strSeed M T z.2 := rfl
    rw [hseed, hs, pR_idem M k r, strSeed_append, Equiv.apply_symm_apply]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hW : concatGen (listR k) ((shoreKindCharts M).strCarrier T) (Y := strType q T') *ᵥ
      Evaluation.Frames.tensorVec (stringSeed M k r T) (stringSeed M k r T') =
      fun p => pR p.1 * strSeed M (T ++ T') ((strAppendEquiv T T').symm p.2) :=
    funext fun ⟨g', x, y⟩ => hc g' x y
  rw [hW]
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, appendRelabel, Matrix.of_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single g (fun x _ hx => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    if_neg (Ne.symm hx)) (fun h => (h (Finset.mem_univ g)).elim)]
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

theorem placeOne_ne : ∃ g : ListTup M k, pR g ≠ 0 := by
  obtain ⟨-, hne, -⟩ := legPass_seed M k r true
  by_contra hall
  push_neg at hall
  exact hne (funext fun z => mul_eq_zero_of_left (hall z.1) (strSeed M [true] z.2))

/-- **The seed of a string returning to the place is not zero.** -/
theorem stringSeed_ne (T : List Bool) : stringSeed M k r T ≠ 0 := by
  obtain ⟨g, hg⟩ := placeOne_ne M k r
  have hs := strSeed_ne M T
  intro h
  apply hs
  funext y
  have e := congrFun h (g, y)
  simp only [stringSeed, Pi.zero_apply, mul_eq_zero] at e
  rcases e with e | e
  · exact absurd e hg
  · exact e

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPass M k) (transferRangeProj M k r)))
include hfin

/-- **The seeds** (7g): every seed `w̃_T` lies in `T^p`, is not zero, and is transparent for `c_T`. -/
theorem stringPassAux_seeds (hk : 0 < k) : ∀ (T : List Bool) (b : Bool),
    returning (shoreKindCharts M) (listR k) pR (b :: T) *ᵥ stringSeed M k r (b :: T) = stringSeed M k r (b :: T) ∧
      Transparent (stringPassAux M k r b T) (stringSeed M k r (b :: T))
  | [], b => ⟨(legPass_seed M k r b).1, (legPass_seed M k r b).2.2⟩
  | b' :: T, b => by
    have ih := stringPassAux_seeds hk T b'
    have ihl := stringPassAux_laws M k r hfin hk T b'
    have hD : ThetaData (lamR pair ^ 2) (gluingCons M k r b b' T)
        (returning (shoreKindCharts M) (listR k) pR (b :: b' :: T))
        (gluingSourceGram M k r [] b b' T) (gluingSourceProj M k r [] b b' T) := gluing_thetaData M k r [] b b' T hk
    have hJ := transferPass_onRange M k r hfin
    have hJa := transferPass_actions M k r hfin
    have hJt := transferPass_letters M k r hfin
    have hE := gluingSource_commutes (S₀ := []) (legPass_onRange M k r b) hJ ihl.onRange
      (fun η a e => (legPass_actions M k r b η a e).2) (fun η a e => (hJa η a e).1) (fun η a e => (hJa η a e).2)
      ihl.left (legPass_last M k r b) hJt.1 hJt.2 ihl.first
    have hv := transparent_successiveCarrier (transparent_successiveCarrier (legPass_seed M k r b).2.2
      (transferSeed_transparent M k r)) ih.2
    have hT := hD.transparent_of_comm hE hv
    have himg : gluingCons M k r b b' T *ᵥ
        Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (stringSeed M k r [b]) (transferSeed M k r))
          (stringSeed M k r (b' :: T)) = stringSeed M k r (b :: b' :: T) := by
      have e := gluing_transferSeed_mulVec M k r [] b b' T (stringSeed M k r [b]) (stringSeed M k r (b' :: T))
      have e1 : returning (shoreKindCharts M) (listR k) pR ([] ++ [b]) *ᵥ stringSeed M k r [b] =
          stringSeed M k r [b] := (legPass_seed M k r b).1
      rw [e1, ih.1] at e
      exact e.trans (strConcat_stringSeed M k r [b] (b' :: T))
    refine ⟨?_, ?_⟩
    · rw [← himg, Matrix.mulVec_mulVec, hD.Q_mul]
    · rw [← himg]
      exact hT

end Corner

end SymPlGH.Paper.Section15Steps
