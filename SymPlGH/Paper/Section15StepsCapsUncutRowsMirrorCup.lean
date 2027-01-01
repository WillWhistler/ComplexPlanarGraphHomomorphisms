module

public import SymPlGH.Paper.Section15StepsCapsUncutRowsAssembly

/-!
# Section 15.11, Lemma 15.52 ((10h)) for the fine classes of rows: the cup of `Vᵛ V` is transparent

The cup `∑ₓ ēₓ ⊗ eₓ` of the string `Vᵛ V` (uncut between its two letters) is transparent for the passage of the
fine classes of rows. The unit `∑ₓ eₓ ⊗ eₓ` of the transfer wire `𝒥` is transparent: up to `λ` it is `ι^*` of the cut
cup of `Vᵛ ⊗ V` with the transparent unit of the host in between (`ι` the bent gluing map of the host). The gluing map
`Θ_{Vᵛ,V}` carries the cut cup with the unit of `𝒥` in between to `λ` times the cup of `Vᵛ V`.

* `sandwich_transparent`: a transparent vector between the two legs of a transparent vector;
* `Corner.cupJ`, `Corner.cupJ_transparent`: the unit of the transfer wire;
* `Corner.mirrorCup_transparent`: the cup of `Vᵛ V` is transparent;
* `Corner.stripPass_capStr_commutes`: **(10h) on the strings**, both orders of the two letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {D H Z Mm : Type} [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H] [Fintype Z] [DecidableEq Z]
  [Fintype Mm] [DecidableEq Mm]

/-- **A transparent vector between the two legs of a transparent vector is transparent.** -/
theorem sandwich_transparent {cH : Matrix (H × D) (D × H) ℂ} {cZ : Matrix (Z × D) (D × Z) ℂ}
    {cM : Matrix (Mm × D) (D × Mm) ℂ} {ω : H × Mm → ℂ} {t : Z → ℂ} (hω : Transparent (successiveCarrierPassage cH cM) ω)
    (ht : Transparent cZ t) :
    Transparent (successiveCarrierPassage (successiveCarrierPassage cH cZ) cM) (fun p => ω (p.1.1, p.2) * t p.1.2) := by
  have h1 := (CommutesPass.passOne (cX := cH)).passKron (commutesPass_vecInsL (c := cM) ht)
  have h2 := h1.passComp (commutesPass_assoc cH cZ cM)
  have h := hω.map h2
  have e : (Carrier.assocMat H Z Mm * ((1 : Matrix H H ℂ) ⊗ₖ vecInsL (X := Mm) t)) *ᵥ ω =
      fun p => ω (p.1.1, p.2) * t p.1.2 := by
    funext ⟨⟨h, z⟩, m⟩
    rw [← Matrix.mulVec_mulVec, assocMat_mulVec_apply]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, vecInsL,
      Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  rwa [e] at h

end Generic

section Strip

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

local notation "JJ" => Fin q × Fin q

/-- **The unit of the transfer wire**, `∑ₓ eₓ ⊗ eₓ`. -/
def cupJ : JJ → ℂ := fun j => if j.1 = j.2 then 1 else 0

theorem blockAA_cupJ : blockAA M *ᵥ cupJ (q := q) = cupJ (q := q) := by
  have hom := (AL_AL_rightAct M).adjoint
  rw [conjTranspose_conjTranspose] at hom
  have h := hom true (refC M) (refC M)
  have e : cupJ (q := q) = coordinateCopy (C := Fin q) *ᵥ (fun _ => 1) := by
    funext j
    simp only [cupJ, coordinateCopy, Matrix.mulVec, dotProduct, mul_one]
    rw [Finset.sum_eq_single j.1]
    · by_cases hj : j.1 = j.2 <;> simp [hj, Prod.ext_iff, eq_comm]
    · intro x _ hx; simp [Prod.ext_iff, Ne.symm hx]
    · simp
  rw [e, Matrix.mulVec_mulVec]
  change (passageBlock ((M.AL.tensor M.AL).pass true) (refC M) (refC M) * coordinateCopy (C := Fin q)) *ᵥ _ = _
  rw [h, ← Matrix.mulVec_mulVec, blockA_ones]

theorem star_legCup (h : strType q [false]) (m y : strType q [true]) (hy : y.1 = h.1) :
    star (legCup (S := S) (h, m)) = refBlock M [true] y m := by
  rw [legCup_apply, refBlock_leg, Matrix.mul_apply, star_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [legStrip_apply, Matrix.conjTranspose_apply]
  rw [hy]
  simp only [legU, Bool.cond_false, Bool.cond_true, Matrix.map_apply, star_mul', star_star]

/-- The cut cup of `Vᵛ ⊗ V` with the cup of the host in between. -/
def hostCupSandwich : (strType q [false] × strType q [true, false]) × strType q [true] → ℂ :=
  fun p => legCup (S := S) (p.1.1, p.2) * cupStr (q := q) true p.1.2

theorem hostBend_apply' (h : strType q [false]) (z : strType q [true, false]) (m : strType q [true]) (k : JJ) :
    hostBend M ((h, z), m) k = legCup (S := S) (h, oneLetter (q := q) true z.1) *
      legCup (S := S) (oneLetter (q := q) false z.2.1, m) * blockAA M (z.1, z.2.1) k :=
  hostBend_apply M h z m k

/-- **`ι^*` of the cut cup with the cup of the host in between is `λ` times the unit of the transfer wire.** -/
theorem hostBend_adj_sandwich : (hostBend M)ᴴ *ᵥ hostCupSandwich (q := q) (S := S) = lamR pair • cupJ (q := q) := by
  funext k
  have inner : ∀ z : strType q [true, false], ∑ h : strType q [false], ∑ m : strType q [true],
      star (hostBend M ((h, z), m) k) * hostCupSandwich (q := q) (S := S) ((h, z), m) =
      cupStr (q := q) true z * (blockAA M k (z.1, z.2.1) * lamR pair) := by
    intro z
    simp only [hostBend_apply', hostCupSandwich, cupStr, legPairEquiv_apply]
    by_cases hz : z.1 = z.2.1
    · simp only [hz, if_true, mul_one, one_mul]
      have hB : star (blockAA M (z.2.1, z.2.1) k) = blockAA M k (z.2.1, z.2.1) := by
        have e := congrFun (congrFun (blockAA_herm M) k) (z.2.1, z.2.1)
        rwa [Matrix.conjTranspose_apply] at e
      have e1 : ∀ h : strType q [false], ∑ m : strType q [true],
          star (legCup (S := S) (h, oneLetter (q := q) true z.2.1) * legCup (S := S) (oneLetter (q := q) false z.2.1, m) *
            blockAA M (z.2.1, z.2.1) k) * legCup (S := S) (h, m) =
          blockAA M k (z.2.1, z.2.1) * (star (legCup (S := S) (h, oneLetter (q := q) true z.2.1)) *
            legCup (S := S) (h, oneLetter (q := q) true z.2.1)) := by
        intro h
        rw [← legCup_sumM M h (oneLetter (q := q) true z.2.1), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [star_mul', star_mul', hB, star_legCup M (oneLetter (q := q) false z.2.1) m (oneLetter (q := q) true z.2.1) rfl]
        ring
      simp only [e1, ← Finset.mul_sum]
      rw [legCup_normH M (oneLetter (q := q) true z.2.1)]
    · simp only [hz, if_false, mul_zero, zero_mul, Finset.sum_const_zero]
  calc ((hostBend M)ᴴ *ᵥ hostCupSandwich (q := q) (S := S)) k
      = ∑ h : strType q [false], ∑ z : strType q [true, false], ∑ m : strType q [true],
          star (hostBend M ((h, z), m) k) * hostCupSandwich (q := q) (S := S) ((h, z), m) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    _ = ∑ z : strType q [true, false], cupStr (q := q) true z * (blockAA M k (z.1, z.2.1) * lamR pair) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => inner z
    _ = lamR pair * (blockAA M *ᵥ cupJ (q := q)) k := by
        have hs : ∀ f : strType q [true, false] → ℂ,
            ∑ z, f z = ∑ j : Fin q × Fin q, f ((hostStrEquiv (q := q)).symm j) :=
          fun f => (Equiv.sum_comp (hostStrEquiv (q := q)).symm f).symm
        rw [hs]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, cupStr, cupJ]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show legPairEquiv true ((hostStrEquiv (q := q)).symm j) = j from rfl,
          show ((hostStrEquiv (q := q)).symm j).1 = j.1 from rfl,
          show ((hostStrEquiv (q := q)).symm j).2.1 = j.2 from rfl]
        split_ifs <;> ring
    _ = _ := by rw [blockAA_cupJ, Pi.smul_apply, smul_eq_mul]

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPass M 1) (transferRangeProj M 1 0)))

include hfin in
/-- **The unit of the transfer wire is transparent for the passage of the fine classes of rows.** -/
theorem cupJ_transparent : Transparent (transferStripPass M) (cupJ (q := q)) := by
  have hS : Transparent (successiveCarrierPassage (successiveCarrierPassage (stripPass M [false])
      (stripPass M [true, false])) (stripPass M [true])) (hostCupSandwich (q := q) (S := S)) :=
    sandwich_transparent (legCup_transparent M) (hostCup_transparent M hfin)
  have hadj := commutesPass_adjoint_of_herm (transferStripPass_onRange M hfin).block_herm
    (passageBlock_successive_herm (passageBlock_successive_herm (stripPass_onRange M hfin [false]).block_herm
      (stripPass_onRange M hfin [true, false]).block_herm) (stripPass_onRange M hfin [true]).block_herm)
    (hostBend_commutes M hfin)
  have h := hS.map hadj
  rw [hostBend_adj_sandwich] at h
  have e := h.smul (lamR pair)⁻¹
  rwa [smul_smul, inv_mul_cancel₀ lamR_ne_zero, one_smul] at e

/-- The cut cup of `Vᵛ ⊗ V` with the unit of the transfer wire in between. -/
def transferSandwich : (strType q [false] × JJ) × strType q [true] → ℂ :=
  fun p => legCup (S := S) (p.1.1, p.2) * cupJ (q := q) p.1.2

/-- **The gluing map `Θ_{Vᵛ,V}` carries the cut cup with the unit of `𝒥` in between to `λ` times the cup.** -/
theorem gluing_transferSandwich :
    stripGluing M [] false true [] *ᵥ transferSandwich (q := q) (S := S) =
      lamR pair • (cupStr (q := q) false : strType q [false, true] → ℂ) := by
  have hB : ((refBlock M ([] ++ [false]) ⊗ₖ blockAA M) ⊗ₖ refBlock M [true]) *ᵥ
      transferSandwich (q := q) (S := S) = transferSandwich (q := q) (S := S) := by
    funext p
    obtain ⟨⟨h, j⟩, m⟩ := p
    have ej := congrFun (blockAA_cupJ M) j
    simp only [Matrix.mulVec, dotProduct] at ej
    have em : ∀ h' : strType q [false], legCup (S := S) (h', m) =
        ∑ m' : strType q [true], legCup (S := S) (h', m') * refBlock M [true] m m' :=
      fun h' => (legCup_sumM M h' m).symm
    have eh : legCup (S := S) (h, m) = ∑ h' : strType q [false], legCup (S := S) (h', m) * refBlock M [false] h h' :=
      (legCup_sumH M m h).symm
    calc (((refBlock M ([] ++ [false]) ⊗ₖ blockAA M) ⊗ₖ refBlock M [true]) *ᵥ transferSandwich (q := q) (S := S))
          ((h, j), m)
        = ∑ h' : strType q [false], ∑ j' : JJ, ∑ m' : strType q [true],
            (legCup (S := S) (h', m') * refBlock M [true] m m' * refBlock M [false] h h') *
              (blockAA M j j' * cupJ (q := q) j') := by
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun j' _ =>
            Finset.sum_congr rfl fun m' _ => ?_
          simp only [kroneckerMap_apply, transferSandwich]
          rw [show refBlock M ([] ++ [false]) = refBlock M [false] from rfl]
          ring
      _ = (∑ h' : strType q [false], (∑ m' : strType q [true], legCup (S := S) (h', m') * refBlock M [true] m m') *
            refBlock M [false] h h') * ∑ j' : JJ, blockAA M j j' * cupJ (q := q) j' := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
      _ = transferSandwich (q := q) (S := S) ((h, j), m) := by
          simp only [← em, ← eh, ej, transferSandwich]
  rw [stripGluing_eq, ← Matrix.mulVec_mulVec, hB, thetaContract_eq_funMat]
  funext t
  rw [funMat_mulVec]
  show legCup (S := S) (oneLetter (q := q) false t.1, t.2) * (if t.1 = t.2.1 then 1 else 0) =
    lamR pair * (if t.1 = t.2.1 then 1 else 0)
  by_cases ht : t.1 = t.2.1
  · rw [if_pos ht, mul_one, mul_one]
    exact legCup_diag M _ _ ht.symm
  · rw [if_neg ht, mul_zero, mul_zero]

include hfin in
/-- **The cup of `Vᵛ V` is transparent for the passage of the fine classes of rows.** -/
theorem mirrorCup_transparent : Transparent (stripPass M [false, !false]) (cupStr (q := q) false) := by
  have hS : Transparent (successiveCarrierPassage (successiveCarrierPassage (stripPass M [false])
      (transferStripPass M)) (stripPass M [true])) (transferSandwich (q := q) (S := S)) :=
    sandwich_transparent (legCup_transparent M) (cupJ_transparent M hfin)
  have hG : CommutesPass (successiveCarrierPassage (successiveCarrierPassage (stripPass M [false])
      (transferStripPass M)) (stripPass M [true])) (stripPass M [false, true]) (stripGluing M [] false true []) :=
    stripGluing_commutes M hfin [] false true []
  have h := hS.map hG
  rw [gluing_transferSandwich] at h
  have e := h.smul (lamR pair)⁻¹
  rwa [smul_smul, inv_mul_cancel₀ lamR_ne_zero, one_smul] at e

include hfin in
/-- The cups of both orders of the two letters are transparent. -/
theorem cupStr_transparent (b : Bool) : Transparent (stripPass M [b, !b]) (cupStr (q := q) b) := by
  cases b
  · exact mirrorCup_transparent M hfin
  · exact hostCup_transparent M hfin

end Corner

end Strip

section Final

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

namespace Corner

include xfer roots conj keep positive in
/-- **Lemma 15.52 ((10h)) on the strings without lists**: for nonempty strings `S`, `S'` of legs and both orders of
the two letters, the cap of the leg on the two middle letters of `S (b, !b) S'`, uncut, commutes with the passages
`u_T` of the fine classes of rows through the strings returning to the place at one number. -/
theorem stripPass_capStr_commutes :
    ∀ (S₁ S₂ : List Bool), S₁ ≠ [] → S₂ ≠ [] → ∀ b : Bool,
      CommutesPass (stripPass M (S₁ ++ ([b, !b] ++ S₂))) (stripPass M (S₁ ++ S₂)) (capStr (q := q) S₁ S₂ b) := by
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive 0 0
  exact capStr_strip_commutes_of_cup M hfin (cupStr_transparent M hfin)

end Corner

end Final

end SymPlGH.Paper.Section15Steps
