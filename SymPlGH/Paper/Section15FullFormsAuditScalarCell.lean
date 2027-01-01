module

public import SymPlGH.Paper.Section15FullFormsAuditScalar
public import SymPlGH.Paper.Section15PrintedFamilyPositivity
public import SymPlGH.Paper.Section15PiecesT2_1572DualTransparent
public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsAlg
public import SymPlGH.Paper.Section15PiecesT3_1572
public import SymPlGH.Paper.Section15StepsLiftsSandwichRealisable
public import SymPlGH.Paper.Section15NumberingPartialTrace

/-!
# Lemma 15.70 in full at the family of (5c)

**Lemma 15.70** (Step 7: the scalar law) at the algebra `𝒩` of numberings of the family of (5c), with its realisable
maps (`printedFamilyRealisable`: zero or the restriction of a realisable map with lists, (PF) at finite type):

* `numberingRealisable_of_nilLift`: a realisable map of `𝒩 ⊗ T` for the empty string `T` is a realisable map of `𝒩`;
* `string_map_scalar`: for a realisable map `u` from `𝒩`, cut by a minimal realisable central projection `k`, into a
  string `𝒩 ⊗ (Vᵛ V)^n` that commutes with the two actions of `𝒩`, `u^*u = 𝔯_k(u^*u) k` with `𝔯_k(u^*u) ≥ 0`, and
  `𝔯_k(u^*u) = 0` only if `u = 0`: `u^*u` is realisable, as a composite of the realisable maps `u^*` and `u`, and the
  two actions of `𝒩` on the string respect adjoints;
* `lemma_15_70_full_printed`: all of Lemma 15.70 at the family of (5c).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)
  {k : ℕ} {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "JL" => jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LS" => KindCharts.legString (shoreKindCharts M)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

include conj keep in
/-- **A realisable map of `𝒩 ⊗ T` for the empty string `T` is a realisable map of `𝒩`.** -/
theorem numberingRealisable_of_nilLift (T : Matrix (Fin k) (Fin k) ℂ)
    (h : LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (JL []) (JL []) (LS []) (LS [])
      (T ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ))) :
    NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R T := by
  obtain ⟨F, hFc, hF, ⟨c, hc, hFr⟩, hFl, hFrt⟩ := h
  let G : Matrix Cs.frameCode.H Cs.frameCode.H ℂ := Matrix.of fun a b => F (a, ()) (b, ())
  have hlit : ∀ z, listRightThrough M xfer roots conj keep positive d lxfer hpc (JL []) z =
      rightMulM Cs.fullMul z ⊗ₖ (1 : Matrix Unit Unit ℂ) := fun z =>
    frameRight_literal Cs (JL []) (jointLeg_nil_block M xfer roots conj keep positive d lxfer hpc _) z
  have entry : ∀ {A B : Matrix (Cs.frameCode.H × Unit) (Cs.frameCode.H × Unit) ℂ}, A = B →
      ∀ a b, A (a, ()) (b, ()) = B (a, ()) (b, ()) := fun h a b => by rw [h]
  have h1 : ∀ u v : strType q [], (1 : Matrix (strType q []) (strType q []) ℂ) u v = 1 := fun u v => by
    cases u; cases v; rfl
  have hd : (default : strType q []) = () := rfl
  refine ⟨G, ?_, ?_, ?_, fun x => ?_, fun z => ?_⟩
  · ext a b
    have := entry hFc a b
    simpa [G, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, h1, hd] using this
  · ext a b
    have := entry hF a b
    simpa [G, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, h1, hd]
      using this
  · refine (fullListRealisable_iff_frameWC M xfer roots conj keep positive d lxfer hpc hper G).mpr ⟨c, hc, ?_⟩
    have hW := frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs
    have h1 := WordChart.Realisable.unitRight C conj keep hW
    have h2 := WordChart.Realisable.unitRight_symm hW
    have h3 := (h1.comp hFr).comp h2
    refine h3.of_eq ?_
    ext a b
    simp [G, Matrix.mul_apply, Fintype.sum_prod_type, coordRelabel_apply, h1, hd]
  · ext a b
    have := entry (hFl x) a b
    simpa [G, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, h1, hd] using this
  · ext a b
    have := entry (hFrt z) a b
    rw [hlit z] at this
    simpa [G, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, h1, hd] using this

include conj keep in
/-- **A map from `𝒩`, cut by `k`, into a string that commutes with the two actions** (Lemma 15.70): for a realisable
map `u` from `𝒩 = 𝒩 ⊗ (Vᵛ V)^0` into `𝒩 ⊗ (Vᵛ V)^n` commuting with the left action `L_z ⊗ 1` and with the right
action of `𝒩` on the string, with `u (L_k ⊗ 1) = u` for a minimal realisable central projection `k`,
`u^*u = 𝔯_k(u^*u) (L_k ⊗ 1)` with `𝔯_k(u^*u) ≥ 0`, and `𝔯_k(u^*u) = 0` only if `u = 0`. -/
theorem string_map_scalar {kk : Fin k → ℂ}
    (hk : (frobNumberingAlgebra R).MinimalRealisable
      (printedFamilyRealisable M xfer roots conj keep positive d lxfer hpc hper R) kk) (n : ℕ)
    (u : Matrix (Fin k × (DWn) n) (Fin k × (DWn) 0) ℂ)
    (hu : LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (JL (doubledWord 0))
      (JL (doubledWord n)) (LS (doubledWord 0)) (LS (doubledWord n)) u)
    (hlu : ∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ)) * u =
      u * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)))
    (hru : ∀ z, numRightString M xfer roots conj keep positive d lxfer hpc R n z * u =
      u * numRightString M xfer roots conj keep positive d lxfer hpc R 0 z)
    (hcut : u * (leftMulR (frobRegAlg R) kk ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) = u) :
    ∃ ω : ℝ, 0 ≤ ω ∧ uᴴ * u = (ω : ℂ) • (leftMulR (frobRegAlg R) kk ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) ∧
      (ω = 0 → u = 0) := by
  have h1 : ∀ a b : strType q [], (1 : Matrix (strType q []) (strType q []) ℂ) a b = 1 := fun a b => by
    cases a; cases b; rfl
  have hsub : ∀ a b : strType q (doubledWord 0), a = b := fun a b => by
    change strType q [] at a b
    cases a; cases b; rfl
  have hs0 : ∀ (f : strType q (doubledWord 0) → ℂ) (t₀ : strType q (doubledWord 0)), ∑ t, f t = f t₀ :=
    fun f t₀ => Finset.sum_eq_single_of_mem t₀ (Finset.mem_univ _) (fun t _ ht => absurd (hsub t t₀) ht)
  let u' : Matrix (Fin k × (DWn) n) (Fin k) ℂ := Matrix.of fun y i => u y (i, ())
  have back : ∀ (A : Matrix (Fin k × (DWn) n) (Fin k × strType q []) ℂ) (B : Matrix (Fin k × (DWn) n) (Fin k) ℂ),
      (∀ y i, A y (i, ()) = B y i) → A = Matrix.of fun y p => B y p.1 := fun A B h => by
    ext y ⟨i, ⟨⟩⟩; exact h y i
  have hu' : u = Matrix.of fun y p => u' y p.1 := back u u' fun _ _ => rfl
  -- `u^*u` in the coordinates of `𝒩`
  have hT : uᴴ * u = (u'ᴴ * u') ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ) := by
    ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    simp [u', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, h1]
  have hreal : printedFamilyRealisable M xfer roots conj keep positive d lxfer hpc hper R (u'ᴴ * u') := by
    right
    apply numberingRealisable_of_nilLift M xfer roots conj keep positive d lxfer hpc hper R
    rw [← hT]
    exact liftNumberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper R
      (liftNumberingRealisable_adjoint M xfer roots conj keep positive d lxfer hpc hper R hu) hu
  have ent : ∀ {A B : Matrix (Fin k × (DWn) n) (Fin k × strType q []) ℂ}, A = B → ∀ y i,
      A y (i, ()) = B y (i, ()) := fun h y i => by rw [h]
  have hlam : ∀ a, u' * (frobNumberingAlgebra R).nlmul a =
      (leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ)) * u' := by
    intro a; ext y i
    have := ent (hlu a) y i
    have e : ∀ x, ∑ x₁ : strType q (doubledWord 0), u y (x, x₁) * leftMulR (frobRegAlg R) a x i =
        u y (x, ()) * leftMulR (frobRegAlg R) a x i := fun x => hs0 _ ()
    simp only [frobNumberingAlgebra_nlmul]
    simpa [u', Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, h1, e] using this.symm
  have hrho : ∀ a, u' * (frobNumberingAlgebra R).nrmul a =
      numRightString M xfer roots conj keep positive d lxfer hpc R n a * u' := by
    intro a; ext y i
    have := ent (hru a) y i
    have e : ∀ x, ∑ x₁ : strType q (doubledWord 0), u y (x, x₁) * rightMulR (frobRegAlg R) a x i =
        u y (x, ()) * rightMulR (frobRegAlg R) a x i := fun x => hs0 _ ()
    simp only [frobNumberingAlgebra_nrmul]
    simpa [u', numRightString, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, h1, e]
      using this.symm
  have slam : ∀ a, ∃ a', ((frobNumberingAlgebra R).nlmul a')ᴴ = (frobNumberingAlgebra R).nlmul a ∧
      (leftMulR (frobRegAlg R) a' ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ))ᴴ =
        leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ) := by
    intro a
    refine ⟨regAlgStar (frobRegAlg R) a, ?_, ?_⟩
    · simp only [frobNumberingAlgebra_nlmul]
      rw [← frobRegAlg_leftMulR_adj, Matrix.conjTranspose_conjTranspose]
    · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← frobRegAlg_leftMulR_adj,
        Matrix.conjTranspose_conjTranspose]
  have srho : ∀ a, ∃ a', ((frobNumberingAlgebra R).nrmul a')ᴴ = (frobNumberingAlgebra R).nrmul a ∧
      (numRightString M xfer roots conj keep positive d lxfer hpc R n a')ᴴ =
        numRightString M xfer roots conj keep positive d lxfer hpc R n a := by
    intro a
    refine ⟨rightStar (frobRegAlg R) a, ?_, ?_⟩
    · simp only [frobNumberingAlgebra_nrmul]
      rw [← SignedCoordsAt.rightMulR_conjTranspose_rightStar R a, Matrix.conjTranspose_conjTranspose]
    · rw [← numRightString_conjTranspose M xfer roots conj keep positive d lxfer hpc R n a,
        Matrix.conjTranspose_conjTranspose]
  have hcut' : u' * (frobNumberingAlgebra R).nlmul kk = u' := by
    ext y i
    have := ent hcut y i
    have e : ∀ x, ∑ x₁ : strType q (doubledWord 0), u y (x, x₁) * leftMulR (frobRegAlg R) kk x i =
        u y (x, ()) * leftMulR (frobRegAlg R) kk x i := fun x => hs0 _ ()
    simp only [frobNumberingAlgebra_nlmul]
    simpa [u', Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, h1, e] using this
  obtain ⟨ω, hω, hM, h0⟩ := NumberingAlgebra.cut_map_scalar (frobNumberingAlgebra_laws R)
    (printedFamily_realisableEndos M xfer roots conj keep positive d lxfer hpc hper R) hk u'
    (fun a => leftMulR (frobRegAlg R) a ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ))
    (numRightString M xfer roots conj keep positive d lxfer hpc R n) hlam hrho slam srho hcut' hreal
  refine ⟨ω, hω, ?_, fun hz => ?_⟩
  · rw [hT, hM, Matrix.smul_kronecker]
    rfl
  · rw [hu', h0 hz]
    ext y p
    simp

include conj keep in
/-- **Lemma 15.70 (Step 7: the scalar law)** in full at the algebra `𝒩` of numberings of the family of (5c), with its
realisable maps (`printedFamilyRealisable`, (PF) at finite type):
(1) a nonzero realisable central projection `h` of least rank below a place `z` (a realisable central projection;
    `z = 𝔷_{c₀}` for the projection fixed in Section 15) is minimal;
(2) at a minimal realisable central projection `k`, the scalar law (15.scalar), and `𝔯_k(x)` is the value of `x` at
    every nonzero central projection below `k` (for `k = h`, the reading at the base point);
(3) for a realisable map `u` from `𝒩`, cut by `k`, into a string `𝒩 ⊗ (Vᵛ V)^n` that commutes with the two actions,
    `u^*u = 𝔯_k(u^*u) k` with `𝔯_k(u^*u) ≥ 0`, and `𝔯_k(u^*u) = 0` only if `u = 0`. -/
theorem lemma_15_70_full_printed :
    (∀ z h : Fin k → ℂ, (frobNumberingAlgebra R).IsCentralProj h → h ≠ 0 →
      printedFamilyRealisable M xfer roots conj keep positive d lxfer hpc hper R (leftMulR (frobRegAlg R) h) →
      (frobNumberingAlgebra R).Le h z →
      (∀ k', (frobNumberingAlgebra R).IsCentralProj k' → k' ≠ 0 →
        printedFamilyRealisable M xfer roots conj keep positive d lxfer hpc hper R (leftMulR (frobRegAlg R) k') →
        (frobNumberingAlgebra R).Le k' z → (leftMulR (frobRegAlg R) h).rank ≤ (leftMulR (frobRegAlg R) k').rank) →
      (frobNumberingAlgebra R).MinimalRealisable
        (printedFamilyRealisable M xfer roots conj keep positive d lxfer hpc hper R) h) ∧
    ∀ {kk : Fin k → ℂ}, (frobNumberingAlgebra R).MinimalRealisable
        (printedFamilyRealisable M xfer roots conj keep positive d lxfer hpc hper R) kk →
      (∀ {T : Matrix (Fin k) (Fin k) ℂ}, printedFamilyRealisable M xfer roots conj keep positive d lxfer hpc hper R T →
        T.PosSemidef →
        (∀ a, T * leftMulR (frobRegAlg R) a = leftMulR (frobRegAlg R) a * T) →
        (∀ a, T * rightMulR (frobRegAlg R) a = rightMulR (frobRegAlg R) a * T) →
        ∃ x : Fin k → ℂ, T = leftMulR (frobRegAlg R) x ∧ (frobNumberingAlgebra R).IsCentralElem x ∧
          (∃ (l : ℝ) (v : Fin k → ℂ), 0 ≤ l ∧ (frobNumberingAlgebra R).IsCentralProj v ∧ x = (l : ℂ) • v ∧
            (x ≠ 0 → printedFamilyRealisable M xfer roots conj keep positive d lxfer hpc hper R
              (leftMulR (frobRegAlg R) v))) ∧
          ∃ ω : ℝ, 0 ≤ ω ∧ regAlgProd (frobRegAlg R) x kk = (ω : ℂ) • kk ∧
            (∀ k', (frobNumberingAlgebra R).IsCentralProj k' → (frobNumberingAlgebra R).Le k' kk →
              regAlgProd (frobRegAlg R) x k' = (ω : ℂ) • k') ∧
            ∀ (b : Fin k → ℂ) (t : ℂ), (frobNumberingAlgebra R).IsCentralProj b → b ≠ 0 →
              (frobNumberingAlgebra R).Le b kk → regAlgProd (frobRegAlg R) x b = t • b → t = ω) ∧
      ∀ (n : ℕ) (u : Matrix (Fin k × (DWn) n) (Fin k × (DWn) 0) ℂ),
        LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (JL (doubledWord 0))
          (JL (doubledWord n)) (LS (doubledWord 0)) (LS (doubledWord n)) u →
        (∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ)) * u =
          u * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ))) →
        (∀ z, numRightString M xfer roots conj keep positive d lxfer hpc R n z * u =
          u * numRightString M xfer roots conj keep positive d lxfer hpc R 0 z) →
        u * (leftMulR (frobRegAlg R) kk ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) = u →
        ∃ ω : ℝ, 0 ≤ ω ∧ uᴴ * u = (ω : ℂ) • (leftMulR (frobRegAlg R) kk ⊗ₖ (1 : Matrix ((DWn) 0) ((DWn) 0) ℂ)) ∧
          (ω = 0 → u = 0) := by
  have hRe := printedFamily_realisableEndos M xfer roots conj keep positive d lxfer hpc hper R
  obtain ⟨hA, hB⟩ := lemma_15_70_full M xfer roots conj keep positive d hpc lxfer Cs R hRe
  exact ⟨hA, fun {kk} hk => ⟨(hB hk).1, fun n u hu hlu hru hcut =>
    string_map_scalar M xfer roots conj keep positive d lxfer hpc hper R hk n u hu hlu hru hcut⟩⟩

/-- **Lemma 15.70 (Step 7: the scalar law).** The printed statement: `lemma_15_70_full_printed`. -/
alias lemma_15_70_printed := lemma_15_70_full_printed

end SymPlGH.Paper.Section15Steps
