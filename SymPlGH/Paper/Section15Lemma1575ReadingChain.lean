module


public import SymPlGH.Paper.Section15PiecesT2_1572DualWordTransport
public import SymPlGH.Paper.Section15Lemma1575AssemblyChain

/-!
# Lemma 15.75 (T2): the chain of the cuts of `𝒞` reached letter by letter, in the setting of (T2)

* `wordChain_of_reach`: a cut `e ≤ k₀` of `𝒞` reaching `ẽ` along a string running from a minimal realisable `k₀` gives
  the chain of the cuts reached (`WordChain`): each a cut of `𝒞` under `1` and under the left end projection of the
  next letter;
* `wordChain_of_setting`, `isNumCentralProj_of_setting`, `isNumCentralProj_end_of_setting`: in the setting of (T2).

Paper: Lemma 15.74 (T1); Lemma 15.75, the proof, *properties*.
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)


set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" x => pieceProj M xfer roots conj keep positive d lxfer hpc R x

/-- **A cut of `𝒞` reaching a cut along a running string gives the chain of the cuts reached**, each a cut of `𝒞`
under `1` and under the left end projection of the next letter. -/
theorem wordChain_of_reach (O : OuterOpening (shoreFamily M)) :
    ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ e f : Fin k → ℂ},
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k₀ →
      (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns
        (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R) k₀
        (L.map fun p => (GG p.1, p.2)) →
      (printedCuts M xfer roots conj keep positive d lxfer hpc R).IsCCut
        (IsCProj M xfer roots conj keep positive d lxfer hpc R O) k₀ e →
      (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringReach
        (IsCProj M xfer roots conj keep positive d lxfer hpc R O) e (L.map fun p => (GG p.1, p.2)) f →
      WordChain M xfer roots conj keep positive d lxfer hpc R O (L.map Prod.fst) e f
  | [], _, _, _, _, _, _, h => h.symm
  | (x, k₁) :: L, k₀, e, f, hk₀, ⟨hrun, hne, hk₁, hL⟩, he, ⟨e₁, he₁, heq, hne₁, hr⟩ => by
    have hS := printedCuts_laws M xfer roots conj keep positive d lxfer hpc R
    have hcut := isCCut_iff_isNumberedCutUnder M xfer roots conj keep positive d lxfer hpc R O
    have hk₀le : regAlgProd (frobRegAlg R) k₀ (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) = k₀ := by
      refine minimalRealisable_le_leftEnd M xfer roots conj keep positive d lxfer hpc hper R
        (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R _)
        (leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x) hk₀ ?_
      change (printedCuts M xfer roots conj keep positive d lxfer hpc R).a k₀ (GG x) ≠ 0
      rw [hrun]; exact hne
    have hk₁le : regAlgProd (frobRegAlg R) k₁ (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) = k₁ :=
      minimalRealisable_le_rightEnd M xfer roots conj keep positive d lxfer hpc hper R
        (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R _)
        (rightEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x) hk₁ hne
    have hu : ∀ z : Fin k → ℂ, regAlgProd (frobRegAlg R) z (frobRegAlg R).unit = z :=
      regAlgProd_unit_right (frobRegAlg_mul_unit R)
    have heL := CutAlgebra.isCCut_of_le hS he hk₀le
    have heU := CutAlgebra.isCCut_of_le hS he (hu k₀)
    have he₁U := CutAlgebra.isCCut_of_le hS he₁ (hu k₁)
    obtain ⟨-, h2, h3, -, -, -⟩ := (hcut _ e₁).1 he₁
    refine ⟨e₁, ⟨he₁.1.1.1, h3, h2⟩, ?_, heq, he.1.1, heL.2.1, (hcut _ e).1 heU, (hcut _ e₁).1 he₁U, ?_⟩
    · have h2' : regAlgProd (frobRegAlg R) e₁ k₁ = e₁ := he₁.2.1
      have h3' : regAlgProd (frobRegAlg R) (regAlgProd (frobRegAlg R) e₁ k₁)
          (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) =
          regAlgProd (frobRegAlg R) e₁ (regAlgProd (frobRegAlg R) k₁
            (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GG x))) := hS.assoc _ _ _
      rw [hk₁le, h2'] at h3'
      exact h3'
    · exact wordChain_of_reach O L hk₁ hL he₁ hr

/-- **The chain of the cuts of `𝒞` reached letter by letter in the setting of (T2).** -/
theorem wordChain_of_setting (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f) :
    WordChain M xfer roots conj keep positive d lxfer hpc R O (L.map Prod.fst) e f := by
  obtain ⟨hleft, hright, ⟨dd, hdd, hcl⟩, hon, hk₀, hL, he, hf, heq, hne⟩ := h
  exact wordChain_of_reach M xfer roots conj keep positive d lxfer hpc hper R O L hk₀ hL
    ((isCCut_iff_isNumberedCutUnder M xfer roots conj keep positive d lxfer hpc R O k₀ e).2 he)
    (stringReach_of_cut_eq M xfer roots conj keep positive d lxfer hpc hper R O hleft hright hdd (fun x => (hcl x).1)
      L hk₀ hL he hf heq hne)

/-- The cut at the start, in the setting of (T2), is a central projection. -/
theorem isNumCentralProj_of_setting (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f) :
    IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e := by
  obtain ⟨-, -, -, -, -, -, he, -⟩ := h
  exact ⟨he.1.1, he.2.2.1, he.2.1⟩

/-- The cut reached, in the setting of (T2), is a nonzero central projection. -/
theorem isNumCentralProj_end_of_setting (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f) :
    IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R f ∧ f ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, -, hf, -⟩ := h
  exact ⟨⟨hf.1.1, hf.2.2.1, hf.2.1⟩, hf.2.2.2.2.1⟩

end SymPlGH.Paper.Section15Steps
