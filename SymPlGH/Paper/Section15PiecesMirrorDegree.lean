module

public import SymPlGH.Paper.Section15Lemma1572ClauseFive
public import SymPlGH.Paper.Section15Lemma1572ClauseOne

/-!
# Counting pieces at a numbered cut

On a fixed cut, an end projection in the numbered algebra acts by the
indicator of the pieces meeting that cut. Equality of the two sums of end
projections therefore gives equality of the two degrees at every cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

open scoped Classical

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Gx" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "endL" => leftEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "endR" => rightEndProj M xfer roots conj keep positive d lxfer hpc R

private theorem mirror_atom_cases {e z : Fin k → ℂ}
    (he : IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R O (frobRegAlg R).unit e)
    (hz : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R z)
    (hx : InNumberedC M xfer roots conj keep positive d lxfer Wc R O z) :
    regAlgProd (frobRegAlg R) e z = 0 ∨ regAlgProd (frobRegAlg R) e z = e := by
  have hp := isCProj_prod M xfer roots conj keep positive d lxfer hpc R O
    (x := e) (y := z) ⟨he.1, he.2.1, he.2.2.1⟩ ⟨hx, hz.2.2, hz.2.1⟩
  apply he.2.2.2.2.2 _ hp.1 hp.2.1 hp.2.2
  exact CutAlgebra.p_le_left (S := printedCuts M xfer roots conj keep positive d lxfer hpc R)
    (printedCuts_laws M xfer roots conj keep positive d lxfer hpc R) he.1.1 hz.1 he.2.2.1

/-- At a numbered atom the left end contributes the atom exactly when the piece meets it. -/
theorem mirror_atom_left {e : Fin k → ℂ}
    (he : IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R O (frobRegAlg R).unit e)
    (x : Cs.X pieceSort)
    (hx : InNumberedC M xfer roots conj keep positive d lxfer Wc R O (endL (Gx x))) :
    regAlgProd (frobRegAlg R) e (endL (Gx x)) =
      if leftCut M xfer roots conj keep positive d lxfer hpc R e (Gx x) = 0 then 0 else e := by
  have hz := leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R (Gx x)
  rcases mirror_atom_cases M xfer roots conj keep positive d lxfer hpc R O he hz.1 hx with h | h
  · have hS := printedCuts_laws M xfer roots conj keep positive d lxfer hpc R
    have ha := hS.a_mul e (endL (Gx x)) (Gx x) he.1.1 hz.1.1
    change leftCut M xfer roots conj keep positive d lxfer hpc R e
        (leftCut M xfer roots conj keep positive d lxfer hpc R (endL (Gx x)) (Gx x)) =
      leftCut M xfer roots conj keep positive d lxfer hpc R
        (regAlgProd (frobRegAlg R) e (endL (Gx x))) (Gx x) at ha
    rw [hz.2.1, h] at ha
    have h0 : leftCut M xfer roots conj keep positive d lxfer hpc R e (Gx x) = 0 :=
      ha.trans (CutAlgebra.a_zero_left (S := printedCuts M xfer roots conj keep positive d lxfer hpc R)
        hS (Gx x))
    rw [h, ite_eq_left h0]
  · have hne : leftCut M xfer roots conj keep positive d lxfer hpc R e (Gx x) ≠ 0 :=
      fun h0 => he.2.2.2.2.1 (hz.2.2 e ⟨he.1.1, he.2.2.1, he.2.1⟩ h h0)
    rw [h, ite_eq_right hne]

/-- At a numbered atom the right end contributes the atom exactly when the piece meets it. -/
theorem mirror_atom_right {e : Fin k → ℂ}
    (he : IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R O (frobRegAlg R).unit e)
    (x : Cs.X pieceSort)
    (hx : InNumberedC M xfer roots conj keep positive d lxfer Wc R O (endR (Gx x))) :
    regAlgProd (frobRegAlg R) e (endR (Gx x)) =
      if rightCut M xfer roots conj keep positive d lxfer hpc R e (Gx x) = 0 then 0 else e := by
  have hz := rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (Gx x)
  rcases mirror_atom_cases M xfer roots conj keep positive d lxfer hpc R O he hz.1 hx with h | h
  · have hS := printedCuts_laws M xfer roots conj keep positive d lxfer hpc R
    have ha := hS.b_mul e (endR (Gx x)) (Gx x) he.1.1 hz.1.1
    change rightCut M xfer roots conj keep positive d lxfer hpc R e
        (rightCut M xfer roots conj keep positive d lxfer hpc R (endR (Gx x)) (Gx x)) =
      rightCut M xfer roots conj keep positive d lxfer hpc R
        (regAlgProd (frobRegAlg R) e (endR (Gx x))) (Gx x) at ha
    rw [hz.2.1, h] at ha
    have h0 : rightCut M xfer roots conj keep positive d lxfer hpc R e (Gx x) = 0 :=
      ha.trans (CutAlgebra.b_zero_left (S := printedCuts M xfer roots conj keep positive d lxfer hpc R)
        hS (Gx x))
    rw [h, ite_eq_left h0]
  · have hne : rightCut M xfer roots conj keep positive d lxfer hpc R e (Gx x) ≠ 0 :=
      fun h0 => he.2.2.2.2.1 (hz.2.2 e ⟨he.1.1, he.2.2.1, he.2.1⟩ h h0)
    rw [h, ite_eq_right hne]

private theorem mirror_count {I A : Type} [Fintype I] [AddCommGroup A] [Module ℂ A]
    (e : A) (P : I → Prop) [DecidablePred P] :
    (∑ i, if P i then 0 else e) = (Nat.card {i // ¬ P i} : ℂ) • e := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.cast_smul_eq_nsmul,
    ← Finset.sum_const, Finset.sum_filter]
  simp only [ite_not]

/-- Equal sums of the two end projections give equal left and right degrees
at each minimal nonzero projection of the numbered algebra. -/
theorem mirror_degree
    (hl : ∀ x, InNumberedC M xfer roots conj keep positive d lxfer Wc R O (endL (Gx x)))
    (hr : ∀ x, InNumberedC M xfer roots conj keep positive d lxfer Wc R O (endR (Gx x)))
    (hs : (∑ x, endL (Gx x)) = ∑ x, endR (Gx x))
    {e : Fin k → ℂ}
    (he : IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R O (frobRegAlg R).unit e) :
    Nat.card {x // leftCut M xfer roots conj keep positive d lxfer hpc R e (Gx x) ≠ 0} =
      Nat.card {x // rightCut M xfer roots conj keep positive d lxfer hpc R e (Gx x) ≠ 0} := by
  have hadd (z : Cs.X pieceSort → Fin k → ℂ) :
      regAlgProd (frobRegAlg R) e (∑ i, z i) = ∑ i, regAlgProd (frobRegAlg R) e (z i) :=
    additive_finsum (regAlgProd (frobRegAlg R) e) (regAlgProd_zero_right e)
      (fun a b => regAlgProd_add_right a b e) Finset.univ z
  have h := congrArg (regAlgProd (frobRegAlg R) e) hs
  rw [hadd, hadd] at h
  have ha := fun x => mirror_atom_left M xfer roots conj keep positive d lxfer hpc R O he x (hl x)
  have hb := fun x => mirror_atom_right M xfer roots conj keep positive d lxfer hpc R O he x (hr x)
  simp only [ha, hb] at h
  rw [mirror_count, mirror_count] at h
  exact Nat.cast_injective (R := ℂ) (smul_left_injective ℂ he.2.2.2.2.1 h)

end SymPlGH.Paper.Section15Steps
