module

public import SymPlGH.Evaluation.Odd.Fine.CentreRefinedCopies
public import SymPlGH.Evaluation.Odd.Fine.HostFlatNeutral
public import SymPlGH.Evaluation.Odd.Record.Cut.CutLoopCentre

/-!
# The inputs of the span of the copies at the refined reference (Lemma 15.17)

See Lemma 15.17.

At a reference refined by the centre code (`CentreRefinedCut`):

* `centreFlat_fix_of_loop`: a vacuum vector fixed by the loop projection is fixed by the centre projection, since on
  the vacuum the loop projection is the centre projection (`CutVacuumCentre.vac_loopProjH`);
* `centreFlat_trace` (`hostFlat_trace_of_closure`): the trace of the centre projection is `r τ(1)` when its closure
  is `r` (`hostFlat_closure_trace` at `x = 1` and `refOne_inner_left`), so it is the number of copies once
  `r τ(1) = n_c` (`centreFlat_trace_eq`);
* `copyVec_ne_zero` (`hostFlat_image_ne_zero`): a copy `l(x) η` is nonzero when `x` acts nonzero on the host: the
  left multiplication by `l(x) η` is `l(x)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Symmetric

attribute [local instance] StrandComponent.positionGroup

section HostFlat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (Hs : GradedHost (BalObj.monoidalDagger A) Γ) (laws : Hs.FrobeniusLaws)

include laws in
/-- **The trace of an endomorphism with closure `r` is `r τ(1)`** (`hostFlat_closure_trace` at `x = 1`). -/
theorem hostFlat_trace_of_closure (hstd : Hs.FlatStandard) (Zm : Hs.H ⟶ Hs.H) (r : ℂ)
    (hcl : mat (BalObj.hom (frobeniusClosure (BalObj.monoidalDagger A) Hs.mul Hs.unit Zm)) = r • 1) :
    (mat (BalObj.hom Zm)).trace = r * F.τ 1 := by
  have h := hostFlat_closure_trace Hs laws hstd Zm 1
  rw [hcl] at h
  simp only [map_one, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
    smul_eq_mul] at h
  have e := refOne_inner_left F 1
  simp only [map_one, Matrix.one_mul] at e
  rw [← h, e]

include laws in
/-- **The image of an element acting nonzero on the host is nonzero**: the left multiplication by `l(x) η` is
`l(x)`. -/
theorem hostFlat_image_ne_zero (x : K) {p : Matrix Hs.H.bo.bim.ι Unit ℂ} (hp : p = Hs.H.bo.bim.left x * hostFlatUnit Hs)
    (hx : Hs.H.bo.bim.left x ≠ 0) : p ≠ 0 := by
  subst hp
  intro h0
  apply hx
  rw [← hostFlat_mulLeft Hs laws x]
  change frobeniusLeftAction (hostFlatMul Hs) (Hs.H.bo.bim.left x * hostFlatUnit Hs) = 0
  rw [h0]
  exact leftAction_zero

end HostFlat

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} (A : CentreRefinedCut R)

namespace CentreRefinedCut

/-- **A vacuum vector fixed by the loop projection is fixed by the centre projection** (Lemma 15.17; `Λ_0 = Z`). -/
theorem centreFlat_fix_of_loop {w : Matrix A.Ks.host.H.bo.bim.ι Unit ℂ} (hw : A.vacFlat * w = w)
    (hΛ : A.loopFlat * w = w) : A.centreFlat * w = w := by
  have h : A.loopFlat * A.vacFlat = A.centreFlat :=
    congrArg (fun f => mat (BalObj.hom f)) A.W.vac_loopProjH
  rw [← h, Matrix.mul_assoc, hw, hΛ]

/-- **The trace of the centre projection is `r τ(1)`** when its closure by the host cup is `r` (Lemma 15.17). -/
theorem centreFlat_trace (r : ℂ)
    (hcl : mat (BalObj.hom (frobeniusClosure (BalObj.monoidalDagger (openedLetters A.Dl)) A.Ks.host.mul
      A.Ks.host.unit (A.W.V.e ≫ sepMorW (BalObj.monoidalDagger (openedLetters A.Dl)) A.W.V.mul A.W.V.unit
        A.W.V.self))) = r • 1) :
    A.centreFlat.trace = r * (cornerRefFrobenius A.hV).τ 1 :=
  hostFlat_trace_of_closure A.Ks.host A.hostLaws A.hostStd _ r hcl

/-- **The trace of the centre projection is the number of copies** once `r τ(1) = n_c` (the input `htr`). -/
theorem centreFlat_trace_eq (r : ℂ)
    (hcl : mat (BalObj.hom (frobeniusClosure (BalObj.monoidalDagger (openedLetters A.Dl)) A.Ks.host.mul
      A.Ks.host.unit (A.W.V.e ≫ sepMorW (BalObj.monoidalDagger (openedLetters A.Dl)) A.W.V.mul A.W.V.unit
        A.W.V.self))) = r • 1)
    (hr : r * (cornerRefFrobenius A.hV).τ 1 = A.nc) : A.centreFlat.trace = A.nc := by
  rw [A.centreFlat_trace r hcl, hr]

/-- **A copy is nonzero when its element acts nonzero on the host** (the input `hne`): the left multiplication by
`l(x) η` is `l(x)`. -/
theorem copyVec_ne_zero {x : Fin A.nc → cornerAlg A.hV}
    (hcopy : ∀ i, A.copyVec i = A.Ks.host.H.bo.bim.left (x i) * hostFlatUnit A.Ks.host)
    (hx : ∀ i, A.Ks.host.H.bo.bim.left (x i) ≠ 0) (i : Fin A.nc) : A.copyVec i ≠ 0 :=
  hostFlat_image_ne_zero A.Ks.host A.hostLaws (x i) (hcopy i) (hx i)

end CentreRefinedCut

end SymPlGH.Evaluation.Odd.Fine
