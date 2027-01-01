module

public import SymPlGH.Evaluation.Odd.Record.LetterCorner
public import SymPlGH.Evaluation.Odd.Record.LetterCopairTraceRight
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutProduct

@[expose] public section

attribute [local simp] Function.swap

/-!
# Right multiplication by a reflected state is self-adjoint

Lemma 15.17 (`H_Y = Y Y^v` for the selected piece),
Lemma 15.17 (the letter algebra of a piece is the range of a self-adjoint projection).

With standard bends both closures of a map `A` of the letter algebra `[b, b^v]` through the copairing
`c = μ^* η` have the trace of `A` (`trace_copairClosure`, and `trace_copairClosure_right`, the cut closure of
`trace_copairClosureRight` at the unit). For a bimodule state `y`, `(L_y ⊗ 1) c = μ^* y = (1 ⊗ R_y) c`, so a
closure on the right turns a trace of the right multiplication `R_y` into one of the left multiplication `L_y`:

    tr R_y = tr L_y,    tr R_y^* = tr L_y^*,    tr (R_y^* R_y) = tr (L_y^* L_y)

(`trace_physRMul`, `trace_oadj_physRMul`, `trace_physRMul_gram`). At a state fixed by the reflection,
`θ♯ = θ`, the left multiplication is self-adjoint, `L_θ^* = L_{θ♯} = L_θ`, and `R_θ R_θ = R_{θ θ}`,
`L_θ L_θ = L_{θ θ}`; so the four traces of `D^* D = R_θ R_θ^* − R_θ R_θ − R_θ^* R_θ^* + R_θ^* R_θ` for
`D = R_θ^* − R_θ` are all `tr (L_θ L_θ)`, `tr (D^* D) = 0`, and positivity of the trace gives `R_θ^* = R_θ`
(`oadj_physRMul_of_reflect`). Then for every map `X`,

    X^* (R_θ ⊗ 1) c = (μ (R_θ ⊗ 1) X)^* η = (μ (1 ⊗ L_θ) X)^* η = X^* (1 ⊗ L_θ) c

by the middle associativity `μ (R_θ ⊗ 1) = μ (1 ⊗ L_θ)`, and positivity again gives
`(R_θ ⊗ 1) c = (1 ⊗ L_θ) c` (`physRMul_copair_middle`). With these two the corner `L_θ R_θ` at a reflected
state is self-adjoint and leaves the copairing invariant (`oadj_letterCorner`, `letterCorner_copair`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {b : Fin R.letters}

variable (laws b) in
/-- **The closure through the right leg of the copairing is the trace** (standard bends):
`tr (c^* (1 ⊗ A) c) = tr A`, the cut closure by the unit. -/
theorem trace_copairClosure_right (snake : R.Snake) (hb : R.StandardBends)
    (A : R.OMap [b, R.dual b] [b, R.dual b]) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (physCopair laws b))
        (ocomp laws (otensor laws (oid laws [b, R.dual b]) A) (physCopair laws b)))) =
      Matrix.trace (atUnit (R.regAlgebra laws) A) := by
  have h := trace_copairClosureRight laws b snake hb R.unit A
  rw [ocut_unit laws, leftMul_unit laws, Matrix.one_kronecker_one] at h
  simpa only [Matrix.mul_one, (wordPassage (R.refPassage laws) [b, R.dual b]).cinv_c] using h

/-- The trace of a composite does not depend on the order: `tr (f g) = tr (g f)`. -/
theorem trace_ocomp_comm {u v : List (Fin R.letters)} (f : R.OMap u v) (g : R.OMap v u) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws f g)) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws g f)) := by
  unfold ocomp
  rw [atUnit_compNode, atUnit_compNode, Matrix.trace_mul_comm]

/-- `(L_y ⊗ 1) c = (1 ⊗ R_y) c`: both are `μ^* y`. -/
theorem physLMul_copair_eq_physRMul (snake : R.Snake) {y : R.OMap [] [b, R.dual b]} (hy : R.OBimod laws y) :
    ocomp laws (otensor laws (physLMul laws b y) (oid laws [b, R.dual b])) (physCopair laws b) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) (physRMul laws b y)) (physCopair laws b) :=
  (physLMul_copair snake hy).trans (physRMul_copair snake hy).symm

/-- The adjoint of a closure through the copairing is the closure of the adjoint. -/
theorem oadj_copairClosure (X : R.OMap [b, R.dual b, b, R.dual b] [b, R.dual b, b, R.dual b]) :
    oadj laws (ocomp laws (oadj laws (physCopair laws b)) (ocomp laws X (physCopair laws b))) =
      ocomp laws (oadj laws (physCopair laws b)) (ocomp laws (oadj laws X) (physCopair laws b)) := by
  rw [oadj_ocomp, oadj_ocomp, oadj_oadj laws _ (obimod_physCopair (laws := laws) (b := b)).1]
  exact (ocomp_assoc laws _ _ _).symm

/-- The closure of `X^* X` through the copairing is the Gram map of `X c`. -/
theorem copairClosure_gram (X : R.OMap [b, R.dual b, b, R.dual b] [b, R.dual b, b, R.dual b]) :
    ocomp laws (oadj laws (physCopair laws b)) (ocomp laws (ocomp laws (oadj laws X) X) (physCopair laws b)) =
      ocomp laws (oadj laws (ocomp laws X (physCopair laws b))) (ocomp laws X (physCopair laws b)) := by
  rw [oadj_ocomp]
  simp only [ocomp_assoc]

/-- **Right and left multiplication have the same trace**: `tr R_y = tr L_y`. -/
theorem trace_physRMul (snake : R.Snake) (hb : R.StandardBends) {y : R.OMap [] [b, R.dual b]}
    (hy : R.OBimod laws y) :
    Matrix.trace (atUnit (R.regAlgebra laws) (physRMul laws b y)) =
      Matrix.trace (atUnit (R.regAlgebra laws) (physLMul laws b y)) := by
  rw [← trace_copairClosure_right laws b snake hb (physRMul laws b y), ← physLMul_copair_eq_physRMul snake hy,
    trace_copairClosure laws b snake hb]

/-- **The adjoints of right and left multiplication have the same trace**: `tr R_y^* = tr L_y^*`. -/
theorem trace_oadj_physRMul (snake : R.Snake) (hb : R.StandardBends) {y : R.OMap [] [b, R.dual b]}
    (hy : R.OBimod laws y) :
    Matrix.trace (atUnit (R.regAlgebra laws) (oadj laws (physRMul laws b y))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (oadj laws (physLMul laws b y))) := by
  have hR := obimod_physRMul (laws := laws) (b := b) hy
  have hL := obimod_physLMul (laws := laws) (b := b) hy
  have e1 : otensor laws (oid laws [b, R.dual b]) (oadj laws (physRMul laws b y)) =
      oadj laws (otensor laws (oid laws [b, R.dual b]) (physRMul laws b y)) := by
    rw [oadj_otensor laws _ _ (olin_oid _) hR.2.1, oadj_oid]
  have e2 : otensor laws (oadj laws (physLMul laws b y)) (oid laws [b, R.dual b]) =
      oadj laws (otensor laws (physLMul laws b y) (oid laws [b, R.dual b])) := by
    rw [oadj_otensor laws _ _ hL.2.2 (leftComm_oid laws _), oadj_oid]
  rw [← trace_copairClosure_right laws b snake hb (oadj laws (physRMul laws b y)), e1, ← oadj_copairClosure,
    ← physLMul_copair_eq_physRMul snake hy, oadj_copairClosure, ← e2, trace_copairClosure laws b snake hb]

/-- **The Gram maps of right and left multiplication have the same trace**:
`tr (R_y^* R_y) = tr (L_y^* L_y)`. -/
theorem trace_physRMul_gram (snake : R.Snake) (hb : R.StandardBends) {y : R.OMap [] [b, R.dual b]}
    (hy : R.OBimod laws y) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (physRMul laws b y)) (physRMul laws b y))) =
      Matrix.trace (atUnit (R.regAlgebra laws)
        (ocomp laws (oadj laws (physLMul laws b y)) (physLMul laws b y))) := by
  have hR := obimod_physRMul (laws := laws) (b := b) hy
  have hL := obimod_physLMul (laws := laws) (b := b) hy
  have e1 : otensor laws (oid laws [b, R.dual b])
      (ocomp laws (oadj laws (physRMul laws b y)) (physRMul laws b y)) =
      ocomp laws (oadj laws (otensor laws (oid laws [b, R.dual b]) (physRMul laws b y)))
        (otensor laws (oid laws [b, R.dual b]) (physRMul laws b y)) := by
    rw [oid_otensor_ocomp _ _ (obimod_oadj laws hR), oadj_otensor laws _ _ (olin_oid _) hR.2.1, oadj_oid]
  have e2 : otensor laws (ocomp laws (oadj laws (physLMul laws b y)) (physLMul laws b y))
      (oid laws [b, R.dual b]) =
      ocomp laws (oadj laws (otensor laws (physLMul laws b y) (oid laws [b, R.dual b])))
        (otensor laws (physLMul laws b y) (oid laws [b, R.dual b])) := by
    rw [otensor_ocomp_oid _ _ hL, oadj_otensor laws _ _ hL.2.2 (leftComm_oid laws _), oadj_oid]
  rw [← trace_copairClosure_right laws b snake hb
      (ocomp laws (oadj laws (physRMul laws b y)) (physRMul laws b y)), e1, copairClosure_gram,
    ← physLMul_copair_eq_physRMul snake hy, ← copairClosure_gram, ← e2, trace_copairClosure laws b snake hb]

/-- **Right multiplication by a reflected state is self-adjoint** (standard bends): `θ♯ = θ` gives
`R_θ^* = R_θ`. -/
theorem oadj_physRMul_of_reflect (snake : R.Snake) (hb : R.StandardBends) {θ : R.OMap [] [b, R.dual b]}
    (hθ : R.OBimod laws θ) (hθs : physReflect laws b θ = θ) :
    oadj laws (physRMul laws b θ) = physRMul laws b θ := by
  have hR := obimod_physRMul (laws := laws) (b := b) hθ
  have hθθ := obimod_stateMul (laws := laws) (b := b) hθ hθ
  have hLa : oadj laws (physLMul laws b θ) = physLMul laws b θ := by rw [oadj_physLMul snake hθ, hθs]
  -- the four traces of `D^* D` are `tr (L_θ L_θ)`
  have t1 : Matrix.trace (atUnit (R.regAlgebra laws)
      (ocomp laws (physRMul laws b θ) (oadj laws (physRMul laws b θ)))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (physLMul laws b θ) (physLMul laws b θ))) := by
    rw [trace_ocomp_comm, trace_physRMul_gram snake hb hθ, hLa]
  have t2 : Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (physRMul laws b θ) (physRMul laws b θ))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (physLMul laws b θ) (physLMul laws b θ))) := by
    rw [physRMul_comp hθ hθ, physLMul_comp hθ hθ, trace_physRMul snake hb hθθ]
  have t3 : Matrix.trace (atUnit (R.regAlgebra laws)
      (ocomp laws (oadj laws (physRMul laws b θ)) (oadj laws (physRMul laws b θ)))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (physLMul laws b θ) (physLMul laws b θ))) := by
    rw [← oadj_ocomp, physRMul_comp hθ hθ, trace_oadj_physRMul snake hb hθθ, ← physLMul_comp hθ hθ, oadj_ocomp,
      hLa]
  have t4 : Matrix.trace (atUnit (R.regAlgebra laws)
      (ocomp laws (oadj laws (physRMul laws b θ)) (physRMul laws b θ))) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (physLMul laws b θ) (physLMul laws b θ))) := by
    rw [trace_physRMul_gram snake hb hθ, hLa]
  -- `D = R_θ^* − R_θ` has `tr (D^* D) = 0`
  set D := oadj laws (physRMul laws b θ) + (-1 : L.K) • physRMul laws b θ with hD
  have hDb : R.OBimod laws D := obimod_add (obimod_oadj laws hR) (obimod_smul (-1) hR)
  have hDa : oadj laws D = physRMul laws b θ + (-1 : L.K) • oadj laws (physRMul laws b θ) := by
    rw [hD, oadj_add, oadj_smul, oadj_oadj laws _ hR.1, map_neg, map_one]
  have hDD : ocomp laws (oadj laws D) D =
      ocomp laws (physRMul laws b θ) (oadj laws (physRMul laws b θ)) +
        (-1 : L.K) • ocomp laws (physRMul laws b θ) (physRMul laws b θ) +
        (-1 : L.K) • ocomp laws (oadj laws (physRMul laws b θ)) (oadj laws (physRMul laws b θ)) +
        ocomp laws (oadj laws (physRMul laws b θ)) (physRMul laws b θ) := by
    rw [hDa, hD, ocomp_add_left, ocomp_add_right, ocomp_add_right, ocomp_smul_left, ocomp_smul_left,
      ocomp_smul_right, ocomp_smul_right]
    module
  have h0 : Matrix.trace (R.adj (atUnit (R.regAlgebra laws) D) * atUnit (R.regAlgebra laws) D) = 0 := by
    rw [← atUnit_oadj, ← atUnit_compNode]
    change Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws D) D)) = 0
    rw [hDD]
    simp only [atUnit_add, atUnit_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rw [t1, t2, t3, t4]
    ring
  have hD0 : D = 0 := eq_zero_of_atUnit hDb.1 (eq_zero_of_trace_gram (laws := laws) _ h0)
  rw [hD, add_eq_zero_iff_eq_neg, neg_one_smul, neg_neg] at hD0
  exact hD0

/-- **Right multiplication by a reflected state slides through the copairing** (standard bends):
`(R_θ ⊗ 1) c = (1 ⊗ L_θ) c`. -/
theorem physRMul_copair_middle (snake : R.Snake) (hb : R.StandardBends) {θ : R.OMap [] [b, R.dual b]}
    (hθ : R.OBimod laws θ) (hθs : physReflect laws b θ = θ) :
    ocomp laws (otensor laws (physRMul laws b θ) (oid laws [b, R.dual b])) (physCopair laws b) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ)) (physCopair laws b) := by
  have hR := obimod_physRMul (laws := laws) (b := b) hθ
  have hL := obimod_physLMul (laws := laws) (b := b) hθ
  have hc : R.OBimod laws (physCopair laws b) := obimod_physCopair
  have hRa := oadj_physRMul_of_reflect snake hb hθ hθs
  have hLa : oadj laws (physLMul laws b θ) = physLMul laws b θ := by rw [oadj_physLMul snake hθ, hθs]
  have e1 : oadj laws (otensor laws (physRMul laws b θ) (oid laws [b, R.dual b])) =
      otensor laws (physRMul laws b θ) (oid laws [b, R.dual b]) := by
    rw [oadj_otensor laws _ _ hR.2.2 (leftComm_oid laws _), hRa, oadj_oid]
  have e2 : oadj laws (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ)) =
      otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ) := by
    rw [oadj_otensor laws _ _ (olin_oid _) hL.2.1, hLa, oadj_oid]
  -- `X^* (A c) = (μ A X)^* η` for a self-adjoint `A`
  have gen : ∀ (X : R.OMap [] [b, R.dual b, b, R.dual b])
      (A : R.OMap [b, R.dual b, b, R.dual b] [b, R.dual b, b, R.dual b]), oadj laws A = A →
      ocomp laws (oadj laws X) (ocomp laws A (physCopair laws b)) =
        ocomp laws (oadj laws (ocomp laws (physMul laws b) (ocomp laws A X))) (ocup laws b) := by
    intro X A hA
    rw [physCopair, oadj_ocomp, oadj_ocomp, hA]
    simp only [ocomp_assoc]
  have key : ∀ X : R.OMap [] [b, R.dual b, b, R.dual b],
      ocomp laws (oadj laws X)
          (ocomp laws (otensor laws (physRMul laws b θ) (oid laws [b, R.dual b])) (physCopair laws b)) =
        ocomp laws (oadj laws X)
          (ocomp laws (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ)) (physCopair laws b)) := by
    intro X
    rw [gen X _ e1, gen X _ e2, ocomp_assoc laws (physMul laws b), physMul_physRMul_otensor hθ,
      ocomp_assoc laws (physMul laws b)]
  -- `W = V₁ − V₂` has `W^* W = 0`
  set V₁ := ocomp laws (otensor laws (physRMul laws b θ) (oid laws [b, R.dual b])) (physCopair laws b) with hV₁
  set V₂ := ocomp laws (otensor laws (oid laws [b, R.dual b]) (physLMul laws b θ)) (physCopair laws b) with hV₂
  have hV₁b : R.OBimod laws V₁ := obimod_ocomp (obimod_otensor hR (obimod_oid laws _)) hc
  have hV₂b : R.OBimod laws V₂ := obimod_ocomp (obimod_otensor (obimod_oid laws _) hL) hc
  set W := V₁ + (-1 : L.K) • V₂ with hW
  have hWb : R.OBimod laws W := obimod_add hV₁b (obimod_smul (-1) hV₂b)
  have hWW : ocomp laws (oadj laws W) W = 0 := by
    show ocomp laws (oadj laws W) (V₁ + (-1 : L.K) • V₂) = 0
    rw [ocomp_add_right, ocomp_smul_right, key W, neg_one_smul, add_neg_cancel]
  have h0 : Matrix.trace (R.adj (atUnit (R.regAlgebra laws) W) * atUnit (R.regAlgebra laws) W) = 0 := by
    rw [← atUnit_oadj, ← atUnit_compNode]
    change Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws W) W)) = 0
    rw [hWW]
    simp [atUnit, Matrix.trace]
  have hW0 : W = 0 := eq_zero_of_atUnit hWb.1 (eq_zero_of_trace_gram (laws := laws) _ h0)
  rw [hW, add_eq_zero_iff_eq_neg, neg_one_smul, neg_neg] at hW0
  exact hW0

/-- **The corner at a reflected state is self-adjoint** (standard bends). -/
theorem oadj_letterCorner (snake : R.Snake) (hb : R.StandardBends) {θ : R.OMap [] [b, R.dual b]}
    (hθ : R.OBimod laws θ) (hθs : physReflect laws b θ = θ) :
    oadj laws (letterCorner laws b θ) = letterCorner laws b θ :=
  oadj_letterCorner_of snake hθ hθs (oadj_physRMul_of_reflect snake hb hθ hθs)

/-- **The corner at a reflected state leaves the copairing invariant** (standard bends):
`(Q ⊗ 1) c = (1 ⊗ Q) c`. -/
theorem letterCorner_copair (snake : R.Snake) (hb : R.StandardBends) {θ : R.OMap [] [b, R.dual b]}
    (hθ : R.OBimod laws θ) (hθs : physReflect laws b θ = θ) :
    ocomp laws (otensor laws (letterCorner laws b θ) (oid laws [b, R.dual b])) (physCopair laws b) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) (letterCorner laws b θ)) (physCopair laws b) :=
  letterCorner_copair_of snake hθ (physRMul_copair_middle snake hb hθ hθs)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
