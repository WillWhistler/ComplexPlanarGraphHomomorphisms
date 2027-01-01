module

public import SymPlGH.Evaluation.Odd.Record.RegularSpan
public import SymPlGH.Evaluation.Odd.Record.RealizedStates

@[expose] public section

attribute [local simp] Function.swap

/-!
# The decoding of a realized state on the reference beside a word (Section 13)

See Section 44.

At a placement of a code family with an isometric opening `ι` of the regular coordinates, a realized state `s` on the
reference beside a word `u` is decoded by pairing the reference with the unit, `y ↦ Σ_p ū(p) s(p, y)`. The adjoint of
the frame unit is a member, but the frame unit is not regular, so the pairing is not realized by a member commuting
with the range projections. Through the opening, the decoding is the adjoint of the frame unit after the regular
projection `ι ιᴴ` on the reference, and the regular projection is in the span of the scaled frame members
(`regularProjectionOn_mem_span`). Hence:

* `shapeMem_frameCounit`: the adjoint of the frame unit beside a word, `(x, y') ↦ [y' = y]`, is a member;
* `decode_mem_span`: **the decoding of a realized state on the reference beside a word is in the span of the realized
  states of the word**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp)) (R : F.SlotResolution sort D.rdim)
  (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
    (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (unitC : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (S.codeWord s)) (currents (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (emptyChart qP)
    (S.codeChart s))
  (adj : Rp.AdjointClosed)

namespace SlotPlacementData

include unitC adj in
/-- **The adjoint of the frame unit beside a word is a member**: `(x, y') ↦ [y' = y]`, the frame coordinates summed
out; the word is split off the empty word, the frame unit is taken off beside it, and the empty word is joined back. -/
theorem shapeMem_frameCounit (u : List (Fin D.letters)) :
    S.ShapeMem sort (.prod .ref (.word u)) (.word u)
      (Matrix.of fun (y : WordIdx D.letterDim u) (p : F.Tup sort × WordIdx D.letterDim u) =>
        if p.2 = y then (1 : ℂ) else 0) := by
  have hfu : S.ShapeMem sort (.word []) (.prod .ref (.word []))
      (Matrix.of fun (_ : F.Tup sort × Unit) (_ : Unit) => (1 : ℂ)) :=
    Or.inr (ResiduePalette.scaledMem_of_mem (S.frameUnitCol_mem sort unitC))
  have h1 := S.shapeMem_kron sort (S.shapeMem_one sort .ref) (S.shapeMem_append sort [] u)
  have h2 := S.shapeMem_assoc_symm sort .ref (.word []) (.word u)
  have h3 := S.shapeMem_kron sort (S.shapeMem_adjoint sort adj hfu) (S.shapeMem_one sort (.word u))
  have h4 := S.shapeMem_adjoint sort adj (S.shapeMem_append sort [] u)
  have key : ∀ M : Matrix (WordIdx D.letterDim u) (F.Tup sort × WordIdx D.letterDim u) ℂ,
      S.ShapeMem sort (.prod .ref (.word u)) (.word u) M →
      M = (Matrix.of fun (y : WordIdx D.letterDim u) (p : F.Tup sort × WordIdx D.letterDim u) =>
        if p.2 = y then (1 : ℂ) else 0) →
      S.ShapeMem sort (.prod .ref (.word u)) (.word u)
        (Matrix.of fun (y : WordIdx D.letterDim u) (p : F.Tup sort × WordIdx D.letterDim u) =>
          if p.2 = y then (1 : ℂ) else 0) := fun M hM e => e ▸ hM
  refine key _ (S.shapeMem_comp sort (S.shapeMem_comp sort (S.shapeMem_comp sort h1 h2) h3) h4) ?_
  ext y ⟨x, y'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, appendEquiv]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single y']
  · by_cases h : y' = y
    · simp [h]
    · simp [h, Ne.symm h]
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

include mul cross unitC adj in
/-- **The decoding of a realized state on the reference beside a word is in the span of the realized states of the
word**: through the opening it is the adjoint of the frame unit beside the word after the regular projection on the
reference, which is in the span of the scaled frame members. -/
theorem decode_mem_span {u : List (Fin D.letters)}
    {s : Matrix (RIdx (.prod .ref (.word u) : Shape D.letters)) (WordIdx D.letterDim []) ℂ}
    (hs : S.StateMem sort R (.prod .ref (.word u)) s) :
    (Matrix.of fun (y : WordIdx D.letterDim u) (q : WordIdx D.letterDim []) =>
        ∑ p : D.Reg, star (R.unitCol p ()) * s (p, y) q :
      Matrix (RIdx (.word u : Shape D.letters)) (WordIdx D.letterDim []) ℂ) ∈
      Submodule.span ℂ {d | S.StateMem sort R (.word u) d} := by
  obtain ⟨z, hz, hzs⟩ := hs
  have ho : openR sort R (.prod .ref (.word u)) =
      R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ) := rfl
  set C : Matrix (WordIdx D.letterDim u) (F.Tup sort × WordIdx D.letterDim u) ℂ :=
    Matrix.of fun y p => if p.2 = y then (1 : ℂ) else 0 with hC
  have hspan : ∀ E ∈ Submodule.span ℂ {M | S.ScaledFrameMem sort sort M},
      C * ((E ⊗ₖ (1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ)) * z) ∈
        Submodule.span ℂ {d | S.StateMem sort R (.word u) d} := by
    intro E hE
    induction hE using Submodule.span_induction with
    | mem E hE =>
      have hE' : S.ShapeMem sort .ref .ref E := hE
      exact Submodule.subset_span ⟨_, S.shapeMem_comp sort (S.shapeMem_comp sort hz
        (S.shapeMem_kron sort hE' (S.shapeMem_one sort (.word u)))) (S.shapeMem_frameCounit sort unitC adj u),
        Matrix.one_mul _⟩
    | zero =>
      rw [Matrix.zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]
      exact Submodule.zero_mem _
    | add E E' _ _ hE hE' =>
      rw [Matrix.add_kronecker, Matrix.add_mul, Matrix.mul_add]
      exact Submodule.add_mem _ hE hE'
    | smul c E _ hE =>
      rw [Matrix.smul_kronecker, Matrix.smul_mul, Matrix.mul_smul]
      exact Submodule.smul_mem _ c hE
  have hP := S.regularProjectionOn_mem_span mul cross adj sort
  rw [← R.range] at hP
  have h := hspan _ hP
  rw [show (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ) =
      (R.ι ⊗ₖ (1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ)) *
        (R.ιᴴ ⊗ₖ (1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one], Matrix.mul_assoc, ← ho, hzs] at h
  convert h using 1
  have key1 : ∀ y q, ∑ p : D.Reg, star (R.unitCol p ()) * s (p, y) q =
      ∑ x : F.Tup sort, ∑ p : D.Reg, R.ι x p * s (p, y) q := by
    intro y q
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    simp [SlotResolution.unitCol, Matrix.mulVec, dotProduct, CodeFamily.frameUnit, Matrix.conjTranspose_apply]
  have key2 : ∀ y q, (C * ((R.ι ⊗ₖ (1 : Matrix (WordIdx D.letterDim u) (WordIdx D.letterDim u) ℂ)) * s)) y q =
      ∑ x : F.Tup sort, ∑ p : D.Reg, R.ι x p * s (p, y) q := by
    intro y q
    simp [hC, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  ext y q
  rw [Matrix.of_apply, key1, key2]

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
