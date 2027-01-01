module

public import SymPlGH.Problem.CaiChen.CaiChenClosedRecordFamily

/-!
# Marginal structure under normalization of native records

Multiplying a record by a nonzero scalar preserves its support
and its same-row-ray relation. The resulting family is used for
the marginal structure of the normalized entry program.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured PlanarCounting.Statement

variable {d : ℕ} {P : Presentation d}

namespace ClosedRecordFamily

/-- Close the family under nonzero rescaling for its projective
structure. Membership here records the original member and scale. -/
def scaled (family : ClosedRecordFamily P) : ClosedRecordFamily P where
  functions n := {e | ∃ z : P.K, z ≠ 0 ∧ ∃ f ∈ family.functions n, e = z • f}
  one n := ⟨1,one_ne_zero,_,family.one n,(one_smul P.K _).symm⟩
  mul := by
    rintro n _ _ ⟨c,hc,f,hf,rfl⟩ ⟨e,he,g,hg,rfl⟩
    refine ⟨c*e,mul_ne_zero hc he,_,family.mul hf hg,?_⟩
    funext a
    change c * f a * (e * g a) = (c*e) * (f a * g a)
    ac_rfl
  reindex := by
    rintro n m _ ⟨c,hc,f,hf,rfl⟩ i
    exact ⟨c,hc,_,family.reindex hf i,rfl⟩
  sumLast := by
    rintro n _ ⟨c,hc,f,hf,rfl⟩
    refine ⟨c,hc,_,family.sumLast hf,?_⟩
    funext a
    change (∑ j : Fin d, c * f (Fin.snoc a j)) = c * ∑ j : Fin d, f (Fin.snoc a j)
    rw [Finset.mul_sum]

/-- A record family with finitely many rays has a finite scaled frame. -/
theorem finite_scaledFrame (family : ClosedRecordFamily P) {n : ℕ}
    (finite : (projectiveRay P.K '' family.functions n).Finite) :
    (projectiveRay P.K '' family.scaled.functions n).Finite := by
  apply finite.subset
  rintro _ ⟨_,⟨c,hc,f,hf,rfl⟩,rfl⟩
  exact ⟨f,hf,(projectiveRay_smul_nonzero P.K c hc f).symm⟩

end ClosedRecordFamily

private theorem scaledRecord_rowRelation {n : ℕ} (c : P.K) (nonzero : c ≠ 0)
    (f : (Fin (n+1) → Fin d) → P.K) :
    NonplanarNonzeroRowRayRelation P (c • f) = NonplanarNonzeroRowRayRelation P f := by
  have row (a : Fin n → Fin d) : nonplanarRowVector (c • f) a = c • nonplanarRowVector f a := rfl
  funext a
  apply propext
  unfold NonplanarNonzeroRowRayRelation
  simp only [row,smul_ne_zero_iff,projectiveRay_smul_nonzero P.K c nonzero]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨nonzero,h.1⟩,h.2⟩⟩

/-- The operation on original records works for all normalized
marginals. Here a scaled entry is justified by one original
member and a nonzero normalization factor for that input. -/
theorem RecordMarginalStructure.of_scaledClosedFamily
    {Context : Type} (F : ExactFieldPresentation) (bits : BitEncoding Context)
    (entry : Program (RecordEntryQuery Context d) F.K
      (recordEntryQueryBits bits) F.toValueCodecPresentation.bitEncoding)
    (arity : Context → ℕ) (family : ClosedRecordFamily (F.toMatrixValuePresentation d))
    (finite : (projectiveRay (F.toMatrixValuePresentation d).K '' family.functions (d*d)).Finite)
    (base : ∀ x, (fun a : Fin (arity x) → Fin d => entry.run (x,List.ofFn a)) ∈
      family.scaled.functions (arity x))
    (op : Fin d → Fin d → Fin d → Fin d)
    (support : ∀ n f, f ∈ family.functions n → PreservesRelation op (fun a => f a ≠ 0))
    (pairs : ∀ n f, f ∈ family.functions (n+1) →
      PreservesRelation op (NonplanarNonzeroRowRayRelation (F.toMatrixValuePresentation d) f)) :
    RecordMarginalStructure F bits op entry arity := by
  apply RecordMarginalStructure.of_closedFamily F bits entry arity family.scaled
    (family.finite_scaledFrame finite) base op
  · rintro n _ ⟨c,hc,f,hf,rfl⟩
    simpa [Pi.smul_apply,smul_eq_mul,hc] using support n f hf
  · rintro n _ ⟨c,hc,f,hf,rfl⟩
    rw [scaledRecord_rowRelation c hc]
    exact pairs n f hf

end SymPlGH.Problem.CaiChen
