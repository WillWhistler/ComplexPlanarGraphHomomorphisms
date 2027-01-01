module

public import SymPlGH.Problem.Native.NativeCentralRecordFamily

/-!
# The closed native record family and its common Mal'tsev operation

The underlying charts read actual fine-boundary tests. Their
operations act on opened coordinates with the shared frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Problem.CaiChen

/-- The native family used by the record algorithm, with its
finite rays and its pointwise conjugate read. -/
structure RouteSRecordFamily {d : ℕ} (P : SymPlGH.Statement.Presentation d) where
  closed : ClosedRecordFamily P
  finite : ∀ n, (projectiveRay P.K '' closed.functions n).Finite
  conjugate : P.K →+* P.K
  conjugate_exact : ∀ z, qbarComplexEmbedding (P.intoQbar (conjugate z)) = star (qbarComplexEmbedding (P.intoQbar z))
  mirror : ∀ {n f}, f ∈ closed.functions n →
    (fun a => conjugate (f a)) ∈ closed.functions n
  pinLast : ∀ {n f}, f ∈ closed.functions (n+1) → ∀ label : Fin d,
    (fun a => f (Fin.snoc a label)) ∈ closed.functions n

namespace RouteSRecordFamily

variable {d : ℕ} {P : SymPlGH.Statement.Presentation d} (F : RouteSRecordFamily P)

/-- One operation serves the whole native family at every arity
and all of its nonzero parallel-row relations. -/
structure CommonMalTsev where
  operation : Fin d → Fin d → Fin d → Fin d
  malTsev : IsMalTsev operation
  support : ∀ n f, f ∈ F.closed.functions n → PreservesRelation operation (fun labels => f labels ≠ 0)
  rowRays : ∀ n f, f ∈ F.closed.functions (n+1) →
    PreservesRelation operation (SymPlGH.Problem.NonplanarNonzeroRowRayRelation P f)

/-- The finite-ray closure supplies the common operation of Section 14. -/
theorem exists_commonMalTsev : Nonempty F.CommonMalTsev := by
  obtain ⟨op,malTsev,support,pairs⟩ := F.closed.exists_commonMalTsev P (F.finite (d*d))
  exact ⟨⟨op,malTsev,support,pairs⟩⟩

end RouteSRecordFamily
end SymPlGH.Record

namespace SymPlGH.TwoSorted.NativeCentralRecordFrame

open SymPlGH.Record
open SymPlGH SymPlGH.Bridge SymPlGH.Problem.CaiChen

variable {l r d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {period : ℕ} {LabelSort Key : Type} {dimension : Key → ℕ}
  [Finite LabelSort] [Finite Key] [DecidableEq Key]
  (F : NativeCentralRecordFrame (d := d) (LabelSort := LabelSort) R period dimension)
  (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
  (character : ∀ k, Fin (dimension k)) (sortOf : Fin d → LabelSort)
  (operations : F.Operations leftDivides rightDivides sortOf)

end SymPlGH.TwoSorted.NativeCentralRecordFrame
