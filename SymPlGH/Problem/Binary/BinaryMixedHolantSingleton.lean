module

public import SymPlGH.Problem.Binary.BinaryMixedHolantSource

/-!
# Regular singleton instances inside the mixed-arity Holant source

The regular public source is embedded with one roster entry and one zero
label per vertex. This literal adapter includes loops and isolates.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement

/-- The same plane graph with the sole roster index at every vertex. -/
def binaryMixedHolantSingleton
    (E : ExactFieldPresentation) (f : Statement.Signature E.K 2)
    (input : RegularPlaneGraphInput f.arity) :
    BinaryMixedHolantInput E [f] := by
  let raw : BinaryMixedHolantRaw :=
    (input.val, List.replicate input.val.val.vertices 0)
  refine ⟨raw, ?_⟩
  constructor
  · simp [raw]
  · intro v
    refine ⟨⟨0, by simp⟩, ?_, ?_⟩
    · simp [binaryMixedHolantLabel, raw, v.isLt]
    · simpa [raw] using input.property v

/-- The typed embedding prints the original public graph and a literal
zero roster label at every vertex. -/
@[simp] theorem binaryMixedHolantSingleton_raw
    (E : ExactFieldPresentation) (f : Statement.Signature E.K 2)
    (input : RegularPlaneGraphInput f.arity) :
    (binaryMixedHolantSingleton E f input).val =
      (input.val, List.replicate input.val.val.vertices 0) :=
  rfl

/-- Every selected table in a singleton instance is literally `f`. -/
theorem binaryMixedHolantOneRoster_signatureAt
    (E : ExactFieldPresentation) (f : Statement.Signature E.K 2)
    (input : BinaryMixedHolantInput E [f])
    (v : Fin input.val.1.val.vertices) :
    binaryMixedHolantSignatureAt E [f] input v = f := by
  unfold binaryMixedHolantSignatureAt
  have hzero : Classical.choose (input.property.2 v) = 0 := Fin.eq_zero _
  rw [hzero]
  rfl

/-- One roster entry forces the degree of every vertex to equal its
fixed arity. -/
theorem binaryMixedHolantOneRoster_regular
    (E : ExactFieldPresentation) (f : Statement.Signature E.K 2)
    (input : BinaryMixedHolantInput E [f]) :
    ∀ v : Fin input.val.1.val.vertices,
      (input.val.1.val.toGraph (Classical.choose input.val.1.property)).degree v =
        f.arity := by
  intro v
  rw [binaryMixedHolantSignatureAt_arity E [f] input v,
    binaryMixedHolantOneRoster_signatureAt E f input v]

/-- Equality of signatures also identifies their degree-cast ordered
tables; both arity certificates erase to the same physical port type. -/
private theorem signatureTable_cast_congr
    {K : Type} [Field K] (s f : Statement.Signature K 2)
    (hs : s = f) {degree : ℕ}
    (sdegree : degree = s.arity) (fdegree : degree = f.arity)
    (bits : Fin degree → Fin 2) :
    s.table (fun port => bits (Fin.cast sdegree.symm port)) =
      f.table (fun port => bits (Fin.cast fdegree.symm port)) := by
  subst s
  rfl

/-- A one-entry mixed roster is the exact regular singleton contraction
on its underlying graph. -/
theorem binaryMixedHolantOneRoster_value
    (E : ExactFieldPresentation) (f : Statement.Signature E.K 2)
    (input : BinaryMixedHolantInput E [f]) :
    binaryMixedHolantValue E [f] input =
      graphRegularBinarySignatureValue
        (input.val.1.val.toGraph (Classical.choose input.val.1.property))
        f (binaryMixedHolantOneRoster_regular E f input) := by
  classical
  unfold binaryMixedHolantValue graphRegularBinarySignatureValue
  apply Finset.sum_congr (by ext; simp)
  intro assignment _
  apply Finset.prod_congr (by ext; simp)
  intro vertex _
  exact signatureTable_cast_congr
    (binaryMixedHolantSignatureAt E [f] input vertex) f
    (binaryMixedHolantOneRoster_signatureAt E f input vertex)
    (binaryMixedHolantSignatureAt_arity E [f] input vertex)
    (binaryMixedHolantOneRoster_regular E f input vertex)
    (fun port => assignment (graphFactorEdgeAt
      (input.val.1.val.toGraph (Classical.choose input.val.1.property)) vertex port))

/-- The mixed-arity source extends the exact regular singleton
source without changing the value or the ordered port convention. -/
theorem binaryMixedHolantSingleton_value
    (E : ExactFieldPresentation) (f : Statement.Signature E.K 2)
    (input : RegularPlaneGraphInput f.arity) :
    binaryMixedHolantValue E [f]
      (binaryMixedHolantSingleton E f input) =
      regularBinarySignatureValue E f input := by
  rw [binaryMixedHolantOneRoster_value]
  rfl

end SymPlGH.GHStatement
