module

public import SymPlGH.Paper.TwoSortedHardStructured
public import SymPlGH.Paper.BipartiteTransfer

/-!
# `#P`-hardness of the bipartite problem, in the form of the public statement

The bipartite problem of a rectangular block takes a plane bipartite multigraph
with its two shores given (`SymPlGH.TwoSorted.PlaneInput`, written by
`SymPlGH.TwoSorted.encodePlaneInput`) and returns its value in the
rational-coordinate word of the number field. Its `#P`-hardness
(`IsBipartiteTuringHard`) is the public statement's Turing hardness for this
oracle: every counting problem has a polynomial-time truth-table or adaptive
oracle reduction to it, exactly as for the planar graph-homomorphism problem.

This hardness is the structured hardness of the bipartite problem
(`isBipartiteTuringHard_iff_isBareStructuredHard`), so the problem of the
bipartite double `bip(B)` and the bipartite problem of `B` are each in FP if
the other is and each `#P`-hard if the other is, both in the form of the public
statement (`bipartiteDouble_transfer_public`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.TwoSorted

variable {l r : ℕ}

/-- **`#P`-hardness of the bipartite problem**: every counting problem has a
polynomial-time truth-table or adaptive oracle reduction to the value of the
block on plane bipartite multigraphs with given shores, with inputs written by
`SymPlGH.TwoSorted.encodePlaneInput` and values in the public value word. -/
def IsBipartiteTuringHard (P : SymPlGH.TwoSorted.Presentation l r) : Prop :=
  PlanarCounting.Statement.IsTuringHard encodePlaneInput (encodeValue P.field) (bareValue P)

private theorem comma_not_mem_unary (n : ℕ) : Computability.Γ'.comma ∉ encodeUnaryNat n := by
  simp [encodeUnaryNat]

/-- No two-sorted graph code is a proper prefix of another. -/
theorem twoSortedGraphCode_prefix_cancel (a b : SymPlGH.TwoSorted.GraphCode)
    (tail₁ tail₂ : List Alphabet)
    (h : SymPlGH.TwoSorted.encodeGraphCode a ++ tail₁ =
      SymPlGH.TwoSorted.encodeGraphCode b ++ tail₂) :
    a = b ∧ tail₁ = tail₂ := by
  have hshape :
      Computability.Γ'.bra :: (encodeUnaryNat a.leftVertices ++ (Computability.Γ'.comma ::
        (Computability.Γ'.bra :: (encodeUnaryNat a.rightVertices ++ (Computability.Γ'.comma ::
          (encodeList (encodePair encodeNat encodeNat) a.edges ++
            (Computability.Γ'.ket :: Computability.Γ'.ket :: tail₁))))))) =
      Computability.Γ'.bra :: (encodeUnaryNat b.leftVertices ++ (Computability.Γ'.comma ::
        (Computability.Γ'.bra :: (encodeUnaryNat b.rightVertices ++ (Computability.Γ'.comma ::
          (encodeList (encodePair encodeNat encodeNat) b.edges ++
            (Computability.Γ'.ket :: Computability.Γ'.ket :: tail₂))))))) := by
    simpa [SymPlGH.TwoSorted.encodeGraphCode, encodePair, List.append_assoc] using h
  obtain ⟨hleft, hrest⟩ := SymPlGH.Statement.append_marker_inj Computability.Γ'.comma
    _ _ _ _ (comma_not_mem_unary _) (comma_not_mem_unary _) (List.cons.inj hshape).2
  obtain ⟨hright, hrest'⟩ := SymPlGH.Statement.append_marker_inj Computability.Γ'.comma
    _ _ _ _ (comma_not_mem_unary _) (comma_not_mem_unary _) (List.cons.inj hrest).2
  obtain ⟨hedges, htail⟩ := edgeCodeList_prefix_cancel a.edges b.edges _ _ hrest'
  have hl := encodeUnaryNat_injective hleft
  have hr := encodeUnaryNat_injective hright
  refine ⟨?_, (List.cons.inj (List.cons.inj htail).2).2⟩
  cases a
  cases b
  simp only at hl hr hedges
  subst hl hr hedges
  rfl

/-- A bracketed batch of two-sorted plane inputs is injectively encoded. -/
theorem encodePlaneInputList_injective : Function.Injective (encodeList encodePlaneInput) := by
  intro a b h
  exact (SymPlGH.Statement.encodeList_prefix_cancel_of_element encodePlaneInput
    (fun a b t₁ t₂ hab => by
      obtain ⟨hg, ht⟩ := twoSortedGraphCode_prefix_cancel a.val b.val t₁ t₂ hab
      exact ⟨Subtype.ext hg, ht⟩)
    a b [] [] (by simpa [encodeList, SymPlGH.Statement.encodeList] using h)).1

/-- **The bipartite problem is `#P`-hard exactly when it is hard by structured
adaptive reductions.** -/
theorem isBipartiteTuringHard_iff_isBareStructuredHard (P : SymPlGH.TwoSorted.Presentation l r) :
    IsBipartiteTuringHard P ↔ IsBareStructuredHard P :=
  isTuringHard_iff_structuredAdaptive encodePlaneInput encodePlaneInput_injective
    encodePlaneInputList_injective wrapped_encodeTwoSortedPlaneInput P.field (oracle := bareValue P)

/-- Structured adaptive hardness of the bipartite problem gives its `#P`-hardness
in the form of the public statement. -/
theorem isBipartiteTuringHard_of_isBareStructuredHard (P : SymPlGH.TwoSorted.Presentation l r)
    (h : IsBareStructuredHard P) : IsBipartiteTuringHard P :=
  isTuringHard_of_structuredAdaptive encodePlaneInput encodePlaneInput_injective P.field
    (oracle := bareValue P) h

/-- `#P`-hardness of `bip(B)` gives `#P`-hardness of the bipartite problem of `B`. -/
theorem isBipartiteTuringHard_of_bipartiteDouble (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (h : SymPlGH.GHStatement.IsTuringHard
      (SymPlGH.Paper.bipartiteDouble F B)) :
    IsBipartiteTuringHard (unmarkedPresentation F B) :=
  isBipartiteTuringHard_of_isBareStructuredHard _ (isBareStructuredHard_of_bipartiteDouble F B h)

/-- `#P`-hardness of the bipartite problem of `B` gives `#P`-hardness of `bip(B)`. -/
theorem isTuringHard_bipartiteDouble_of_bipartiteTuringHard (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (h : IsBipartiteTuringHard (unmarkedPresentation F B)) :
    SymPlGH.GHStatement.IsTuringHard (SymPlGH.Paper.bipartiteDouble F B) :=
  isTuringHard_bipartiteDouble_of_bipartite F B
    ((isBipartiteTuringHard_iff_isBareStructuredHard _).1 h)

/-- **The two sides of a rectangular block, in the form of the public
statement.** The problem of the bipartite double `bip(B)` and the bipartite
problem of `B` are each in FP if the other is, and each `#P`-hard if the other
is. -/
theorem bipartiteDouble_transfer_public (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) :
    (SymPlGH.GHStatement.HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B) ↔
        HasBarePolynomialTimeAlgorithm (unmarkedPresentation F B)) ∧
      (SymPlGH.GHStatement.IsTuringHard (SymPlGH.Paper.bipartiteDouble F B) ↔
        IsBipartiteTuringHard (unmarkedPresentation F B)) :=
  ⟨(bipartiteDouble_transfer F B).1,
    (bipartiteDouble_transfer F B).2.trans (isBipartiteTuringHard_iff_isBareStructuredHard _).symm⟩

end SymPlGH.Paper
