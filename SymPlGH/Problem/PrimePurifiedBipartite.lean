module

public import SymPlGH.Problem.ParallelInterpolationHardness
public import SymPlGH.Problem.CrossGeneratorPhase

/-!
# Prime purification of a bipartite GH block

The exact-field prime purification of a symmetric off-diagonal GH
matrix still has zero same-shore blocks. Its cross entries define a
two-sorted block in the same fixed field and coordinate basis. The
public P2 branch equivalence therefore applies to that two-sorted
presentation without changing the colour set or encoding.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open SymPlGH.TwoSorted
open SymPlGH.Problem

variable {l r : ℕ}

/-- The cross block of the exact prime purification of a symmetric
bipartite GH presentation. It has no unary fields. -/
def primePurifiedCrossPresentation
    (P : TwoSorted.Presentation l r)
    (pure : P.field.K → ℂ) : TwoSorted.Presentation l r where
  field := P.field
  block a b :=
    (primePurifiedExactPresentation P.symmetricBlockPresentation pure).interaction.table
      (Fin.castAdd r a) (Fin.natAdd l b)
  leftFields := []
  rightFields := []

/-- Every purified same-shore entry is still zero. -/
theorem primePurifiedBipartite_left_zero
    (P : TwoSorted.Presentation l r)
    (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P.symmetricBlockPresentation)
      (presentationComplexEmbedding
        (purificationPresentation P.symmetricBlockPresentation))
      (fun _ : Unit => 1)
      (binaryFamily P.symmetricBlockPresentation.interaction) pure)
    (a a' : Fin l) :
    (primePurifiedExactPresentation P.symmetricBlockPresentation pure).interaction.table
      (Fin.castAdd r a) (Fin.castAdd r a') = 0 := by
  apply (primePurifiedExact_zero_iff
    P.symmetricBlockPresentation pure hpure _ _).mp
  exact symmetricBlock_left_left P.block a a'

/-- Prime purification keeps the right-right block zero. -/
theorem primePurifiedBipartite_right_zero
    (P : TwoSorted.Presentation l r)
    (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P.symmetricBlockPresentation)
      (presentationComplexEmbedding
        (purificationPresentation P.symmetricBlockPresentation))
      (fun _ : Unit => 1)
      (binaryFamily P.symmetricBlockPresentation.interaction) pure)
    (b b' : Fin r) :
    (primePurifiedExactPresentation P.symmetricBlockPresentation pure).interaction.table
      (Fin.natAdd l b) (Fin.natAdd l b') = 0 := by
  apply (primePurifiedExact_zero_iff
    P.symmetricBlockPresentation pure hpure _ _).mp
  exact symmetricBlock_right_right P.block b b'

/-- The purified cross block reproduces the exact purified GH table
in the original fixed number field. -/
theorem primePurifiedCross_symmetricBlock_table_eq
    (P : TwoSorted.Presentation l r)
    (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P.symmetricBlockPresentation)
      (presentationComplexEmbedding
        (purificationPresentation P.symmetricBlockPresentation))
      (fun _ : Unit => 1)
      (binaryFamily P.symmetricBlockPresentation.interaction) pure) :
    symmetricBlock (primePurifiedCrossPresentation P pure).block =
      (primePurifiedExactPresentation P.symmetricBlockPresentation pure).interaction.table := by
  let C := (primePurifiedCrossPresentation P pure).symmetricBlockPresentation
  let Q := primePurifiedExactPresentation P.symmetricBlockPresentation pure
  have htable : C.interaction.table = Q.interaction.table := by
    funext i j
    cases hi : finSumFinEquiv.symm i with
    | inl a =>
      cases hj : finSumFinEquiv.symm j with
      | inl a' =>
        have hi' : i = Fin.castAdd r a := by
          simpa using (congrArg finSumFinEquiv hi.symm).symm
        have hj' : j = Fin.castAdd r a' := by
          simpa using (congrArg finSumFinEquiv hj.symm).symm
        subst i; subst j
        change symmetricBlock (primePurifiedCrossPresentation P pure).block
            (Fin.castAdd r a) (Fin.castAdd r a') = _
        rw [symmetricBlock_left_left]
        exact (primePurifiedBipartite_left_zero P pure hpure a a').symm
      | inr b =>
        have hi' : i = Fin.castAdd r a := by
          simpa using (congrArg finSumFinEquiv hi.symm).symm
        have hj' : j = Fin.natAdd l b := by
          simpa using (congrArg finSumFinEquiv hj.symm).symm
        subst i; subst j
        change symmetricBlock (primePurifiedCrossPresentation P pure).block
            (Fin.castAdd r a) (Fin.natAdd l b) = _
        rw [symmetricBlock_left_right]
        rfl
    | inr b =>
      cases hj : finSumFinEquiv.symm j with
      | inl a =>
        have hi' : i = Fin.natAdd l b := by
          simpa using (congrArg finSumFinEquiv hi.symm).symm
        have hj' : j = Fin.castAdd r a := by
          simpa using (congrArg finSumFinEquiv hj.symm).symm
        subst i; subst j
        have h1 : C.interaction.table (Fin.natAdd l b) (Fin.castAdd r a) =
            C.interaction.table (Fin.castAdd r a) (Fin.natAdd l b) :=
          C.interaction.symmetric _ _
        have h2 : C.interaction.table (Fin.castAdd r a) (Fin.natAdd l b) =
            Q.interaction.table (Fin.castAdd r a) (Fin.natAdd l b) := by
          change symmetricBlock (primePurifiedCrossPresentation P pure).block
              (Fin.castAdd r a) (Fin.natAdd l b) = _
          rw [symmetricBlock_left_right]
          rfl
        have h3 : Q.interaction.table (Fin.castAdd r a) (Fin.natAdd l b) =
            Q.interaction.table (Fin.natAdd l b) (Fin.castAdd r a) :=
          (Q.interaction.symmetric _ _).symm
        exact h1.trans (h2.trans h3)
      | inr b' =>
        have hi' : i = Fin.natAdd l b := by
          simpa using (congrArg finSumFinEquiv hi.symm).symm
        have hj' : j = Fin.natAdd l b' := by
          simpa using (congrArg finSumFinEquiv hj.symm).symm
        subst i; subst j
        change symmetricBlock (primePurifiedCrossPresentation P pure).block
            (Fin.natAdd l b) (Fin.natAdd l b') = _
        rw [symmetricBlock_right_right]
        exact (primePurifiedBipartite_right_zero P pure hpure b b').symm
  exact htable

/-- Exact purification commutes with packing a rectangular block
into its symmetric off-diagonal GH matrix. -/
theorem primePurifiedCross_symmetricBlock_eq
    (P : TwoSorted.Presentation l r)
    (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P.symmetricBlockPresentation)
      (presentationComplexEmbedding
        (purificationPresentation P.symmetricBlockPresentation))
      (fun _ : Unit => 1)
      (binaryFamily P.symmetricBlockPresentation.interaction) pure) :
    (primePurifiedCrossPresentation P pure).symmetricBlockPresentation =
      primePurifiedExactPresentation P.symmetricBlockPresentation pure := by
  apply congrArg (fun M : SymmetricInteraction P.field.K (l+r) =>
    ({ field := P.field, interaction := M } : Presentation (l+r)))
  exact SymmetricInteraction.ext_table
    (fun i j => congrFun
      (congrFun (primePurifiedCross_symmetricBlock_table_eq
        P pure hpure) i) j)

end SymPlGH.GHStatement
