module

public import SymPlGH.Paper.WireSystemRoute

/-!
# Finite type provides a wire system with base vectors, without a conjugation in the field

The route form of the wire system (`exists_routeWireSystem`) asks the field of the datum for a
conjugation compatible with the complex embedding and for the square roots of the copy scales. Every
even datum of finite raw type reaches such a field without changing its matrix: the replica of order
one at roots (`replicaAtRoots`) reads the datum in an extension of the field of the normalization
that has the conjugation and the roots (`replicaAtRoots_conjugationRoots`). Its colours are the
colours of the datum (a replica colour of order one is its single digit), and its block is the block
of the datum read in the larger field (`replicaOne_block`). The replica of an even datum is even
(`isEvenDatum_replica`) and finite raw type passes to it (`hasFiniteRawType_of_replica`).

So for every even datum with a framed cyclic presentation of finite raw type the replay table of the
route at the replica of order one at roots is a wire system with base vectors whose Hadamard matrix
is the block of the datum itself, read in the field of the letters
(`exists_routeWireSystem_of_finiteRawType`).

Theorem 41.3 (the replica) and Section 14 (the field of the route).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.WireSystemRoute

open SymPlGH.Record.Direct SymPlGH SymPlGH.TwoSorted SymPlGH.Decision.ReplicaDatum

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}

/-- **A replica colour of order one is its single digit**: the colour `a` of the datum, read among
the `q ^ 1` replica colours of order one, has the single digit `a`. -/
theorem digits_one_cast (a : Fin q) : digits q 1 (Fin.cast (pow_one q).symm a) 0 = a := by
  have h : Fin.cast (pow_one q).symm a = (digits q 1).symm (fun _ => a) := by
    ext
    simp
  rw [h, Equiv.apply_symm_apply]

/-- **The block of the replica of order one is the block of the datum read in the larger field**: at
the colours `a`, `b` of the datum, the block of `D.replica 1 ψ` is `ψ` of the block of `D`. -/
theorem replicaOne_block (D : FramedProductData P₀ R₀)
    {F : PlanarCounting.Statement.ExactFieldPresentation}
    (ψ : P₀.field.K →+* F.K) (a b : Fin q) :
    (D.replica 1 ψ).presentation.block (Fin.cast (pow_one q).symm a) (Fin.cast (pow_one q).symm b) =
      ψ (D.presentation.block a b) := by
  rw [D.replica_presentation_block 1 ψ, repBlock_apply, Fin.prod_univ_one, digits_one_cast,
    digits_one_cast]

/-- **Finite type provides a wire system with base vectors at the matrix of the datum** (14.15,
route form, every even datum). For an even datum `D` with a framed cyclic presentation `Cy` of
finite raw type, let `D'` be the replica of order one of `D` at roots, read in the extension
`Cy.rootField 1` of the field of the normalization through `ψ = Cy.rootCoefficients 1`, with its
cyclic presentation `Cy.replicaAtRoots 1`. The route at `D'` has an entrance `E`, the replay table
of the route at its typing is a wire system with base vectors (`RouteWireSystem`), and its Hadamard
matrix at the colours `a`, `b` of `D` is the block of `D` at `a`, `b`, read through `ψ` and the
embedding `ι` of the field of `D'` into the field of the letters. -/
theorem exists_routeWireSystem_of_finiteRawType {D : FramedProductData P₀ R₀} {n : ℕ}
    (Cy : FramedCyclicPresentation D n) (even : FramedCyclicPresentation.IsEvenDatum D n)
    (raw : Cy.HasFiniteRawType) :
    ∃ E : EvenRouteEntrance (D.replica 1 (Cy.rootCoefficients 1)) (Cy.replicaAtRoots 1),
      letI := E.nonempty
      Nonempty (RouteWireSystem E.X) ∧
        ∀ a b : Fin q, (routeTable E.X (routeTyping E.X)).H (Fin.cast (pow_one q).symm a)
          (Fin.cast (pow_one q).symm b) = (routeLetters E.X).ι
            (Cy.rootCoefficients 1 (D.presentation.block a b)) := by
  obtain ⟨E, hE⟩ := exists_routeWireSystem (Cy.replicaAtRoots 1)
    (FramedCyclicPresentation.isEvenDatum_replica one_pos _ even)
    (Cy.hasFiniteRawType_of_replica one_pos (Cy.replicaAtRoots 1) raw)
    (Cy.replicaAtRoots_conjugationRoots 1)
  let _ : Nonempty (Fin (q ^ 1)) := E.nonempty
  refine ⟨E, hE, fun a b => ?_⟩
  exact (routeTable_H E.X _ _).trans (congrArg (routeLetters E.X).ι (replicaOne_block D _ a b))

end SymPlGH.Paper.WireSystemRoute
