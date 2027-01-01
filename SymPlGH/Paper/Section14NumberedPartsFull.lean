module

public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Paper.WireSystemRouteReplica

/-!
# Lemma 14.32 as printed

Lemma 14.32 (numbered parts). Let `W` have finite type; the datum is read at its replica of order one at roots
(`replicaAtRoots`), with the same matrix, at an entrance of the route. With the numbering adjoined (the typed datum of
the route, `routeTDatum`, whose readers of a letter are indexed by the numbers, the slots of its sort), every factor of
the system (the ranges of the squares and the displacement wires: the letters of the table, whose typed names are
exactly the line letters, `routeTD_isLine_iff`) is the sum of its numbered parts, one for each number: the readers `Θ_i` are
orthogonal projections summing to the identity. Each numbered part is single and matches the simple summands of the
reference (the blocks of the Morita lines `routeML`) on its left bijectively with those on its right: there is a
permutation `σ` of the blocks with multiplicity `1` at the pairs `(σ c, c)` and `0` elsewhere, and the range of `Θ_i` is
spanned by the identifications at these pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix

section Generic

variable {Lf : ExactFieldPresentation} {Rd : RecordDatum Lf} {laws : Rd.Laws}

/-- A line letter total on both sides has, at every reader slot, the multiplicities of a permutation of the blocks. -/
private theorem mult_perm_of_total (M : MoritaLines Rd laws) (a : Fin Rd.letters) (ha : M.isLine a)
    (i : Fin (Rd.readerCount a))
    (hcol : ∀ c, ∃ b, 0 < M.mult a i b c) (hrow : ∀ b, ∃ c, 0 < M.mult a i b c) :
    ∃ σ : Equiv.Perm (Fin M.blocks), ∀ b c, M.mult a i b c = if b = σ c then 1 else 0 := by
  classical
  choose f hf using hcol
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨c, hc⟩ := hrow b
    exact ⟨c, M.line_partial a ha i _ _ c (hf c) hc⟩
  have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  refine ⟨Equiv.ofBijective f hbij, fun b c => ?_⟩
  simp only [Equiv.ofBijective_apply]
  split_ifs with h
  · subst h
    have := M.line_rankOne a ha i (f c) c
    have := hf c
    omega
  · by_contra hne
    exact h (M.line_partial a ha i _ _ c (Nat.pos_of_ne_zero hne) (hf c))

end Generic

end SymPlGH.Record.Direct

namespace SymPlGH.Paper.PrintedFirstB

open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute
open scoped BigOperators Matrix

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

/-- **Lemma 14.32 at an entrance of the route**: the line letters of the typed datum are the orientations of the typed
names of the letters of the table (the factors of the system); at each of them the numbered parts (the readers, one for each number) are orthogonal projections
summing to the identity, and each numbered part is single, matching the blocks on its left bijectively with those on
its right with multiplicity one, its range spanned by the identifications at the matched pairs. -/
theorem lemma_14_32_printed_full_at (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)] :
    (∀ j, (routeML X).isLine j ↔
      (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X (routeTyping X)).names)[nameOf j]).1 ∈
        (routeTable X (routeTyping X)).oldLetters) ∧
    ∀ a, (routeML X).isLine a →
      (∑ i, (routeTDatum X).reader a i = 1) ∧
      (∀ i j, (routeTDatum X).reader a i * (routeTDatum X).reader a j =
        if i = j then (routeTDatum X).reader a i else 0) ∧
      ∀ i, ∃ σ : Equiv.Perm (Fin (routeML X).blocks),
        (∀ b c, (routeML X).mult a i b c = if b = σ c then 1 else 0) ∧
        ∀ v, (routeTDatum X).reader a i *ᵥ v =
          ∑ c, ∑ μ : Fin ((routeML X).mult a i (σ c) c), ∑ j, ∑ k,
            (routeTDatum X).inner ((routeML X).line a i (σ c) c μ j k) v • (routeML X).line a i (σ c) c μ j k := by
  refine ⟨fun j => (iff_of_eq (congrFun (routeML_isLine X) j)).trans (routeTD_isLine_iff X (routeTyping X) j), fun a ha => ⟨(routeTD_laws X (routeTyping X)).reader_sum a,
    (routeTD_laws X (routeTyping X)).reader_orth a, fun i => ?_⟩⟩
  obtain ⟨σ, hσ⟩ := mult_perm_of_total (routeML X) a ha i (routeML_col X a ha i) (routeML_row X a ha i)
  refine ⟨σ, hσ, fun v => ?_⟩
  rw [(routeML X).reader_expand a i v, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun b _ hb => ?_
  have h0 : (routeML X).mult a i b c = 0 := by simp only [hσ, hb, ↓reduceIte]
  have : IsEmpty (Fin ((routeML X).mult a i b c)) := by rw [h0]; exact Fin.isEmpty'
  exact Finset.sum_of_isEmpty _

end Route

/-- **Lemma 14.32 (numbered parts)**, at every even datum of finite raw type, read at its replica of order one at
roots, at an entrance of the route: with the numbering adjoined, every factor of the system (the ranges of the squares
and the displacement wires, the letters of the table, whose typed names are exactly the line letters) is the sum of
its numbered parts, one for each number (orthogonal projections summing to the identity), and each numbered part is
single and matches the simple summands of the reference on its left bijectively with those on its right
(multiplicity `1` at the pairs of a permutation of the blocks and `0` elsewhere, its range spanned by the
identifications at these pairs). -/
theorem lemma_14_32_printed_full {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} (Cy : FramedCyclicPresentation D period) (even : FramedCyclicPresentation.IsEvenDatum D period)
    (raw : Cy.HasFiniteRawType) :
    ∃ E : EvenRouteEntrance (D.replica 1 (Cy.rootCoefficients 1)) (Cy.replicaAtRoots 1), letI := E.nonempty;
      (∀ j, (routeML E.X).isLine j ↔
        (Nat.unpair (typedNames (ClassVariant _ E.DL E.DR E.C) (routeKeyData E.X (routeTyping E.X)).names)[nameOf j]).1 ∈
          (routeTable E.X (routeTyping E.X)).oldLetters) ∧
      ∀ a, (routeML E.X).isLine a →
        (∑ i, (routeTDatum E.X).reader a i = 1) ∧
        (∀ i j, (routeTDatum E.X).reader a i * (routeTDatum E.X).reader a j =
          if i = j then (routeTDatum E.X).reader a i else 0) ∧
        ∀ i, ∃ σ : Equiv.Perm (Fin (routeML E.X).blocks),
          (∀ b c, (routeML E.X).mult a i b c = if b = σ c then 1 else 0) ∧
          ∀ v, (routeTDatum E.X).reader a i *ᵥ v =
            ∑ c, ∑ μ : Fin ((routeML E.X).mult a i (σ c) c), ∑ j, ∑ k,
              (routeTDatum E.X).inner ((routeML E.X).line a i (σ c) c μ j k) v •
                (routeML E.X).line a i (σ c) c μ j k := by
  obtain ⟨E, -, -⟩ := exists_routeWireSystem_of_finiteRawType Cy even raw
  let _ := E.nonempty
  exact ⟨E, lemma_14_32_printed_full_at E.X⟩

/-- **Lemma 14.32 (numbered parts).** The printed statement: `lemma_14_32_printed_full`. -/
alias lemma_14_32_printed := lemma_14_32_printed_full

end SymPlGH.Paper.PrintedFirstB
