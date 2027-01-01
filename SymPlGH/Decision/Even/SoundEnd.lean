module

public import SymPlGH.Decision.Even.EndState
public import SymPlGH.Decision.Even.Sound
public import SymPlGH.FiniteType.SortedCriterion

/-!
# Soundness of the even branch from the end readings

Theorem 42.1 with Section 42, Theorem 42.2 and Theorem 41.3. The open reduction of Theorem 42.1
(Lemmas 14.5, 14.6, 14.7, 14.8 and 14.9, Theorem 14.10 and Lemma 14.11)
writes a nonzero multiple of the mixed replica of the original representative of every neutral
table as a finite sum of end readings (`EndReading`: one or two marked trees with allowed old content). With the
interval lists closed under the rules and the head and tail tests on the test vectors, every neutral table is flat,
and the sheet has finite raw type given the boundary criterion at the cyclic datum and the primary transfer
(`frt_of_endReadings`).
-/

@[expose] public section

namespace SymPlGH.Decision.Even

open SymPlGH.TwoSorted SymPlGH.Decision.Replica SymPlGH.Decision.Arithmetic

variable {K : Type} [Field K] {ι : Type} {Hc : ι → Type} [∀ i, Fintype (Hc i)]
  [∀ i, DecidableEq (Hc i)]

/-- A finite sum of end readings lies in `T_LL`. -/
theorem sum_endReadings_mem {M : Type} [Fintype M] [DecidableEq M] {N : NameData (K := K) Hc}
    {F : IntervalFrame (K := K) M Hc} {R : ∀ t, Set (Rule K F.V t)} (terms : List (Matrix M M K))
    (h : ∀ t ∈ terms, EndReading N F R t) : terms.sum ∈ requiredTLL (N := N) (F := F) R :=
  list_sum_mem fun t ht => (h t ht).mem_TLL

variable {q entryPeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} (C : FramedCyclicPresentation D entryPeriod)

/-- **Soundness of the even branch through the sheet's own boundary criterion.** As
`frt_of_endReadings`, with the two last hypotheses replaced by one: flat neutral tables of the cyclic
datum give flat exact-degree tables of the sheet (Theorem 11.1 and Lemma 11.2: each two-mark table of
the sheet is, up to a nonzero scalar and the terminal phases, a pullback of `Z_odd ⊗ Z_D` with bare
terminals of degree `0` modulo `h`). The criterion `EdgeProblem.frt_iff_exactFlat_isSheet`
(Theorem 7.1 for sheets) then gives finite raw type. -/
theorem frt_of_endReadings_sheet (e : C.field.K →+* ℂ) {N p : ℕ} {lam : Fin (p + 1) → ℕ}
    (hlam : DetectsTorsion N lam) (Nm : NameData (K := ℂ) Hc)
    (F : IntervalFrame (K := ℂ) (Fin (p + 1) → Fin q) Hc)
    (Rl : ∀ t, Set (Rule ℂ F.V t)) (L : ∀ t, Set (F.V t))
    (hL : ∀ t, ∀ r ∈ Rl t, ∀ x : ∀ i, F.V (r.input i),
      (∀ i, x i ∈ L (r.input i)) → r.map x ∈ Submodule.span ℂ (L t))
    (tests : ∀ v ∈ testVectors (N := Nm) (F := F) L, ∀ x y,
      zipL (p + 1) v (replicaHead p x y) = zipL (p + 1) v (replicaTail p x y))
    (contain : ∀ f ∈ C.leftNeutralTables,
      ∃ (g : Fin q × Fin q → cycField N) (κ : ℂ), κ ≠ 0 ∧ (∀ z, e (f z) = κ * (g z : ℂ)) ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∃ terms : List (Matrix (Fin (p + 1) → Fin q) (Fin (p + 1) → Fin q) ℂ),
          (∀ t ∈ terms, EndReading Nm F Rl t) ∧ zipL (p + 1) terms.sum = c • mixedReplica N lam g)
    {Sh : SymPlGH.Assembly.EdgeProblem} (sheet : Sh.IsSheet)
    (bridge : (∀ f ∈ C.leftNeutralTables, SymPlGH.HasTorsionRatios f) →
      Sh.ExactFlat (Sh.sheetPeriod sheet)) : Sh.FRT := by
  refine (Sh.frt_iff_exactFlat_isSheet sheet).mpr (bridge ?_)
  refine neutralTables_flat _ _ _ _ _ e hlam (requiredTLL (N := Nm) (F := F) Rl)
    (testVectors (N := Nm) (F := F) L) (TLL_le_span_testVectors L hL) tests fun f hf => ?_
  obtain ⟨g, κ, hκ, hg, c, hc, terms, hterms, read⟩ := contain f hf
  exact ⟨g, κ, hκ, hg, c, hc, terms.sum, sum_endReadings_mem terms hterms, read⟩

end SymPlGH.Decision.Even
