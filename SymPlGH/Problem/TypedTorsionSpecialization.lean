module

public import SymPlGH.Problem.SupportedTorsionMinors
public import SymPlGH.Problem.Source.SourceDomainFieldBatch
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch

/-!
# Paid torsion specialization of a typed binary label

The selected label may be rectangular or directed on its permitted
domains. Its entries are read inside a symmetric bipartite block for
the value-group argument. This is an algebraic encoding only. The
queries retain the original graph type and use parallel copies of
the original selected label with its original placement policy.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.ProductCompatibility
open SymPlGH.Reduction.Exact

variable {q b u dt : ℕ}

private theorem hasProductMaps_pullback {I S K : Type} [Field K]
    (A C : S → K) (f : I → S) (products : HasProductMaps A C) :
    HasProductMaps (A ∘ f) (C ∘ f) := by
  apply hasProductMaps_of_compatible
  intro xs ys len hx hy equal
  have projected (zs : List I) (hz : ∀ i ∈ zs, (A ∘ f) i ≠ 0) :
      ∀ a ∈ zs.map f, A a ≠ 0 := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact hz i hi
  have answer := compatible_of_hasProductMaps A C products (xs.map f) (ys.map f)
    (by simp only [List.length_map, len]) (projected xs hx) (projected ys hy)
    (by simpa only [List.map_map] using equal)
  simpa only [List.map_map] using answer

/-- A joint typed language can append a torsion specialization of
one binary label. All old coefficients, vertex weights and unary
marks use their original values in the same exact extension field.
The new label has the same placement policy as its source label. -/
theorem exists_paidTorsionSpecialization_preserving_minors
    {OracleInput OracleValue : Type}
    {inputBits : SymPlGH.BitEncoding OracleInput}
    {valueBits : SymPlGH.BitEncoding OracleValue}
    {oracle : OracleInput → OracleValue}
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (w : Fin q → F.K) (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b)
    (available : DomainProductQuery F.planarHomBasis M U w D B T inputBits valueBits oracle) :
    ∃ (G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K)
      (A : Matrix (Fin q) (Fin q) G.K),
      (∀ x, G.intoQbar (φ x) = F.intoQbar x) ∧
      (∀ i j, A i j = 0 ↔ M original i j = 0) ∧
      (∀ i j, M original i j ≠ 0 → IsOfFinOrder (A i j)) ∧
      (∀ i j a d,
        (A i a * A j d = A i d * A j a) ↔
          (M original i a * M original j d = M original i d * M original j a)) ∧
      Nonempty (DomainProductQuery G.planarHomBasis
        (appendOne (fun l i j => φ (M l i j)) A) (fun l i => φ (U l i))
        (fun i => φ (w i)) D (appendOne B (B original)) T inputBits valueBits oracle) := by
  let P := (unmarkedPresentation F (M original)).symmetricBlockPresentation
  obtain ⟨J, fintypeJ, ⟨data⟩⟩ := exists_ghGeneratorDecomposition P
  let : Fintype J := fintypeJ
  obtain ⟨z, roots, minors⟩ := exists_supportedTorsionInteraction_preserving_minors P data
  let G := supportedTorsionField F z
  let φ := supportedTorsionFieldMap F z
  let W := supportedTorsionInteraction P data z roots
  let A : Matrix (Fin q) (Fin q) G.K := fun i j =>
    W.table (Fin.castAdd q i) (Fin.natAdd q j)
  have cross (i j : Fin q) :
      P.interaction.table (Fin.castAdd q i) (Fin.natAdd q j) = M original i j :=
    symmetricBlock_left_right (M original) i j
  have support (i j) : A i j = 0 ↔ M original i j = 0 := by
    exact (supportedTorsionInteraction_zero_iff P data z roots
      (Fin.castAdd q i) (Fin.natAdd q j)).trans (by rw [cross i j]; rfl)
  have keep (i j a d : Fin q) :
      (A i a * A j d = A i d * A j a) ↔
        (M original i a * M original j d = M original i d * M original j a) := by
    have h := minors (Fin.castAdd q i) (Fin.castAdd q j) (Fin.natAdd q a) (Fin.natAdd q d)
    change (A i a * A j d = A i d * A j a) ↔
      (P.interaction.table (Fin.castAdd q i) (Fin.natAdd q a) *
          P.interaction.table (Fin.castAdd q j) (Fin.natAdd q d) =
        P.interaction.table (Fin.castAdd q i) (Fin.natAdd q d) *
          P.interaction.table (Fin.castAdd q j) (Fin.natAdd q a)) at h
    simp only [cross] at h
    exact h
  have finite_order (i j) (live : M original i j ≠ 0) : IsOfFinOrder (A i j) := by
    have source : P.interaction.table (Fin.castAdd q i) (Fin.natAdd q j) ≠ 0 := by
      rwa [cross i j]
    change IsOfFinOrder (W.table (Fin.castAdd q i) (Fin.natAdd q j))
    rw [supportedTorsionInteraction_value_of_ne P data z roots _ _ source]
    exact (Units.coeHom _).isOfFinOrder
      (supportedTorsionCharacter_finiteOrder P data z roots _)
  let M' : Fin b → Matrix (Fin q) (Fin q) G.K := fun l i j => φ (M l i j)
  let U' : Fin u → Fin q → G.K := fun l i => φ (U l i)
  let w' (i : Fin q) := φ (w i)
  let placement (p : Fin q × Fin q) := (Fin.castAdd q p.1, Fin.natAdd q p.2)
  have products : HasProductMaps (fun p : Fin q × Fin q => M' original p.1 p.2)
      (fun p => A p.1 p.2) := by
    have pull := hasProductMaps_pullback _ _ placement
      (supportedTorsionInteraction_hasProductMaps P data z roots)
    change HasProductMaps
      (fun p : Fin q × Fin q => φ (P.interaction.table (Fin.castAdd q p.1) (Fin.natAdd q p.2)))
      (fun p => A p.1 p.2) at pull
    simpa only [cross] using pull
  have embedQuery := domainFieldMapStructuredFiniteQuery F.planarHomBasis G.planarHomBasis
    φ M U w D B T
  have specialize := domainBinaryAppendProductStructuredFiniteQuery
    G.planarHomBasis M' U' w' D B T (B original) A original (fun _ _ h => h)
    (fun i j zero => (support i j).mpr ((map_eq_zero_iff φ φ.injective).mp zero)) products
  exact ⟨G, φ, A, fun _ => rfl, support, finite_order, keep,
    ⟨available.comp (embedQuery.comp specialize)⟩⟩

end SymPlGH.TwoSorted
