module

public import SymPlGH.Hardness.Ordinary.BlockRestriction
public import SymPlGH.Problem.Ising.IsingTwinClassFiniteQuery

/-!
# Compression of a palette along uniform fibres

Lemma 35.4 and Section 32: a binary
palette with access whose labels are blow-ups of labels on a quotient
alphabet, along a map with fibres of one size `h`, gives access for the
quotient labels: on every plane graph the value of the blow-up labels is
`h^V` times the value of the quotient labels, `V` the number of vertices
(isolated vertices and loops included). The blow-up identity
`[κ x = κ y]` compresses to the identity of the quotient.

* `uniformPullbackOnStructuredFiniteQuery`: one query on the same graph,
  for any validity predicate implying planar validity.
* `binaryPaletteAccessOn_compress`, `binaryPaletteAccessU_compress`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K] {dimension b : ℕ}

/-- **One query for uniform blow-ups** on any promise implying planar
validity: the same graph, recovered by dividing by `h^V`. -/
def uniformPullbackOnStructuredFiniteQuery {C D : Type} [Fintype C] [Fintype D]
    (basis : Module.Basis (Fin dimension) ℚ K) (projection : C → D)
    (m : ℕ) (positive : 0 < m) (fibres : ∀ d, Nat.card {c : C // projection c = d} = m)
    (Y : Fin b → Matrix D D K) (good : MixedCode → Prop) (planar : ∀ g, good g → g.PlanarValid b 0) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding good)
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding good)
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g // good g} => totalEvaluation Y (fun u : Fin 0 => u.elim0) (fun _ => 1) g.val)
      (fun g : {g // good g} =>
        totalEvaluation (binaryColourPullback projection Y) (fun u : Fin 0 => u.elim0) (fun _ => 1)
          g.val) := by
  let field := numberFieldEncoding basis
  have power : FP (encoding.prod field.list) field
      (fun pair : MixedCode × List K => (m : K) ^ pair.1.vertices) :=
    ((fp_fst encoding field.list).comp fp_vertices).comp
      (PlanarHom.FixedPowerMachines.fp_power basis (m : K))
  have answer : FP (encoding.prod field.list) field (fun pair : MixedCode × List K => pair.2.sum) :=
    (fp_snd encoding field.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  have divide : FP (encoding.prod field.list) field
      (fun pair : MixedCode × List K => pair.2.sum / (m : K) ^ pair.1.vertices) :=
    (answer.pair power).comp (PlanarHom.FixedFieldArithmetic.fp_division basis)
  apply sourceCertifiedBatchFiniteQuery encoding encoding field field good good
    (totalEvaluation Y (fun u : Fin 0 => u.elim0) (fun _ => 1))
    (totalEvaluation (binaryColourPullback projection Y) (fun u : Fin 0 => u.elim0) (fun _ => 1))
    (fun g => [g]) (fun g answers => answers.sum / (m : K) ^ g.vertices)
    (PlanarHom.FisherCodeMachines.fp_singleton encoding) divide
  · intro g hg query member
    obtain rfl := List.mem_singleton.mp member
    exact hg
  · intro g hg
    have valid := planar g hg
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid _ _ _ _ valid.1, totalEvaluation_valid _ _ _ _ valid.1,
      evaluate_uniformColourPullback g valid.1 projection m fibres Y]
    let _ : CharZero K := Algebra.charZero_of_charZero ℚ K
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr positive.ne'))

variable {h : ℕ}

/-- **Compression of a palette with access** along a map with uniform
fibres: labels that are blow-ups of quotient labels give access for the
quotient labels. -/
theorem binaryPaletteAccessOn_compress (good : MixedCode → Prop)
    (planar : ∀ g, good g → g.PlanarValid b 0) (host : Presentation h)
    (F : ExactFieldPresentation) {C C' : Type} [Fintype C] [Fintype C']
    (M : Fin b → Matrix C C F.K) (M' : Fin b → Matrix C' C' F.K) (κ : C → C') (m : ℕ)
    (positive : 0 < m) (fibres : ∀ c', Nat.card {x : C // κ x = c'} = m)
    (blowUp : ∀ l x y, M l x y = M' l (κ x) (κ y))
    (access : BinaryPaletteAccessOn good host F M) : BinaryPaletteAccessOn good host F M' := by
  obtain ⟨query⟩ := access
  have hM : M = binaryColourPullback κ M' := by
    funext l x y
    exact blowUp l x y
  subst hM
  exact ⟨query.comp (uniformPullbackOnStructuredFiniteQuery F.planarHomBasis κ m positive fibres M'
    good planar)⟩

omit [Algebra ℚ K] in
/-- The blow-up identity compresses to the identity. -/
theorem blowUpIdentity_compress {C C' : Type} (κ : C → C') (onto : Function.Surjective κ)
    {N : Matrix C' C' K} (read : ∀ x y, N (κ x) (κ y) = if κ x = κ y then 1 else 0) :
    ∀ x' y', N x' y' = if x' = y' then 1 else 0 := by
  intro x' y'
  obtain ⟨x, rfl⟩ := onto x'
  obtain ⟨y, rfl⟩ := onto y'
  exact read x y

/-- **Compression for undirected balanced palettes** (`BinaryPaletteAccessU`),
with the blow-up identity read as the identity of the quotient. -/
theorem binaryPaletteAccessU_compress (host : Presentation h) (F : ExactFieldPresentation)
    {C C' : Type} [Fintype C] [Fintype C'] (M : Fin b → Matrix C C F.K)
    (M' : Fin b → Matrix C' C' F.K) (charge : Fin b → ℤ) (κ : C → C') (m : ℕ) (positive : 0 < m)
    (fibres : ∀ c', Nat.card {x : C // κ x = c'} = m)
    (blowUp : ∀ l x y, M l x y = M' l (κ x) (κ y))
    (access : BinaryPaletteAccessU host F M charge) (bl : Fin b)
    (blRead : ∀ x y, M bl x y = if κ x = κ y then 1 else 0) :
    BinaryPaletteAccessU host F M' charge ∧ ∀ x' y', M' bl x' y' = if x' = y' then 1 else 0 := by
  have onto : Function.Surjective κ := fun c' => by
    have : 0 < Nat.card {x : C // κ x = c'} := by rw [fibres]; exact positive
    obtain ⟨⟨x, hx⟩⟩ := Nat.card_pos_iff.mp this |>.1
    exact ⟨x, hx⟩
  refine ⟨binaryPaletteAccessOn_compress (UndirectedPlaneValid charge) (fun g hg => hg.1) host F
    M M' κ m positive fibres blowUp access, blowUpIdentity_compress κ onto fun x y => ?_⟩
  rw [← blowUp, blRead]

end SymPlGH.Hardness.Ordinary
