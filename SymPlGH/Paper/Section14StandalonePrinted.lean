module

public import SymPlGH.Paper.Section14ClosedDiagramEveryField
public import SymPlGH.Even.Direct.LabelledRouteData
public import SymPlGH.Even.Direct.LabelledRouteDataAt
public import SymPlGH.Even.Direct.LabelledRouteInputs
public import SymPlGH.Assembly.SolutionOpen
public import SymPlGH.Assembly.RouteWitnessEveryRest

/-!
# Lemmas 14.21 and 14.23 as printed

The two lemmas are stated in the setting of Section 14: an even datum of finite raw type, with no condition on
the field in which its entries are written. As for Lemma 14.23, the construction is made at the replica of order one
at roots (`replicaAtRoots`), which reads the datum in a field with the conjugation and the square roots without
changing its matrix; an instance of the datum is read there with the same graph (`replicaOneConnected`), and its value
is unchanged (`value_replicaOneConnected`).

* `lemma_14_21_printed`: the diagram `D₀` of an instance, whose remaining graph is `G`, is computed in polynomial
  time, and `Z_W(G,w) = n^{|E|/2} Z(D₀)`.
* `lemma_14_23_printed`: the `|E|/2` moves give `0` or a closed diagram `D` and `q ≤ |E|/2` with
  `Z_W(G,w) = n^q Z(D)`, every diagram of the run within the printed bounds, in polynomial time.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Decision.ReplicaDatum SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even.Open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen

/-- The dart code of a plane graph, with the well-formedness of its plane map. -/
def dartCodeOf (g : PlaneInput) (w : (publicBlockFaceMap g).WellFormed) : DartCode where
  count := (publicBlockFaceMap g).dartCount
  left := List.ofFn fun d => ((publicBlockFaceMap g).rotation d).val
  right := List.ofFn fun d => ((publicBlockFaceMap g).pairing d).val
  shore := List.ofFn fun d => (publicBlockFaceHost g d).isRight
  shaded := List.ofFn fun d => computedCheckerboardBit (publicBlockFaceMap g) d
  cornerNames := List.ofFn fun d => (((publicBlockFaceMap g).rotationPermutation w).symm d).val + 2

/-- **The dart code of an instance depends only on its graph.** -/
theorem dartCode_eq_of_graph {n₁ n₂ : ℕ} {P₁ : Presentation n₁ n₁} {R₁ : ResiduePalette P₁}
    {D₁ : FramedProductData P₁ R₁} {P₂ : Presentation n₂ n₂} {R₂ : ResiduePalette P₂} {D₂ : FramedProductData P₂ R₂}
    (x₁ : Input D₁) (x₂ : Input D₂) (h : x₁.val.val.val.val.graph = x₂.val.val.val.val.graph) :
    dartCode x₁ = dartCode x₂ := by
  have key : ∀ (g₁ g₂ : PlaneInput), g₁ = g₂ → ∀ (w₁ : (publicBlockFaceMap g₁).WellFormed)
      (w₂ : (publicBlockFaceMap g₂).WellFormed), dartCodeOf g₁ w₁ = dartCodeOf g₂ w₂ := by
    rintro g _ rfl _ _
    rfl
  exact key _ _ h (board_wellFormed x₁) (board_wellFormed x₂)

/-- **An instance read at the replica of order one has the dart code of the instance.** -/
theorem dartCode_replicaOneConnected {n : ℕ} {P : Presentation n n} {R : ResiduePalette P}
    {D : FramedProductData P R} {period : ℕ} (C : FramedCyclicPresentation D period) (x : Input D) :
    dartCode (D.replicaOneConnected (C.rootCoefficients 1) x) = dartCode x :=
  dartCode_eq_of_graph _ _ (by rw [FramedProductData.replicaOneConnected_input]; rfl)

/-- **Lemma 14.21 (the diagram of `G`)**, at every even datum of finite raw type with the matrix `W` and `n` colours:
for an instance `(G,w)` the diagram `D₀` is computed in polynomial time; its remaining graph is `G` (its drawing is
the dart code of the plane map of `G`); and `Z_W(G,w) = n^{|E|/2} Z(D₀)`, where `Z(D₀)` is the value of the open state
that the record of `D₀` describes. The boxes are those of the wire system with base vectors of Lemma 14.13 at `W`,
read in a field with the conjugation and the roots (the replica of order one at roots, `IsWireSystemKit`). -/
theorem lemma_14_21_printed {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} (C : FramedCyclicPresentation D period) (even : FramedCyclicPresentation.IsEvenDatum D period)
    (raw : C.HasFiniteRawType) :
    ∃ (K : RecordKit) (Kt : OpenKit) (diagram : Input D → Record) (recordBits : BitEncoding Record),
      IsWireSystemKit (C.replicaAtRoots 1) K ∧
      (∃ program : Program (Input D) Record (InputBits D) recordBits, ∀ x, program.run x = diagram x) ∧
      ∀ x, (diagram x).graph = dartCode x ∧
        (diagram x).graph.count = 2 * edges D x ∧ (diagram x).q = edges D x / 2 ∧
        ∃ (nm : Naming) (Dt : Type) (_ : Fintype Dt) (_ : DecidableEq Dt) (st : OState Dt),
          Denotes Kt K (diagram x) nm st ∧ value D x = (n : ℂ) ^ (edges D x / 2) * uvalue Kt st := by
  have hev' : FramedCyclicPresentation.IsEvenDatum (D.replica 1 (C.rootCoefficients 1)) period :=
    FramedCyclicPresentation.isEvenDatum_replica one_pos _ even
  have hraw' := C.hasFiniteRawType_of_replica one_pos (C.replicaAtRoots 1) raw
  have hroots' := C.replicaAtRoots_conjugationRoots 1
  obtain ⟨E, ⟨W⟩⟩ := WireSystemRoute.exists_routeWireSystem (C.replicaAtRoots 1) hev' hraw' hroots'
  let _ := E.nonempty
  let S := (partsEvery (C.replicaAtRoots 1) hev' hraw' hroots' E W).concrete.pieces
  let lift := D.replicaOneConnected (C.rootCoefficients 1)
  refine ⟨S.K, S.Kt, fun x => S.entrance (lift x), recordData, ⟨E, ⟨W⟩, rfl⟩,
    ⟨S.entProgram.comp (D.replicaOneConnectedProgram (C.rootCoefficients 1)), fun x => ?_⟩, fun x => ?_⟩
  · simp only [Program.comp_run, FramedProductData.replicaOneConnectedProgram_run]
    exact S.entProgram_run (lift x)
  · obtain ⟨hH, hq, hcount, -, -, -⟩ := S.entrance_spec (lift x)
    obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, i1, i2, st, hden, -, -, -, -, hval⟩ := hH
    refine ⟨(entranceWithForms_shape _ _ _ _ _ _ _).1.trans (dartCode_replicaOneConnected C x), hcount, hq, nm, Dt, i1, i2, st, hden, ?_⟩
    rw [← value_replicaOneConnected C x, hval, hq]
    simp only [pow_one]
    rfl

/-- **Lemma 14.23 (the closed diagram)**, at every even datum of finite raw type with the matrix `W` and `n` colours:
for every instance `(G,w)` the `|E|/2` moves of Lemma 14.5, each followed by the replacement of the detached trees,
produce in polynomial time either the value `0` or a closed diagram `D` and an integer `q` with `0 ≤ q ≤ |E|/2` and
`Z_W(G,w) = n^q Z(D)`; the description of the diagram after the entrance and after each move has trees in normal form
with fewer than `8|G|` nodes, a program of at most `42|G|²` nodes and expressions of at most `160|G|²` nodes, with
`|G| = |V| + |E|`. The diagrams are those of the wire system with base vectors of Lemma 14.13 at `W` (the replica of
order one at roots, `IsWireSystemKit`), and their fixed scalars are among the first `M` of the kit. -/
theorem lemma_14_23_printed {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
    {period : ℕ} (C : FramedCyclicPresentation D period) (even : FramedCyclicPresentation.IsEvenDatum D period)
    (raw : C.HasFiniteRawType) :
    ∃ (K : RecordKit) (run : Input D → RecordRun) (recordBits : BitEncoding Record),
      IsWireSystemKit (C.replicaAtRoots 1) K ∧
      (∃ M, ∀ x, ∀ r ∈ (run x).records, ∀ e ∈ r.exprs, ∀ c a, e = .scalar c a → c < M) ∧
      (∀ x, (run x).moves ≤ edges D x / 2 ∧ (run x).records.length = (run x).moves + 1 ∧
        ∀ r ∈ (run x).records, r.TreesNormal ∧ Bounded (gsize D x) r) ∧
      (∀ x, (run x).outcome = none → value D x = 0) ∧
      (∀ x r root, (run x).outcome = some (r, root) →
        (run x).moves = edges D x / 2 ∧ r.IsClosed root ∧ r.q ≤ edges D x / 2 ∧
          value D x = (n : ℂ) ^ r.q * r.closedValue K root) ∧
      ∃ program : Program (Input D) (List Record) (InputBits D) (listBitEncoding recordBits),
        ∀ x, program.run x = (run x).records :=
  lemma14_17_everyField C even raw

end SymPlGH.Paper.Section14Record
