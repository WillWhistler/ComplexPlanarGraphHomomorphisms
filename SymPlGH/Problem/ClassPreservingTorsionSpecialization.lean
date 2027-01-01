module

public import SymPlGH.Problem.TypedTorsionSpecialization
public import SymPlGH.Problem.Flat.FlatGramUnitLevel
public import SymPlGH.Core.NonzeroRowCrossMinors

/-!
# A paid flat block preserving proportional classes

The finite minor tests determine proportionality on the two
ordered domains. The new exact field contains the old marks
and the chosen root-of-unity edge table. Both sides may use
the same class relations while evaluating the new label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open scoped Matrix

variable {q b u dt : ℕ}

private theorem complexProduct_eq_iff {K : Type} [Field K]
    (embed : K →+* ℂ) (a b c d : K) :
    embed a * embed b = embed c * embed d ↔ a * b = c * d := by
  rw [← map_mul, ← map_mul]
  exact embed.injective.eq_iff

private theorem sameProportionalRows_of_exactMinors
    {I C K L : Type} [Nonempty C] [Field K] [Field L]
    (A : Matrix I C K) (N : Matrix I C L)
    (embedA : K →+* ℂ) (embedN : L →+* ℂ)
    (liveA : ∀ i a, A i a ≠ 0) (liveN : ∀ i a, N i a ≠ 0)
    (keep : ∀ i j a d, (N i a * N j d = N i d * N j a) ↔
      (A i a * A j d = A i d * A j a))
    (i j : I) :
    FlatRowsProportional (fun i a => embedN (N i a)) i j ↔
      FlatRowsProportional (fun i a => embedA (A i a)) i j := by
  let a₀ : C := Classical.choice inferInstance
  have hA (i : I) : ∃ a : C, embedA (A i a) ≠ 0 :=
    ⟨a₀, (map_ne_zero embedA).mpr (liveA i a₀)⟩
  have hN (i : I) : ∃ a : C, embedN (N i a) ≠ 0 :=
    ⟨a₀, (map_ne_zero embedN).mpr (liveN i a₀)⟩
  exact (SymPlGH.nonzeroRows_proportional_iff_crossMinors _ _ (hN i) (hN j)).trans
    (Iff.trans (forall_congr' fun a => forall_congr' fun d =>
      (complexProduct_eq_iff embedN (N i a) (N j d) (N i d) (N j a)).trans
        ((keep i j a d).trans (complexProduct_eq_iff embedA (A i a) (A j d) (A i d) (A j a)).symm))
      (SymPlGH.nonzeroRows_proportional_iff_crossMinors _ _ (hA i) (hA j)).symm)

/-- A zero-free block on the indicated domains has a jointly paid
flat specialization, with exactly its proportional row and column
classes. The source placement and its whole companion language
are available in the same fixed extension field. -/
theorem exists_paidFlatSpecialization_preserving_classes
    {OracleInput OracleValue : Type}
    {inputBits : SymPlGH.BitEncoding OracleInput}
    {valueBits : SymPlGH.BitEncoding OracleValue}
    {oracle : OracleInput → OracleValue}
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (w : Fin q → F.K) (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (rowTag colTag : Fin dt)
    [Nonempty (D rowTag)] [Nonempty (D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M original i.val j.val ≠ 0)
    (available : DomainProductQuery F.planarHomBasis M U w D B T inputBits valueBits oracle) :
    ∃ (G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K)
      (A : Matrix (Fin q) (Fin q) G.K),
      (∀ x, G.intoQbar (φ x) = F.intoQbar x) ∧
      (let originalBlock : Matrix (D rowTag) (D colTag) ℂ := fun i j =>
         F.complexEmbedding (M original i.val j.val)
       let flatBlock : Matrix (D rowTag) (D colTag) ℂ := fun i j =>
         G.complexEmbedding (A i.val j.val)
       (∀ i j, ‖flatBlock i j‖ = 1) ∧
       (∀ i j, FlatRowsProportional flatBlock i j ↔ FlatRowsProportional originalBlock i j) ∧
       (∀ i j, FlatRowsProportional flatBlockᵀ i j ↔ FlatRowsProportional originalBlockᵀ i j)) ∧
      Nonempty (DomainProductQuery G.planarHomBasis
        (appendOne (fun l i j => φ (M l i j)) A) (fun l i => φ (U l i))
        (fun i => φ (w i)) D (appendOne B (B original)) T inputBits valueBits oracle) := by
  obtain ⟨G, φ, A, embedding, support, finite_order, minors, query⟩ :=
    exists_paidTorsionSpecialization_preserving_minors F M U w D B T original available
  refine ⟨G, φ, A, embedding, ?_, query⟩
  let source : Matrix (D rowTag) (D colTag) F.K := fun i j => M original i.val j.val
  let special : Matrix (D rowTag) (D colTag) G.K := fun i j => A i.val j.val
  have live (i : D rowTag) (j : D colTag) : special i j ≠ 0 :=
    fun hz => zeroFree i j ((support i.val j.val).mp hz)
  have keep (i j : D rowTag) (a d : D colTag) :
      (special i a * special j d = special i d * special j a) ↔
        (source i a * source j d = source i d * source j a) :=
    minors i.val j.val a.val d.val
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    exact (G.complexEmbedding.toMonoidHom.isOfFinOrder
      (finite_order i.val j.val (zeroFree i j))).norm_eq_one
  · exact sameProportionalRows_of_exactMinors source special F.complexEmbedding
      G.complexEmbedding zeroFree live keep
  · have keepTranspose (i j : D colTag) (a d : D rowTag) :
      (specialᵀ i a * specialᵀ j d = specialᵀ i d * specialᵀ j a) ↔
        (sourceᵀ i a * sourceᵀ j d = sourceᵀ i d * sourceᵀ j a) := by
      change (special a i * special d j = special d i * special a j) ↔
        (source a i * source d j = source d i * source a j)
      rw [mul_comm (special d i), mul_comm (source d i)]
      exact keep a d i j
    exact sameProportionalRows_of_exactMinors sourceᵀ specialᵀ F.complexEmbedding
      G.complexEmbedding (fun j i => zeroFree i j) (fun j i => live i j) keepTranspose

end SymPlGH.TwoSorted
