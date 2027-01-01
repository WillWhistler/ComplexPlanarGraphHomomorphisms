module

public import SymPlGH.Paper.Section16DualRing
public import SymPlGH.Paper.Section16DualClauses
public import SymPlGH.Paper.Section16FacesForVertices
public import SymPlGH.Paper.FacesForVerticesInstance
public import SymPlGH.Evaluation.Parity.Export
public import SymPlGH.Evaluation.Parity.SortedFRT
public import SymPlGH.Paper.FiniteType.Evaluators
public import SymPlGH.Evaluation.Ordinary.OrderOne

/-!
# Printed statements of Section 16, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `lemma_16_3_printed`: Lemma 16.3 (finite type gives a dual).
* `lemma_16_7_printed`: Lemma 16.7 (faces for vertices).
* `corollary_16_9_printed`: Corollary 16.9 (the value is in FP).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstB2

/-! ### Lemma 16.3 -/

section Dual

open PlanarHom SymPlGH PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly
open SymPlGH.Hardness.Ordinary SymPlGH.FiniteType SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Parity.Channel SymPlGH.Paper.Faces SymPlGH.Paper.StarTriangle
open scoped BigOperators Matrix

variable {n : ℕ}

private theorem map_star_mul (A B : Matrix (Fin n) (Fin n) ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply]

private theorem map_star_conjTranspose (A : Matrix (Fin n) (Fin n) ℂ) :
    (A.map star)ᴴ = Aᴴ.map star := by
  ext i j
  simp

private theorem avg_map_star (K : Fin n → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    avg (fun a => (K a).map star) (X.map star) = (avg K X).map star := by
  rw [avg_apply, avg_apply]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.sum_apply, star_mul',
    star_sum, star_inv₀, star_natCast]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_star_conjTranspose, ← map_star_mul, ← map_star_mul]
  rfl

private theorem avg_conjTranspose (K : Fin n → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    avg K Xᴴ = (avg K X)ᴴ := by
  rw [avg_apply, avg_apply, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, star_inv₀,
    star_natCast, Matrix.mul_assoc]

private theorem ip_map_star (A B : Matrix (Fin n) (Fin n) ℂ) :
    ip (A.map star) (B.map star) = star (ip A B) := by
  rw [ip_apply, ip_apply]
  simp [star_sum]

private theorem ip_conjTranspose (A B : Matrix (Fin n) (Fin n) ℂ) :
    ip Aᴴ Bᴴ = star (ip A B) := by
  rw [ip_apply, ip_apply, Finset.sum_comm]
  simp only [Matrix.conjTranspose_apply, star_sum, star_mul', star_star, mul_comm]

private theorem matUnit_map_star (a b : Fin n) :
    (SliceFamily.matUnit a b).map star = SliceFamily.matUnit a b := by
  ext i j
  simp only [SliceFamily.matUnit, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

private theorem matUnit_conjTranspose (a b : Fin n) :
    (SliceFamily.matUnit a b)ᴴ = SliceFamily.matUnit b a := by
  ext i j
  simp only [SliceFamily.matUnit, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : j = a ∧ i = b
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have h' : ¬(i = b ∧ j = a) := fun h' => h ⟨h'.2, h'.1⟩
    simp only [h, h', ite_false, star_zero]

private theorem avgGram_map_star (D D' : SliceFamily n) (h : ∀ a, D'.U a = (D.U a).map star)
    (X : Matrix (Fin n) (Fin n) ℂ) : D'.avgGram (X.map star) = (D.avgGram X).map star := by
  have hU : D'.U = fun a => (D.U a).map star := funext h
  have hA : adjFam D'.U = fun a => (adjFam D.U a).map star := by
    funext a
    simp only [adjFam, hU, map_star_conjTranspose]
  simp only [SliceFamily.avgGram, SliceFamily.avgMap, SliceFamily.avgMapAdj, LinearMap.comp_apply]
  rw [hA, hU, avg_map_star, avg_map_star]

private theorem avgGram_conjTranspose (D : SliceFamily n) (X : Matrix (Fin n) (Fin n) ℂ) :
    D.avgGram Xᴴ = (D.avgGram X)ᴴ := by
  simp only [SliceFamily.avgGram, SliceFamily.avgMap, SliceFamily.avgMapAdj, LinearMap.comp_apply,
    avg_conjTranspose]

/-- The matrix `Y₂` of the conjugate family is the conjugate of `Y₂`. -/
theorem ytwo_map_star (D D' : SliceFamily n) (h : ∀ a, D'.U a = (D.U a).map star) (a b : Fin n) :
    D'.ytwo a b = star (D.ytwo a b) := by
  have hE := matUnit_map_star a b
  have hG : D'.avgGram (D'.avgGram (SliceFamily.matUnit a b)) =
      (D.avgGram (D.avgGram (SliceFamily.matUnit a b))).map star := by
    conv_lhs => rw [← hE]
    rw [avgGram_map_star D D' h, avgGram_map_star D D' h]
  have hip := ip_map_star (SliceFamily.matUnit a b) (D.avgGram (D.avgGram (SliceFamily.matUnit a b)))
  rw [hE] at hip
  simp only [SliceFamily.ytwo]
  rw [hG, hip, star_mul', star_natCast]

/-- `Y₂(b, a)` is the conjugate of `Y₂(a, b)`. -/
theorem ytwo_swap (D : SliceFamily n) (a b : Fin n) : D.ytwo b a = star (D.ytwo a b) := by
  have hE := matUnit_conjTranspose a b
  have hG : D.avgGram (D.avgGram (SliceFamily.matUnit b a)) =
      (D.avgGram (D.avgGram (SliceFamily.matUnit a b)))ᴴ := by
    rw [← hE, avgGram_conjTranspose, avgGram_conjTranspose]
  have hip := ip_conjTranspose (SliceFamily.matUnit a b) (D.avgGram (D.avgGram (SliceFamily.matUnit a b)))
  rw [hE] at hip
  simp only [SliceFamily.ytwo]
  rw [hG, hip, star_mul', star_natCast]

variable {q : ℕ} {P : Presentation q} (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1)

/-- The printed slices `S_a` of the factor `H` of an ordinary sheet with unit diagonal, as a family
of slices. -/
def factorSlices : SliceFamily L.order :=
  sliceFamilyOf L.core L.order_pos (triangleDataOfLift L hdiag).symmetric
    (triangleDataOfLift L hdiag).diagonal_one
    (fun a b => norm_of_mul_star ((triangleDataOfLift L hdiag).entry_unit a b))
    (triangleDataOfLift L hdiag).row_hadamard

/-- The conjugates of the printed slices (the slices of `TriangleData`), as a family of slices. -/
def conjFactorSlices : SliceFamily L.order where
  U := (triangleDataOfLift L hdiag).U
  order_pos := L.order_pos
  unitary := (triangleDataOfLift L hdiag).U_mul_conjTranspose
  swap := (triangleDataOfLift L hdiag).U_swap
  sum := (triangleDataOfLift L hdiag).sum_U

theorem conjFactorSlices_ytwo (a b : Fin L.order) :
    (conjFactorSlices L hdiag).ytwo a b = (triangleDataOfLift L hdiag).B2 a b := rfl

/-- `Y₂` of the printed slices, read at the indices of the two terminals in their order. -/
theorem B2_eq_factorSlices_ytwo (a b : Fin L.order) :
    (triangleDataOfLift L hdiag).B2 b a = (factorSlices L hdiag).ytwo a b := by
  have h : ∀ c, (conjFactorSlices L hdiag).U c = ((factorSlices L hdiag).U c).map star := fun c =>
    triangleSlice_eq_map_star L.core (triangleDataOfLift L hdiag).symmetric c
  rw [← conjFactorSlices_ytwo, ytwo_swap, ytwo_map_star _ _ h, star_star]

/-- **Lemma 16.3 (finite type gives a dual)**, as printed. For any `m` unitary matrices `S_a` of
order `m` with `∑_a S_a = √m I` and `S_a e_{a'} = S_{a'} e_a` (`SliceFamily`), with
`𝒯(X) = (1/m) ∑_a S_a X S_a^*` and `Y₂(a, a') = m ‖𝒯^* 𝒯 (e_a e_{a'}^*)‖²`: (a)
`𝒯(e_a e_{a'}^*) = (1/m) S_a S_{a'}^*`, so `‖𝒯(e_a e_{a'}^*)‖² = 1/m`, and `Y₂` has positive entries and
unit diagonal; (b) if `𝒯` is idempotent the `S_a` commute, and `𝒯` is idempotent if `Y₂ = J`. For the
slices of the factor `H` of an ordinary sheet with unit diagonal: (c) the value on twin classes of the
ring of four bowties at the indices `(a, a')` of its terminals `u, u'` is `m⁷ t¹⁰ Y₂(a, a')`, and both
terminals are neutral; (d) if the value of the ring is torsion the slices commute, and in particular
they commute if the sheet has finite type. -/
theorem lemma_16_3_printed_core :
    -- (a) and (b), for every family of slices
    (∀ {n : ℕ} (D : SliceFamily n),
      ((∀ a b, D.avgMap (SliceFamily.matUnit a b) = (n : ℂ)⁻¹ • (D.U a * (D.U b)ᴴ)) ∧
        (∀ a b, ip (D.avgMap (SliceFamily.matUnit a b)) (D.avgMap (SliceFamily.matUnit a b)) = (n : ℂ)⁻¹) ∧
        (∀ a b, ∃ r : ℝ, 0 < r ∧ D.ytwo a b = r) ∧ (∀ a, D.ytwo a a = 1)) ∧
      (((∀ X, D.avgMap (D.avgMap X) = D.avgMap X) → ∀ a b, Commute (D.U a) (D.U b)) ∧
        ((∀ a b, D.ytwo a b = 1) → ∀ X, D.avgMap (D.avgMap X) = D.avgMap X))) ∧
    -- (c) and (d), for the slices of the factor
    (∀ {q : ℕ} {P : Presentation q} (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1),
      ((∀ pin : Fin 2 → Fin L.order, classTwoMark L (bowtieRing L.period) pin =
          (L.order : ℂ) ^ 7 * (L.rowSize : ℂ) ^ 10 * (factorSlices L hdiag).ytwo (pin 0) (pin 1)) ∧
        (∀ t : Fin 2, L.period ∣ (bowtieRing L.period).degree (.inl t))) ∧
      ((HasTorsionRatios (bowtieRingValue L) →
          ∀ a b, Commute ((factorSlices L hdiag).U a) ((factorSlices L hdiag).U b)) ∧
        (OrdinaryFRT P.interaction.table →
          ∀ a b, Commute ((factorSlices L hdiag).U a) ((factorSlices L hdiag).U b)))) := by
  refine ⟨fun D => ⟨D.dual_a, D.dual_b⟩, fun L hdiag => ?_⟩
  obtain ⟨c1, c2, d1, d2⟩ := dual_cd L hdiag
  refine ⟨⟨fun pin => ?_, c2⟩, d1, d2⟩
  rw [c1 pin, B2_eq_factorSlices_ytwo]

end Dual

/-! ### Lemma 16.7 -/

section Faces

open SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly
open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact SymPlGH.Bridge
open SymPlGH.Hardness.Ordinary SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Paper.StarTriangle
open SymPlGH.Paper.FacesForVertices SymPlGH.ProjectingSpider SymPlGH.Paper.Example
open scoped BigOperators Classical

/-- **Lemma 16.7 (faces for vertices)**, as printed. The face identity: for a symmetric Hadamard
factor `H` with a torsion dual `Ĥ` (entries `Ĥ(a, α) / κ` roots of unity), phases `θ` whose squares
are roots of unity and a plane graph `G` with all degrees even (the other graphs have value zero by
Lemma 16.1), there is a shading of `G` whose face instance `G•` is plane, of size linear in that of
`G`, with `Z(G) = m^{-(s+t)/2} κ^{f+t} Z_B(G•)` for `B(x, α) = θ_x² Ĥ(a_x, α) / κ`. For the ordinary
sheet `D` with unit diagonal whose moments vanish at odd degrees, a torsion dual `Ĥ` of its factor
and an exact presentation of `B(x, α) = θ_x² Ĥ(a_x, α)`: the value of `D` is computed in polynomial
time from the values of `B` (a finite-query reduction to the bipartite problem of `B`); so `Pl-GH(D)`
is in FP if the bipartite problem of `B` is, and the bipartite problem of `B` is `#P`-hard if
`Pl-GH(D)` is. -/
theorem lemma_16_7_printed :
    -- the face instance
    (∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {m q : ℕ}
      {H : Matrix (Fin m) (Fin m) ℂ} (T : TorsionDual H) (cls : Fin q → Fin m) (θ : Fin q → ℂ)
      {N : ℕ}, 0 < N → (∀ x, (θ x ^ 2) ^ N = 1) → ∀ {G : PlanarCounting.Statement.MultiGraph V E},
        G.IsPlane → (∀ v, Even (degree G v)) →
      ∃ S : Shading G,
        partitionFunction G (twinned H cls θ) =
          (sqrtOrder m)⁻¹ ^ (S.pieceCount + S.leafTotal T.p N) *
            T.κ ^ (S.faceCount + S.leafTotal T.p N) *
              bipartiteValue (S.faceInstance T.p N) (dualBipartite T cls θ) ∧
        (S.faceInstanceGraph T.p N).IsPlane ∧
        Fintype.card (V ⊕ (S.Piece ⊕ S.Leaf T.p N)) ≤ (N + 2) * (Fintype.card V + Fintype.card E) ∧
        Fintype.card (S.Arm T.p ⊕ S.Leaf T.p N) ≤ (6 * T.p + N) *
          (Fintype.card V + Fintype.card E)) ∧
    -- the value of `D` from the values of `B`, and the two transfers
    (∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
      OddMomentsVanish L → ∀ (Λ : Matrix (Fin L.order) (Fin L.order) ℂ), IsDual L.core Λ →
      (∀ c r c' r', ∃ k, 0 < k ∧ (Λ c r / Λ c' r') ^ k = 1) →
      ∀ (F : ExactFieldPresentation) (B : Fin q → Fin L.order → F.K),
      (∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) →
        Nonempty (PublicFiniteQuery P (EdgeProblem.sorted F B).member.2) ∧
        (HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2 →
          HasPolynomialTimeAlgorithm P) ∧
        (IsTuringHard P → IsTuringHard (EdgeProblem.sorted F B).member.2)) :=
  ⟨fun T cls θ _ hN hθ _ hplane heven =>
      partitionFunction_twinned_eq_of_plane' T cls θ hN hθ hplane heven,
    fun P L hdiag h2 hodd Λ hΛd htors F B hB =>
      ⟨facesQuery P L hdiag h2 hodd Λ hΛd htors F B hB,
        faces_reduces P L hdiag h2 hodd Λ hΛd htors F B hB⟩⟩

end Faces

/-! ### Corollary 16.9 -/

section FP

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity

/-- **Corollary 16.9 (moments vanishing at odd degrees: in FP)**, as printed: if a nonbipartite twinned Hadamard matrix
(an ordinary lift of the edge) has finite type and all its moments vanish at odd degrees, then its
problem is in FP. -/
theorem corollary_16_9_printed {q : ℕ} (P : Presentation q)
    (L : OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
    (finite : EdgeProblem.FRT (.ordinary P)) (hvan : OddMomentsVanish (normalizeLift L)) :
    HasPolynomialTimeAlgorithm P := by
  by_cases one : L.order = 1
  · exact SymPlGH.Evaluation.Ordinary.hasPolynomialTimeAlgorithm_of_orderOne P L one
  · have h2 : 2 ≤ (normalizeLift L).order := by
      have := L.order_pos
      change 2 ≤ L.order
      omega
    obtain ⟨G, Λ, F, B, hΛ, hGu, hcol, -, tri, -, -, hB, hS⟩ :=
      exists_sortedSheet (normalizeLift L) (normalizeLift_core_diag L) h2 finite
    obtain ⟨sfrt, red⟩ := allEvenSortedTransfer P (normalizeLift L) (normalizeLift_core_diag L) h2
      hvan finite G Λ F B hΛ hGu hcol tri hB
    exact red (SymPlGH.Paper.FiniteType.fp_of_sheet_frt hS sfrt)

end FP

end SymPlGH.Paper.PrintedFirstB2
