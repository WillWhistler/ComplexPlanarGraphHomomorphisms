module

public import SymPlGH.Hardness.Ordinary.ResidualLift
public import SymPlGH.Hardness.Ordinary.Chart.Secondary
public import SymPlGH.Problem.Actual.ActualBinaryLabelInsertion
public import SymPlGH.Problem.Ordered.OrderedBoundaryBarePort
public import SymPlGH.Problem.Ordered.OrderedMixedBinary
public import SymPlGH.Problem.Binary.BinaryFiniteType
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

attribute [local simp] Function.swap

/-!
# Real nonnegative approximants of approximable binaries (Lemma 34.2)

Lemma 34.2: for arbitrary complex
approximants `C_n` of a real binary `B`, the binaries
`|C_n C_n^*|^{∘2}` are real, nonnegative and positive semidefinite, and
tend to `(B B^*)^{∘2}`.

* `planarBinaryGraphValue_of_markedTwo`: a two-mark ordered plane graph
  value is a two-terminal plane gadget value.
* `classActual_of_actualClass`: a real class matrix that is a nonzero
  multiple of an actual class binary is class actual.
* `ActualClass.bin_mul`, `ActualClass.hadamard`, `ActualClass.transpose`:
  series composition at an even junction, parallel composition and
  reversal of the two marks.
* `exists_real_approximants`: every approximable binary `B` with a real
  symmetric limit has class actual nonnegative positive semidefinite
  approximants tending to `(B B)^{∘2}`.
-/

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal SymPlGH
open scoped Classical Matrix BigOperators

variable {C K : Type} [Fintype C] [Field K]

/-- A two-mark ordered plane graph value is a two-terminal plane gadget
value, with its two marks as the terminals. -/
theorem planarBinaryGraphValue_of_markedTwo
    (tables : Set (Matrix C C K)) (f : (Fin 2 → C) → K)
    (actual : f ∈ orderedBoundaryGraphValues tables 2) :
    PlanarBinaryGraphValue tables (Matrix.of fun x y => f ![x,y]) := by
  obtain ⟨V,E,_,_,G,⟨D⟩,W,labels,rfl⟩ := actual
  let index := finTwoEquiv.sumCongr (Equiv.refl V)
  let H : TwoTerminal V E := G.reindex index (Equiv.refl _)
  let transport := G.reindexEquiv index (Equiv.refl E)
  have outer := D.drawing.outerCofacial_of_upperHalfPlane D.support_upperHalfPlane (.inl 0) (.inl 1)
    (D.boundaryAxis 0) (D.boundaryAxis 1)
  have plane : H.PlanarEdgeGadget :=
    ⟨D.drawing.transport transport,
      (D.drawing.outerCofacial_transport_iff transport (.inl 0) (.inl 1)).mpr outer⟩
  refine ⟨V,E,inferInstance,inferInstance,H,plane,W,labels,1,?_⟩
  ext x y
  simp only [Units.val_one,one_smul,Matrix.of_apply,boundaryGraphValue,coloredSignature]
  have same (a : V → C) (v : Fin 2 ⊕ V) :
      extend x y a (index v) = Sum.elim (![x,y] : Fin 2 → C) a v := by
    rcases v with i | v
    · fin_cases i <;> rfl
    · rfl
  simp only [H,MultiGraph.reindex,Equiv.refl_symm,Equiv.refl_apply,same]

end SymPlGH

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  Filter Topology
open scoped BigOperators ComplexConjugate Matrix ComplexOrder

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- A binary class tensor read as a matrix. -/
def binOf (M : Matrix (Fin L.order) (Fin L.order) ℂ) : (Fin 2 → Fin L.order) → ℂ :=
  fun x => M (x 0) (x 1)

/-- A pair is determined by its two entries. -/
theorem fin2_eta {α : Type} (x : Fin 2 → α) : x = ![x 0, x 1] := by
  funext i; fin_cases i <;> rfl

/-- **A nonzero multiple of an actual class binary, when real, is class
actual.** -/
theorem classActual_of_actualClass {A : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hA : binOf A ∈ ActualClass P L 2) {c : ℂ} (hc : c ≠ 0)
    {M : Matrix (Fin L.order) (Fin L.order) ℝ} (hM : ∀ x y, c * A x y = (M x y : ℂ)) :
    ClassActual P L M := by
  obtain ⟨f, hf, c', hc', hfA⟩ := hA
  set T : Matrix (Fin q) (Fin q) P.field.K := Matrix.of fun x y => f ![x, y]
  have hTA : ∀ x y, P.field.complexEmbedding (T x y) = c' * A (L.rowClass x) (L.rowClass y) := by
    intro x y
    simp only [T, Matrix.of_apply, hfA, binOf]
    rfl
  have hact : Actual P T := planarBinaryGraphValue_of_markedTwo _ f hf
  have hL : CovL P L 0 T := fun x x' z hx => by
    simp only [pow_zero, mul_one, hTA, hx]
  have hR : CovR P L 0 T := fun z y y' hy => by
    simp only [pow_zero, mul_one, hTA, hy]
  refine ⟨T, ⟨hact, hL, hR⟩, c' / c, div_ne_zero hc' hc, ?_⟩
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe, res]
  rw [hTA, classRep_spec, classRep_spec, ← hM]
  field_simp

/-- Reversal of the two marks. -/
theorem ActualClass.transpose {A : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hA : binOf A ∈ ActualClass P L 2) : binOf Aᵀ ∈ ActualClass P L 2 := by
  have h := ActualClass.reindex Fin.rev (fun _ hf => reflectBoundaryTensor_actual _ hf) hA
  convert h using 1
  funext x
  simp [binOf, Matrix.transpose_apply]

/-- Conjugation of a binary. -/
theorem ActualClass.conj_bin {A : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hA : binOf A ∈ ActualClass P L 2) : binOf (A.map conj) ∈ ActualClass P L 2 :=
  ActualClass.conj hA

/-- **Series composition** at an even junction: `B A` (the class sum, the
physical sum being the class sum times the class size). -/
theorem ActualClass.bin_mul {A B : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hA : binOf A ∈ ActualClass P L 2) (hB : binOf B ∈ ActualClass P L 2) :
    binOf (B * A) ∈ ActualClass P L 2 := by
  have J := ActualClass.juxt hA hB
  have R := ActualClass.reindex (finRotate 4) (fun _ hf => rotateBoundaryTensor_actual (a := 2) _ hf) J
  have Cp := ActualClass.cap (k := 2) R
  have Rf := ActualClass.reindex Fin.rev (fun _ hf => reflectBoundaryTensor_actual _ hf) Cp
  convert Rf using 1
  funext x
  simp only [binOf, Matrix.mul_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Fin.append, Fin.addCases, finRotate_apply, Fin.rev, mul_comm]

/-- **Parallel composition**: the entrywise product. -/
theorem ActualClass.hadamard {A B : Matrix (Fin L.order) (Fin L.order) ℂ}
    (hA : binOf A ∈ ActualClass P L 2) (hB : binOf B ∈ ActualClass P L 2) :
    binOf (A ⊙ B) ∈ ActualClass P L 2 := by
  have J := ActualClass.juxt hA (ActualClass.transpose hB)
  have R1 := ActualClass.reindex (finRotate 4) (fun _ hf => rotateBoundaryTensor_actual (a := 2) _ hf) J
  have M1 := ActualClass.merge (a := 2) (b := 1) R1
  have R2 := ActualClass.reindex (finRotate 3) (fun _ hf => rotateBoundaryTensor_actual (a := 1) _ hf) M1
  have M2 := ActualClass.merge (a := 1) (b := 1) R2
  have Rf := ActualClass.reindex Fin.rev (fun _ hf => reflectBoundaryTensor_actual _ hf) M2
  convert Rf using 1
  funext x
  simp only [binOf, Matrix.hadamard_apply, Matrix.transpose_apply, Function.comp_apply]
  simp [copyGatherPins, Fin.append, Fin.addCases, finRotate_apply, Fin.rev]

/-- A real matrix whose complexification is positive semidefinite is
positive semidefinite. -/
theorem posSemidef_of_map_ofReal {n : Type} [Fintype n] {M : Matrix n n ℝ}
    (h : (M.map (fun r : ℝ => (r : ℂ))).PosSemidef) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    have := congrFun (congrFun h.isHermitian i) j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal] at this
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact_mod_cast this
  · have hx := h.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
    have e : star (fun i => (x i : ℂ)) ⬝ᵥ (M.map (fun r : ℝ => (r : ℂ)) *ᵥ fun i => (x i : ℂ)) =
        ((star x ⬝ᵥ (M *ᵥ x) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
        Complex.conj_ofReal, star_trivial]
      push_cast; rfl
    rw [e] at hx
    exact_mod_cast hx

/-- The real Gram square `|G|^{∘2}` of a complex matrix: entries `|G(u, v)|²`. -/
def normSqMat (G : Matrix (Fin L.order) (Fin L.order) ℂ) : Matrix (Fin L.order) (Fin L.order) ℝ :=
  fun u v => Complex.normSq (G u v)

/-- The squared-modulus matrix of `S Sᴴ` is positive semidefinite. -/
theorem normSqMat_posSemidef (S : Matrix (Fin L.order) (Fin L.order) ℂ) :
    (normSqMat (L := L) (S * Sᴴ)).PosSemidef := by
  apply posSemidef_of_map_ofReal
  have hG := Matrix.posSemidef_self_mul_conjTranspose S
  have hGt := hG.transpose
  have e : (normSqMat (L := L) (S * Sᴴ)).map (fun r : ℝ => (r : ℂ)) = (S * Sᴴ) ⊙ (S * Sᴴ)ᵀ := by
    ext u v
    simp only [Matrix.map_apply, normSqMat, Matrix.hadamard_apply, Matrix.transpose_apply]
    have hh := congrFun (congrFun hG.isHermitian v) u
    simp only [Matrix.conjTranspose_apply] at hh
    rw [← hh, Complex.star_def, Complex.mul_conj]
  rw [e]
  exact hG.hadamard hGt

/-- **Real approximants** (Lemma 34.2): an approximable binary with a real
limit `B` has class actual, nonnegative, positive semidefinite approximants
tending to `(B Bᵀ)^{∘2}`. -/
theorem exists_real_approximants {B : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hB : binOf (B.map (fun r : ℝ => (r : ℂ))) ∈ ApproxEven P L 2) (hne : B ≠ 0) :
    ∃ Y : ℕ → Matrix (Fin L.order) (Fin L.order) ℝ, (∀ j, ClassActual P L (Y j)) ∧
      (∀ j u v, 0 ≤ Y j u v) ∧ (∀ j, (Y j).PosSemidef) ∧
      ∀ u v, Tendsto (fun j => Y j u v) atTop (𝓝 (((B * Bᵀ) u v) ^ 2)) := by
  rw [approxEven_eq_closure] at hB
  obtain ⟨S, hS, lim⟩ := mem_closure_iff_seq_limit.mp hB
  choose c A hA hSA using hS
  -- the matrices of the approximants
  set Sm : ℕ → Matrix (Fin L.order) (Fin L.order) ℂ := fun j u v => c j * A j ![u, v]
  have limS : ∀ u v, Tendsto (fun j => Sm j u v) atTop (𝓝 (B u v : ℂ)) := by
    intro u v
    have := tendsto_pi_nhds.mp lim ![u, v]
    simp only [hSA, binOf] at this
    simpa [Sm] using this
  -- eventually the scalar is nonzero
  obtain ⟨u0, v0, huv⟩ : ∃ u v, B u v ≠ 0 := by
    by_contra h; push Not at h; exact hne (Matrix.ext h)
  have ev : ∀ᶠ j in atTop, c j ≠ 0 := by
    have := (limS u0 v0).eventually (isOpen_ne.mem_nhds (show ((B u0 v0 : ℝ) : ℂ) ≠ 0 by
      exact_mod_cast huv))
    filter_upwards [this] with j hj
    intro h0; apply hj; simp [Sm, h0]
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  -- the Gram squares
  set G : ℕ → Matrix (Fin L.order) (Fin L.order) ℂ := fun j => Sm j * (Sm j)ᴴ
  refine ⟨fun j => normSqMat (L := L) (G (j + N)), fun j => ?_, fun j u v => Complex.normSq_nonneg _,
    fun j => normSqMat_posSemidef _, fun u v => ?_⟩
  · set k := j + N
    set Am : Matrix (Fin L.order) (Fin L.order) ℂ := fun u v => A k ![u, v]
    have hAm : binOf Am ∈ ActualClass P L 2 := by
      convert hA k using 1; funext x; simp only [binOf, Am]; rw [← fin2_eta x]
    have hGA : binOf ((Am * Amᴴ) ⊙ (Am * Amᴴ).map conj) ∈ ActualClass P L 2 := by
      have h1 : binOf (Am * Amᴴ) ∈ ActualClass P L 2 := by
        have hct : binOf Amᴴ ∈ ActualClass P L 2 := by
          have := ActualClass.conj_bin (ActualClass.transpose hAm)
          convert this using 2
          ext u v
          simp [Matrix.conjTranspose_apply]
        exact ActualClass.bin_mul hct hAm
      exact ActualClass.hadamard h1 (ActualClass.conj_bin h1)
    have hck : c k ≠ 0 := hN k (by omega)
    have hc4 : ((Complex.normSq (c k)) ^ 2 : ℂ) ≠ 0 := by
      have : Complex.normSq (c k) ≠ 0 := (Complex.normSq_pos.mpr hck).ne'
      exact_mod_cast pow_ne_zero 2 this
    refine classActual_of_actualClass hGA hc4 fun u v => ?_
    simp only [normSqMat, G, Matrix.hadamard_apply, Matrix.map_apply]
    have e : Sm k * (Sm k)ᴴ = ((Complex.normSq (c k) : ℂ)) • (Am * Amᴴ) := by
      ext u' v'
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      simp only [Sm, Am, star_mul', Complex.star_def]
      rw [← Complex.mul_conj]; ring
    rw [e, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.mul_conj]
    push_cast; ring
  · have limG : Tendsto (fun j => G (j + N) u v) atTop (𝓝 ((B * Bᵀ) u v : ℂ)) := by
      have : ((B * Bᵀ) u v : ℂ) = ∑ w, (B u w : ℂ) * star (B v w : ℂ) := by
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      rw [this]
      have eG : ∀ j, G (j + N) u v = ∑ w, Sm (j + N) u w * star (Sm (j + N) v w) := fun j => by
        simp only [G, Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp_rw [eG]
      refine tendsto_finsetSum _ fun w _ => ?_
      exact ((limS u w).comp (tendsto_add_atTop_nat N)).mul
        ((continuous_star.tendsto _).comp ((limS v w).comp (tendsto_add_atTop_nat N)))
    have h2 := (Complex.continuous_normSq.tendsto _).comp limG
    have e2 : Complex.normSq ((B * Bᵀ) u v : ℂ) = ((B * Bᵀ) u v) ^ 2 := by
      rw [Complex.normSq_ofReal, sq]
    rw [e2] at h2
    exact h2

end SymPlGH.Hardness.Ordinary
