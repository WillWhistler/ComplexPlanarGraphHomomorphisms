module

public import SymPlGH.Problem.Source.SourceDomainWordExpansionBatch
public import SymPlGH.Problem.Source.SourceDomainBinaryProductBatch
public import SymPlGH.Problem.Source.SourceTypedTransposeGramBatch
public import SymPlGH.Problem.ConjugateEdgeInterpolation

@[expose] public section

attribute [local simp] Function.swap

/-!
# Paid products and conjugate squares of typed edge tables

Parallel occurrences multiply two edge values. Product interpolation
pays for conjugating a table in its exact field, so the absolute square
and the symmetric directed return retain a costed planar source.
-/

noncomputable section

namespace SymPlGH.TypedIncidence

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open scoped Classical Matrix

variable {K : Type} [Field K] [Algebra ℚ K]
variable {q b u dt dimension : ℕ}

/-- Realize a parallel pair of two placed labels, keeping both labels available. -/
def appendParallelProductStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (allowed : Fin dt → Fin dt → Prop) (f g : Fin b)
    (placed : ∀ x y, allowed x y → B f x y ∧ B g x y) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph (appendOne B allowed) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun h : {g : MixedCode // EncodedGraph (appendOne B allowed) T g} =>
        totalEvaluation (appendOne M (fun i j => M f i j * M g i j))
          (extendedUnaries U D) (fun _ => 1) h.val)
      (fun h : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) h.val) := by
  let word : Fin (b + 1) → List (Fin b) := appendOne (fun i => [i]) [f, g]
  have good (i : Fin (b + 1)) (x y : Fin dt) (h : appendOne B allowed i x y) :
      ∀ j ∈ word i, B j x y := by
    revert h
    refine Fin.lastCases ?_ ?_ i
    · intro h j mem
      have hxy : allowed x y := by simpa only [appendOne_aux] using h
      simp only [word, appendOne_aux, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact (placed x y hxy).1
      · exact (placed x y hxy).2
    · intro i
      rw [show i.castSucc = i.castAdd 1 from Fin.ext rfl]
      intro h j mem
      simp only [word, appendOne_old, List.mem_singleton] at mem
      simpa only [appendOne_old, mem] using h
  have tables : wordMatrices word M = appendOne M (fun i j => M f i j * M g i j) := by
    funext i x y
    let table : Matrix (Fin q) (Fin q) K := fun i j => M f i j * M g i j
    change wordMatrices word M i x y = appendOne M table i x y
    refine Fin.lastCases ?_ ?_ i
    · rw [appendOne_aux]
      simp [wordMatrices, word, appendOne_aux, table]
    · intro i
      rw [show i.castSucc = i.castAdd 1 from Fin.ext rfl, appendOne_old]
      simp [wordMatrices, word, appendOne_old]
  have expanded := domainBinaryWordExpansionStructuredFiniteQuery basis word M U (fun _ => 1)
    D (appendOne B allowed) B T good
  rw [tables] at expanded
  exact expanded

def skipIntermediateBinaryStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (middle final : Matrix (Fin q) (Fin q) K) (A₀ A₁ : Fin dt → Fin dt → Prop) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph (appendOne B A₁) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne (appendOne B A₀) A₁) T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun h : {g : MixedCode // EncodedGraph (appendOne B A₁) T g} =>
        totalEvaluation (appendOne M final) (extendedUnaries U D) (fun _ => 1) h.val)
      (fun h : {g : MixedCode // EncodedGraph (appendOne (appendOne B A₀) A₁) T g} =>
        totalEvaluation (appendOne (appendOne M middle) final)
          (extendedUnaries U D) (fun _ => 1) h.val) := by
  let keep : Fin (b + 1) → Fin (b + 1 + 1) :=
    appendOne (fun i => (i.castAdd 1).castAdd 1) (Fin.last (b + 1))
  have hkeep (i : Fin (b + 1)) (x y : Fin dt) :
      appendOne B A₁ i x y → appendOne (appendOne B A₀) A₁ (keep i) x y := by
    refine Fin.lastCases ?_ ?_ i
    · simp only [keep, appendOne_aux, imp_self]
    · intro i
      rw [show i.castSucc = i.castAdd 1 from Fin.ext rfl]
      simp only [keep, appendOne_old, imp_self]
  have tables : appendOne (appendOne M middle) final ∘ keep = appendOne M final := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Function.comp_apply, keep, appendOne_aux]
    · intro i
      rw [show i.castSucc = i.castAdd 1 from Fin.ext rfl]
      simp only [Function.comp_apply, keep, appendOne_old]
  have choose := domainBinaryRelabelStructuredFiniteQuery basis keep (appendOne (appendOne M middle) final)
    U (fun _ => 1) D (appendOne B A₁) (appendOne (appendOne B A₀) A₁) T hkeep
  rw [tables] at choose
  exact choose

/-- Conjugate square of the entry in each ordered pair. -/
def entryNormSquare (conj : K →+* K) (A : Matrix (Fin q) (Fin q) K) :
    Matrix (Fin q) (Fin q) K :=
  fun i j => A i j * conj (A i j)

/-- Pay a conjugate square on the chosen subset of allowed placements. -/
def entryNormSquareAppendStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (allowed : Fin dt → Fin dt → Prop) (f : Fin b) (conj : K →+* K)
    (placed : ∀ x y, allowed x y → B f x y) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph (appendOne B allowed) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun h : {g : MixedCode // EncodedGraph (appendOne B allowed) T g} =>
        totalEvaluation (appendOne M (entryNormSquare conj (M f)))
          (extendedUnaries U D) (fun _ => 1) h.val)
      (fun h : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) h.val) := by
  let adj : Matrix (Fin q) (Fin q) K := fun i j => conj (M f i j)
  let M' := appendOne M adj
  let B' := appendOne B allowed
  let f' := f.castAdd 1
  let c' := Fin.last b
  have payAdj := domainBinaryAppendProductStructuredFiniteQuery basis M U (fun _ => 1)
    D B T allowed adj f placed (by intro i j h; simp [adj, h])
    (SymPlGH.ConjugateInterpolation.hasProductMaps_ringHom _ conj)
  have payBoth := appendParallelProductStructuredFiniteQuery basis M' U D B' T allowed f' c'
    (fun x y h => ⟨by simpa only [B', f', appendOne_old] using placed x y h,
      by simpa only [B', c', appendOne_aux] using h⟩)
  have hmain : M' f' = M f := appendOne_old _ _ _
  have hadj : M' c' = adj := appendOne_aux _ _
  rw [hmain, hadj] at payBoth
  let remove := skipIntermediateBinaryStructuredFiniteQuery basis M U D B T adj
    (entryNormSquare conj (M f)) allowed allowed
  exact payAdj.comp (payBoth.comp remove)

/-- Entrywise product with the actual transposed table. -/
def directedSymmetrizedTable (A : Matrix (Fin q) (Fin q) K) :
    Matrix (Fin q) (Fin q) K :=
  fun i j => A i j * A j i

/-- Same-tag directional product followed by its conjugate square. -/
def directedSymmetrizedSquareAppendStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (f : Fin b) (tag : Fin dt) (placed : B f tag tag) (conj : K →+* K) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (EncodedGraph (appendOne B (fun x y => x = tag ∧ y = tag)) T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun h : {g : MixedCode // EncodedGraph (appendOne B (fun x y => x = tag ∧ y = tag)) T g} =>
        totalEvaluation (appendOne M (entryNormSquare conj (directedSymmetrizedTable (M f))))
          (extendedUnaries U D) (fun _ => 1) h.val)
      (fun h : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) h.val) := by
  let allowed (x y : Fin dt) := x = tag ∧ y = tag
  let A₀ (x y : Fin dt) := B f y x
  let R := (M f)ᵀ
  let Prod := directedSymmetrizedTable (M f)
  let Sq := entryNormSquare conj Prod
  let M' := appendOne M R
  let B' := appendOne B A₀
  let f' := f.castAdd 1
  let r' := Fin.last b
  let payTranspose := SymPlGH.TypedPendant.transposeAppendStructuredFiniteQuery basis M U D B T f tag
  have payBoth := appendParallelProductStructuredFiniteQuery basis M' U D B' T allowed f' r'
    (by
      intro x y h
      obtain ⟨hx, hy⟩ := h
      subst x
      subst y
      exact ⟨by simpa only [B', f', appendOne_old] using placed,
        by simpa only [B', r', appendOne_aux, A₀] using placed⟩)
  have hmain : M' f' = M f := appendOne_old _ _ _
  have hrev : M' r' = R := appendOne_aux _ _
  rw [hmain, hrev] at payBoth
  let keepProduct := skipIntermediateBinaryStructuredFiniteQuery basis M U D B T R Prod A₀ allowed
  let M₂ := appendOne M Prod
  let B₂ := appendOne B allowed
  let p₂ := Fin.last b
  have paySquare := entryNormSquareAppendStructuredFiniteQuery basis M₂ U D B₂ T allowed p₂ conj
    (fun x y h => by simpa only [B₂, p₂, appendOne_aux] using h)
  have read : M₂ p₂ = Prod := appendOne_aux _ _
  rw [read] at paySquare
  let keepSquare := skipIntermediateBinaryStructuredFiniteQuery basis M U D B T Prod Sq allowed allowed
  exact payTranspose.comp (payBoth.comp (keepProduct.comp (paySquare.comp keepSquare)))

end SymPlGH.TypedIncidence
