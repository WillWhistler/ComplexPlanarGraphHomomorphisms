module

public import SymPlGH.Problem.Paid.PaidNormalizedQuotientRank
public import SymPlGH.Problem.Paid.PaidNormalizedOriginalGram
public import SymPlGH.Problem.Original.OriginalProportionalUniformity

/-!
# Quotient rank of a placed rectangular block

A placed block pays its normalized Hermitian Gram and squared
modulus on the row domain. Public nonhardness and uniform class
sizes then force full rank of the actual proportional-row quotient.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement (publicInputBits)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open scoped Classical Matrix

/-- The quotient rank and normalized component charts of a placed
block with supplied common fibre size. The Gram and its modulus are constructed as paid labels;
no support partition or Gram presentation is an input. -/
theorem paidBlock_normalizedGramStructure
    {q b u dt hostColours : ℕ}
    (host : SymPlGH.GHStatement.Presentation hostColours)
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (rowTag colTag : Fin dt) (placed : B old rowTag colTag)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value host))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host) :
    let A : Matrix (D rowTag) (D colTag) ℂ := fun i j =>
      F.complexEmbedding (M old i.val j.val)
    (∀ i, ∃ j, A i j ≠ 0) →
    ∀ width, 0 < width →
      (∀ c : ProportionalRowClass A, Fintype.card {x // proportionalRowClassOf A x = c} = width) →
      A.rank = Fintype.card (ProportionalRowClass A) ∧
        Nonempty (NormalizedGramComponentChart A) := by
  intro A live width positive fibres
  obtain ⟨G, φ, H, _, gramRead, ⟨paid⟩⟩ :=
    exists_paidNormalizedHermitianRowGram F M U D B T old rowTag colTag placed available
  let wide : Matrix (Fin q) (D colTag) ℂ := fun i j =>
    F.complexEmbedding (M old i j.val)
  let same : Fin dt → Fin dt → Prop := fun x y => x = rowTag ∧ y = rowTag
  let M' : Fin (b + 1) → Matrix (Fin q) (Fin q) G.K :=
    appendOne (fun l i j => φ (M l i j)) H
  let U' : Fin u → Fin q → G.K := fun l i => φ (U l i)
  let B' := appendOne B same
  let g := Fin.last b
  let V := gramModulusSquare H
  have gRead : M' g = H := appendOne_aux _ _
  have allowed (x y : Fin dt) : same x y → B' g x y := by
    rw [show B' g = same from appendOne_aux _ _]
    exact id
  have hermitian (i j : Fin q) : G.complexEmbedding (H j i) =
      star (G.complexEmbedding (H i j)) := by
    rw [gramRead, gramRead]
    exact ((unitNormalizedRowGram_hermitian wide).apply j i).symm
  have hasProducts := gramModulusSquare_hasProductMaps H G.complexEmbedding hermitian
  have modulusQuery := domainBinaryAppendProductStructuredFiniteQuery G.planarHomBasis
    M' U' (fun _ => 1) D B' T same V g allowed (by
      rw [gRead]
      intro i j h
      simp [V, gramModulusSquare, h]) (by rw [gRead]; exact hasProducts)
  let M'' := appendOne M' V
  let B'' := appendOne B' same
  let gram := Fin.castAdd 1 g
  let modulus := Fin.last (b + 1)
  have gramPlaced : B'' gram rowTag rowTag := by
    rw [show B'' gram = B' g from appendOne_old _ _ _, show B' g = same from appendOne_aux _ _]
    exact ⟨rfl, rfl⟩
  have modulusPlaced : B'' modulus rowTag rowTag := by
    rw [show B'' modulus = same from appendOne_aux _ _]
    exact ⟨rfl, rfl⟩
  have gramTable : M'' gram = H := (appendOne_old M' V g).trans gRead
  have modulusTable : M'' modulus = V := appendOne_aux _ _
  have gramRestricted (i j : D rowTag) :
      G.complexEmbedding (M'' gram i.val j.val) = unitNormalizedRowGram A i j := by
    rw [gramTable, gramRead]
    rfl
  have squares (i j : Fin q) :
      G.complexEmbedding (M'' modulus i j) =
        ((‖G.complexEmbedding (M'' gram i j)‖ ^ 2 : ℝ) : ℂ) := by
    rw [modulusTable, gramTable]
    change G.complexEmbedding (H i j * H j i) = _
    rw [map_mul, hermitian i j]
    simpa only [Complex.star_def, Complex.ofReal_pow] using
      Complex.mul_conj' (G.complexEmbedding (H i j))
  exact structure_of_paidNormalizedGram host G M'' U' D B'' T
    gram modulus rowTag gramPlaced modulusPlaced A live gramRestricted squares width positive fibres
    (paid.comp modulusQuery) notHard

/-- On a zero-free block literal public nonhardness supplies the
uniform fibre size, full row quotient rank, divisibility, and the
normalized component charts. -/
theorem paidZeroFreeBlock_rowGramStructure
    {q b u dt hostColours : ℕ}
    (host : SymPlGH.GHStatement.Presentation hostColours)
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (rowTag colTag : Fin dt) (placed : B old rowTag colTag)
    [Nonempty (D rowTag)] [Nonempty (D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M old i.val j.val ≠ 0)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value host))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host) :
    let A : Matrix (D rowTag) (D colTag) ℂ := fun i j =>
      F.complexEmbedding (M old i.val j.val)
    A.rank = Fintype.card (ProportionalRowClass A) ∧
      A.rank ∣ Fintype.card (D rowTag) ∧ Nonempty (NormalizedGramComponentChart A) := by
  let A : Matrix (D rowTag) (D colTag) ℂ := fun i j => F.complexEmbedding (M old i.val j.val)
  obtain ⟨uniform, _⟩ := paidZeroFreeBlock_uniformProportionalClassSizes host
    F M U D B T old rowTag colTag placed zeroFree available notHard
  let i : D rowTag := Classical.choice inferInstance
  let width := Fintype.card {k : D rowTag // FlatRowsProportional A i k}
  have positive : 0 < width := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨i, ⟨1, one_ne_zero, fun a => (one_mul _).symm⟩⟩⟩
  have fibres (c : ProportionalRowClass A) :
      Fintype.card {x // proportionalRowClassOf A x = c} = width :=
    (proportionalRowClass_fibre_card A c).trans (uniform _ _)
  have live (i : D rowTag) : ∃ j, A i j ≠ 0 := by
    let j : D colTag := Classical.choice inferInstance
    exact ⟨j, (map_ne_zero F.complexEmbedding).mpr (zeroFree i j)⟩
  obtain ⟨rank,chart⟩ := paidBlock_normalizedGramStructure host F M U D B T old rowTag colTag
    placed available notHard live width positive fibres
  exact ⟨rank, rank.symm ▸ proportionalRowClass_card_dvd A width fibres, chart⟩

/-- On a zero-free block literal public nonhardness supplies the
uniform fibre size as well as full row quotient rank and divisibility. -/
theorem paidZeroFreeBlock_rowQuotientRank
    {q b u dt hostColours : ℕ}
    (host : SymPlGH.GHStatement.Presentation hostColours)
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (rowTag colTag : Fin dt) (placed : B old rowTag colTag)
    [Nonempty (D rowTag)] [Nonempty (D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M old i.val j.val ≠ 0)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value host))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host) :
    let A : Matrix (D rowTag) (D colTag) ℂ := fun i j =>
      F.complexEmbedding (M old i.val j.val)
    A.rank = Fintype.card (ProportionalRowClass A) ∧
      A.rank ∣ Fintype.card (D rowTag) := by
  obtain ⟨rank,divides,_⟩ := paidZeroFreeBlock_rowGramStructure host F M U D B T
    old rowTag colTag placed zeroFree available notHard
  exact ⟨rank,divides⟩

/-- A zero-free placed block over the literal public oracle has rank
equal to both proportional-class counts and dividing both shore sizes. -/
theorem paidZeroFreeBlock_fullQuotientRank
    {q b u dt hostColours : ℕ}
    (host : SymPlGH.GHStatement.Presentation hostColours)
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (rowTag colTag : Fin dt) (placed : B old rowTag colTag)
    [Nonempty (D rowTag)] [Nonempty (D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M old i.val j.val ≠ 0)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value host))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host) :
    let A : Matrix (D rowTag) (D colTag) ℂ := fun i j =>
      F.complexEmbedding (M old i.val j.val)
    A.rank = Fintype.card (ProportionalRowClass A) ∧
      A.rank = Fintype.card (ProportionalRowClass Aᵀ) ∧
      A.rank ∣ Fintype.card (D rowTag) ∧ A.rank ∣ Fintype.card (D colTag) := by
  obtain ⟨rowRank, rowDiv⟩ := paidZeroFreeBlock_rowQuotientRank host
    F M U D B T old rowTag colTag placed zeroFree available notHard
  let A : Matrix (D rowTag) (D colTag) ℂ := fun i j => F.complexEmbedding (M old i.val j.val)
  let M' := appendOne M (M old)ᵀ
  let B' := appendOne B (fun x y => B old y x)
  let rev := Fin.last b
  have revTable : M' rev = (M old)ᵀ := appendOne_aux _ _
  have revPlaced : B' rev colTag rowTag := by
    simpa only [B', rev, appendOne_aux] using placed
  have revZeroFree (j : D colTag) (i : D rowTag) : M' rev j.val i.val ≠ 0 := by
    rw [revTable, Matrix.transpose_apply]
    exact zeroFree i j
  let paidRev := available.comp (SymPlGH.TypedPendant.transposeAppendStructuredFiniteQuery
    F.planarHomBasis M U D B T old colTag)
  obtain ⟨revRank, revDiv⟩ := paidZeroFreeBlock_rowQuotientRank host
    F M' U D B' T rev colTag rowTag revPlaced revZeroFree paidRev notHard
  let W : Matrix (D colTag) (D rowTag) ℂ := fun j i =>
    F.complexEmbedding (M' rev j.val i.val)
  have revRead : W = Aᵀ := by
    funext j i
    change F.complexEmbedding (M' rev j.val i.val) = F.complexEmbedding (M old i.val j.val)
    rw [revTable, Matrix.transpose_apply]
  change W.rank = Fintype.card (ProportionalRowClass W) at revRank
  change W.rank ∣ _ at revDiv
  rw [revRead, Matrix.rank_transpose] at revRank revDiv
  exact ⟨rowRank, revRank, rowDiv, revDiv⟩

end SymPlGH.TwoSorted
