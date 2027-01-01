module

public import SymPlGH.Even.Support.OldWords

/-!
# The compressed actual maps of the replay table are the native maps

Lemma 14.20 and, Section 14 (: a map
between supported carriers is the ambient map compressed by their projections; an old word is the ordered tensor
word of its letters). An old word `V` of the replay table of an even datum is read on its physical word with the
coordinate isometry `wordEmbed` of the table: the native object `OldTable.flatObj E V`, whose coordinates are the
assignments of `V`. It is unitarily equivalent to the word of the native letters (`OldTable.flatObj_dominated`,
`OldTable.dominated_flatObj`), so the old words keep their finite support (`exists_flatDomination`).

The compression `compress` of an actual placed map between the physical words of two old words is a native map
between their objects (`OldTable.compressMat_mem`), and every native map is a complex combination of such
compressions (`OldTable.mem_span_compressMat`).

* `NativeObject.compress_mem`: `Z.chartᴴ T Y.chart` is native for `T` in the native span.
* `nativeSpan_cast`: the native span along equal lengths of the cuts.
* `OldTable.wordAssignEquiv`, `OldTable.wordObj_letterObj_chart`: the word of the letters in the coordinates of
  the table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.CopyPartition Matrix NativeObject
  MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope
open scoped Matrix Kronecker BigOperators

section Generic

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace NativeObject

/-- **The compression of a native map is native**: `Z.chartᴴ T Y.chart` for `T` in the native span between the cuts. -/
theorem compress_mem {Y Z : NativeObject R} {T : Matrix (Fin Z.n → Fin l ⊕ Fin r) (Fin Y.n → Fin l ⊕ Fin r) ℂ}
    (hT : T ∈ nativeSpan R Y.word Z.word Y.cur Z.cur) : Z.chartᴴ * T * Y.chart ∈ Y.Hom Z := by
  refine mem_hom_iff.2 ?_
  have e : Z.chart * (Z.chartᴴ * T * Y.chart) * Y.chartᴴ = Z.chart * Z.chartᴴ * (T * (Y.chart * Y.chartᴴ)) := by
    simp only [Matrix.mul_assoc]
  rw [e]
  exact nativeSpan_series (nativeSpan_series Y.proj hT) Z.proj

/-- **A native map is the compression of its read.** -/
theorem eq_compress {Y Z : NativeObject R} (f : Matrix Z.X Y.X ℂ) :
    f = Z.chartᴴ * (Z.chart * f * Y.chartᴴ) * Y.chart := by
  have e : Z.chartᴴ * (Z.chart * f * Y.chartᴴ) * Y.chart = (Z.chartᴴ * Z.chart) * f * (Y.chartᴴ * Y.chart) := by
    simp only [Matrix.mul_assoc]
  rw [e, Z.iso, Y.iso, Matrix.one_mul, Matrix.mul_one]

end NativeObject

/-- **The native span along equal lengths of the cuts.** -/
theorem nativeSpan_cast {a b a' b' : ℕ} (ea : a' = a) (eb : b' = b) {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {S : Matrix (Fin b → Fin l ⊕ Fin r) (Fin a → Fin l ⊕ Fin r) ℂ} (hS : S ∈ nativeSpan R u v p q) :
    S.submatrix (fun y : Fin b' → Fin l ⊕ Fin r => y ∘ Fin.cast eb.symm)
        (fun x : Fin a' → Fin l ⊕ Fin r => x ∘ Fin.cast ea.symm) ∈
      nativeSpan R (u ∘ Fin.cast ea) (v ∘ Fin.cast eb) (p ∘ Fin.cast ea) (q ∘ Fin.cast eb) := by
  subst ea eb
  exact hS

end Generic

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace OldTable

variable (E : EvenTableLetters D DL DR C)

/-- The coordinates of the word of the native letters are the assignments of the word. -/
def wordAssignEquiv : ∀ V : Word, (wordObj (letterObj E) V).X ≃ WordAssign E.dim V
  | [] => Equiv.refl Unit
  | x :: V => (Equiv.refl (Fin (E.dim x.1))).prodCongr (wordAssignEquiv V)

/-- **The word of the native letters reads the coordinate isometry of the word** (Theorem 14.1). -/
theorem wordObj_letterObj_chart : ∀ (V : Word) (y : Fin (wordObj (letterObj E) V).n → Fin q ⊕ Fin q)
    (t : (wordObj (letterObj E) V).X),
    (wordObj (letterObj E) V).chart y t =
      E.K.complexEmbedding (wordEmbed E.fine E.embed V (WordAssign.toList V (wordAssignEquiv E V t)) (List.ofFn y))
  | [], y, t => by
    have hy : List.ofFn y = [] := by simp
    change (1 : ℂ) = _
    rw [hy]
    simp [wordEmbed, WordAssign.toList]
  | x :: V, y, t => by
    obtain ⟨a, t'⟩ := t
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (Fin.appendEquiv (letterObj E x).n (wordObj (letterObj E) V).n).surjective y
    change orderedProductChart (letterObj E x).chart (wordObj (letterObj E) V).chart (Fin.append y₁ y₂) (a, t') =
      E.K.complexEmbedding (wordEmbed E.fine E.embed (x :: V) (a.val :: WordAssign.toList V (wordAssignEquiv E V t'))
        (List.ofFn (Fin.append y₁ y₂)))
    rw [EvenTableLetters.orderedProductChart_append_entry, letterObj_chart, wordObj_letterObj_chart V y₂ t',
      List.ofFn_fin_append]
    have len : (orFine E.fine x).length = (List.ofFn y₁).length := by
      rw [← ofFn_letterObj_word, List.length_ofFn, List.length_ofFn]
    simp only [wordEmbed, len, List.take_left', List.drop_left', map_mul]

/-- The physical word of the word of the native letters. -/
theorem ofFn_wordObj_word : ∀ V : Word, List.ofFn (wordObj (letterObj E) V).word = wordFine E.fine V
  | [] => rfl
  | x :: V => by
    change List.ofFn (Fin.append (letterObj E x).word (wordObj (letterObj E) V).word) = _
    rw [List.ofFn_fin_append, ofFn_letterObj_word, ofFn_wordObj_word V]
    simp [wordFine]

/-- The current word of the word of the native letters. -/
theorem ofFn_wordObj_cur : ∀ V : Word,
    List.ofFn (wordObj (letterObj E) V).cur = wordCurrent D.residuePalette E.current V
  | [] => by simp [wordCurrent]
  | x :: V => by
    change List.ofFn (Fin.append (letterObj E x).cur (wordObj (letterObj E) V).cur) = _
    rw [List.ofFn_fin_append, ofFn_letterObj_cur, ofFn_wordObj_cur V]
    simp [wordCurrent]

/-- The word object of an old word has the length of its fine word. -/
theorem wordObj_length (V : Word) : (wordObj (letterObj E) V).n = (wordFine E.fine V).length := by
  rw [← ofFn_wordObj_word, List.length_ofFn]

/-- The colourings of the physical word of an old word and of the cut of the word of the native letters. -/
def cutEquiv (V : Word) :
    (Fin (wordFine E.fine V).length → Fin q ⊕ Fin q) ≃ (Fin (wordObj (letterObj E) V).n → Fin q ⊕ Fin q) :=
  Equiv.arrowCongr (finCongr (wordObj_length E V).symm) (Equiv.refl _)

/-- The cut equivalence recasts the indices. -/
theorem cutEquiv_apply (V : Word) (y : Fin (wordFine E.fine V).length → Fin q ⊕ Fin q) :
    cutEquiv E V y = y ∘ Fin.cast (wordObj_length E V) := rfl

/-- The chart of an old word: its coordinate isometry in the table, on the assignments. -/
def flatChart (V : Word) : Matrix (Fin (wordFine E.fine V).length → Fin q ⊕ Fin q) (WordAssign E.dim V) ℂ :=
  Matrix.of fun y t => E.K.complexEmbedding (wordEmbed E.fine E.embed V (WordAssign.toList V t) (List.ofFn y))

/-- The flat chart is the reindexed chart of the word object. -/
theorem flatChart_eq (V : Word) :
    flatChart E V = (wordObj (letterObj E) V).chart.submatrix (cutEquiv E V) (wordAssignEquiv E V).symm := by
  ext y t
  rw [Matrix.submatrix_apply, wordObj_letterObj_chart, Equiv.apply_symm_apply, cutEquiv_apply]
  change E.K.complexEmbedding (wordEmbed E.fine E.embed V (WordAssign.toList V t) (List.ofFn y)) = _
  rw [ofFn_comp_cast]

/-- The flat chart is an isometry. -/
theorem flatChart_iso (V : Word) : (flatChart E V)ᴴ * flatChart E V = 1 := by
  rw [flatChart_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, (wordObj (letterObj E) V).iso,
    Matrix.submatrix_one_equiv]

/-- The physical word of an old word as the cut of the word of the native letters, read back. -/
theorem wordObj_word_cast (V : Word) :
    (wordObj (letterObj E) V).word ∘ Fin.cast (wordObj_length E V).symm = (wordFine E.fine V).get := by
  have h := ofFn_wordObj_word E V
  apply List.ofFn_injective
  rw [ofFn_comp_cast, h, List.ofFn_get]

/-- The currents of the word object are the currents of the old word. -/
theorem wordObj_cur_cast (V : Word) :
    (wordObj (letterObj E) V).cur ∘ Fin.cast (wordObj_length E V).symm =
      currentAt D.residuePalette (wordCurrent D.residuePalette E.current V) := by
  have h := ofFn_wordObj_cur E V
  have hl : (wordCurrent D.residuePalette E.current V).length = (wordFine E.fine V).length := by
    rw [← h, List.length_ofFn, wordObj_length]
  apply List.ofFn_injective
  rw [ofFn_comp_cast, h, ofFn_currentAt_eq _ hl]

/-- The range projection of the flat chart lies in the native span. -/
theorem flatChart_proj (V : Word) : flatChart E V * (flatChart E V)ᴴ ∈
    nativeSpan D.residuePalette (wordFine E.fine V).get (wordFine E.fine V).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V)) := by
  have h := nativeSpan_cast (wordObj_length E V).symm (wordObj_length E V).symm (wordObj (letterObj E) V).proj
  rw [wordObj_word_cast, wordObj_cur_cast] at h
  have e : flatChart E V * (flatChart E V)ᴴ =
      ((wordObj (letterObj E) V).chart * (wordObj (letterObj E) V).chartᴴ).submatrix
        (fun y => y ∘ Fin.cast (wordObj_length E V).symm.symm) (fun x => x ∘ Fin.cast (wordObj_length E V).symm.symm) := by
    rw [flatChart_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    rfl
  rw [e]
  exact h

/-- **The native object of an old word** (Theorem 14.1): its physical word and current word with the coordinate
isometry of the table on the assignments. -/
def flatObj (V : Word) : NativeObject D.residuePalette where
  n := (wordFine E.fine V).length
  word := (wordFine E.fine V).get
  cur := currentAt D.residuePalette (wordCurrent D.residuePalette E.current V)
  X := WordAssign E.dim V
  chart := flatChart E V
  iso := flatChart_iso E V
  proj := flatChart_proj E V

/-- The comparison of the word of the native letters with the object of the old word. -/
def flatComparison (V : Word) : Matrix (WordAssign E.dim V) (wordObj (letterObj E) V).X ℂ :=
  (1 : Matrix (wordObj (letterObj E) V).X (wordObj (letterObj E) V).X ℂ).submatrix (wordAssignEquiv E V).symm id

/-- The flat comparison is a native map. -/
theorem flatComparison_mem (V : Word) : flatComparison E V ∈ (wordObj (letterObj E) V).Hom (flatObj E V) := by
  refine mem_hom_iff.2 ?_
  have e1 : flatChart E V * flatComparison E V = (wordObj (letterObj E) V).chart.submatrix (cutEquiv E V) id := by
    rw [flatChart_eq, flatComparison, Matrix.submatrix_mul_equiv _ _ _ (wordAssignEquiv E V).symm, Matrix.mul_one]
  have e : flatChart E V * flatComparison E V * Matrix.conjTranspose (wordObj (letterObj E) V).chart =
      ((wordObj (letterObj E) V).chart * Matrix.conjTranspose (wordObj (letterObj E) V).chart).submatrix
        (cutEquiv E V) id := by
    rw [e1, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]
  have h := nativeSpan_cast rfl (wordObj_length E V).symm (wordObj (letterObj E) V).proj
  rw [wordObj_word_cast, wordObj_cur_cast] at h
  change flatChart E V * flatComparison E V * Matrix.conjTranspose (wordObj (letterObj E) V).chart ∈ _
  rw [e]
  exact h

/-- The flat comparison is unitary. -/
theorem flatComparison_unitary (V : Word) :
    Matrix.conjTranspose (flatComparison E V) * flatComparison E V = 1 ∧
      flatComparison E V * Matrix.conjTranspose (flatComparison E V) = 1 := by
  unfold flatComparison
  constructor
  · rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, Matrix.submatrix_mul_equiv, Matrix.mul_one,
      Matrix.submatrix_id_id]
  · rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.mul_one, Matrix.submatrix_one_equiv]

/-- The object of the old word is dominated by the word of the native letters. -/
theorem flatObj_dominated (Mi : MirrorData D.residuePalette) (V : Word) :
    Dominated (flatObj E V) (fun _ : Unit => wordObj (letterObj E) V) := by
  refine Dominated.of_isometry () (flatComparison E V)ᴴ (adjoint_mem Mi (flatComparison_mem E V)) ?_
  have h : Matrix.conjTranspose (Matrix.conjTranspose (flatComparison E V)) * Matrix.conjTranspose (flatComparison E V) =
      (1 : Matrix (WordAssign E.dim V) (WordAssign E.dim V) ℂ) := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact (flatComparison_unitary E V).2
  exact h

/-- **The compressed matrix of a placed map between the physical words of two old words** (Theorem 14.1). -/
def compressMat (U V : Word)
    (G : MarkedRectangularOperator D.residuePalette (wordFine E.fine U).get (wordFine E.fine V).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current U))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V))) :
    Matrix (WordAssign E.dim V) (WordAssign E.dim U) ℂ :=
  Matrix.of fun o i => E.K.complexEmbedding
    (compress E.ι E.fine E.embed U V G.table (WordAssign.toList V o) (WordAssign.toList U i))

/-- The compressed map is the table conjugated by the flat charts. -/
theorem compressMat_eq (U V : Word)
    (G : MarkedRectangularOperator D.residuePalette (wordFine E.fine U).get (wordFine E.fine V).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current U))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V))) :
    compressMat E U V G =
      Matrix.conjTranspose (flatChart E V) * G.table.map D.presentation.field.complexEmbedding * flatChart E U := by
  ext o i
  simp only [compressMat, compress, Matrix.of_apply, map_sum, map_mul, E.star_emb, E.ι_emb, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.map_apply, flatChart, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **A compressed actual map is native** (Theorem 14.1 and Lemma 14.20). -/
theorem compressMat_mem (U V : Word)
    (G : MarkedRectangularOperator D.residuePalette (wordFine E.fine U).get (wordFine E.fine V).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current U))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V))) :
    compressMat E U V G ∈ (flatObj E U).Hom (flatObj E V) := by
  rw [compressMat_eq]
  exact compress_mem (Y := flatObj E U) (Z := flatObj E V) (table_mem_nativeSpan G)

/-- **Every native map between old words is a combination of compressed actual maps** (Lemma 14.20: every
allowed map between old words is native). -/
theorem mem_span_compressMat (U V : Word) {f : Matrix (WordAssign E.dim V) (WordAssign E.dim U) ℂ}
    (hf : f ∈ (flatObj E U).Hom (flatObj E V)) :
    f ∈ Submodule.span ℂ (Set.range (compressMat E U V)) := by
  let Φ : Matrix (Fin (wordFine E.fine V).length → Fin q ⊕ Fin q) (Fin (wordFine E.fine U).length → Fin q ⊕ Fin q) ℂ
      →ₗ[ℂ] Matrix (WordAssign E.dim V) (WordAssign E.dim U) ℂ :=
    { toFun := fun S => Matrix.conjTranspose (flatChart E V) * S * flatChart E U
      map_add' := fun S S' => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun z S => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have read : flatChart E V * f * Matrix.conjTranspose (flatChart E U) ∈
      nativeSpan D.residuePalette (wordFine E.fine U).get (wordFine E.fine V).get
        (currentAt D.residuePalette (wordCurrent D.residuePalette E.current U))
        (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V)) := mem_hom_iff.1 hf
  have back : f = Φ (flatChart E V * f * Matrix.conjTranspose (flatChart E U)) :=
    eq_compress (Y := flatObj E U) (Z := flatObj E V) f
  rw [back]
  have image : Submodule.map Φ (nativeSpan D.residuePalette (wordFine E.fine U).get (wordFine E.fine V).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current U))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V))) ≤
      Submodule.span ℂ (Set.range (compressMat E U V)) := by
    rw [nativeSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨G, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨G, compressMat_eq E U V G⟩
  exact image (Submodule.mem_map_of_mem read)

end OldTable

end SymPlGH.Even.Support
