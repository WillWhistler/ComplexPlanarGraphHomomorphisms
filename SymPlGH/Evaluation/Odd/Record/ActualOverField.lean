module

public import SymPlGH.Evaluation.Odd.Fine.PairOpenedSlots
public import SymPlGH.Evaluation.Odd.Fine.PaletteFrameExact
public import SymPlGH.Evaluation.Odd.Record.RecordRealizeL
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreLetters
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreRightLetters

/-!
# The openings of actual maps are defined over the field of the record (Section 15)

Lemma 15.23 (the entries of the datum lie in a number field), Lemma 15.17 and the base change in its
proof (an actual map of words at the last two slots is the compression of a member of the bank),
Lemma 17.24 (the bank of the palette at fixed charts), Section 13.

A member of the code-map bank of a palette, between isometric charts whose entries lie in the field of the
presentation, has its entries in that field: it is the read table of a marked operator, scaled by the inverse of the
field scalar of the member, between the charts (`matOverL_of_currentCodeMapBank`). The charts of the outer codes and of
the base letters of a support pair have entries `0`, `1` and `(√n)⁻¹` with `n ≤ q`, all in the field when it holds the
square roots `√n`, `n ≤ q` (`matOverL_outerCodeChart`, `matOverL_baseChart`), and so do the charts of the frame beside
any word (`PaletteFrameData.matOverL_fullChart`); hence every member of the bank of the base letters is over the field
of the presentation (`matOverL_baseFrameBank`).

An actual map of words at the whole old reference, over the members opened by the slots before the last two, is the
compression `(ιᴴ ⊗ 1) M (ι ⊗ 1)` of a member `M` (`PairReads.of_actual`). So its map of the openings is defined over
any field, closed under the conjugation, containing the entries of the members and of the coordinates `ι` of the
reference (`Fine.matOverL_wordBimHom`). The field of the record contains the field of the presentation
(`ChargedInputData.hι`), so the members are over it (`MatOverL.of_field`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace SymPlGH.Evaluation.Odd.Record

namespace MatOverL

variable {m p : Type}

/-- **A matrix over a field is over every field containing it compatibly.** -/
theorem of_field {L₁ L₂ : ExactFieldPresentation} (φ : L₁.K → L₂.K)
    (hφ : ∀ x, L₂.complexEmbedding (φ x) = L₁.complexEmbedding x) {A : Matrix m p ℂ} (hA : MatOverL L₁ A) :
    MatOverL L₂ A := fun i j => by
  obtain ⟨x, hx⟩ := hA i j
  exact ⟨φ x, by rw [hφ, hx]⟩

end MatOverL

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'}
  {e : σ → σ'} {n : ℕ} {old : Fin (n + 2) → σ} {k : ℕ} (R : (F.restrictSorts e).SlotResolution old k)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (P : ∀ a, (F.restrictSorts e).Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier ((F.restrictSorts e).compMulOf old R.ι) R.unitCol
    ((F.restrictSorts e).compPass (wordCar P w) old R.ι)
    ((1 : Matrix (Fin k) (Fin k) ℂ) * (1 : Matrix (Fin k) (Fin k) ℂ)ᴴ))

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct

section Bank

variable {l r a b : ℕ} {Pr : Presentation l r} (Pal : ResiduePalette Pr) {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- **A member of the code-map bank at isometric charts over the field of the presentation is over that field**
(Lemma 13.19): it is the read table of a marked operator, scaled by the inverse of the field scalar of the
member, between the charts. -/
theorem matOverL_of_currentCodeMapBank (conj : Pr.field.K →+* Pr.field.K)
    (keep : ∀ z, Pr.field.complexEmbedding (conj z) = starRingEnd ℂ (Pr.field.complexEmbedding z))
    {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → Pal.PortCurrent} {q : Fin b → Pal.PortCurrent}
    {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (hAK : MatOverL Pr.field A) (hBK : MatOverL Pr.field B)
    {M : Matrix J I ℂ} (hM : M ∈ Pal.currentCodeMapBank u v p q A B) : MatOverL Pr.field M := by
  obtain ⟨G, s, hs, hread⟩ := hM
  have hs' : Pr.field.complexEmbedding s ≠ 0 := (map_ne_zero _).mpr hs
  have e : M = Bᴴ * ((Pr.field.complexEmbedding s)⁻¹ • G.table.map Pr.field.complexEmbedding) * A := by
    rw [hread, smul_smul, inv_mul_cancel₀ hs', one_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB,
      Matrix.one_mul, Matrix.mul_assoc, hA, Matrix.mul_one]
  rw [e]
  refine ((hBK.conjTranspose conj keep).mul ?_).mul hAK
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, ← map_inv₀]
  exact Subring.mul_mem _ ⟨_, rfl⟩ ⟨_, rfl⟩

end Bank

section Charts

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word

variable {Lf : ExactFieldPresentation}

/-- The pin chart of an embedding has entries in the field of the record. -/
theorem matOverL_physicalPinChart {I B : Type} [DecidableEq B] (f : I ↪ B) : MatOverL Lf (physicalPinChart f) :=
  MatOverL.of_zero_one fun i j => by
    by_cases h : i = f j
    · right; simp [physicalPinChart, h]
    · left; simp [physicalPinChart, h]

/-- The ordered product of two charts with entries in the field of the record has entries in that field. -/
theorem matOverL_orderedProductChart {l r n m : ℕ} {X Y : Type} {A : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ}
    {B : Matrix (Fin m → Fin l ⊕ Fin r) Y ℂ} (hA : MatOverL Lf A) (hB : MatOverL Lf B) :
    MatOverL Lf (orderedProductChart A B) :=
  (hA.kron hB).submatrix _ _

/-- The empty chart has entries in the field of the record. -/
theorem matOverL_emptyChart (q : ℕ) : MatOverL Lf (emptyChart q) :=
  MatOverL.of_zero_one fun _ _ => Or.inr rfl

/-- The cable chart of a frame built from charts with entries in the field of the record has entries in that field. -/
theorem matOverL_frameCableChart {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} :
    ∀ {N : ℕ} {C : Fin (N + 1) → Type} (W : Fin (N + 1) → Word (Letter Pal))
      (χ : ∀ i, Matrix (Fin (len (W i)) → Fin q ⊕ Fin q) (C i) ℂ), (∀ i, MatOverL Lf (χ i)) →
      MatOverL Lf (frameCableChart W χ)
  | 0, C, _, χ, h => by
    show MatOverL Lf ((χ 0).submatrix id (SymPlGH.Record.Direct.oneSlotEquiv C))
    exact (h 0).submatrix _ _
  | _ + 1, C, W, χ, h => by
    show MatOverL Lf ((orderedProductChart (χ 0) (frameCableChart (fun i => W i.succ) (fun i => χ i.succ))).submatrix
      id (Fin.consEquiv C).symm)
    exact (matOverL_orderedProductChart (h 0)
      (matOverL_frameCableChart (fun i => W i.succ) (fun i => χ i.succ) fun i => h i.succ)).submatrix _ _

/-- **The normalization of a uniform class is in a field holding the square root of its size.** -/
theorem hadamardClassScale_mem_range (D : Type) [Fintype D]
    (hroot : ∃ root : Lf.K, Lf.complexEmbedding root = balancedCopyScale (Fintype.card D)) :
    hadamardClassScale D ∈ Lf.complexEmbedding.range := by
  obtain ⟨t, ht⟩ := hroot
  refine ⟨t⁻¹, ?_⟩
  rw [map_inv₀, ht]
  unfold hadamardClassScale balancedCopyScale
  rw [Complex.ofReal_inv]

/-- The class inclusion of a masked Hadamard class numbering has entries in the field of the record, when the balanced
copy scale of the class size has a preimage in that field. -/
theorem matOverL_classInclusion {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
    (C : MaskedHadamardClassNumbering H S)
    (hroot : ∃ root : Lf.K, Lf.complexEmbedding root = balancedCopyScale (Fintype.card S)) :
    MatOverL Lf C.classInclusion := fun i d => by
  rw [MaskedHadamardClassNumbering.classInclusion_apply]
  split_ifs
  · exact hadamardClassScale_mem_range _ hroot
  · exact Subring.zero_mem _

/-- The fine incidence matrix of a masked Hadamard class numbering has entries in the field of the record, when the
balanced copy scale of the number of classes has a preimage in that field. -/
theorem matOverL_fineIncidence {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
    (C : MaskedHadamardClassNumbering H S)
    (hroot : ∃ root : Lf.K, Lf.complexEmbedding root = balancedCopyScale (Fintype.card (Fin (Fintype.card I / S.card)))) :
    MatOverL Lf (fineIncidence C) := fun i s => by
  show (hadamardClassIncidence : Matrix (Fin (Fintype.card I / S.card) × S) S ℂ) (C.row i) s ∈ _
  simp only [hadamardClassIncidence, Matrix.of_apply]
  split_ifs
  · exact hadamardClassScale_mem_range _ hroot
  · exact Subring.zero_mem _

/-- The pin chart of every word has entries in the field of the record. -/
theorem matOverL_wordPinChart {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} :
    ∀ W : Word (Letter Pal), MatOverL Lf (wordPinChart W)
  | .empty => MatOverL.of_zero_one fun _ _ => Or.inr rfl
  | .letter _ => matOverL_physicalPinChart _
  | .tensor X Y => matOverL_orderedProductChart (matOverL_wordPinChart X) (matOverL_wordPinChart Y)

/-- **The square roots `√n`, `n ≤ q`, in a field give the class charts of the support pair over it.** -/
theorem matOverL_outerCodeChart {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
    {period : ℕ} {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (hroots : ∀ n ≤ q, ∃ root : Lf.K, Lf.complexEmbedding root = balancedCopyScale n) :
    ∀ s, MatOverL Lf (outerCodeChart charts s)
  | false => (matOverL_physicalPinChart _).mul (matOverL_classInclusion _ (hroots _ (by
      rw [Fintype.card_coe]
      exact (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin q)))))
  | true => (matOverL_physicalPinChart _).mul (matOverL_classInclusion _ (hroots _ (by
      rw [Fintype.card_coe]
      exact (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin q)))))

/-- The fine incidence of a class numbering of `Fin q` is over a field holding the square roots `√n`, `n ≤ q`. -/
theorem matOverL_fineIncidence_of_roots {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
    (C : MaskedHadamardClassNumbering H S)
    (hroots : ∀ n ≤ q, ∃ root : Lf.K, Lf.complexEmbedding root = balancedCopyScale n) :
    MatOverL Lf (fineIncidence C) :=
  matOverL_fineIncidence C (hroots _ (by
    rw [Fintype.card_fin, Fintype.card_fin]
    exact Nat.div_le_self _ _))

end Charts

section Frame

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (Dd : Fine.PaletteFrameData Pal F Y) {Lf : ExactFieldPresentation}

/-- **The charts of the words of letters with charts over a field are over it.** -/
theorem palChart_overL (h : ∀ a, MatOverL Lf (Dd.letterChart a)) : ∀ u : Word L, MatOverL Lf (Dd.palChart u)
  | .empty => matOverL_emptyChart q
  | .letter a => h a
  | .tensor u v => matOverL_orderedProductChart (palChart_overL h u) (palChart_overL h v)

/-- **The chart of the frame beside a word is over a field containing the code and letter charts.** -/
theorem fullChart_overL (hc : ∀ s, MatOverL Lf (Dd.codeChart s)) (hl : ∀ a, MatOverL Lf (Dd.letterChart a))
    {n : ℕ} (sort : Fin (n + 2) → σ) (u : Word L) : MatOverL Lf (Dd.fullChart sort u) :=
  matOverL_orderedProductChart (matOverL_frameCableChart _ _ fun i => hc (sort i)) (palChart_overL Dd hl u)

/-- **The members of the bank of the frame with the letters are over the field of the presentation** when the code
and letter charts are Lemma 17.24. -/
theorem bank_overL (conj : Pr.field.K →+* Pr.field.K)
    (keep : ∀ z, Pr.field.complexEmbedding (conj z) = starRingEnd ℂ (Pr.field.complexEmbedding z))
    (hc : ∀ s, MatOverL Pr.field (Dd.codeChart s)) (hl : ∀ a, MatOverL Pr.field (Dd.letterChart a))
    {n : ℕ} (sort : Fin (n + 2) → σ) {u v : Word L}
    {M : Matrix (F.Tup sort × Fine.wordTy Y v) (F.Tup sort × Fine.wordTy Y u) ℂ} (hM : M ∈ Dd.bank sort u v) :
    MatOverL Pr.field M :=
  matOverL_of_currentCodeMapBank Pal conj keep (Dd.full_iso sort u) (Dd.full_iso sort v)
    (fullChart_overL Dd hc hl sort u) (fullChart_overL Dd hc hl sort v) hM

end Frame

section Base

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {A : Type} {B : Type} (cb : A → ChargedBase S) (fb : B → FineBase S)
  {Lf : ExactFieldPresentation}

/-- The charts of the base letters are over a field containing the incidences of the fine letters. -/
theorem matOverL_baseChart (hJ : ∀ b, MatOverL Lf (fb b).J) : ∀ x, MatOverL Lf (baseChart cb fb x)
  | .inl _ => matOverL_wordPinChart _
  | .inr b => (matOverL_wordPinChart _).mul (hJ b)

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr) (C : FramedCyclicPresentation D period) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

/-- **The members of the bank of the opened base letters are over the field of the presentation**
(Lemma 15.23 and Section 13): the class charts and the fine incidences have entries `0`, `1` and `(√n)⁻¹`, `n ≤ q`. -/
theorem matOverL_baseFrameBank (finite : C.HasFiniteRawType) {n : ℕ} (sort : Fin (n + 2) → Bool)
    (hJ : ∀ b, MatOverL D.presentation.field (fb b).J) (u v : Word (A ⊕ B))
    (M : Matrix (S.outer.Tup sort × Fine.wordTy (baseY A fb) v) (S.outer.Tup sort × Fine.wordTy (baseY A fb) u) ℂ)
    (hM : M ∈ (baseFrameBank cb fb xfer C positive conj keep roots finite sort).mem u v) :
    MatOverL D.presentation.field M :=
  bank_overL (baseFrameData cb fb xfer C positive conj keep roots) conj
    (fun z => (keep z).trans (starRingEnd_apply _).symm) (matOverL_outerCodeChart S.charts roots)
    (matOverL_baseChart cb fb hJ) sort hM

end Base

end SymPlGH.Evaluation.Odd.Record
