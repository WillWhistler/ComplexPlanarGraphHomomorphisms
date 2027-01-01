module

public import SymPlGH.Even.Direct.Route.RoutePlacedLetters

/-!
# The occurrence coupons of the even datum are bank members

Sections 13 and 14 (a native test is a gadget built from the actual resources; here every old coupon between two
words of old letters is a nonzero multiple of the compression of an actual placed gadget between their physical
words), Section 13 and Theorem 14.1 (the coupons of the probe bank).

A coupon of the datum whose words are the type of an old label and whose entries are those of the old coupon is a
bank member of the local palette with extended coefficients at the charts of its words, when every old letter is
placed as its physical word (`EvenDatumCore.memCoupon_old`). The old coupon is `s` times the compression of an
actual gadget `G` by the coordinates of its two words (`ReplayTable.ActualFor.coupons`); the gadget, loosened and
read with extended coefficients, is a bank member between the colourings of the physical words; the charts of the
words of the coupon are the coordinates read on the realized colourings (`mem_of_physical`), and the compressions of
the words of the datum letters are identities (`wC_listWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix Kronecker

section Lists

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)

/-- Mapping by a zero-preserving map commutes with reading a current with default zero. -/
theorem currentAt_map {S : Type} [AddCommGroup S] (g : R.PortCurrent → S) (hg : g 0 = 0)
    (c : List R.PortCurrent) {m : ℕ} (j : Fin m) : g (c.getD j.val 0) = (c.map g).getD j.val 0 := by
  by_cases hj : j.val < c.length
  · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega), hg]

/-- Loosening commutes with negation. -/
theorem loosenCurrent_neg (period : ℕ) (c : R.PortCurrent) :
    R.loosenCurrent period (-c) = -R.loosenCurrent period c := by
  have h := R.loosenCurrent_sub period 0 c
  rw [zero_sub, R.loosenCurrent_zero, zero_sub] at h
  exact h

/-- The loosened word current is the loosening of the word current. -/
theorem wordCurrent_loosen (period : ℕ) (current : ℕ → List R.PortCurrent) (U : Word) :
    wordCurrent (R.phaseLoosened period) (fun x => (current x).map (R.loosenCurrent period)) U =
      (wordCurrent R current U).map (R.loosenCurrent period) := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    rw [wordCurrent_cons, wordCurrent_cons, ih, List.map_append]
    congr 1
    obtain ⟨x, o⟩ := a
    cases o
    · rfl
    · simp only [orCurrent, ite_true, List.map_reverse, List.map_map]
      congr 1
      refine List.map_congr_left fun c _ => ?_
      exact (loosenCurrent_neg R period c).symm

end Lists

section Embed

variable {q : ℕ} {K₁ K₂ : Type} [Field K₁] [StarRing K₁] [Field K₂] [StarRing K₂] (φ : K₁ →+* K₂)
  (hφ : ∀ z, φ (star z) = star (φ z))

include hφ in
/-- Mapping the oriented embedding maps each embedding. -/
theorem orEmbed_map (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K₁) (x : Letter) (a : ℕ) (c : List (Fin q ⊕ Fin q)) :
    φ (orEmbed embed x a c) = orEmbed (fun y b w => φ (embed y b w)) x a c := by
  unfold orEmbed
  split_ifs
  · exact hφ _
  · rfl

include hφ in
/-- **The coordinates of a word read through a star-preserving map** are the product of the read coordinates of
its letters. -/
theorem wordEmbed_map (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K₁) :
    ∀ (w : Word) (as : List ℕ) (c : List (Fin q ⊕ Fin q)),
      φ (wordEmbed fine embed w as c) = wordEmbed fine (fun y b u => φ (embed y b u)) w as c
  | [], [], [] => by simp [wordEmbed]
  | [], [], _ :: _ => by simp [wordEmbed]
  | [], _ :: _, _ => by simp [wordEmbed]
  | _ :: _, [], _ => by simp [wordEmbed]
  | x :: w, a :: as, c => by
    simp only [wordEmbed, map_mul]
    rw [orEmbed_map φ hφ, wordEmbed_map fine embed w as]

end Embed

namespace EvenDatumCore

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- The coordinates of a word of datum letters in the full alphabet and in the datum are the same. -/
def fullIdxEquiv : ∀ w : List (Fin (C.datum f conj).tensorsR.letters),
    SymPlGH.Decision.Spaces.Word.Index (C.fullDim f conj) (listWord w) ≃
      SymPlGH.Decision.Spaces.Word.Index (C.datum f conj).tensorsR.dim (listWord w)
  | [] => Equiv.refl Unit
  | a :: w => (Equiv.refl (Fin (C.dim a))).prodCongr (fullIdxEquiv w)

/-- **The compression of a word of datum letters is the identity** (the letters carry no reference strand), read
through `fullIdxEquiv`. -/
theorem wC_listWord : ∀ w : List (Fin (C.datum f conj).tensorsR.letters),
    C.wC f conj (listWord w) =
      (1 : Matrix (SymPlGH.Decision.Spaces.Word.Index (C.datum f conj).tensorsR.dim (listWord w))
        (SymPlGH.Decision.Spaces.Word.Index (C.datum f conj).tensorsR.dim (listWord w)) ℂ).submatrix
        (C.fullIdxEquiv f conj w) id
  | [] => by
    ext i j
    rfl
  | a :: w => by
    have ih := wC_listWord w
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    revert i₁ j₁
    change ∀ i₁ j₁ : Fin (C.dim a), (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) i₁ j₁ * C.wC f conj (listWord w) i₂ j₂ =
      (1 : Matrix (Fin (C.dim a) × _) (Fin (C.dim a) × _) ℂ) (i₁, C.fullIdxEquiv f conj w i₂) (j₁, j₂)
    intro i₁ j₁
    rw [ih, Matrix.one_apply, Matrix.one_apply]
    simp only [Matrix.submatrix_apply, id, Matrix.one_apply]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : C.fullIdxEquiv f conj w i₂ = j₂ <;> simp [h1, h2]

/-- The list index of the full index equivalence, in closed form. -/
theorem listWordIdx_fullIdxEquiv : ∀ (w : List (Fin (C.datum f conj).tensorsR.letters))
    (o : SymPlGH.Decision.Spaces.Word.Index (C.fullDim f conj) (listWord w)),
    listWordIdx (C.datum f conj).tensorsR.dim w (C.fullIdxEquiv f conj w o) = listWordIdx (C.fullDim f conj) w o
  | [], _ => rfl
  | _ :: w, o => by
    change o.1.val :: listWordIdx (C.datum f conj).tensorsR.dim w (C.fullIdxEquiv f conj w o.2) = _
    rw [listWordIdx_fullIdxEquiv w o.2]
    rfl

/-- The index lists of a coordinate of a word of datum letters, read through the coordinates of the datum. -/
theorem idxList_indexEquiv : ∀ (w : List (Fin (C.datum f conj).letters))
    (o : SymPlGH.Decision.Spaces.Word.Index (C.datum f conj).tensors.dim (listWord w)),
    idxList (C.datum f conj).letterDim w ((C.datum f conj).indexEquiv w o) =
      listWordIdx (C.datum f conj).tensors.dim w o
  | [], _ => rfl
  | _ :: w, o => by
    change o.1.val :: idxList (C.datum f conj).letterDim w ((C.datum f conj).indexEquiv w o.2) = _
    rw [idxList_indexEquiv w o.2]
    rfl

/-- The index list of the full index is the list word index. -/
theorem idx_fullIdx (w : List (Fin (C.datum f conj).tensorsR.letters))
    (o : SymPlGH.Decision.Spaces.Word.Index (C.fullDim f conj) (listWord w)) :
    idxList (C.datum f conj).letterDim w ((C.datum f conj).indexEquiv w (C.fullIdxEquiv f conj w o)) =
      listWordIdx (C.fullDim f conj) w o :=
  (C.idxList_indexEquiv f conj w _).trans (C.listWordIdx_fullIdxEquiv f conj w o)

/-- **The index lists of a word of letters of the names are valid.** -/
theorem valid_listWordIdx : ∀ (U : Word), (∀ a ∈ U, a.1 ∈ names) →
    ∀ o : SymPlGH.Decision.Spaces.Word.Index (C.fullDim f conj) (listWord (U.map C.lo)),
      Valid dimOf U (listWordIdx (C.fullDim f conj) (U.map C.lo) o)
  | [], _, _ => List.Forall₂.nil
  | a :: U, h, o => by
    refine List.Forall₂.cons ?_ (valid_listWordIdx U (fun b hb => h b (List.mem_cons_of_mem a hb)) o.2)
    have := o.1.isLt
    change o.1.val < C.dim (C.lo a) at this
    rwa [C.dim_lo (h a List.mem_cons_self)] at this

end EvenDatumCore

section Occurrence

variable {q : ℕ} {P : Presentation q q} (R₀ : ResiduePalette P) {L : ExactFieldPresentation} [StarRing L.K]
  (ι : P.field.K →+* L.K) (ι_emb : ∀ z, L.complexEmbedding (ι z) = P.field.complexEmbedding z)
  (star_emb : ∀ z : L.K, L.complexEmbedding (star z) = star (L.complexEmbedding z)) (period : ℕ)

/-- A matrix compressed on both sides by identities read through equivalences of coordinates. -/
theorem one_submatrix_mul_mul {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [DecidableEq I]
    [DecidableEq J] (eI : I' ≃ I) (eJ : J' ≃ J) (M : Matrix J I ℂ) :
    (1 : Matrix J J ℂ).submatrix eJ id * M * ((1 : Matrix I I ℂ).submatrix eI id)ᴴ = M.submatrix eJ eI := by
  ext o i
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id, Matrix.one_apply]
  simp [Finset.sum_ite_eq', eq_comm]

include ι_emb star_emb in
/-- **A multiple of the compression of a gadget read in `ℂ`** is the compression of the read gadget by the read
coordinates. -/
theorem compress_read (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K) (U V : Word)
    (Gt : Matrix (Fin (wordFine fine V).length → Fin q ⊕ Fin q) (Fin (wordFine fine U).length → Fin q ⊕ Fin q) P.field.K)
    (s : L.K) (o i : List ℕ) :
    L.complexEmbedding (s * compress ι fine embed U V Gt o i) = L.complexEmbedding s * ∑ x, (∑ y,
      star (wordEmbed fine (fun x a c => L.complexEmbedding (embed x a c)) V o (List.ofFn y)) *
        P.field.complexEmbedding (Gt y x)) * wordEmbed fine (fun x a c => L.complexEmbedding (embed x a c)) U i
          (List.ofFn x) := by
  unfold compress
  simp only [map_mul, map_sum, ι_emb, star_emb, wordEmbed_map L.complexEmbedding star_emb, Finset.sum_mul]
  rw [Finset.sum_comm]

include ι_emb star_emb in
/-- **An old coupon of the datum is a bank member at the charts of its words** (Section 13 and Theorem 14.1):
a coupon of the datum whose words are the type of an old label and whose entries are those of the old coupon,
when every old letter is placed as its physical word on the local palette with extended coefficients. -/
theorem EvenDatumCore.memCoupon_old {names : List ℕ} (T : ReplayTable L.K)
    (C : EvenDatumCore L.K L.complexEmbedding names T.alphabet.dim) (f : ℂ → L.K) (conj : L.K →+* L.K)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K} {current : ℕ → List R₀.PortCurrent}
    {couponType : ℕ → Word × Word} {codeWord : ℕ → List Bool} {codeCurrent : ℕ → List R₀.PortCurrent}
    {codeEmbed : ℕ → ℕ → List (Fin q ⊕ Fin q) → L.K}
    (actual : ReplayTable.ActualFor R₀ ι T fine embed current couponType codeWord codeCurrent codeEmbed)
    (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀ period ι) (Fin (T.alphabet.dim names[i])))
    (placed : ∀ x ∈ T.oldLetters, (pl (C.nameIdx x)).PlacedAs (fine x) ((current x).map (R₀.loosenCurrent period))
      (fun a c => L.complexEmbedding (embed x a c)))
    (old : ∀ x ∈ T.oldLetters, x ∈ names)
    (k : Fin C.coupons) {l : ℕ} (hl : l ∈ T.oldLabels) (hw : C.couponWords k = couponType l)
    (ht : ∀ o i, C.couponTable k o i = T.old.coupon l (C.couponWords k).1 (C.couponWords k).2 o i) :
    (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) ∈ (localExt R₀ period ι).currentCodeMapBank
      (shores ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponIn k))))
      (shores ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponOut k))))
      (currents ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponIn k))))
      (currents ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponOut k))))
      ((C.fullBankLetters f conj codePl pl).tupleChart (listWord ((C.datum f conj).couponIn k)) *
        C.wC f conj (listWord ((C.datum f conj).couponIn k)))
      ((C.fullBankLetters f conj codePl pl).tupleChart (listWord ((C.datum f conj).couponOut k)) *
        C.wC f conj (listWord ((C.datum f conj).couponOut k))) := by
  have letters : (∀ a ∈ (C.couponWords k).1, a.1 ∈ T.oldLetters) ∧ ∀ a ∈ (C.couponWords k).2, a.1 ∈ T.oldLetters := by
    rw [hw]; exact actual.typeLetters l hl
  have hU : ∀ a ∈ (C.couponWords k).1, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine
      (fun x a c => L.complexEmbedding (embed x a c)) (fun x => (current x).map (R₀.loosenCurrent period)) a :=
    fun a ha => C.physicalLetter_full f conj codePl pl _ _ _ a (placed a.1 (letters.1 a ha))
  have hV : ∀ a ∈ (C.couponWords k).2, PhysicalLetter (C.fullBankLetters f conj codePl pl) C.lo fine
      (fun x a c => L.complexEmbedding (embed x a c)) (fun x => (current x).map (R₀.loosenCurrent period)) a :=
    fun a ha => C.physicalLetter_full f conj codePl pl _ _ _ a (placed a.1 (letters.2 a ha))
  obtain ⟨G, s, hs, hG⟩ : ∃ (G : MarkedRectangularOperator R₀ (wordFine fine (C.couponWords k).1).get
      (wordFine fine (C.couponWords k).2).get (currentAt R₀ (wordCurrent R₀ current (C.couponWords k).1))
      (currentAt R₀ (wordCurrent R₀ current (C.couponWords k).2))) (s : L.K), s ≠ 0 ∧
      ∀ o i, Valid T.alphabet.dim (C.couponWords k).2 o → Valid T.alphabet.dim (C.couponWords k).1 i →
        T.old.coupon l (C.couponWords k).1 (C.couponWords k).2 o i =
          s * compress ι fine embed (C.couponWords k).1 (C.couponWords k).2 G.table o i := by
    rw [hw]; exact actual.coupons l hl
  have hN := ResiduePalette.currentCodeMapBank_coefficientExtend ι ι_emb
    (ResiduePalette.currentCodeMapBank_phaseLoosened period (R₀.table_mem G))
  refine (ResiduePalette.currentCodeMapBank_rechart _ _ _ _ _ _).mpr ?_
  rw [C.wC_listWord f conj, C.wC_listWord f conj]
  refine Set.mem_of_eq_of_mem (one_submatrix_mul_mul _ _ _) ?_
  refine mem_of_physical (C.fullBankLetters f conj codePl pl) C.lo fine (fun x a c => L.complexEmbedding (embed x a c))
    (fun x => (current x).map (R₀.loosenCurrent period)) hU hV (N := G.table.map P.field.complexEmbedding) ?_ s hs ?_
  · have e1 : ∀ W : Word, (fun j : Fin (wordFine fine W).length => (wordFine fine W).getD j.val false) =
        (wordFine fine W).get := fun W => funext fun j => by rw [List.get_eq_getElem, List.getD_eq_getElem]
    have e3 : ∀ W : Word, (fun j : Fin (wordFine fine W).length => currentAt (localExt R₀ period ι)
        (wordCurrent (localExt R₀ period ι) (fun x => (current x).map (R₀.loosenCurrent period)) W) j) =
        R₀.loosenCurrent period ∘ currentAt R₀ (wordCurrent R₀ current W) := fun W => funext fun j => by
      show (wordCurrent (R₀.phaseLoosened period) (fun x => (current x).map (R₀.loosenCurrent period)) W).getD j.val 0 =
        R₀.loosenCurrent period ((wordCurrent R₀ current W).getD j.val 0)
      rw [wordCurrent_loosen]
      exact (currentAt_map R₀ _ (R₀.loosenCurrent_zero period) _ j).symm
    rw [e1, e1, e3, e3]
    exact hN
  · ext o i
    change L.complexEmbedding ((C.datum f conj).coupon k ((C.datum f conj).indexEquiv ((C.datum f conj).couponOut k) (C.fullIdxEquiv f conj ((C.datum f conj).couponOut k) o))
      ((C.datum f conj).indexEquiv ((C.datum f conj).couponIn k) (C.fullIdxEquiv f conj ((C.datum f conj).couponIn k) i))) = _
    refine (congrArg L.complexEmbedding (C.coupon_entry hf (RingHom.id L.K) (fun _ => rfl) k _ _)).trans ?_
    rw [RingHom.id_apply]
    have key : ∀ a b : List ℕ, a = listWordIdx (C.fullDim f conj) ((C.couponWords k).2.map C.lo) o →
        b = listWordIdx (C.fullDim f conj) ((C.couponWords k).1.map C.lo) i →
        L.complexEmbedding (C.couponTable k a b) = L.complexEmbedding s * ∑ x, (∑ y,
          star (wordEmbed fine (fun x a c => L.complexEmbedding (embed x a c)) (C.couponWords k).2
            (listWordIdx (C.fullDim f conj) ((C.couponWords k).2.map C.lo) o) (List.ofFn y)) *
          P.field.complexEmbedding (G.table y x)) *
          wordEmbed fine (fun x a c => L.complexEmbedding (embed x a c)) (C.couponWords k).1
            (listWordIdx (C.fullDim f conj) ((C.couponWords k).1.map C.lo) i) (List.ofFn x) := by
      intro a b ha hb
      subst ha hb
      rw [ht, hG _ _ (C.valid_listWordIdx f conj _ (fun a ha => old a.1 (letters.2 a ha)) o)
        (C.valid_listWordIdx f conj _ (fun a ha => old a.1 (letters.1 a ha)) i)]
      exact compress_read ι ι_emb star_emb _ _ _ _ _ _ _ _
    exact key _ _ (C.idx_fullIdx f conj _ o) (C.idx_fullIdx f conj _ i)

end Occurrence

end SymPlGH.Record.Direct
