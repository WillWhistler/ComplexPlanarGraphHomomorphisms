module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesCap

/-!
# The read cap has a right inverse at a matched slot (Lemma 14.51)

In the proof of Lemma 14.51 the pairing of a numbered letter with its dual, restricted to a summand, is not zero,
because the cup and the pairing satisfy the snake identity. At the expansion `D⁺` this is the range of a read cap: at
a slot `i` of the letter `y'` that meets every block of the reference on the left, the genuine cap `[y', y] → []`
after the readers of its input at `(i, i)` has a right inverse, `U_cap · Sel(i, i) · Z = 1`.

The map `Y = U_cap · Sel(i, i)` from the word to the reference is left and right linear, so its image is a two-sided
ideal. Through the snake identity it sends the vector `x' ⊗ cup`, for a line `x'` of the selected piece of `y'` at the
left block `b`, to a column of `x'`, which the block unit `z_b` keeps; so the image meets every block
(`MoritaLines.capSel_blockUnit_ne_zero`). A nonzero element of a block generates all its matrix units as a two-sided
ideal (the sandwich of matrix units), so the image contains the unit and is everything, and `Y` has a right inverse
(`MoritaLines.exists_rightInv_of_bimodule`, `MoritaLines.exists_capSel_rightInv`). At an even datum the genuine cap
coupon of a letter satisfies the hypotheses (`exists_datumCapE_sel_rightInv`), and so does the read cap at labels
reading the matched slot (`exists_readCap_datumCapE_rightInv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace MoritaLines

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (M : MoritaLines R laws)

/-- **An element not killed by a block unit has a nonzero coordinate in that block.** -/
theorem exists_coord_ne_of_blockUnit (b : Fin M.blocks) (w : R.Reg → L.K) (h : R.prod (M.blockUnit b) w ≠ 0) :
    ∃ j k, M.coord w b j k ≠ 0 := by
  by_contra hne
  simp only [not_exists, not_not] at hne
  apply h
  conv_lhs => rw [M.expand w]
  simp only [R.prod_sum_right, R.prod_smul_right, M.blockUnit_prod_unit]
  refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => ?_
  by_cases hb : b = b'
  · subst hb
    rw [hne p r, zero_smul]
  · rw [ite_eq_right hb, smul_zero]

/-- The Kronecker product with the identity of `Unit` acts on the first coordinate. -/
theorem kron_one_unit_mulVec_apply (A : Matrix R.Reg R.Reg L.K) (w : R.Reg × Unit → L.K) (t : R.Reg) :
    ((A ⊗ₖ (1 : Matrix Unit Unit L.K)) *ᵥ w) (t, ()) = (A *ᵥ fun s => w (s, ())) t := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]

/-- **A bimodule map onto the reference meeting every block has a right inverse** (Lemma 14.51): a map `Y` from a
word to the reference, left and right linear, whose image is not killed by any block unit, has image a two-sided
ideal meeting every block, hence containing every matrix unit and the unit, hence everything. -/
theorem exists_rightInv_of_bimodule {W : Type} [Fintype W] [DecidableEq W] (PW : RefPassage R.Reg W L.K)
    (Y : Matrix (R.Reg × Unit) (R.Reg × W) L.K)
    (hYl : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix Unit Unit L.K)) * Y =
      Y * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)))
    (hYr : ∀ z, Y * passRightAct (R.regAlgebra laws) PW z =
      passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) z * Y)
    (hnz : ∀ b, ∃ v, R.prod (M.blockUnit b) (fun t => (Y *ᵥ v) (t, ())) ≠ 0) :
    ∃ Z : Matrix (R.Reg × W) (R.Reg × Unit) L.K, Y * Z = 1 := by
  classical
  let Img : (R.Reg → L.K) → Prop := fun u => ∃ v, (fun t => (Y *ᵥ v) (t, ())) = u
  have hL : ∀ x u, Img u → Img (R.prod x u) := by
    rintro x u ⟨v, rfl⟩
    refine ⟨(leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)) *ᵥ v, ?_⟩
    funext t
    rw [Matrix.mulVec_mulVec, ← hYl, ← Matrix.mulVec_mulVec, kron_one_unit_mulVec_apply, MoritaRel.leftMulR_mulVec laws]
  have hR : ∀ z u, Img u → Img (R.prod u z) := by
    rintro z u ⟨v, rfl⟩
    refine ⟨passRightAct (R.regAlgebra laws) PW z *ᵥ v, ?_⟩
    funext t
    rw [Matrix.mulVec_mulVec, hYr, ← Matrix.mulVec_mulVec, passRightAct_nil_mulVec]
  have h0 : Img 0 := ⟨0, by funext t; simp⟩
  have hAdd : ∀ u u', Img u → Img u' → Img (u + u') := by
    rintro u u' ⟨v, rfl⟩ ⟨v', rfl⟩
    exact ⟨v + v', by funext t; simp [Matrix.mulVec_add]⟩
  have hSmul : ∀ (c : L.K) u, Img u → Img (c • u) := by
    rintro c u ⟨v, rfl⟩
    exact ⟨c • v, by funext t; simp [Matrix.mulVec_smul]⟩
  have hSum : ∀ {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K), (∀ i ∈ s, Img (f i)) → Img (∑ i ∈ s, f i) :=
    fun s f hf => Finset.sum_induction f Img hAdd h0 hf
  have hUnits : ∀ b j k, Img (M.unit b j k) := by
    intro b j k
    obtain ⟨v, hv⟩ := hnz b
    obtain ⟨j₀, k₀, hc⟩ := M.exists_coord_ne_of_blockUnit b _ hv
    have h1 := hR (M.unit b k₀ k) _ (hL (M.unit b j j₀) _ ⟨v, rfl⟩)
    rw [M.unit_sandwich] at h1
    have h2 := hSmul (M.coord (fun t => (Y *ᵥ v) (t, ())) b j₀ k₀)⁻¹ _ h1
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
  have hOne : Img R.unit := by
    rw [← M.unit_sum]
    exact hSum _ _ fun b _ => hSum _ _ fun j _ => hUnits b j j
  have hAll : ∀ u, Img u := fun u => by
    have := hL u _ hOne
    rwa [RecordDatum.prod_unit_right'] at this
  have hsurj : ∀ q : R.Reg × Unit → L.K, ∃ v, Y *ᵥ v = q := by
    intro q
    obtain ⟨v, hv⟩ := hAll fun t => q (t, ())
    exact ⟨v, funext fun ⟨t, u⟩ => by cases u; exact congrFun hv t⟩
  choose pre hpre using fun c : R.Reg × Unit => hsurj (Pi.single c 1)
  refine ⟨Matrix.of fun r c => pre c r, ?_⟩
  ext a c
  have h := congrFun (hpre c) a
  simp only [Matrix.mulVec, dotProduct] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply]
  rw [h, Pi.single_apply]

/-- The reader of the first letter, beside the identity of the rest, on a vector that is a product of a vector of the
first letter and a function of the rest. -/
theorem firstOn_mulVec_prod {Y W : Type} [Fintype Y] [Fintype W] [DecidableEq W]
    (T : Matrix (R.Reg × Y) (R.Reg × Y) L.K) (x : R.Reg × Y → L.K) (g : W → L.K) :
    firstOn T W *ᵥ (fun q : R.Reg × (Y × W) => x (q.1, q.2.1) * g q.2.2) =
      fun q => (T *ᵥ x) (q.1, q.2.1) * g q.2.2 := by
  funext ⟨r, a, w⟩
  simp only [firstOn, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single w]
  · simp [mul_assoc]
  · intro w' _ hw
    simp [Ne.symm hw]
  · simp

/-- **The cap after the reader of the first letter, on the vector `x ⊗ cup`**: through the snake identity of the cap
of `y' y` with a cup of `y y'`, a column of `x`. -/
theorem capFirstOn_mulVec_line {y' y : Fin R.letters} (i : Fin (R.readerCount y'))
    (capM : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim [y', y]) L.K)
    (cupM : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim []) L.K)
    (hzig : ∀ w w₀ : Fin (R.letterDim y'),
      ∑ a : Fin (R.letterDim y), capM () (w, a, ()) * cupM (a, w₀, ()) () = if w = w₀ then 1 else 0)
    (x : R.Reg × Fin (R.letterDim y') → L.K) (hx : R.reader y' i *ᵥ x = x) (w₀ : Fin (R.letterDim y')) (r : R.Reg) :
    ((((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ capM) * firstOn (R.readerAt y' i.val) (WordIdx R.letterDim [y])) *ᵥ
      (fun q : R.Reg × WordIdx R.letterDim [y', y] => x (q.1, q.2.1) * cupM (q.2.2.1, w₀, ()) ())) (r, ()) =
      x (r, w₀) := by
  rw [← Matrix.mulVec_mulVec]
  have h1 := firstOn_mulVec_prod (R.readerAt y' i.val) x (fun q : WordIdx R.letterDim [y] => cupM (q.1, w₀, ()) ())
  rw [show R.readerAt y' i.val = R.reader y' i by simp [RecordDatum.readerAt, i.isLt], hx] at h1
  rw [show (fun q : R.Reg × WordIdx R.letterDim [y', y] => x (q.1, q.2.1) * cupM (q.2.2.1, w₀, ()) ()) =
    (fun q : R.Reg × (Fin (R.letterDim y') × WordIdx R.letterDim [y]) => x (q.1, q.2.1) * cupM (q.2.2.1, w₀, ()) ())
    from rfl]
  rw [show R.readerAt y' i.val = R.reader y' i by simp [RecordDatum.readerAt, i.isLt], h1]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Fintype.sum_unique]
  rw [Finset.sum_eq_single r (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [↓reduceIte]
  have hw : ∀ w : Fin (R.letterDim y'), (∑ a : Fin (R.letterDim y),
      capM () (w, a, ()) * (x (r, w) * cupM (a, w₀, ()) ())) = x (r, w) * (if w = w₀ then 1 else 0) := fun w => by
    rw [← hzig w w₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [Finset.sum_congr rfl fun w _ => hw w]
  simp

/-- **The cap after the readers at a matched slot meets every block** (Lemma 14.51, the snake identity): when the slot
`i` of `y'` meets the block `b` on the left, the image of the vector `x' ⊗ cup` of a line `x'` of the selected piece
at `b` is a nonzero column of `x'`, kept by the block unit `z_b`. -/
theorem capSel_blockUnit_ne_zero {y' y : Fin R.letters} (i : Fin (R.readerCount y'))
    (capM : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim [y', y]) L.K)
    (cupM : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim []) L.K)
    (hzig : ∀ w w₀ : Fin (R.letterDim y'),
      ∑ a : Fin (R.letterDim y), capM () (w, a, ()) * cupM (a, w₀, ()) () = if w = w₀ then 1 else 0)
    (b : Fin M.blocks) (hb : ∃ c, 0 < M.mult y' i b c) :
    ∃ v : R.Reg × WordIdx R.letterDim [y', y] → L.K, R.prod (M.blockUnit b)
      (fun t => ((((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ capM) * firstOn (R.readerAt y' i.val) (WordIdx R.letterDim [y])) *ᵥ
        v) (t, ())) ≠ 0 := by
  obtain ⟨c, hc⟩ := hb
  set e := M.unit b ⟨0, M.size_pos b⟩ ⟨0, M.size_pos b⟩ with he
  set x := M.line y' i b c ⟨0, hc⟩ ⟨0, M.size_pos b⟩ ⟨0, M.size_pos c⟩ with hxdef
  have hxr : R.reader y' i *ᵥ x = x := M.line_reader y' i b c _ _ _
  have hxl : R.actLeft y' e x = x := by
    rw [hxdef, he, M.line_left]
    simp
  have hxn : R.inner x x = 1 := by
    rw [hxdef, M.line_orthonormal]
    simp
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hxn
    simp [RecordDatum.inner] at hxn
  obtain ⟨⟨t₀, w₀⟩, ht₀⟩ := Function.ne_iff.mp hx0
  refine ⟨fun q => x (q.1, q.2.1) * cupM (q.2.2.1, w₀, ()) (), ?_⟩
  have hcol : (fun t => ((((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ capM) *
      firstOn (R.readerAt y' i.val) (WordIdx R.letterDim [y])) *ᵥ
        (fun q : R.Reg × WordIdx R.letterDim [y', y] => x (q.1, q.2.1) * cupM (q.2.2.1, w₀, ()) ())) (t, ())) =
      fun t => x (t, w₀) := funext fun t => capFirstOn_mulVec_line i capM cupM hzig x hxr w₀ t
  rw [hcol]
  have hu : R.prod e (fun t => x (t, w₀)) = fun t => x (t, w₀) := by
    rw [← MoritaRel.leftMulR_mulVec laws]
    funext r
    have h := congrFun hxl (r, w₀)
    rw [← h]
    rfl
  rw [← hu, ← R.prod_assoc laws, he, M.blockUnit_prod_unit]
  simp only [↓reduceIte]
  rw [← he, hu]
  intro h0
  exact ht₀ (congrFun h0 t₀)

/-- **The cap after the readers at a matched slot has a right inverse** (Lemma 14.51): for a slot `i` of `y'` (also a
slot of `y`) meeting every block on the left, a cap of `y' y` passing the reference, with the snake identity with a
cup of `y y'` and killed by the readers of its input at two different slots, `U_cap · Sel(i, i) · Z = 1`. -/
theorem exists_capSel_rightInv {y' y : Fin R.letters} (i : Fin (R.readerCount y')) (hi : i.val < R.readerCount y)
    (hrow : ∀ b, ∃ c, 0 < M.mult y' i b c)
    (capM : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim [y', y]) L.K)
    (hpass : SymPlGH.Record.Direct.PassesReference [y', y] [] capM)
    (cupM : Matrix (WordIdx R.letterDim [y, y']) (WordIdx R.letterDim []) L.K)
    (hzig : ∀ w w₀ : Fin (R.letterDim y'),
      ∑ a : Fin (R.letterDim y), capM () (w, a, ()) * cupM (a, w₀, ()) () = if w = w₀ then 1 else 0)
    (hdiag : ∀ j : ℕ, j ≠ i.val →
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ capM) * R.selAt laws [y', y] (fun k => if k = 0 then i.val else j) = 0) :
    ∃ Z : Matrix (R.Reg × WordIdx R.letterDim [y', y]) (R.Reg × WordIdx R.letterDim []) L.K,
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ capM) * R.selAt laws [y', y] (fun k => if k = 0 then i.val else i.val) * Z =
        1 := by
  have hYS : ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ capM) * R.selAt laws [y', y] (fun k => if k = 0 then i.val else i.val) =
      ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ capM) * firstOn (R.readerAt y' i.val) (WordIdx R.letterDim [y]) := by
    rw [RecordDatum.firstOn_readerAt_eq_sum laws y' y i.val, Matrix.mul_sum, Finset.sum_eq_single ⟨i.val, hi⟩]
    · intro j _ hj
      exact hdiag j.val fun h => hj (Fin.ext h)
    · simp
  have hcap : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [y', y])
      (wordPassage (R.refPassage laws) []) ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ capM) := by
    rw [← SymPlGH.Record.Direct.conjugate_eq_of_passes laws hpass]
    exact rightLin_conjugate _ _ _ _
  have hY := RightLin.mul hcap (R.selAt_rightLin laws [y', y] (fun k => if k = 0 then i.val else i.val))
  refine M.exists_rightInv_of_bimodule (wordPassage (R.refPassage laws) [y', y]) _ (fun x => ?_) (fun z => hY z)
    (fun b => ?_)
  · rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
      ← R.selAt_leftLinear laws, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  · rw [hYS]
    exact M.capSel_blockUnit_ne_zero i capM cupM hzig b (hrow b)

end MoritaLines

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Datum

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

include hf in
/-- **The snake identity of the genuine cap and cup of a letter of an even datum**, summed over the letter. -/
theorem datum_cap_cup_zig (b : Fin (2 * names.length)) (w w₀ : Fin ((C.datum f conj).letterDim ((C.datum f conj).dual b))) :
    ∑ a : Fin ((C.datum f conj).letterDim b), letterCapMat (C.datum f conj) b () (w, a, ()) *
      letterCupMat (C.datum f conj) b (a, w₀, ()) () = if w = w₀ then 1 else 0 := by
  have hdim : (C.datum f conj).letterDim ((C.datum f conj).dual b) = (C.datum f conj).letterDim b := C.dim_dual b
  simp only [letterCapMat, letterCupMat, Matrix.of_apply, C.capsGenuine hf b, C.cupsGenuine hf b, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (finCongr hdim w)]
  · by_cases h : w = w₀
    · subst h
      simp
    · have hv : w.val ≠ w₀.val := fun e' => h (Fin.ext e')
      simp [h, hv]
  · intro a _ ha
    have hv : w.val ≠ a.val := fun e' => ha (Fin.ext (by simp [e']))
    simp [hv]
  · intro h
    exact absurd (Finset.mem_univ _) h

include hf hc in
/-- **The cap coupon of a letter of an even datum after the readers at a matched slot has a right inverse**
(Lemma 14.51): at a slot `n` of the dual letter meeting every block on the left, `U_cap · Sel(n, n) · Z = 1`. -/
theorem exists_datumCapE_sel_rightInv (laws : (C.datum f conj).Laws) (M : MoritaLines (C.datum f conj) laws)
    (b : Fin (2 * names.length)) (n : ℕ) (hn : n < (C.datum f conj).readerCount ((C.datum f conj).dual b))
    (hn' : n < (C.datum f conj).readerCount b) (hrow : ∀ c, ∃ c', 0 < M.mult ((C.datum f conj).dual b) ⟨n, hn⟩ c c') :
    ∃ Z : Matrix ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim [(C.datum f conj).dual b, b])
        ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim []) L.K,
      ((1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ letterCapMat (C.datum f conj) b) *
        (C.datum f conj).selAt laws [(C.datum f conj).dual b, b] (fun k => if k = 0 then n else n) * Z = 1 :=
  M.exists_capSel_rightInv ⟨n, hn⟩ hn' hrow (letterCapMat (C.datum f conj) b) (fun p q => laws.cap_natural b p q)
    (letterCupMat (C.datum f conj) b) (datum_cap_cup_zig C hf b)
    (fun j hj => C.capDiag_ne hf hc laws b n j (Ne.symm hj))

include hf hc in
/-- **The read cap coupon of a letter of an even datum has a right inverse at labels reading a matched slot**
(Lemma 14.51): when the readers of its input read the slot `n` at both letters, `n` a slot of the dual letter meeting
every block on the left. -/
theorem exists_readCap_datumCapE_rightInv (laws : (C.datum f conj).Laws) (M : MoritaLines (C.datum f conj) laws)
    (b : Fin (2 * names.length)) (n : ℕ) (hn : n < (C.datum f conj).readerCount ((C.datum f conj).dual b))
    (hn' : n < (C.datum f conj).readerCount b) (hrow : ∀ c, ∃ c', 0 < M.mult ((C.datum f conj).dual b) ⟨n, hn⟩ c c')
    (ℓ : Expr.Labels (C.datum f conj).Perms (C.datum f conj).readerCount
      (Expr.comp (readsOn (S := (C.datum f conj).signature) [(C.datum f conj).dual b, b]) (datumCapE (C.datum f conj) b)))
    (hcn : (C.datum f conj).ConsistentNode laws
      (Expr.comp (readsOn (S := (C.datum f conj).signature) [(C.datum f conj).dual b, b]) (datumCapE (C.datum f conj) b))
      ℓ)
    (h0 : readsPos [(C.datum f conj).dual b, b] ℓ.2.1 0 = n) (h1 : readsPos [(C.datum f conj).dual b, b] ℓ.2.1 1 = n) :
    ∃ Z : Matrix ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim [(C.datum f conj).dual b, b])
        ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim []) L.K,
      (C.datum f conj).unitOf laws
        (Expr.comp (readsOn (S := (C.datum f conj).signature) [(C.datum f conj).dual b, b])
          (datumCapE (C.datum f conj) b)) ℓ * Z = 1 := by
  obtain ⟨Z, hZ⟩ := exists_datumCapE_sel_rightInv C hf hc laws M b n hn hn' hrow
  refine ⟨Z, ?_⟩
  rw [unitOf_readCapT laws _ ℓ hcn, unitOf_datumCapE laws b _ hcn.2.1,
    selAt_pair_eq_ite (R := C.datum f conj) laws ((C.datum f conj).dual b) (show Fin (C.datum f conj).letters from b)
      (readsPos [(C.datum f conj).dual b, b] ℓ.2.1), h0, h1]
  exact hZ

end Datum

end SymPlGH.Paper.StepsDiscs
