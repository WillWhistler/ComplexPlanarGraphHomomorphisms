module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreGadget
public import SymPlGH.Evaluation.Odd.Record.Core.CoreProbeMatrix

/-!
# The kernel of the pair test of a node and the columns of its doubled tests at the lifts

Lemma 12.7 (the test `G(λ, μ) = Tr(M_λ M_μ)`: on nonzero rows positive exactly for parallel
rows of one summand), Lemma 15.21, read in the labelled frame of Section 14 (a node at a right lift, twisted or not).

At a right lift `ρ` and a block `c`, the state of the pair test of a node `e : u → v` read at `ℓ` and the selected word
`tv` (`gadgetState`, with the labels of the doubled node) has its column at the first matrix unit of `c` parallel to
that of a second reading exactly when the doubled tests of the values at the lifts in typed coordinates have parallel
columns at `e_(c,0,0)` (`gadget_col_smul_iff`, `liftCol`): the left bend is faithful on the column
(`leftBent_col_smul_iff`), and the doubled read node is the renumbered doubled test of the value
(`unitL_doubledRead_col_typedVal`). Hence, when the kernel has one nonzero value on the readings (Lemma 15.21), the
kernel of the state at the column is nonzero exactly when the columns are nonzero and parallel
(`gadget_kern_ne_zero_iff`), and, for two readings of one label at the root, exactly when the probe rows of the values
are parallel (`gadget_kern_ne_zero_iff_mrow`, `CoreProbeMatrix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (OneNonzeroValue)
open scoped Kronecker

/-- A renumbering by surjective maps is injective on the relations `X = κ Y`. -/
theorem submatrix_surj_smul_iff {K : Type} [Field K] {m p m' p' : Type} (X Y : Matrix m p K) {f : m' → m}
    {g : p' → p} (hf : Function.Surjective f) (hg : Function.Surjective g) (κ : K) :
    X.submatrix f g = κ • Y.submatrix f g ↔ X = κ • Y := by
  constructor
  · intro h
    ext i j
    obtain ⟨i', rfl⟩ := hf i
    obtain ⟨j', rfl⟩ := hg j
    have := congrFun (congrFun h i') j'
    simpa only [Matrix.submatrix_apply, Matrix.smul_apply] using this
  · intro h
    rw [h]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply]

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} (Mr : LiftMirrors R T.dim S mat)

/-- **The labels of the state of the pair test** at a reading `ℓ` of the node and a selected word `tv` of its output:
the left bend of the labels of the doubled read node. -/
abbrev gadgetLabels (ρ : H) (u : List (Fin n)) {v : List (Fin n)} (e : Expr S u v)
    (hN : Mr.Good (LiftedLetters.readNodeE S e)) (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE u))
    (ℓ : Expr.Labels R.Perms readers e) (tv : TSel readers) (htv : tv.letters = v) :
    Expr.Labels R.Perms readers (K.gadgetState Mr u e hN) :=
  K.leftBentLabels u (T.doubledE Mr (LiftedLetters.readNodeE S e) hN) ν
    (T.doubledLabels act Mr ρ (LiftedLetters.readNodeE S e) hN (LiftedLetters.readNodeLabels e ℓ tv htv))

/-- The state of the pair test has the top label `1` at every reading. -/
theorem top_gadgetLabels (ρ : H) (u : List (Fin n)) {v : List (Fin n)} (e : Expr S u v)
    (hN : Mr.Good (LiftedLetters.readNodeE S e)) (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE u))
    (ℓ : Expr.Labels R.Perms readers e) (tv : TSel readers) (htv : tv.letters = v) :
    Expr.top (K.gadgetState Mr u e hN) (K.gadgetLabels (act := act) Mr ρ u e hN ν ℓ tv htv) = 1 := rfl

/-- **The lifted column of the pair test**: the doubled test of the value of the node at the lifts in typed coordinates,
at the typed selected word, times the right action of the first matrix unit of the block on the typed input word. -/
abbrev liftCol (M : MoritaLines R laws) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (tv : TSel readers) (c : Fin M.blocks) :
    Matrix (R.Reg × WordIdx R.letterDim (T.word u (leftLift T.σ u ρ)))
      (R.Reg × WordIdx R.letterDim (T.word u (leftLift T.σ u ρ))) L.K :=
  R.dTestM laws (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ e ℓ 1 1)
      (T.selWord readers hreaders tv (leftLift T.σ v ρ)) *
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u (leftLift T.σ u ρ))) (M.corner c)

/-- **The columns of the pair test at two readings are parallel exactly when the lifted columns are** (Lemma 12.7 at the
lifts). -/
theorem gadget_col_smul_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (M : MoritaLines R laws) (ρ : H) (u : List (Fin n)) {v : List (Fin n)} (e : Expr S u v)
    (hN : Mr.Good (LiftedLetters.readNodeE S e))
    (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE u)) (hν : Expr.IsOnes _ ν)
    (ℓ ℓ' : Expr.Labels R.Perms readers e) (tv tv' : TSel readers) (htv : tv.letters = v) (htv' : tv'.letters = v)
    (c : Fin M.blocks) (κ : L.K) :
    T.unitL laws mat A readers hreaders ρ (K.gadgetState Mr u e hN)
        (K.gadgetLabels (act := act) Mr ρ u e hN ν ℓ tv htv) * twColMat (T := T) M c =
      κ • (T.unitL laws mat A readers hreaders ρ (K.gadgetState Mr u e hN)
        (K.gadgetLabels (act := act) Mr ρ u e hN ν ℓ' tv' htv') * twColMat (T := T) M c) ↔
    liftCol (T := T) (mat := mat) (A := A) (hreaders := hreaders) M ρ e ℓ tv c =
      κ • liftCol (T := T) (mat := mat) (A := A) (hreaders := hreaders) M ρ e ℓ' tv' c := by
  have hcol : twColMat (T := T) M c =
      leftMulR (R.regAlgebra laws) (M.corner c) ⊗ₖ (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K) :=
    T.twColMat_eq_kron M c
  rw [hcol]
  refine (K.leftBent_col_smul_iff hA hT ρ u (T.doubledE Mr (LiftedLetters.readNodeE S e) hN)
    (T.doubledLabels act Mr ρ (LiftedLetters.readNodeE S e) hN (LiftedLetters.readNodeLabels e ℓ tv htv))
    (T.doubledLabels act Mr ρ (LiftedLetters.readNodeE S e) hN (LiftedLetters.readNodeLabels e ℓ' tv' htv')) rfl ν hν
    (M.corner c) κ).trans ?_
  rw [T.unitL_doubledRead_col_typedVal hA hT Mr ρ e hN ℓ tv htv,
    T.unitL_doubledRead_col_typedVal hA hT Mr ρ e hN ℓ' tv' htv']
  refine submatrix_surj_smul_iff _ _ ?_ ?_ κ <;>
    exact Function.Surjective.prodMap Function.surjective_id (Equiv.surjective _)

/-- **The column of the pair test is zero exactly when the lifted column is.** -/
theorem gadget_col_eq_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (M : MoritaLines R laws) (ρ : H) (u : List (Fin n)) {v : List (Fin n)} (e : Expr S u v)
    (hN : Mr.Good (LiftedLetters.readNodeE S e))
    (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE u)) (hν : Expr.IsOnes _ ν)
    (ℓ : Expr.Labels R.Perms readers e) (tv : TSel readers) (htv : tv.letters = v) (c : Fin M.blocks) :
    T.unitL laws mat A readers hreaders ρ (K.gadgetState Mr u e hN)
        (K.gadgetLabels (act := act) Mr ρ u e hN ν ℓ tv htv) * twColMat (T := T) M c = 0 ↔
      liftCol (T := T) (mat := mat) (A := A) (hreaders := hreaders) M ρ e ℓ tv c = 0 := by
  have h := K.gadget_col_smul_iff (act := act) (hreaders := hreaders) Mr hA hT M ρ u e hN ν hν ℓ ℓ tv tv htv htv c 0
  simp only [zero_smul] at h
  exact h

/-- **The kernel of the pair test at a column is nonzero exactly when the lifted columns are nonzero and parallel**
(Section 14: a positive cross value attains equality in the Cauchy–Schwarz inequality), when the kernel has one
nonzero value on the readings of the top label `1` (Section 15). -/
theorem gadget_kern_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (M : MoritaLines R laws) (ρ : H) (u : List (Fin n)) {v : List (Fin n)} (e : Expr S u v)
    (hN : Mr.Good (LiftedLetters.readNodeE S e))
    (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE u)) (hν : Expr.IsOnes _ ν)
    (ℓ ℓ' : Expr.Labels R.Perms readers e) (tv tv' : TSel readers) (htv : tv.letters = v) (htv' : tv'.letters = v)
    (c : Fin M.blocks)
    (hR1 : OneNonzeroValue fun (x y : {l // (twGramKernelAt R laws T mat A readers (T.liftedReader readers hreaders) M
        hA (T.rightLin_liftedReader laws readers hreaders) ρ c (K.gadgetState Mr u e hN)).top l =
          twTopLabel readers (K.gadgetState Mr u e hN) (K.gadgetLabels (act := act) Mr ρ u e hN ν ℓ' tv' htv')}) =>
      L.complexEmbedding ((twGramKernelAt R laws T mat A readers (T.liftedReader readers hreaders) M hA
        (T.rightLin_liftedReader laws readers hreaders) ρ c (K.gadgetState Mr u e hN)).kern y.1 x.1)) :
    twKernAt R laws T mat A readers (T.liftedReader readers hreaders) M ρ c (K.gadgetState Mr u e hN)
        (K.gadgetLabels (act := act) Mr ρ u e hN ν ℓ' tv' htv') (K.gadgetLabels (act := act) Mr ρ u e hN ν ℓ tv htv) ≠
        0 ↔
      liftCol (T := T) (mat := mat) (A := A) (hreaders := hreaders) M ρ e ℓ tv c ≠ 0 ∧
        ∃ κ : L.K, κ ≠ 0 ∧
          liftCol (T := T) (mat := mat) (A := A) (hreaders := hreaders) M ρ e ℓ' tv' c =
            κ • liftCol (T := T) (mat := mat) (A := A) (hreaders := hreaders) M ρ e ℓ tv c := by
  have hz0 := K.gadget_col_eq_zero_iff (act := act) (hreaders := hreaders) Mr hA hT M ρ u e hN ν hν ℓ tv htv c
  have hp := K.gadget_col_smul_iff (act := act) (hreaders := hreaders) Mr hA hT M ρ u e hN ν hν ℓ' ℓ tv' tv
    htv' htv c
  have htop := (K.top_gadgetLabels (act := act) Mr ρ u e hN ν ℓ tv htv).trans
    (K.top_gadgetLabels (act := act) Mr ρ u e hN ν ℓ' tv' htv').symm
  constructor
  · intro hk
    obtain ⟨hz, κ, hκ, hpar⟩ := LiftedLetters.twCol_smul_of_twKernAt_ne_zero (T := T) (mat := mat)
      (hreaders := hreaders) M hA ρ c (K.gadgetState Mr u e hN) (K.gadgetLabels (act := act) Mr ρ u e hN ν ℓ' tv' htv')
      (K.gadgetLabels (act := act) Mr ρ u e hN ν ℓ tv htv) htop hR1 hk
    exact ⟨fun h0 => hz (hz0.mpr h0), κ, hκ, (hp κ).mp hpar⟩
  · rintro ⟨hz, κ, hκ, hpar⟩
    exact LiftedLetters.twKernAt_ne_zero_of_twCol_smul (T := T) (mat := mat) (hreaders := hreaders) M hA ρ c
      (K.gadgetState Mr u e hN) (K.gadgetLabels (act := act) Mr ρ u e hN ν ℓ' tv' htv')
      (K.gadgetLabels (act := act) Mr ρ u e hN ν ℓ tv htv) htop (fun h0 => hz (hz0.mp h0)) hκ ((hp κ).mpr hpar)

/-- **The banks of lines of the pair test at a column** (Lemma 12.7 at the enlarged port, with Lemma 15.21): for two
readings of a node at
one right lift with one label at the root, with nonzero probe rows of their values at the column, the kernel of the pair
test at the column is nonzero exactly when the probe rows of the values at the lifts are parallel. -/
theorem gadget_kern_ne_zero_iff_mrow (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) (ρ : H) (u : List (Fin n))
    {v : List (Fin n)} (e : Expr S u v) (hN : Mr.Good (LiftedLetters.readNodeE S e))
    (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE u)) (hν : Expr.IsOnes _ ν)
    (ℓ ℓ' : Expr.Labels R.Perms readers e) (tv tv' : TSel readers) (htv : tv.letters = v) (htv' : tv'.letters = v)
    (c : Fin M.blocks) (hτ : Expr.top e ℓ = Expr.top e ℓ')
    (hl : ∀ s ∈ T.selWord readers hreaders tv (leftLift T.σ v ρ), M.isLine s.1)
    (hl' : ∀ s ∈ T.selWord readers hreaders tv' (leftLift T.σ v ρ), M.isLine s.1)
    (hx : M.prowAt (T.word u (leftLift T.σ u ρ)) (ML.mrow
      (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ e ℓ 1 1)
      (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv (leftLift T.σ v ρ) htv)
      c) ≠ 0)
    (hx' : M.prowAt (T.word u (leftLift T.σ u ρ)) (ML.mrow
      (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ e ℓ' 1 1)
      (T.selWord readers hreaders tv' (leftLift T.σ v ρ))
      (T.letters_selWord readers hreaders tv' (leftLift T.σ v ρ) htv') c) ≠ 0)
    (hR1 : OneNonzeroValue fun (x y : {l // (twGramKernelAt R laws T mat A readers (T.liftedReader readers hreaders) M
        hA (T.rightLin_liftedReader laws readers hreaders) ρ c (K.gadgetState Mr u e hN)).top l =
          twTopLabel readers (K.gadgetState Mr u e hN) (K.gadgetLabels (act := act) Mr ρ u e hN ν ℓ' tv' htv')}) =>
      L.complexEmbedding ((twGramKernelAt R laws T mat A readers (T.liftedReader readers hreaders) M hA
        (T.rightLin_liftedReader laws readers hreaders) ρ c (K.gadgetState Mr u e hN)).kern y.1 x.1)) :
    twKernAt R laws T mat A readers (T.liftedReader readers hreaders) M ρ c (K.gadgetState Mr u e hN)
        (K.gadgetLabels (act := act) Mr ρ u e hN ν ℓ' tv' htv') (K.gadgetLabels (act := act) Mr ρ u e hN ν ℓ tv htv) ≠
        0 ↔
      ∃ μ : L.K, μ ≠ 0 ∧
        M.prowAt (T.word u (leftLift T.σ u ρ)) (ML.mrow
          (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ e ℓ 1 1)
          (T.selWord readers hreaders tv (leftLift T.σ v ρ))
          (T.letters_selWord readers hreaders tv (leftLift T.σ v ρ) htv) c) =
        μ • M.prowAt (T.word u (leftLift T.σ u ρ)) (ML.mrow
          (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ e ℓ' 1 1)
          (T.selWord readers hreaders tv' (leftLift T.σ v ρ))
          (T.letters_selWord readers hreaders tv' (leftLift T.σ v ρ) htv') c) := by
  rw [K.gadget_kern_ne_zero_iff Mr hA hT M ρ u e hN ν hν ℓ ℓ' tv tv' htv htv' c hR1]
  set V := T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ e ℓ 1 1
  set V' := T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ e ℓ' 1 1
  set svt := T.selWord readers hreaders tv (leftLift T.σ v ρ)
  set svt' := T.selWord readers hreaders tv' (leftLift T.σ v ρ)
  have evt := T.letters_selWord readers hreaders tv (leftLift T.σ v ρ) htv
  have evt' := T.letters_selWord readers hreaders tv' (leftLift T.σ v ρ) htv'
  have hV : R.TwistedRL laws V (R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) := T.typedVal_twistedRL hA ρ e ℓ
  have hV' : R.TwistedRL laws V' (R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) := by
    rw [hτ]
    exact T.typedVal_twistedRL hA ρ e ℓ'
  obtain ⟨i, hi⟩ := MultLines.exists_prowAt_ne_zero hx
  have hb := ML.leftOf_of_mrowAt_ne_zero V svt evt c i hi
  obtain ⟨i', hi'⟩ := MultLines.exists_prowAt_ne_zero hx'
  have hb' := ML.leftOf_of_mrowAt_ne_zero V' svt' evt' c i' hi'
  constructor
  · rintro ⟨hz, κ, hκ, hpar⟩
    have hz' : liftCol (T := T) (mat := mat) (A := A) (hreaders := hreaders) M ρ e ℓ' tv' c ≠ 0 := by
      rw [hpar]
      exact smul_ne_zero hκ hz
    have hbb := ML.leftOf_eq_of_colM_smul V' V hV' hV svt' svt evt' evt hl' hl c _ _ hb' hb κ hpar hz'
    rw [hbb] at hb'
    obtain ⟨μ, hμ, hxμ⟩ := ML.mrow_smul_of_col V' V hV' hV svt' svt evt' evt hl' hl c _ hb' hb κ hκ hpar hx
    refine ⟨μ⁻¹, inv_ne_zero hμ, ?_⟩
    rw [hxμ, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  · rintro ⟨μ, hμ, hxμ⟩
    have hi'' : M.prowAt (T.word u (leftLift T.σ u ρ)) (ML.mrow V' svt' evt' c) i ≠ 0 := by
      intro h0
      apply hi
      rw [hxμ, Pi.smul_apply, h0, smul_zero]
    have hb'' := ML.leftOf_of_mrowAt_ne_zero V' svt' evt' c i hi''
    have hx'μ : M.prowAt (T.word u (leftLift T.σ u ρ)) (ML.mrow V' svt' evt' c) =
        μ⁻¹ • M.prowAt (T.word u (leftLift T.σ u ρ)) (ML.mrow V svt evt c) := by
      rw [hxμ, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    have hcol := ML.col_smul_of_mrow V' V hV' hV svt' svt evt' evt hl' hl c _ hb'' hb μ⁻¹ hx'μ
    refine ⟨fun h0 => hx (ML.mrowAt_eq_zero_of_col V hV svt evt hl c _ hb h0), _, ?_, hcol⟩
    have hn := ML.norm_ne svt' i.2.1.1 c (M.lineIdx svt' i.2.1.1 c hb'')
    have hn' := ML.norm_ne svt i.2.1.1 c (M.lineIdx svt i.2.1.1 c hb)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hμ) ((map_ne_zero R.conj).mpr (inv_ne_zero hμ)))
      ((map_ne_zero R.conj).mpr hn)) ((map_ne_zero R.conj).mpr hn')

/-- **The record of the pair test** at the readings `(ℓ', tv')` and `(ℓ, tv)` of a node (Section 14): the loop of
the word `W` around the kernel test of the state of the pair test, at the labels before the reversal of the mirror of
the doubled node, the edges of the mirrors reversed by the mask. -/
abbrev gadgetRecord (W : List (Fin n))
    (pos : (i : Fin (T.word W (leftLift T.σ W 1)).length) → Fin (R.readerCount ((T.word W (leftLift T.σ W 1)).get i)))
    (u : List (Fin n)) {v : List (Fin n)} (e : Expr S u v) (hN : Mr.Good (LiftedLetters.readNodeE S e))
    (hP : Mr.Good (K.gadgetState Mr u e hN)) (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE u))
    (ℓ ℓ' : Expr.Labels R.Perms readers e) (tv tv' : TSel readers) (htv : tv.letters = v) (htv' : tv'.letters = v) :
    L.K :=
  twRecord R laws T mat A readers (T.liftedReader readers hreaders)
    (K.loopS W (Mr.kernelE (K.gadgetState Mr u e hN) hP))
    (Expr.twInvAt T.σ act 1 (K.loopS W (Mr.kernelE (K.gadgetState Mr u e hN) hP))
      (loopM W (Mr.kernelE (K.gadgetState Mr u e hN) hP)
        (Mr.kernelMaskOf (K.gadgetState Mr u e hN) hP (K.gadgetMaskP u e)))
      (K.loopLS hreaders W (leftLift T.σ W 1) pos (Mr.kernelLabels T.σ act (leftLift T.σ W 1)
        (K.gadgetState Mr u e hN) hP (K.gadgetPre Mr u e hN ν (LiftedLetters.readNodeLabels e ℓ' tv' htv'))
        (K.gadgetPre Mr u e hN ν (LiftedLetters.readNodeLabels e ℓ tv htv)))))

/-- **The pair test at a reached column** (Lemma 12.7 at the enlarged port, Sections 14 and 15): the record of the
pair test enclosed in the loop of a word of line letters reaching the column is nonzero exactly when the probe rows of
the values at the lifts at the two readings are parallel, for nonzero rows of one label at the root. -/
theorem gadget_record_ne_zero_iff_mrow (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    (W : List (Fin n))
    (pos : (i : Fin (T.word W (leftLift T.σ W 1)).length) → Fin (R.readerCount ((T.word W (leftLift T.σ W 1)).get i)))
    (hline : ∀ x ∈ T.word W (leftLift T.σ W 1), M.isLine x) (c : Fin M.blocks)
    (hc : M.leftOf (selectedAt (T.word W (leftLift T.σ W 1)) pos) M.readingBlock = some c)
    (u : List (Fin n)) {v : List (Fin n)} (e : Expr S u v)
    (hN : Mr.Good (LiftedLetters.readNodeE S e)) (hP : Mr.Good (K.gadgetState Mr u e hN))
    (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE u)) (hν : Expr.IsOnes _ ν)
    (ℓ ℓ' : Expr.Labels R.Perms readers e) (tv tv' : TSel readers) (htv : tv.letters = v) (htv' : tv'.letters = v)
    (hτ : Expr.top e ℓ = Expr.top e ℓ')
    (hl : ∀ s ∈ T.selWord readers hreaders tv (leftLift T.σ v (leftLift T.σ W 1)), M.isLine s.1)
    (hl' : ∀ s ∈ T.selWord readers hreaders tv' (leftLift T.σ v (leftLift T.σ W 1)), M.isLine s.1)
    (hx : M.prowAt (T.word u (leftLift T.σ u (leftLift T.σ W 1))) (ML.mrow
      (T.typedVal laws mat A readers hreaders (leftLift T.σ u (leftLift T.σ W 1)) (leftLift T.σ W 1) e ℓ 1 1)
      (T.selWord readers hreaders tv (leftLift T.σ v (leftLift T.σ W 1)))
      (T.letters_selWord readers hreaders tv (leftLift T.σ v (leftLift T.σ W 1)) htv) c) ≠ 0)
    (hx' : M.prowAt (T.word u (leftLift T.σ u (leftLift T.σ W 1))) (ML.mrow
      (T.typedVal laws mat A readers hreaders (leftLift T.σ u (leftLift T.σ W 1)) (leftLift T.σ W 1) e ℓ' 1 1)
      (T.selWord readers hreaders tv' (leftLift T.σ v (leftLift T.σ W 1)))
      (T.letters_selWord readers hreaders tv' (leftLift T.σ v (leftLift T.σ W 1)) htv') c) ≠ 0)
    (hR1 : OneNonzeroValue fun (x y : {l // (twGramKernelAt R laws T mat A readers (T.liftedReader readers hreaders) M
        hA (T.rightLin_liftedReader laws readers hreaders) (leftLift T.σ W 1) c (K.gadgetState Mr u e hN)).top l =
          twTopLabel readers (K.gadgetState Mr u e hN)
            (K.gadgetLabels (act := act) Mr (leftLift T.σ W 1) u e hN ν ℓ' tv' htv')}) =>
      L.complexEmbedding ((twGramKernelAt R laws T mat A readers (T.liftedReader readers hreaders) M hA
        (T.rightLin_liftedReader laws readers hreaders) (leftLift T.σ W 1) c (K.gadgetState Mr u e hN)).kern
          y.1 x.1)) :
    K.gadgetRecord (act := act) (hreaders := hreaders) Mr W pos u e hN hP ν ℓ ℓ' tv tv' htv htv' ≠ 0 ↔
      ∃ μ : L.K, μ ≠ 0 ∧
        M.prowAt (T.word u (leftLift T.σ u (leftLift T.σ W 1))) (ML.mrow
          (T.typedVal laws mat A readers hreaders (leftLift T.σ u (leftLift T.σ W 1)) (leftLift T.σ W 1) e ℓ 1 1)
          (T.selWord readers hreaders tv (leftLift T.σ v (leftLift T.σ W 1)))
          (T.letters_selWord readers hreaders tv (leftLift T.σ v (leftLift T.σ W 1)) htv) c) =
        μ • M.prowAt (T.word u (leftLift T.σ u (leftLift T.σ W 1))) (ML.mrow
          (T.typedVal laws mat A readers hreaders (leftLift T.σ u (leftLift T.σ W 1)) (leftLift T.σ W 1) e ℓ' 1 1)
          (T.selWord readers hreaders tv' (leftLift T.σ v (leftLift T.σ W 1)))
          (T.letters_selWord readers hreaders tv' (leftLift T.σ v (leftLift T.σ W 1)) htv') c) := by
  unfold gadgetRecord
  rw [K.twRecord_loopKernelOf_ne_zero_iff Mr hA hT M W pos hline _ hP _ (K.gadgetMaskP_zero u e),
    K.twInvAt_gadgetPre Mr, K.twInvAt_gadgetPre Mr]
  have hD1 := K.gadget_kern_ne_zero_iff_mrow Mr hA hT ML (leftLift T.σ W 1) u e hN ν hν ℓ ℓ' tv tv' htv htv' c hτ hl
    hl' hx hx' hR1
  constructor
  · rintro ⟨c', hc', hk⟩
    rw [hc] at hc'
    obtain rfl := Option.some.inj hc'
    exact hD1.mp hk
  · intro hpar
    exact ⟨c, hc, hD1.mpr hpar⟩

/-- **The diagonal of the pair test at a reached column** (Lemma 12.7: `G(λ, λ) > 0` exactly for a nonzero row): the
record of the pair test at one reading is nonzero exactly when the probe row of the value at the lifts is. -/
theorem gadget_record_diag_ne_zero_iff (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    (W : List (Fin n))
    (pos : (i : Fin (T.word W (leftLift T.σ W 1)).length) → Fin (R.readerCount ((T.word W (leftLift T.σ W 1)).get i)))
    (hline : ∀ x ∈ T.word W (leftLift T.σ W 1), M.isLine x) (c : Fin M.blocks)
    (hc : M.leftOf (selectedAt (T.word W (leftLift T.σ W 1)) pos) M.readingBlock = some c)
    (u : List (Fin n)) {v : List (Fin n)} (e : Expr S u v)
    (hN : Mr.Good (LiftedLetters.readNodeE S e)) (hP : Mr.Good (K.gadgetState Mr u e hN))
    (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE u)) (hν : Expr.IsOnes _ ν)
    (ℓ : Expr.Labels R.Perms readers e) (tv : TSel readers) (htv : tv.letters = v)
    (hl : ∀ s ∈ T.selWord readers hreaders tv (leftLift T.σ v (leftLift T.σ W 1)), M.isLine s.1)
    (hR1 : OneNonzeroValue fun (x y : {l // (twGramKernelAt R laws T mat A readers (T.liftedReader readers hreaders) M
        hA (T.rightLin_liftedReader laws readers hreaders) (leftLift T.σ W 1) c (K.gadgetState Mr u e hN)).top l =
          twTopLabel readers (K.gadgetState Mr u e hN)
            (K.gadgetLabels (act := act) Mr (leftLift T.σ W 1) u e hN ν ℓ tv htv)}) =>
      L.complexEmbedding ((twGramKernelAt R laws T mat A readers (T.liftedReader readers hreaders) M hA
        (T.rightLin_liftedReader laws readers hreaders) (leftLift T.σ W 1) c (K.gadgetState Mr u e hN)).kern
          y.1 x.1)) :
    K.gadgetRecord (act := act) (hreaders := hreaders) Mr W pos u e hN hP ν ℓ ℓ tv tv htv htv ≠ 0 ↔
      M.prowAt (T.word u (leftLift T.σ u (leftLift T.σ W 1))) (ML.mrow
        (T.typedVal laws mat A readers hreaders (leftLift T.σ u (leftLift T.σ W 1)) (leftLift T.σ W 1) e ℓ 1 1)
        (T.selWord readers hreaders tv (leftLift T.σ v (leftLift T.σ W 1)))
        (T.letters_selWord readers hreaders tv (leftLift T.σ v (leftLift T.σ W 1)) htv) c) ≠ 0 := by
  unfold gadgetRecord
  rw [K.twRecord_loopKernelOf_ne_zero_iff Mr hA hT M W pos hline _ hP _ (K.gadgetMaskP_zero u e),
    K.twInvAt_gadgetPre Mr]
  have hK := K.gadget_kern_ne_zero_iff Mr hA hT M (leftLift T.σ W 1) u e hN ν hν ℓ ℓ tv tv htv htv c hR1
  have hcol := ML.colM_ne_zero_iff_mrowAt
    (T.typedVal laws mat A readers hreaders (leftLift T.σ u (leftLift T.σ W 1)) (leftLift T.σ W 1) e ℓ 1 1)
    (T.typedVal_twistedRL hA (leftLift T.σ W 1) e ℓ)
    (T.selWord readers hreaders tv (leftLift T.σ v (leftLift T.σ W 1)))
    (T.letters_selWord readers hreaders tv (leftLift T.σ v (leftLift T.σ W 1)) htv) hl c
  constructor
  · rintro ⟨c', hc', hk⟩
    rw [hc] at hc'
    obtain rfl := Option.some.inj hc'
    exact hcol.mp (hK.mp hk).1
  · intro hx
    refine ⟨c, hc, hK.mpr ⟨hcol.mpr hx, 1, one_ne_zero, (one_smul _ _).symm⟩⟩

end LoopCaps

end SymPlGH.Evaluation.Odd.Record
