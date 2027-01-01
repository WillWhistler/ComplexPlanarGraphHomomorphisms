module

public import SymPlGH.Paper.Section14PlusDiscLink
public import SymPlGH.Paper.Section14DiscRules
public import SymPlGH.Evaluation.Odd.Record.ProbeLines
public import SymPlGH.Evaluation.Odd.Record.Row.RowBankLifted

/-!
# The value of a disc at a station and its operator (Section 14.10, 'Positive tests'; Lemmas 14.55 and 14.56)

The value of a disc at a station, read in the coordinates of the typed words, is the value at the list `1` followed by
the station of its port (`typedVal_mul_wordStation`); two values of a disc at one station have the same operator
`𝔓_{Δ,ω}` exactly when their values in the coordinates of the typed words have the same operator `W^* W`
(`discP_eq_iff_adj_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker ComplexOrder

section Disc

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {act : H → R.Perms → R.Perms}

/-- **The value of a disc at a station in the coordinates of the typed words** is the value at the list `1` followed
by the station of its port. -/
theorem typedVal_mul_wordStation (hA : TwistLaws R A act) (ρ : H) (c : Fin M.blocks) {u v : List (Fin n)}
    (D : Expr S u v) (μ : Expr.Labels R.Perms readers D) :
    T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ D μ 1 1 *
        wordStation laws M (T.word u (leftLift T.σ u ρ)) c =
      (discValAt T laws mat A readers hreaders M ρ c D μ).submatrix
        (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv v (leftLift T.σ v ρ)))
        (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv u (leftLift T.σ u ρ))) := by
  rw [T.typedVal_one hA, wordStation,
    WordLines.passRightAct_wordPassage_view (laws := laws) T u (leftLift T.σ u ρ) (M.blockUnit c),
    Matrix.submatrix_mul_equiv]
  rfl

include laws in
/-- The complex embedding takes the operator `W^* W` over the record field to the operator of the embedding. -/
theorem map_adj_mul_self {m k : Type} [Fintype m] (W : Matrix m k L.K) :
    (R.adj W * W).map L.complexEmbedding = (W.map L.complexEmbedding)ᴴ * W.map L.complexEmbedding := by
  rw [Matrix.map_mul]
  congr 1
  ext i j
  simp [RecordDatum.adj, Matrix.conjTranspose_apply, laws.conj_embedding, RCLike.star_def]

/-- **Two values of a disc at one station have the same operator `𝔓` exactly when their values in the coordinates of
the typed words have the same operator `W^* W`.** -/
theorem discP_eq_iff_adj_mul (hA : TwistLaws R A act) (ρ : H) (c : Fin M.blocks) {u v : List (Fin n)}
    (D : Expr S u v) (μ μ' : Expr.Labels R.Perms readers D) :
    discP T laws mat A readers hreaders M ρ c D μ = discP T laws mat A readers hreaders M ρ c D μ' ↔
      R.adj (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ D μ 1 1 *
          wordStation laws M (T.word u (leftLift T.σ u ρ)) c) *
        (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ D μ 1 1 *
          wordStation laws M (T.word u (leftLift T.σ u ρ)) c) =
      R.adj (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ D μ' 1 1 *
          wordStation laws M (T.word u (leftLift T.σ u ρ)) c) *
        (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ D μ' 1 1 *
          wordStation laws M (T.word u (leftLift T.σ u ρ)) c) := by
  rw [typedVal_mul_wordStation T mat A readers hreaders hA, typedVal_mul_wordStation T mat A readers hreaders hA]
  set eU := Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv u (leftLift T.σ u ρ))
  set eV := Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv v (leftLift T.σ v ρ))
  have key : ∀ ν : Expr.Labels R.Perms readers D,
      R.adj ((discValAt T laws mat A readers hreaders M ρ c D ν).submatrix eV eU) *
          (discValAt T laws mat A readers hreaders M ρ c D ν).submatrix eV eU =
        (R.adj (discValAt T laws mat A readers hreaders M ρ c D ν) *
          discValAt T laws mat A readers hreaders M ρ c D ν).submatrix eU eU := by
    intro ν
    have : R.adj ((discValAt T laws mat A readers hreaders M ρ c D ν).submatrix eV eU) =
        (R.adj (discValAt T laws mat A readers hreaders M ρ c D ν)).submatrix eU eV := by
      ext i j; rfl
    rw [this, Matrix.submatrix_mul_equiv]
  rw [key, key]
  have hP : ∀ ν : Expr.Labels R.Perms readers D, discP T laws mat A readers hreaders M ρ c D ν =
      (R.adj (discValAt T laws mat A readers hreaders M ρ c D ν) *
        discValAt T laws mat A readers hreaders M ρ c D ν).map L.complexEmbedding := by
    intro ν
    rw [map_adj_mul_self (laws := laws)]
    rfl
  rw [hP, hP]
  constructor
  · intro h
    have h' : R.adj (discValAt T laws mat A readers hreaders M ρ c D μ) * discValAt T laws mat A readers hreaders M ρ c D μ =
        R.adj (discValAt T laws mat A readers hreaders M ρ c D μ') *
          discValAt T laws mat A readers hreaders M ρ c D μ' := by
      ext i j
      exact L.complexEmbedding.injective (congrFun (congrFun h i) j)
    rw [h']
  · intro h
    have h' := congrArg (fun X => X.submatrix eU.symm eU.symm) h
    simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h'
    rw [h']

/-- **An input list carries the station of its word at the moved lift to the station of the permuted block**: when
`α_h A_s` sends every block unit `1_c` to `1_(τ c)`, the input list in typed coordinates, from the input word at the
lift `l s` to the input word at the left lift `l`, carries the station `c` to the station `τ c`. -/
theorem twistMat_wordStation (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (u : List (Fin n))
    (h : R.Perms) (s : H) (τ : Equiv.Perm (Fin M.blocks))
    (hτ : ∀ c, (R.slotAction h * A s) *ᵥ M.blockUnit c = M.blockUnit (τ c)) (c : Fin M.blocks) :
    T.twistMat A u (leftLift T.σ u ρ) (leftLift T.σ u ρ * s) h s *
        wordStation laws M (T.word u (leftLift T.σ u ρ * s)) c =
      wordStation laws M (T.word u (leftLift T.σ u ρ)) (τ c) *
        T.twistMat A u (leftLift T.σ u ρ) (leftLift T.σ u ρ * s) h s := by
  have hψ : (R.slotAction h * A s) * R.mul = R.mul * ((R.slotAction h * A s) ⊗ₖ (R.slotAction h * A s)) :=
    R.mulHom_mul (R.slotAction_mul_eq laws h) (hA.mul_hom s)
  have hP : (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ)).c *
      ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) =
      ((1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) ⊗ₖ (R.slotAction h * A s)) *
        (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ * s)).c := by
    have hp := passesAt_wordPassageAt T.σ (T.passage laws) (storedList R A h s) s
      (fun a b' d' hbd => by rw [← hbd]; exact passesAt_twistLetter hT hA a b' d' h) u
      (leftLift T.σ u ρ * s) (leftLift T.σ u ρ) (by rw [inv_mul_cancel_left])
    exact (passesAt_iff _ _ _).mp hp
  have key := twist_passRightAct (laws := laws) hP hψ (M.blockUnit c)
  rw [hτ c] at key
  unfold LiftedLetters.twistMat
  rw [wordStation, wordStation,
    WordLines.passRightAct_wordPassage_view (laws := laws) T u (leftLift T.σ u ρ * s) (M.blockUnit c),
    WordLines.passRightAct_wordPassage_view (laws := laws) T u (leftLift T.σ u ρ) (M.blockUnit (τ c)),
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, key]

omit T in
/-- The probe rows are linear in the matrix. -/
theorem mrow_smul_matrix {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {u' v' : List (Fin R.letters)}
    (t : L.K) (X : Matrix (R.Reg × WordIdx R.letterDim v') (R.Reg × WordIdx R.letterDim u') L.K) (sv : SelWord R)
    (ev : sv.letters = v') (c : Fin M.blocks) : ML.mrow (t • X) sv ev c = t • ML.mrow X sv ev c := by
  funext p o q
  unfold MultLines.mrow MultLines.basisRow
  simp only [Matrix.smul_mulVec, ML.basisCoef_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **The value of a disc at a station and its operator determine each other up to scalars** (Section 14.10, after
Lemma 14.55: two values with the same operator differ by a scalar): for labellings of one disc with one top label,
whose values lie in the selected part of the front `tw` of line letters, the value `val_Δ(z, ω)` (`stationRow`) and the
operator `𝔓_{Δ,ω}(z)` (`discP`) are linked (`ValOpLink`). -/
theorem stationRow_valOpLink {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) (hA : TwistLaws R A act)
    (ρ : H) (c : Fin M.blocks) {u v : List (Fin n)} (D : Expr S u v) (tw : TSel readers) (hw : tw.letters = v)
    {na da : ℕ} (Inv : (Fin na → Fin da) → Prop) (μ : (Fin na → Fin da) → Expr.Labels R.Perms readers D)
    (g : R.Perms)
    (htop : ∀ z, Inv z → Expr.top D (μ z) = g)
    (hl : ∀ y ∈ T.selWord readers hreaders tw (leftLift T.σ v ρ), M.isLine y.1)
    (hsel : ∀ z, Inv z → SelectedIn laws (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ D (μ z) 1 1)
      (T.selWord readers hreaders tw (leftLift T.σ v ρ))) :
    ValOpLink (K := L.K) Inv (fun z => stationRow ML T mat A readers hreaders ρ D (μ z) tw hw c)
      (fun z => discP T laws mat A readers hreaders M ρ c D (μ z)) := by
  classical
  set sv := T.selWord readers hreaders tw (leftLift T.σ v ρ) with hsv
  have ev : sv.letters = T.word v (leftLift T.σ v ρ) := T.letters_selWord readers hreaders tw _ hw
  set St := wordStation laws M (T.word u (leftLift T.σ u ρ)) c with hSt
  set V := fun z => T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ D (μ z) 1 1 with hV
  set eU := Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv u (leftLift T.σ u ρ))
  set eV := Equiv.prodCongr (Equiv.refl R.Reg) (T.wordEquiv v (leftLift T.σ v ρ))
  have hrow : ∀ z, stationRow ML T mat A readers hreaders ρ D (μ z) tw hw c =
      ML.mrow (V z) sv (T.letters_selWord readers hreaders tw _ hw) c := fun z => by
    unfold stationRow
    exact mrow_typedVal_lin (mul_one _) ρ D (μ z) 1 1 _ _ c
  have hRL := fun z => T.typedVal_twistedRL (laws := laws) (mat := mat) (hreaders := hreaders) hA ρ D (μ z)
  have hR : ∀ z, RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u (leftLift T.σ u ρ)))
      (wordPassage (R.refPassage laws) (T.word v (leftLift T.σ v ρ))) (V z) := fun z => (hRL z).right
  have hVst : ∀ z, V z * St = (discValAt T laws mat A readers hreaders M ρ c D (μ z)).submatrix eV eU :=
    fun z => typedVal_mul_wordStation T mat A readers hreaders hA ρ c D (μ z)
  have hsubinj : ∀ X Y : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K,
      X.submatrix eV eU = Y.submatrix eV eU → X = Y := fun X Y h => by
    have h' := congrArg (fun Z => Z.submatrix eV.symm eU.symm) h
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h'
  have hP0 : ∀ z, discP T laws mat A readers hreaders M ρ c D (μ z) = 0 ↔ V z * St = 0 := by
    intro z
    rw [hVst]
    unfold discP
    rw [Matrix.conjTranspose_mul_self_eq_zero]
    constructor
    · intro h
      have : discValAt T laws mat A readers hreaders M ρ c D (μ z) = 0 := by
        ext i j; exact L.complexEmbedding.injective (by simpa using congrFun (congrFun h i) j)
      rw [this]; rfl
    · intro h
      have : discValAt T laws mat A readers hreaders M ρ c D (μ z) = 0 := hsubinj _ 0 (by rw [h]; rfl)
      rw [this]; ext i j; simp
  have hM0 : ∀ z, Inv z → (ML.mrow (V z) sv (T.letters_selWord readers hreaders tw _ hw) c = 0 ↔ V z * St = 0) := by
    intro z hz
    constructor
    · intro h
      have := station_eq_smul_of_mrow ML (hR z) (hR z) (T.letters_selWord readers hreaders tw _ hw) hl (hsel z hz)
        (hsel z hz) c 0 (by rw [h, smul_zero])
      rw [this, zero_smul]
    · intro h
      rw [← mrow_mul_wordStation ML (hR z), ← hSt, h, mrow_zero]
  refine ⟨fun z hz => ?_, fun z z' hz hz' hray => ?_, fun z z' hz hz' hPe => ?_⟩
  · simp only [hrow]
    rw [ne_eq, ne_eq, hM0 z hz, hP0 z]
  · -- same line of the rows: proportional values at the station, proportional operators
    simp only [hrow] at hray
    obtain ⟨u₀, hu₀⟩ := (projectiveRay_eq_iff L.K _ _).mp hray
    have hst := station_eq_smul_of_mrow ML (hR z) (hR z') (T.letters_selWord readers hreaders tw _ hw) hl
      (hsel z hz.1) (hsel z' hz'.1) c (u₀ : L.K) hu₀.symm
    rw [hVst, hVst] at hst
    have hX := hsubinj _ ((u₀ : L.K) • discValAt T laws mat A readers hreaders M ρ c D (μ z))
      (by rw [hst]; ext i j; simp)
    show projectiveRay ℂ (discP T laws mat A readers hreaders M ρ c D (μ z)) =
      projectiveRay ℂ (discP T laws mat A readers hreaders M ρ c D (μ z'))
    unfold discP
    rw [hX]
    have hm : ((u₀ : L.K) • discValAt T laws mat A readers hreaders M ρ c D (μ z)).map L.complexEmbedding =
        L.complexEmbedding (u₀ : L.K) • (discValAt T laws mat A readers hreaders M ρ c D (μ z)).map
          L.complexEmbedding := by
      ext i j; simp
    rw [hm, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hne : star (L.complexEmbedding (u₀ : L.K)) * L.complexEmbedding (u₀ : L.K) ≠ 0 :=
      mul_ne_zero (star_ne_zero.mpr ((map_ne_zero _).mpr u₀.ne_zero)) ((map_ne_zero _).mpr u₀.ne_zero)
    exact (projectiveRay_smul_nonzero ℂ _ hne _).symm
  · -- same operator: the values at the station are proportional (the rank-one step), so are the rows
    have hG := (discP_eq_iff_adj_mul T mat A readers hreaders hA ρ c D (μ z) (μ z')).mp hPe
    have hT := (hRL z).twisted
    have hT' := (hRL z').twisted
    have hmul := (hRL z).mul
    have hun := (hRL z).unitary
    rw [htop z hz.1] at hT hmul hun
    rw [htop z' hz'.1] at hT'
    set φ := R.slotAction g * A (nodeTwist T.σ u v ρ)
    have hφ1 : φ * R.adj φ = 1 := mul_eq_one_comm.mp hun
    have hmv := R.mulVec_prod_of_mul_eq laws hmul
    obtain ⟨τ, hτ⟩ := M.exists_blockPerm hmv hφ1 hun
    have hnz : V z * St ≠ 0 := fun h => hz.2 ((hP0 z).mpr h)
    have hmz : ML.mrow (V z) sv (T.letters_selWord readers hreaders tw _ hw) c ≠ 0 :=
      fun h => hnz ((hM0 z hz.1).mp h)
    obtain ⟨b₀, hb⟩ : ∃ b₀, M.leftOf sv c = some b₀ := by
      cases h : M.leftOf sv c with
      | none => exact absurd (ML.mrow_eq_zero_of_leftOf _ sv _ c h) hmz
      | some b₀ => exact ⟨b₀, rfl⟩
    obtain ⟨t, ht⟩ := station_smul_of_gram_eq_twisted ML (hR z) (hR z') φ (R.adj φ) hmv hφ1 τ hτ hT hT'
      (T.letters_selWord readers hreaders tw _ hw) hl (hsel z hz.1) (hsel z' hz'.1) c hb hG hnz
    have hrw : ML.mrow (V z') sv (T.letters_selWord readers hreaders tw _ hw) c =
        t • ML.mrow (V z) sv (T.letters_selWord readers hreaders tw _ hw) c := by
      rw [← mrow_mul_wordStation ML (hR z'), ← hSt, ht, mrow_smul_matrix ML, mrow_mul_wordStation ML (hR z)]
    have ht0 : t ≠ 0 := by
      intro h0
      have hnz' : V z' * St ≠ 0 := fun h => hz'.2 ((hP0 z').mpr h)
      exact hnz' ((hM0 z' hz'.1).mp (by rw [hrw, h0, zero_smul]))
    simp only [hrow]
    rw [hrw]
    exact (projectiveRay_smul_nonzero L.K t ht0 _).symm

end Disc

section Code

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} [Fintype R.Perms]

open Classical in
/-- **The direction code of a value of a disc at a station** (Lemma 14.36, the direction classes): the pair of the top
label `g` of the disc and the index of the line of its probe row `x` in an enumeration `dir` of the directions
(Lemma 14.56), in `Fin (r · |Perms|)`; the index `0` off the enumeration. -/
noncomputable def dirCodeOf {r : ℕ} (hr : 0 < r) (dir : Fin r → M.PRow) (g : R.Perms) (x : M.PRow) :
    Fin (r * Fintype.card R.Perms) :=
  finProdFinEquiv ((if h : ∃ i, dir i = lineDir L.K x then Classical.choose h else ⟨0, hr⟩),
    Fintype.equivFin R.Perms g)

/-- **Two values with directions in the enumeration have the same code exactly when they have the same top label and
the same direction.** -/
theorem dirCodeOf_eq_iff {r : ℕ} (hr : 0 < r) {dir : Fin r → M.PRow} (hinj : Function.Injective dir)
    {g g' : R.Perms} {x x' : M.PRow} (hx : lineDir L.K x ∈ Set.range dir) (hx' : lineDir L.K x' ∈ Set.range dir) :
    dirCodeOf hr dir g x = dirCodeOf hr dir g' x' ↔ g = g' ∧ lineDir L.K x = lineDir L.K x' := by
  classical
  have hsp : ∀ y, lineDir L.K y ∈ Set.range dir →
      dir (if h : ∃ i, dir i = lineDir L.K y then Classical.choose h else ⟨0, hr⟩) = lineDir L.K y := by
    intro y hy
    have h : ∃ i, dir i = lineDir L.K y := hy
    rw [dif_pos h]
    exact Classical.choose_spec h
  unfold dirCodeOf
  rw [finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq, (Fintype.equivFin R.Perms).apply_eq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by rw [← hsp x hx, ← hsp x' hx', h1]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hinj ?_, h1⟩
    rw [hsp x hx, hsp x' hx', h2]

open Classical in
/-- **The direction code without a positivity hypothesis**: as `dirCodeOf`, in `Fin ((r + 1) · |Perms|)`, the index
`r` off the enumeration. -/
noncomputable def dirCodeSucc {r : ℕ} (dir : Fin r → M.PRow) (g : R.Perms) (x : M.PRow) :
    Fin ((r + 1) * Fintype.card R.Perms) :=
  finProdFinEquiv ((if h : ∃ i, dir i = lineDir L.K x then (Classical.choose h).castSucc else Fin.last r),
    Fintype.equivFin R.Perms g)

/-- **Two values with directions in the enumeration have the same code exactly when they have the same top label and
the same direction.** -/
theorem dirCodeSucc_eq_iff {r : ℕ} {dir : Fin r → M.PRow} (hinj : Function.Injective dir)
    {g g' : R.Perms} {x x' : M.PRow} (hx : lineDir L.K x ∈ Set.range dir) (hx' : lineDir L.K x' ∈ Set.range dir) :
    dirCodeSucc dir g x = dirCodeSucc dir g' x' ↔ g = g' ∧ lineDir L.K x = lineDir L.K x' := by
  classical
  have h₁ : ∃ i, dir i = lineDir L.K x := hx
  have h₂ : ∃ i, dir i = lineDir L.K x' := hx'
  unfold dirCodeSucc
  rw [dif_pos h₁, dif_pos h₂, finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq,
    (Fintype.equivFin R.Perms).apply_eq_iff_eq]
  constructor
  · rintro ⟨e₁, e₂⟩
    refine ⟨e₂, ?_⟩
    rw [← Classical.choose_spec h₁, ← Classical.choose_spec h₂, Fin.castSucc_injective _ e₁]
  · rintro ⟨e₁, e₂⟩
    refine ⟨congrArg Fin.castSucc (hinj ?_), e₁⟩
    rw [Classical.choose_spec h₁, Classical.choose_spec h₂, e₂]

/-- **The direction code of the discs of the fold** (the map `dirCodeC` of the list of the fold): at a context, a key
of a disc and the labels of the text, the code of a value is its direction code at the top label of the disc of the
key at the labels. -/
noncomputable def dirCodeOfKeys {r : ℕ} (dir : Fin r → M.PRow) {Ctx DK : Type} {Lab : Ctx → Type}
    (topOf : (x : Ctx) → DK → Lab x → R.Perms) : (x : Ctx) → DK → Lab x → M.PRow →
      Fin ((r + 1) * Fintype.card R.Perms) :=
  fun x k ℓ w => dirCodeSucc dir (topOf x k ℓ) w

end Code

section Congruence

open SymPlGH.Evaluation.Odd.Overlap (IsGram OneNonzeroValue)
open SymPlGH.Paper.PositiveTests SymPlGH.Problem.CaiChen SymPlGH.Statement SymPlGH.Core

variable {d : ℕ} {P : Presentation d} {family : ClosedRecordFamily P} {op : Fin d → Fin d → Fin d → Fin d}
  {n : ℕ} {ι : Type} [Fintype ι] {Inv : (Fin n → Fin d) → Prop} {𝔓 : (Fin n → Fin d) → Matrix ι ι ℂ}
  {e : P.K →+* ℂ} {K : Type} [Field K] {Vs : Type} [AddCommGroup Vs] [Module K Vs]

/-- **The direction code is a label congruence of `R_{Δ,ω}`** (Lemma 14.36, the direction classes; Lemma 12.7 (b)):
when the code of a tuple is its top label and the line of its value, the top label is a label congruence, and for two
tuples with one top label the lines of their values agree exactly when their operators do. -/
theorem code_congruence (finite : (projectiveRay P.K '' family.functions (d * d)).Finite)
    (hfam : ∀ m (f : (Fin m → Fin d) → P.K), f ∈ family.functions m → PreservesRelation op (fun a => f a ≠ 0))
    (hInv : PreservesRelation op Inv) (pos : ∀ z, Inv z → IsGram (𝔓 z)) {m : ℕ}
    (Rg : RingData family (op := op) Inv 𝔓 e m) {G Q : Type} (val : (Fin n → Fin d) → Vs)
    (top : (Fin n → Fin d) → G) (code : G → Vs → Q)
    (hcode : ∀ z z', discSupport Inv 𝔓 z → discSupport Inv 𝔓 z' →
      (code (top z) (val z) = code (top z') (val z') ↔ top z = top z' ∧ lineDir K (val z) = lineDir K (val z')))
    (hlink : ∀ z z', discSupport Inv 𝔓 z → discSupport Inv 𝔓 z' → top z = top z' →
      (lineDir K (val z) = lineDir K (val z') ↔ 𝔓 z = 𝔓 z'))
    (hTop : LabelCongruence op (discSupport Inv 𝔓) top) :
    LabelCongruence op (discSupport Inv 𝔓) (fun z => code (top z) (val z)) := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  obtain ⟨t₁, l₁⟩ := (hcode a a' ha ha').mp e₁
  obtain ⟨t₂, l₂⟩ := (hcode b b' hb hb').mp e₂
  obtain ⟨t₃, l₃⟩ := (hcode c c' hc hc').mp e₃
  have p₁ := (hlink a a' ha ha' t₁).mp l₁
  have p₂ := (hlink b b' hb hb' t₂).mp l₂
  have p₃ := (hlink c c' hc hc' t₃).mp l₃
  have h := positiveTest_pair_preserved family hfam Inv hInv 𝔓 pos (ring_oneNonzeroValue finite Rg) Rg.mem Rg.ρ
    Rg.comm (ring_trace_ne_zero_iff Rg) ⟨ha.1, ha'.1, ha.2, p₁⟩ ⟨hb.1, hb'.1, hb.2, p₂⟩ ⟨hc.1, hc'.1, hc.2, p₃⟩
  have hs : discSupport Inv 𝔓 (combineTuple op a b c) := ⟨h.1, h.2.2.1⟩
  have hs' : discSupport Inv 𝔓 (combineTuple op a' b' c') := ⟨h.2.1, h.2.2.2 ▸ h.2.2.1⟩
  have ht := hTop a b c a' b' c' ha hb hc ha' hb' hc' t₁ t₂ t₃
  exact (hcode _ _ hs hs').mpr ⟨ht, (hlink _ _ hs hs' ht).mpr h.2.2.2⟩

/-- **The link for tuples of one top label** from the links on the sets of one top label: two tuples of `R_{Δ,ω}`
with one top label have the same line of their values exactly when they have the same operator. -/
theorem link_of_valOpLink (finite : (projectiveRay P.K '' family.functions (d * d)).Finite)
    (pos : ∀ z, Inv z → IsGram (𝔓 z)) {m : ℕ} (Rg : RingData family (op := op) Inv 𝔓 e m) {G : Type}
    (val : (Fin n → Fin d) → Vs) (top : (Fin n → Fin d) → G)
    (hL : ∀ g, ValOpLink (K := K) (fun z => Inv z ∧ top z = g) val 𝔓) :
    ∀ z z', discSupport Inv 𝔓 z → discSupport Inv 𝔓 z' → top z = top z' →
      (lineDir K (val z) = lineDir K (val z') ↔ 𝔓 z = 𝔓 z') := by
  intro z z' hz hz' ht
  have sz : discSupport (fun w => Inv w ∧ top w = top z) 𝔓 z := ⟨⟨hz.1, rfl⟩, hz.2⟩
  have sz' : discSupport (fun w => Inv w ∧ top w = top z) 𝔓 z' := ⟨⟨hz'.1, ht.symm⟩, hz'.2⟩
  rw [lineDir_eq_iff]
  exact ⟨fun h => discP_eq_of_ray_eq finite pos Rg hz hz' ((hL (top z)).fwd z z' sz sz' h),
    (hL (top z)).bwd z z' sz sz'⟩

end Congruence

end SymPlGH.Paper.Section14Record
