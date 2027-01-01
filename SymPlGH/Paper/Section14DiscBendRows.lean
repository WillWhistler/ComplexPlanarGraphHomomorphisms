module

public import SymPlGH.Evaluation.Odd.Record.LiftedStripNestRows

/-!
# The rows of a bend in the fixed unit vectors (Section 14.10, Rule 3)

A map `Q` between words of line letters that commutes with both actions of `𝒩` (left linear: twisted by `1`; right
linear) is, at a station `c` and between two selected words whose matchings agree at `c`, a scalar in the fixed unit
vectors of the simple bimodules: its row between the lines of the two words at the block `(b, c)` is one constant
`κ`, read at the zero indices of the matrix units (`bendConst`), times the delta of the indices.

* `basisRow_selAt`: the projection of a selected word keeps the coordinates of that word only;
* `sum_basisRow_bend`: the row of such a map, summed against coordinates carried by the input selected word, is `κ`
  times the coordinate of the line;
* `mrow_bend`: **a map commuting with both actions after a value projected to a selected word multiplies the value at
  the station by `κ`**: `mrow (Q (P_{sv'} V)) sv c = κ • mrow V sv' c`;
* `image_bendLine`: the image of the line of the input word at the zero indices is `κ` times the line of the output
  word, so `κ ≠ 0` exactly when that image is not zero (`bendConst_ne_zero_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Bend

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The projection of a selected word keeps the coordinates of that word only.** -/
theorem basisRow_selAt {u v : List (Fin R.letters)} (s : SelOver R v)
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (p : M.BasisIdx u)
    (r : M.BasisIdx v) :
    ML.basisRow (R.selAt laws v (R.posOf s.1) * X) p r = if r.1 = s then ML.basisRow X p r else 0 := by
  unfold MultLines.basisRow
  rw [← Matrix.mulVec_mulVec, ML.image_basisVec X p, ML.selAt_sum_basis, ML.basisCoef_sum, ← ML.image_basisVec X p]
  rfl

/-- **The constant of a bend** at the station `c`: the row of `Q` from the line of the input selected word `sv'` at
the block `(b, c)` to the line of the output selected word `sv` there, both at the zero indices of the matrix units. -/
def bendConst {v' v : List (Fin R.letters)}
    (Q : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v') L.K) (sv' sv : SelWord R)
    (ev' : sv'.letters = v') (ev : sv.letters = v) (b c : Fin M.blocks) (hb' : M.leftOf sv' c = some b)
    (hb : M.leftOf sv c = some b) : L.K :=
  ML.basisRow Q ⟨⟨sv', ev'⟩, b, c, M.lineIdx sv' b c hb', ⟨0, hsize b⟩, ⟨0, hsize c⟩⟩
    ⟨⟨sv, ev⟩, b, c, M.lineIdx sv b c hb, ⟨0, hsize b⟩, ⟨0, hsize c⟩⟩

variable {v' v : List (Fin R.letters)} {Q : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v') L.K}

/-- The row of a map commuting with both actions between the two lines at any indices of the matrix units is the
constant at the zero indices. -/
theorem basisRow_bend_line (hQl : R.TwistedBy laws 1 Q)
    (hQr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) v') (wordPassage (R.refPassage laws) v) Q)
    (sv' sv : SelWord R) (ev' : sv'.letters = v') (ev : sv.letters = v) (b c : Fin M.blocks)
    (hb' : M.leftOf sv' c = some b) (hb : M.leftOf sv c = some b) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    ML.basisRow Q ⟨⟨sv', ev'⟩, b, c, M.lineIdx sv' b c hb', j, k⟩ ⟨⟨sv, ev⟩, b, c, M.lineIdx sv b c hb, j, k⟩ =
      bendConst ML Q sv' sv ev' ev b c hb' hb := by
  rw [← ML.basisRow_leftLin_indep Q hQl _ _ b c c _ _ j ⟨0, hsize b⟩ k k,
    ← ML.basisRow_rightLin_indep Q hQr _ _ b b c _ _ ⟨0, hsize b⟩ ⟨0, hsize b⟩ k ⟨0, hsize c⟩]
  rfl

/-- The row of a map commuting with both actions vanishes from every other index of the input selected word. -/
theorem basisRow_bend_off (hQl : R.TwistedBy laws 1 Q)
    (hQr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) v') (wordPassage (R.refPassage laws) v) Q)
    (sv' sv : SelWord R) (ev' : sv'.letters = v') (ev : sv.letters = v) (hl' : ∀ s ∈ sv', M.isLine s.1)
    (b c : Fin M.blocks) (hb' : M.leftOf sv' c = some b) (hb : M.leftOf sv c = some b) (j : Fin (M.size b))
    (k : Fin (M.size c)) (b₂ c₂ : Fin M.blocks) (ι₂ : M.MIdx sv' b₂ c₂) (j₂ : Fin (M.size b₂)) (k₂ : Fin (M.size c₂))
    (hne : (⟨⟨sv', ev'⟩, b₂, c₂, ι₂, j₂, k₂⟩ : M.BasisIdx v') ≠ ⟨⟨sv', ev'⟩, b, c, M.lineIdx sv' b c hb', j, k⟩) :
    ML.basisRow Q ⟨⟨sv', ev'⟩, b₂, c₂, ι₂, j₂, k₂⟩ ⟨⟨sv, ev⟩, b, c, M.lineIdx sv b c hb, j, k⟩ = 0 := by
  by_contra h0
  obtain ⟨hbb, hjj⟩ := ML.basisRow_leftLin_proj Q hQl _ _ h0
  rw [ML.basisRow_rightProj hQr] at h0
  have hr := left_ne_zero_of_mul h0
  unfold MoritaLines.rightProj at hr
  simp only at hbb hjj hr
  subst hbb
  split_ifs at hr with hcc hkk
  · subst hcc
    simp only at hjj hkk
    subst hjj hkk
    have := M.midx_subsingleton sv' hl' b₂ c₂
    exact hne (by rw [Subsingleton.elim ι₂ (M.lineIdx sv' b₂ c₂ hb')])
  · exact hr rfl
  · exact hr rfl

/-- **The row of a bend against the coordinates of its input selected word** is the constant times the coordinate of
the line. -/
theorem sum_basisRow_bend (hQl : R.TwistedBy laws 1 Q)
    (hQr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) v') (wordPassage (R.refPassage laws) v) Q)
    (sv' sv : SelWord R) (ev' : sv'.letters = v') (ev : sv.letters = v) (hl' : ∀ s ∈ sv', M.isLine s.1)
    (b c : Fin M.blocks) (hb' : M.leftOf sv' c = some b) (hb : M.leftOf sv c = some b) (j : Fin (M.size b))
    (k : Fin (M.size c)) (G : M.BasisIdx v' → L.K) :
    ∑ r : M.BasisIdx v', ML.basisRow Q r ⟨⟨sv, ev⟩, b, c, M.lineIdx sv b c hb, j, k⟩ *
        (if r.1 = ⟨sv', ev'⟩ then G r else 0) =
      bendConst ML Q sv' sv ev' ev b c hb' hb * G ⟨⟨sv', ev'⟩, b, c, M.lineIdx sv' b c hb', j, k⟩ := by
  rw [Finset.sum_eq_single ⟨⟨sv', ev'⟩, b, c, M.lineIdx sv' b c hb', j, k⟩]
  · rw [basisRow_bend_line ML hQl hQr]
    exact congrArg _ (dif_pos rfl)
  · rintro ⟨s₂, b₂, c₂, ι₂, j₂, k₂⟩ _ hne
    by_cases hs : s₂ = ⟨sv', ev'⟩
    · subst hs
      rw [basisRow_bend_off ML hQl hQr sv' sv ev' ev hl' b c hb' hb j k b₂ c₂ ι₂ j₂ k₂ hne, zero_mul]
    · exact mul_eq_zero_of_right _ (dif_neg hs)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **A bend after a projected value** (Rule 3): a map `Q` commuting with both actions of `𝒩`, after a value `V`
projected to the input selected word `sv'`, multiplies the value at the station `c` by the constant of the bend, when
the matchings of `sv'` and of the output selected word `sv` agree at `c`. -/
theorem mrow_bend {u : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v') (R.Reg × WordIdx R.letterDim u) L.K) (hQl : R.TwistedBy laws 1 Q)
    (hQr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) v') (wordPassage (R.refPassage laws) v) Q)
    (sv' sv : SelWord R) (ev' : sv'.letters = v') (ev : sv.letters = v) (hl' : ∀ s ∈ sv', M.isLine s.1)
    (b c : Fin M.blocks) (hb' : M.leftOf sv' c = some b) (hb : M.leftOf sv c = some b) :
    ML.mrow (Q * (R.selAt laws v' (R.posOf sv') * V)) sv ev c =
      bendConst ML Q sv' sv ev' ev b c hb' hb • ML.mrow V sv' ev' c := by
  rw [ML.mrow_mul]
  funext ⟨w, p⟩ o q
  unfold MoritaLines.compP
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hw : w = u
  · subst hw
    have hl : ∀ r : M.BasisIdx v', ML.lmatM (R.selAt laws v' (R.posOf sv') * V) ⟨w, p⟩ ⟨v', r⟩ =
        if r.1 = ⟨sv', ev'⟩ then ML.basisRow V p r else 0 := fun r => by
      rw [ML.lmatM_mk]
      exact basisRow_selAt ML ⟨sv', ev'⟩ V p r
    simp only [hl, ML.mrow_mk]
    obtain ⟨ob, oj⟩ := o
    obtain ⟨qc, qk⟩ := q
    by_cases hq : qc = c
    · subst hq
      simp only [↓reduceIte]
      by_cases hob : M.leftOf sv qc = some ob
      · obtain rfl : b = ob := Option.some.inj (hb.symm.trans hob)
        simp only [hob, hb', ↓reduceDIte]
        exact sum_basisRow_bend ML hQl hQr sv' sv ev' ev hl' b qc hb' hob oj qk (ML.basisRow V p)
      · have hob' : ¬ M.leftOf sv' qc = some ob := by rw [hb']; rw [hb] at hob; exact hob
        simp only [hob, hob', ↓reduceDIte, zero_mul, Finset.sum_const_zero, mul_zero]
    · simp only [hq, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
  · rw [ML.mrow_other _ _ _ _ _ hw, mul_zero]
    refine Finset.sum_eq_zero fun r _ => ?_
    unfold MultLines.lmatM
    simp only [hw, ↓reduceDIte, mul_zero]

/-- **The image of the line of the input word** at the zero indices under a map commuting with both actions, read in
the output selected word, is the constant of the bend times the line of the output word there. -/
theorem image_bendLine (hQl : R.TwistedBy laws 1 Q)
    (hQr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) v') (wordPassage (R.refPassage laws) v) Q)
    (sv' sv : SelWord R) (ev' : sv'.letters = v') (ev : sv.letters = v) (hl : ∀ s ∈ sv, M.isLine s.1)
    (b c : Fin M.blocks) (hb' : M.leftOf sv' c = some b) (hb : M.leftOf sv c = some b) :
    R.selAt laws v (R.posOf sv) *ᵥ
        (Q *ᵥ M.basisVec hsize ⟨⟨sv', ev'⟩, b, c, M.lineIdx sv' b c hb', ⟨0, hsize b⟩, ⟨0, hsize c⟩⟩) =
      bendConst ML Q sv' sv ev' ev b c hb' hb •
        M.basisVec hsize ⟨⟨sv, ev⟩, b, c, M.lineIdx sv b c hb, ⟨0, hsize b⟩, ⟨0, hsize c⟩⟩ := by
  rw [ML.image_basisVec, ML.selAt_sum_basis (s := ⟨sv, ev⟩),
    Finset.sum_eq_single ⟨⟨sv, ev⟩, b, c, M.lineIdx sv b c hb, ⟨0, hsize b⟩, ⟨0, hsize c⟩⟩]
  · exact congrArg (· • _) (dif_pos rfl)
  · rintro ⟨s₂, b₂, c₂, ι₂, j₂, k₂⟩ _ hne
    by_cases hs : s₂ = ⟨sv, ev⟩
    · subst hs
      have h0 : ML.basisRow Q ⟨⟨sv', ev'⟩, b, c, M.lineIdx sv' b c hb', ⟨0, hsize b⟩, ⟨0, hsize c⟩⟩
          ⟨⟨sv, ev⟩, b₂, c₂, ι₂, j₂, k₂⟩ = 0 := by
        by_contra h0
        obtain ⟨hbb, hjj⟩ := ML.basisRow_leftLin_proj Q hQl _ _ h0
        rw [ML.basisRow_rightProj hQr] at h0
        have hr := left_ne_zero_of_mul h0
        unfold MoritaLines.rightProj at hr
        simp only at hbb hjj hr
        subst hbb
        split_ifs at hr with hcc hkk
        · subst hcc
          simp only at hjj hkk
          subst hjj hkk
          have := M.midx_subsingleton sv hl b c
          exact hne (by rw [Subsingleton.elim ι₂ (M.lineIdx sv b c hb)])
        · exact hr rfl
        · exact hr rfl
      simp only [↓reduceIte, h0, zero_smul]
    · simp only [hs, ↓reduceIte, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The constant of a bend is not zero exactly when the image of the line**, read in the output selected word, is
not zero. -/
theorem bendConst_ne_zero_iff (hQl : R.TwistedBy laws 1 Q)
    (hQr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) v') (wordPassage (R.refPassage laws) v) Q)
    (sv' sv : SelWord R) (ev' : sv'.letters = v') (ev : sv.letters = v) (hl : ∀ s ∈ sv, M.isLine s.1)
    (b c : Fin M.blocks) (hb' : M.leftOf sv' c = some b) (hb : M.leftOf sv c = some b) :
    bendConst ML Q sv' sv ev' ev b c hb' hb ≠ 0 ↔
      R.selAt laws v (R.posOf sv) *ᵥ
        (Q *ᵥ M.basisVec hsize ⟨⟨sv', ev'⟩, b, c, M.lineIdx sv' b c hb', ⟨0, hsize b⟩, ⟨0, hsize c⟩⟩) ≠ 0 := by
  rw [image_bendLine ML hQl hQr sv' sv ev' ev hl b c hb' hb]
  set q₀ : M.BasisIdx v := ⟨⟨sv, ev⟩, b, c, M.lineIdx sv b c hb, ⟨0, hsize b⟩, ⟨0, hsize c⟩⟩
  have hv : M.basisVec hsize q₀ ≠ 0 := fun h => by
    have := ML.basisCoef_basisVec q₀ q₀
    rw [h] at this
    unfold MultLines.basisCoef at this
    simp [RecordDatum.inner] at this
  constructor
  · intro hk h
    exact hv ((smul_eq_zero.mp h).resolve_left hk)
  · intro h hk
    exact h (by rw [hk, zero_smul])

/-! ## Identity rows and tensor steps at the zero indices -/

/-- **The probe row of an identity sits on its own selected word.** -/
theorem mrow_one_sel {w : List (Fin R.letters)} (sw : SelWord R) (ew : sw.letters = w) (c : Fin M.blocks)
    (r : M.BasisIdx w) (o q : M.UnitIdx)
    (h : ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) sw ew c ⟨w, r⟩ o q
      ≠ 0) : r.1 = ⟨sw, ew⟩ := by
  rw [ML.mrow_mk] at h
  split_ifs at h with hq hb
  · unfold MultLines.basisRow at h
    rw [Matrix.one_mulVec, ML.basisCoef_basisVec] at h
    split_ifs at h with he
    · rw [he]
    · exact absurd rfl h
  · exact absurd rfl h
  · exact absurd rfl h

/-- **The probe row of an identity on its own line** at the indices of the line is one. -/
theorem mrow_one_self {w : List (Fin R.letters)} (sw : SelWord R) (ew : sw.letters = w) (b c : Fin M.blocks)
    (hb : M.leftOf sw c = some b) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) sw ew c
      ⟨w, ⟨⟨sw, ew⟩, b, c, M.lineIdx sw b c hb, j, k⟩⟩ ⟨b, j⟩ ⟨c, k⟩ = 1 := by
  rw [ML.mrow_mk]
  simp only [↓reduceIte, hb, ↓reduceDIte]
  unfold MultLines.basisRow
  rw [Matrix.one_mulVec, ML.basisCoef_basisVec, if_pos rfl]

/-- **A tensor step with a left-linear second factor at the zero index of the middle block**: the contraction over
the middle block reduces to the zero index there. -/
theorem tensP_leftLin {u₁ u₂ w₂ : List (Fin R.letters)} (c₁ : Fin M.blocks) (X₁ : M.PRow)
    (V₂ : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × WordIdx R.letterDim u₂) L.K) (hV₂ : R.TwistedBy laws 1 V₂)
    (sv₂ : SelWord R) (ev₂ : sv₂.letters = w₂) (c : Fin M.blocks) (s₁ : SelOver R u₁) (s₂ : SelOver R u₂)
    (b c' : Fin M.blocks) (ι₁ : M.MIdx s₁.1 b c₁) (ι₂ : M.MIdx s₂.1 c₁ c') (j : Fin (M.size b))
    (k : Fin (M.size c')) (o q : M.UnitIdx) :
    M.tensP hsize u₁ u₂ c₁ X₁ (ML.mrow V₂ sv₂ ev₂ c) ⟨u₁ ++ u₂, M.basisOfPair ⟨s₁, s₂, b, c₁, c', ι₁, ι₂, j, k⟩⟩ o q =
      X₁ ⟨u₁, ⟨s₁, b, c₁, ι₁, j, ⟨0, hsize c₁⟩⟩⟩ o ⟨c₁, ⟨0, hsize c₁⟩⟩ *
        ML.mrow V₂ sv₂ ev₂ c ⟨u₂, ⟨s₂, c₁, c', ι₂, ⟨0, hsize c₁⟩, k⟩⟩ ⟨c₁, ⟨0, hsize c₁⟩⟩ q := by
  rw [MultLines.tensP_pair (hsize := hsize), Finset.sum_eq_single ⟨0, hsize c₁⟩]
  · rfl
  · intro m _ hm
    have h0 : ML.mrow V₂ sv₂ ev₂ c ⟨u₂, ⟨s₂, c₁, c', ι₂, ⟨0, hsize c₁⟩, k⟩⟩ ⟨c₁, m⟩ q = 0 := by
      rw [ML.mrow_mk]
      split_ifs with hq hb
      · by_contra h0
        obtain ⟨_, hj⟩ := ML.basisRow_leftLin_proj V₂ hV₂ _ _ h0
        exact hm hj.symm
      · rfl
      · rfl
    exact mul_eq_zero_of_right _ h0
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The probe row of an identity: the indicator of the line of its selected word. -/
theorem mrow_one_apply {w : List (Fin R.letters)} (sw : SelWord R) (ew : sw.letters = w) (c : Fin M.blocks)
    (r : M.BasisIdx w) (o q : M.UnitIdx) :
    ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) sw ew c ⟨w, r⟩ o q =
      if hq : q.1 = c then
        (if hb : M.leftOf sw q.1 = some o.1 then
          (if r = ⟨⟨sw, ew⟩, o.1, q.1, M.lineIdx sw o.1 q.1 hb, o.2, q.2⟩ then 1 else 0) else 0) else 0 := by
  rw [ML.mrow_mk]
  unfold MultLines.basisRow
  simp only [Matrix.one_mulVec, ML.basisCoef_basisVec]
  split_ifs <;> rfl

/-- **A tensor step with an identity on the left**, at an input whose left part is on the line of the identity:
the row of the second factor at the left index `0` of the middle block. -/
theorem tensP_one_left {u₁ u₂ : List (Fin R.letters)} (s₁ : SelWord R) (e₁ : s₁.letters = u₁) (c₁ : Fin M.blocks)
    (X₂ : M.PRow) (t₂ : SelOver R u₂) (b c' : Fin M.blocks) (hb : M.leftOf s₁ c₁ = some b)
    (ι₂ : M.MIdx t₂.1 c₁ c') (k : Fin (M.size c')) (q : M.UnitIdx) :
    M.tensP hsize u₁ u₂ c₁ (ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × WordIdx R.letterDim u₁) L.K)
        s₁ e₁ c₁) X₂ ⟨u₁ ++ u₂, M.basisOfPair ⟨⟨s₁, e₁⟩, t₂, b, c₁, c', M.lineIdx s₁ b c₁ hb, ι₂, ⟨0, hsize b⟩, k⟩⟩
        ⟨b, ⟨0, hsize b⟩⟩ q =
      X₂ ⟨u₂, ⟨t₂, c₁, c', ι₂, ⟨0, hsize c₁⟩, k⟩⟩ ⟨c₁, ⟨0, hsize c₁⟩⟩ q := by
  rw [MultLines.tensP_pair (hsize := hsize), Finset.sum_eq_single ⟨0, hsize c₁⟩]
  · unfold MoritaLines.pairLeft MoritaLines.pairRight
    rw [mrow_one_self ML s₁ e₁ b c₁ hb, one_mul]
  · intro m _ hm
    unfold MoritaLines.pairLeft
    rw [mrow_one_apply]
    simp only [↓reduceDIte, hb]
    rw [ite_eq_right_iff.mpr, zero_mul]
    intro h
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at h
    exact absurd h.symm hm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A tensor step with an identity on the left vanishes at an input whose left part is on another selected word. -/
theorem tensP_one_left_off {u₁ u₂ : List (Fin R.letters)} (s₁ : SelWord R) (e₁ : s₁.letters = u₁) (c₁ : Fin M.blocks)
    (X₂ : M.PRow) (x : M.BasisPair u₁ u₂) (hx : x.1 ≠ ⟨s₁, e₁⟩) (o q : M.UnitIdx) :
    M.tensP hsize u₁ u₂ c₁ (ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × WordIdx R.letterDim u₁) L.K)
        s₁ e₁ c₁) X₂ ⟨u₁ ++ u₂, M.basisOfPair x⟩ o q = 0 := by
  rw [MultLines.tensP_pair (hsize := hsize)]
  refine Finset.sum_eq_zero fun m _ => ?_
  have h0 : ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × WordIdx R.letterDim u₁) L.K) s₁ e₁ c₁
      ⟨u₁, M.pairLeft x ⟨0, hsize _⟩⟩ o ⟨c₁, m⟩ = 0 := by
    by_contra h
    exact hx (mrow_one_sel ML s₁ e₁ c₁ _ o _ h)
  rw [h0, zero_mul]

/-- **A tensor step with an identity on the right**, at an input whose right part is on the line of the identity:
the row of the first factor at the right index `0` of the middle block. -/
theorem tensP_one_right {u₁ u₂ : List (Fin R.letters)} (X₁ : M.PRow) (s₂ : SelWord R) (e₂ : s₂.letters = u₂)
    (c₁ c : Fin M.blocks) (t₁ : SelOver R u₁) (b : Fin M.blocks) (hc : M.leftOf s₂ c = some c₁)
    (ι₁ : M.MIdx t₁.1 b c₁) (j : Fin (M.size b)) (o : M.UnitIdx) :
    M.tensP hsize u₁ u₂ c₁ X₁ (ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × WordIdx R.letterDim u₂) L.K)
        s₂ e₂ c) ⟨u₁ ++ u₂, M.basisOfPair ⟨t₁, ⟨s₂, e₂⟩, b, c₁, c, ι₁, M.lineIdx s₂ c₁ c hc, j, ⟨0, hsize c⟩⟩⟩
        o ⟨c, ⟨0, hsize c⟩⟩ =
      X₁ ⟨u₁, ⟨t₁, b, c₁, ι₁, j, ⟨0, hsize c₁⟩⟩⟩ o ⟨c₁, ⟨0, hsize c₁⟩⟩ := by
  rw [MultLines.tensP_pair (hsize := hsize), Finset.sum_eq_single ⟨0, hsize c₁⟩]
  · unfold MoritaLines.pairLeft MoritaLines.pairRight
    rw [mrow_one_self ML s₂ e₂ c₁ c hc, mul_one]
  · intro m _ hm
    unfold MoritaLines.pairRight
    rw [mrow_one_apply]
    simp only [↓reduceDIte, hc]
    rw [ite_eq_right_iff.mpr, mul_zero]
    intro h
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at h
    exact absurd h.1.symm hm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A tensor step with an identity on the right vanishes at an input whose right part is on another selected word. -/
theorem tensP_one_right_off {u₁ u₂ : List (Fin R.letters)} (X₁ : M.PRow) (s₂ : SelWord R) (e₂ : s₂.letters = u₂)
    (c₁ c : Fin M.blocks) (x : M.BasisPair u₁ u₂) (hx : x.2.1 ≠ ⟨s₂, e₂⟩) (o q : M.UnitIdx) :
    M.tensP hsize u₁ u₂ c₁ X₁ (ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × WordIdx R.letterDim u₂) L.K)
        s₂ e₂ c) ⟨u₁ ++ u₂, M.basisOfPair x⟩ o q = 0 := by
  rw [MultLines.tensP_pair (hsize := hsize)]
  refine Finset.sum_eq_zero fun m _ => ?_
  have h0 : ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × WordIdx R.letterDim u₂) L.K) s₂ e₂ c
      ⟨u₂, M.pairRight x ⟨0, hsize _⟩⟩ ⟨c₁, m⟩ q = 0 := by
    by_contra h
    exact hx (mrow_one_sel ML s₂ e₂ c _ _ q h)
  rw [h0, mul_zero]

theorem mrow_one_congr {w w' : List (Fin R.letters)} (hw : w = w') (sw : SelWord R) (ew : sw.letters = w)
    (ew' : sw.letters = w') (c : Fin M.blocks) :
    ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) sw ew c =
      ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim w') (R.Reg × WordIdx R.letterDim w') L.K) sw ew' c := by
  subst hw
  rfl

/-- **The row of a matrix into a line is its probe row** at the selected word of the line. -/
theorem basisRow_eq_mrow {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (p : M.BasisIdx u)
    (s : SelWord R) (e : s.letters = v) (hl : ∀ x ∈ s, M.isLine x.1) (b c : Fin M.blocks) (ι : M.MIdx s b c)
    (j : Fin (M.size b)) (k : Fin (M.size c)) :
    ML.basisRow V p ⟨⟨s, e⟩, b, c, ι, j, k⟩ = ML.mrow V s e c ⟨u, p⟩ ⟨b, j⟩ ⟨c, k⟩ := by
  have hb : M.leftOf s c = some b := (M.leftOf_eq_some_iff s b c).mpr ⟨ι, M.leftIdx_of_isLine s hl b c ι⟩
  rw [ML.mrow_mk]
  simp only [↓reduceIte, hb, ↓reduceDIte]
  have := M.midx_subsingleton s hl b c
  rw [Subsingleton.elim ι (M.lineIdx s b c hb)]

/-- **The support of a map commuting with both actions from a line at the zero indices**: its row vanishes into
every index at other blocks or other indices of the matrix units. -/
theorem basisRow_bend_supp {v' v : List (Fin R.letters)}
    {Q : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v') L.K} (hQl : R.TwistedBy laws 1 Q)
    (hQr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) v') (wordPassage (R.refPassage laws) v) Q)
    (s : SelOver R v') (b c : Fin M.blocks) (ι : M.MIdx s.1 b c) (t : SelOver R v) (b' c' : Fin M.blocks)
    (ι' : M.MIdx t.1 b' c') (j : Fin (M.size b')) (k : Fin (M.size c'))
    (h : ML.basisRow Q ⟨s, b, c, ι, ⟨0, hsize b⟩, ⟨0, hsize c⟩⟩ ⟨t, b', c', ι', j, k⟩ ≠ 0) :
    ∃ (hb : b = b') (hc : c = c'), (hb ▸ (⟨0, hsize b⟩ : Fin (M.size b))) = j ∧
      (hc ▸ (⟨0, hsize c⟩ : Fin (M.size c))) = k := by
  obtain ⟨hbb, hjj⟩ := ML.basisRow_leftLin_proj Q hQl _ _ h
  rw [ML.basisRow_rightProj hQr] at h
  have hr := left_ne_zero_of_mul h
  unfold MoritaLines.rightProj at hr
  simp only at hbb hjj hr
  split_ifs at hr with hcc hkk
  · exact ⟨hbb, hcc, hjj, hkk⟩
  · exact absurd rfl hr
  · exact absurd rfl hr

/-- **The support of a map commuting with both actions into a line at the zero indices.** -/
theorem basisRow_bend_supp' {v' v : List (Fin R.letters)}
    {Q : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v') L.K} (hQl : R.TwistedBy laws 1 Q)
    (hQr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) v') (wordPassage (R.refPassage laws) v) Q)
    (s : SelOver R v') (b' c' : Fin M.blocks) (ι' : M.MIdx s.1 b' c') (j : Fin (M.size b')) (k : Fin (M.size c'))
    (t : SelOver R v) (b c : Fin M.blocks) (ι : M.MIdx t.1 b c)
    (h : ML.basisRow Q ⟨s, b', c', ι', j, k⟩ ⟨t, b, c, ι, ⟨0, hsize b⟩, ⟨0, hsize c⟩⟩ ≠ 0) :
    ∃ (hb : b' = b) (hc : c' = c), (hb ▸ j) = ⟨0, hsize b⟩ ∧ (hc ▸ k) = ⟨0, hsize c⟩ := by
  obtain ⟨hbb, hjj⟩ := ML.basisRow_leftLin_proj Q hQl _ _ h
  rw [ML.basisRow_rightProj hQr] at h
  have hr := left_ne_zero_of_mul h
  unfold MoritaLines.rightProj at hr
  simp only at hbb hjj hr
  split_ifs at hr with hcc hkk
  · exact ⟨hbb, hcc, hjj, hkk⟩
  · exact absurd rfl hr
  · exact absurd rfl hr

/-- A tensor step with an identity on the left vanishes at an input whose middle block is not the column of the
identity. -/
theorem tensP_one_left_offMid {u₁ u₂ : List (Fin R.letters)} (s₁ : SelWord R) (e₁ : s₁.letters = u₁)
    (c₁ : Fin M.blocks) (X₂ : M.PRow) (x : M.BasisPair u₁ u₂) (hx : x.2.2.2.1 ≠ c₁) (o q : M.UnitIdx) :
    M.tensP hsize u₁ u₂ c₁ (ML.mrow (1 : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × WordIdx R.letterDim u₁) L.K)
        s₁ e₁ c₁) X₂ ⟨u₁ ++ u₂, M.basisOfPair x⟩ o q = 0 := by
  rw [MultLines.tensP_pair (hsize := hsize)]
  refine Finset.sum_eq_zero fun m _ => ?_
  refine mul_eq_zero_of_left ?_ _
  rw [mrow_one_apply]
  split_ifs with hq hb he
  · exfalso
    exact hx (congrArg (fun r : M.BasisIdx u₁ => r.2.2.1) he)
  · rfl
  · rfl
  · rfl

/-- **A bend after a projected value vanishes at a station where the matchings disagree.** -/
theorem mrow_bend_off {v' v u : List (Fin R.letters)}
    {Q : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v') L.K}
    (V : Matrix (R.Reg × WordIdx R.letterDim v') (R.Reg × WordIdx R.letterDim u) L.K) (hQl : R.TwistedBy laws 1 Q)
    (hQr : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) v') (wordPassage (R.refPassage laws) v) Q)
    (sv' sv : SelWord R) (ev' : sv'.letters = v') (ev : sv.letters = v) (hl' : ∀ s ∈ sv', M.isLine s.1)
    (c : Fin M.blocks) (hne : M.leftOf sv c ≠ M.leftOf sv' c) :
    ML.mrow (Q * (R.selAt laws v' (R.posOf sv') * V)) sv ev c = 0 := by
  rw [ML.mrow_mul]
  funext ⟨w, p⟩ o q
  unfold MoritaLines.compP
  simp only [Pi.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hw : w = u
  · subst hw
    rw [ML.lmatM_mk, basisRow_selAt ML ⟨sv', ev'⟩ V p r, ML.mrow_mk]
    split_ifs with hq hb hs
    · obtain ⟨s₂, b₂, c₂, ι₂, j₂, k₂⟩ := r
      have hs' : s₂.1 = sv' := congrArg Subtype.val hs
      have hl₂ : ∀ x ∈ s₂.1, M.isLine x.1 := by rw [hs']; exact hl'
      by_contra h0
      have h1 := left_ne_zero_of_mul h0
      obtain ⟨hbb, -⟩ := ML.basisRow_leftLin_proj Q hQl _ _ h1
      rw [ML.basisRow_rightProj hQr] at h1
      have hr := left_ne_zero_of_mul h1
      unfold MoritaLines.rightProj at hr
      simp only at hbb hr
      split_ifs at hr with hcc
      · subst hbb hcc
        apply hne
        have h2 := (M.leftOf_eq_some_iff s₂.1 _ _).mpr ⟨ι₂, M.leftIdx_of_isLine s₂.1 hl₂ _ _ ι₂⟩
        rw [hs'] at h2
        rw [← hq, hb, h2]
      · exact hr rfl
      · exact hr rfl
    all_goals (first | exact zero_mul _ | exact mul_zero _ | simp)
  · unfold MultLines.lmatM
    simp only [hw, ↓reduceDIte, mul_zero]

/-! ## A bend beside an identity, and points of words -/

/-- **A tensor of an identity with a map sending a line to a multiple of a line** sends the basis vector of a pair
at the zero right index to the same multiple of the basis vector of the pair of the images. -/
theorem tensorImage_id_image {u₁ v₁ u₂ v₂ : List (Fin R.letters)} (hv : v₁ = u₁)
    (Vt : Matrix (R.Reg × WordIdx R.letterDim (v₁ ++ v₂)) (R.Reg × WordIdx R.letterDim (u₁ ++ u₂)) L.K)
    (V₁ : Matrix (R.Reg × WordIdx R.letterDim v₁) (R.Reg × WordIdx R.letterDim u₁) L.K)
    (V₂ : Matrix (R.Reg × WordIdx R.letterDim v₂) (R.Reg × WordIdx R.letterDim u₂) L.K)
    (hT : ML.TensorImage Vt V₁ V₂)
    (h1 : HEq V₁ (1 : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × WordIdx R.letterDim u₁) L.K))
    (s₁ : SelOver R u₁) (s₂ : SelOver R u₂) (t₂ : SelOver R v₂) (b c₁ c : Fin M.blocks) (ι₁ : M.MIdx s₁.1 b c₁)
    (ι₂ : M.MIdx s₂.1 c₁ c) (ι₂' : M.MIdx t₂.1 c₁ c) (j : Fin (M.size b)) (κ : L.K)
    (h₂ : V₂ *ᵥ M.basisVec hsize ⟨s₂, c₁, c, ι₂, ⟨0, hsize c₁⟩, ⟨0, hsize c⟩⟩ =
      κ • M.basisVec hsize ⟨t₂, c₁, c, ι₂', ⟨0, hsize c₁⟩, ⟨0, hsize c⟩⟩) :
    Vt *ᵥ M.basisVec hsize (M.basisOfPair ⟨s₁, s₂, b, c₁, c, ι₁, ι₂, j, ⟨0, hsize c⟩⟩) =
      κ • M.basisVec hsize (M.basisOfPair ⟨⟨s₁.1, s₁.2.trans hv.symm⟩, t₂, b, c₁, c, ι₁, ι₂', j, ⟨0, hsize c⟩⟩) := by
  subst hv
  have hV : V₁ = 1 := eq_of_heq h1
  subst hV
  rw [hT]
  rw [Finset.sum_eq_single ⟨s₁, t₂, b, c₁, c, ι₁, ι₂', j, ⟨0, hsize c⟩⟩]
  · rw [Finset.sum_eq_single ⟨0, hsize c₁⟩]
    · unfold MoritaLines.pairLeft MoritaLines.pairRight MultLines.basisRow
      rw [Matrix.one_mulVec, ML.basisCoef_basisVec, if_pos rfl, one_mul, h₂, ML.basisCoef_smul,
        ML.basisCoef_basisVec, if_pos rfl, mul_one]
    · intro m _ hm
      unfold MoritaLines.pairLeft MultLines.basisRow
      rw [Matrix.one_mulVec, ML.basisCoef_basisVec, if_neg, zero_mul]
      intro h
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at h
      exact absurd h.symm hm
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro ⟨y₁, y₂, yb, yc₁, yc, yι₁, yι₂, yj, yk⟩ _ hne
    refine smul_eq_zero_of_left (Finset.sum_eq_zero fun m _ => ?_) _
    unfold MoritaLines.pairLeft MoritaLines.pairRight MultLines.basisRow
    rw [Matrix.one_mulVec, ML.basisCoef_basisVec, h₂, ML.basisCoef_smul, ML.basisCoef_basisVec]
    split_ifs with e1 e2
    · exfalso
      apply hne
      cases e1
      dsimp only at e2
      cases e2
      rfl
    all_goals simp
  · intro h; exact absurd (Finset.mem_univ _) h

omit ML in
/-- Points of equal words: the same basis data. -/
theorem pt_congr_word {w w' : List (Fin R.letters)} (hw : w = w') (s : SelWord R) (e : s.letters = w)
    (e' : s.letters = w') (b c : Fin M.blocks) (ι : M.MIdx s b c) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    (⟨w, ⟨⟨s, e⟩, b, c, ι, j, k⟩⟩ : Σ u : List (Fin R.letters), M.BasisIdx u) = ⟨w', ⟨⟨s, e'⟩, b, c, ι, j, k⟩⟩ := by
  subst hw
  rfl

omit ML in
/-- A point read along an equality of words. -/
theorem pt_transport {w w' : List (Fin R.letters)} (hw : w = w') (r : M.BasisIdx w) :
    (⟨w', hw ▸ r⟩ : Σ u : List (Fin R.letters), M.BasisIdx u) = ⟨w, r⟩ := by
  subst hw
  rfl

omit ML in
/-- **The multiplicity indices of a concatenation are associative.** -/
theorem midxAppend_assoc : ∀ (s₁ s₂ s₃ : SelWord R) (b c₁ c₂ c : Fin M.blocks) (ι₁ : M.MIdx s₁ b c₁)
    (ι₂ : M.MIdx s₂ c₁ c₂) (ι₃ : M.MIdx s₃ c₂ c),
    HEq (M.midxAppend (s₁ ++ s₂) s₃ b c₂ c (M.midxAppend s₁ s₂ b c₁ c₂ ι₁ ι₂) ι₃)
      (M.midxAppend s₁ (s₂ ++ s₃) b c₁ c ι₁ (M.midxAppend s₂ s₃ c₁ c₂ c ι₂ ι₃))
  | [], _, _, _, _, _, _, ⟨rfl⟩, _, _ => HEq.rfl
  | ⟨a, i⟩ :: rest, s₂, s₃, b, c₁, c₂, c, ⟨c', μ, ι⟩, ι₂, ι₃ => by
      have ih := midxAppend_assoc rest s₂ s₃ c' c₁ c₂ c ι ι₂ ι₃
      change HEq (⟨c', μ, M.midxAppend (rest ++ s₂) s₃ c' c₂ c (M.midxAppend rest s₂ c' c₁ c₂ ι ι₂) ι₃⟩ :
          M.MIdx (⟨a, i⟩ :: (rest ++ s₂ ++ s₃)) b c)
        (⟨c', μ, M.midxAppend rest (s₂ ++ s₃) c' c₁ c ι (M.midxAppend s₂ s₃ c₁ c₂ c ι₂ ι₃)⟩ :
          M.MIdx (⟨a, i⟩ :: (rest ++ (s₂ ++ s₃))) b c)
      have hl : rest ++ s₂ ++ s₃ = rest ++ (s₂ ++ s₃) := List.append_assoc _ _ _
      revert ih
      generalize M.midxAppend (rest ++ s₂) s₃ c' c₂ c (M.midxAppend rest s₂ c' c₁ c₂ ι ι₂) ι₃ = X
      generalize M.midxAppend rest (s₂ ++ s₃) c' c₁ c ι (M.midxAppend s₂ s₃ c₁ c₂ c ι₂ ι₃) = Y
      revert X
      rw [hl]
      intro X hXY
      rw [eq_of_heq hXY]

omit ML in
/-- Points with equal words, equal selected words and corresponding multiplicity indices are equal. -/
theorem pt_congr_full {w w' : List (Fin R.letters)} (hw : w = w') {s s' : SelWord R} (hs : s = s')
    (e : s.letters = w) (e' : s'.letters = w') (b c : Fin M.blocks) (ι : M.MIdx s b c) (ι' : M.MIdx s' b c)
    (hι : HEq ι ι') (j : Fin (M.size b)) (k : Fin (M.size c)) :
    (⟨w, ⟨⟨s, e⟩, b, c, ι, j, k⟩⟩ : Σ u : List (Fin R.letters), M.BasisIdx u) = ⟨w', ⟨⟨s', e'⟩, b, c, ι', j, k⟩⟩ := by
  subst hw hs
  cases hι
  rfl

omit ML in
/-- **The basis indices of triple concatenations are associative.** -/
theorem basisOfPair_assoc_pt {u₁ u₂ u₃ : List (Fin R.letters)} (s₁ : SelOver R u₁) (s₂ : SelOver R u₂)
    (s₃ : SelOver R u₃) (b c₁ c₂ c : Fin M.blocks) (ι₁ : M.MIdx s₁.1 b c₁) (ι₂ : M.MIdx s₂.1 c₁ c₂)
    (ι₃ : M.MIdx s₃.1 c₂ c) (j : Fin (M.size b)) (k : Fin (M.size c)) (e₁₂ : (s₁.1 ++ s₂.1).letters = u₁ ++ u₂)
    (e₂₃ : (s₂.1 ++ s₃.1).letters = u₂ ++ u₃) :
    (⟨(u₁ ++ u₂) ++ u₃, M.basisOfPair ⟨⟨s₁.1 ++ s₂.1, e₁₂⟩, s₃, b, c₂, c, M.midxAppend s₁.1 s₂.1 b c₁ c₂ ι₁ ι₂, ι₃,
        j, k⟩⟩ : Σ u : List (Fin R.letters), M.BasisIdx u) =
      ⟨u₁ ++ (u₂ ++ u₃), M.basisOfPair ⟨s₁, ⟨s₂.1 ++ s₃.1, e₂₃⟩, b, c₁, c, ι₁, M.midxAppend s₂.1 s₃.1 c₁ c₂ c ι₂ ι₃,
        j, k⟩⟩ := by
  unfold MoritaLines.basisOfPair
  exact pt_congr_full (List.append_assoc _ _ _) (List.append_assoc _ _ _) _ _ b c _ _
    (midxAppend_assoc s₁.1 s₂.1 s₃.1 b c₁ c₂ c ι₁ ι₂ ι₃) j k

/-- The row of a matrix at an input read along an equality of words is the row of the matrix with its words cast. -/
theorem basisRow_castWords' {u u₂ v v₂ : List (Fin R.letters)} (hu : u = u₂) (hv : v = v₂)
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (P : M.BasisIdx u₂)
    (r : M.BasisIdx v) :
    ML.basisRow V (hu.symm ▸ P) r = ML.basisRow (MultLines.castWords hu hv V) P (hv ▸ r) := by
  subst hu hv
  rfl

omit ML in
theorem cast_cast_basis {w w' : List (Fin R.letters)} (h : w = w') (r : M.BasisIdx w') : h ▸ (h.symm ▸ r) = r := by
  subst h
  rfl

omit ML in
theorem eq_cast_symm_of {w w' : List (Fin R.letters)} (h : w = w') (r : M.BasisIdx w) (y : M.BasisIdx w')
    (e : y = h ▸ r) : r = h.symm ▸ y := by
  subst h e
  rfl

end Bend

end SymPlGH.Paper.StepsDiscs
