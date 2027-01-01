module

public import SymPlGH.Evaluation.Odd.Record.Row.RowBankLifted
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLiftedRows
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftKernelTest
public import SymPlGH.Evaluation.Odd.Record.PermittedPath

/-!
# The rows at lifts on one line block, and the move of the input

Lemma 15.23 (the rows of a node at its columns), Theorem 13.30,
read in the labelled frame of Lemmas 13.25 and 13.27 (the stored lists `α_g A_t` and the move of a selected
word).

A row of a node at a column is the image of the lines of the input word at that column, and the lines of one pair of
blocks are moved into each other by the matrix units on both sides; so the nonvanishing of a row is that of the image
of one line, and a move of the input by a stored list only renames the blocks.

* `RecordDatum.isCentral_mulVec`, `MoritaLines.blockUnit_injective`, `eq_sum_blockUnit_of_central`,
  `coord_of_centralIdem`, `exists_blockPerm`: **a multiplicative invertible matrix of the reference permutes its
  blocks** (`ψ z_c = z_(τ c)`): it sends central idempotents to central idempotents, whose coordinates at the blocks
  are `0` or `1`, and a block projection is minimal among them (the block projections are nonzero,
  `MoritaLines.blockUnit_ne_zero`);
* `MoritaLines.unit_sandwich`, `coord_eq_zero_of_blockUnit`, `prod_blockUnit_mulVec_unit`: `e_(j₁,j) x e_(k,k₁)` is
  `x_(j,k) e_(j₁,k₁)`, so an element below a block projection has no coordinates at the other blocks, and the image of
  a matrix unit lies in the image block;
* `WordLines.castLineL_eq_move`, `image_castLineL_eq_zero`: **one line generates the lines of its pair of blocks**, so a
  map twisted on both sides killing one of them kills all of them;
* `WordLines.coefOfL_zero`, `image_castLineL_move`, `fullRowOfL_ne_zero_iff`: **the full row of a node at lifts is
  nonzero exactly when the image of the line at the first input index of the left block of its column is nonzero**;
* `WordLines.twist_castLineL_eq_sum`: a line moved by a multiplicative invertible matrix carrying the passages lies on
  the lines of the image pair of blocks;
* `WordLines.fullRowOfL_ne_zero_iff_moved`: **the row at the label `h` and the twist `s` is nonzero exactly when the
  row at the label `1` and the twist `1`, on the input moved by `h`, is nonzero at the column moved by `α_h A_s`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-! ## A multiplicative invertible matrix permutes the blocks -/

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- A multiplicative matrix with a right inverse sends central elements to central elements. -/
theorem isCentral_mulVec {ψ ψ' : Matrix R.Reg R.Reg L.K}
    (hmul : ∀ u v, ψ *ᵥ R.prod u v = R.prod (ψ *ᵥ u) (ψ *ᵥ v)) (h₁ : ψ * ψ' = 1) {z : R.Reg → L.K}
    (hz : R.IsCentral z) : R.IsCentral (ψ *ᵥ z) := by
  refine R.isCentral_of_comm fun w => ?_
  have hw : w = ψ *ᵥ (ψ' *ᵥ w) := by rw [Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec]
  rw [hw, ← hmul, ← hmul, RecordDatum.IsCentral.prod_comm R hz]

end RecordDatum

namespace MoritaLines

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (M : MoritaLines R laws)

/-- The block units are injective. -/
theorem blockUnit_injective : Function.Injective M.blockUnit := by
  intro c c' h
  by_contra hne
  have e := M.blockUnit_prod_unit c c' ⟨0, M.size_pos c'⟩ ⟨0, M.size_pos c'⟩
  rw [h, M.blockUnit_prod_unit c' c', ite_eq_left rfl, ite_eq_right hne] at e
  exact M.unit_ne c' _ _ e

include laws in
/-- **A central element is the combination of the block projections with its coordinates.** -/
theorem eq_sum_blockUnit_of_central {z : R.Reg → L.K} (hz : R.IsCentral z) :
    z = ∑ c, M.coord z c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ • M.blockUnit c := by
  conv_lhs => rw [← R.prod_unit_right' laws z, ← M.sum_blockUnit, R.prod_sum_right]
  exact Finset.sum_congr rfl fun c _ => M.prod_blockUnit_of_central hz c

include laws in
/-- The coordinates of a central idempotent at the blocks are `0` or `1`. -/
theorem coord_of_centralIdem {z : R.Reg → L.K} (hz : R.IsCentral z) (hzz : R.prod z z = z) (c : Fin M.blocks) :
    M.coord z c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ = 0 ∨ M.coord z c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ = 1 := by
  set l := M.coord z c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ with hl
  have e1 := M.prod_blockUnit_of_central hz c
  have e2 : R.prod z (R.prod z (M.blockUnit c)) = R.prod z (M.blockUnit c) := by
    rw [← R.prod_assoc laws, hzz]
  rw [e1, R.prod_smul_right, e1, smul_smul] at e2
  have e3 : (l * l - l) • M.blockUnit c = 0 := by rw [sub_smul, e2, sub_self]
  rcases smul_eq_zero.mp e3 with h0 | h0
  · have : l * (l - 1) = 0 := by rw [mul_sub, mul_one]; exact h0
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  · exact absurd h0 (M.blockUnit_ne_zero c)

include laws in
/-- **A multiplicative matrix with an inverse on both sides permutes the blocks**: it sends every block projection to a
block projection. -/
theorem exists_blockPerm {ψ ψ' : Matrix R.Reg R.Reg L.K}
    (hmul : ∀ u v, ψ *ᵥ R.prod u v = R.prod (ψ *ᵥ u) (ψ *ᵥ v)) (h₁ : ψ * ψ' = 1) (h₂ : ψ' * ψ = 1) :
    ∃ τ : Equiv.Perm (Fin M.blocks), ∀ c, ψ *ᵥ M.blockUnit c = M.blockUnit (τ c) := by
  have hmul' : ∀ u v, ψ' *ᵥ R.prod u v = R.prod (ψ' *ᵥ u) (ψ' *ᵥ v) := by
    intro u v
    have hu : u = ψ *ᵥ (ψ' *ᵥ u) := by rw [Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec]
    have hv : v = ψ *ᵥ (ψ' *ᵥ v) := by rw [Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec]
    conv_lhs => rw [hu, hv, ← hmul, Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec]
  have inj : ∀ x y : R.Reg → L.K, ψ *ᵥ x = ψ *ᵥ y → x = y := by
    intro x y h
    have := congrArg (fun v => ψ' *ᵥ v) h
    simpa only [Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec] using this
  -- the image of a block projection is a central idempotent
  have cen : ∀ c, R.IsCentral (ψ *ᵥ M.blockUnit c) := fun c =>
    R.isCentral_mulVec hmul h₁ (M.blockUnit_central c)
  have idem : ∀ c, R.prod (ψ *ᵥ M.blockUnit c) (ψ *ᵥ M.blockUnit c) = ψ *ᵥ M.blockUnit c := by
    intro c
    rw [← hmul, M.blockUnit_mul, ite_eq_left rfl]
  -- at most one block below the image
  have uniq : ∀ c c₁ c₂, M.coord (ψ *ᵥ M.blockUnit c) c₁ ⟨0, M.size_pos c₁⟩ ⟨0, M.size_pos c₁⟩ = 1 →
      M.coord (ψ *ᵥ M.blockUnit c) c₂ ⟨0, M.size_pos c₂⟩ ⟨0, M.size_pos c₂⟩ = 1 → c₁ = c₂ := by
    intro c c₁ c₂ h1 h2
    by_contra hne
    set w := ψ' *ᵥ M.blockUnit c₁ with hw
    have hψw : ψ *ᵥ w = M.blockUnit c₁ := by rw [hw, Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec]
    have wcen : R.IsCentral w := R.isCentral_mulVec hmul' h₂ (M.blockUnit_central c₁)
    have wbelow : R.prod w (M.blockUnit c) = w := by
      apply inj
      rw [hmul, hψw, RecordDatum.IsCentral.prod_comm R (M.blockUnit_central c₁), M.prod_blockUnit_of_central (cen c),
        h1, one_smul]
    have ew := M.prod_blockUnit_of_central wcen c
    rw [wbelow] at ew
    have hz : ψ *ᵥ w = M.coord w c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩ • ψ *ᵥ M.blockUnit c := by
      conv_lhs => rw [ew]
      rw [Matrix.mulVec_smul]
    rw [hψw] at hz
    have hc₂ := congrArg (R.prod (M.blockUnit c₂)) hz
    rw [R.prod_smul_right, RecordDatum.IsCentral.prod_comm R (M.blockUnit_central c₂) (ψ *ᵥ M.blockUnit c),
      M.prod_blockUnit_of_central (cen c), h2, one_smul, M.blockUnit_mul, ite_eq_right (Ne.symm hne)] at hc₂
    rcases smul_eq_zero.mp hc₂.symm with h0 | h0
    · rw [h0, zero_smul] at hz
      exact M.blockUnit_ne_zero c₁ hz
    · exact M.blockUnit_ne_zero c₂ h0
  -- at least one block below the image
  have exi : ∀ c, ∃ c', M.coord (ψ *ᵥ M.blockUnit c) c' ⟨0, M.size_pos c'⟩ ⟨0, M.size_pos c'⟩ = 1 := by
    intro c
    by_contra hno
    push Not at hno
    have h0 : ψ *ᵥ M.blockUnit c = 0 := by
      rw [M.eq_sum_blockUnit_of_central (cen c)]
      refine Finset.sum_eq_zero fun c' _ => ?_
      rcases M.coord_of_centralIdem (cen c) (idem c) c' with h | h
      · rw [h, zero_smul]
      · exact absurd h (hno c')
    have : M.blockUnit c = 0 := inj _ _ (by rw [h0, Matrix.mulVec_zero])
    exact M.blockUnit_ne_zero c this
  choose f hf using exi
  have himg : ∀ c, ψ *ᵥ M.blockUnit c = M.blockUnit (f c) := by
    intro c
    rw [M.eq_sum_blockUnit_of_central (cen c), Finset.sum_eq_single (f c)]
    · rw [hf c, one_smul]
    · intro c' _ hc'
      rcases M.coord_of_centralIdem (cen c) (idem c) c' with h | h
      · rw [h, zero_smul]
      · exact absurd (uniq c c' (f c) h (hf c)) hc'
    · simp
  have finj : Function.Injective f := by
    intro c c' h
    apply M.blockUnit_injective
    apply inj
    rw [himg, himg, h]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj), himg⟩

/-- **Two matrix units of a block cut an element down to its coordinate**: `e_(j₁,j) x e_(k,k₁) = x_(j,k) e_(j₁,k₁)`. -/
theorem unit_sandwich (b : Fin M.blocks) (j₁ j k k₁ : Fin (M.size b)) (x : R.Reg → L.K) :
    R.prod (R.prod (M.unit b j₁ j) x) (M.unit b k k₁) = M.coord x b j k • M.unit b j₁ k₁ := by
  conv_lhs => rw [M.expand x]
  simp only [R.prod_sum_right, R.prod_sum_left, R.prod_smul_right, R.prod_smul_left]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single k]
      · simp only [M.prod_unit_same, ↓reduceIte]
      · intro k' _ hk
        simp only [M.prod_unit_same, ↓reduceIte, hk, smul_zero]
      · simp
    · intro j' _ hj
      refine Finset.sum_eq_zero fun k' _ => ?_
      simp only [M.prod_unit_same, Ne.symm hj, ↓reduceIte, prod_zero_left', smul_zero]
    · simp
  · intro b' _ hb
    refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_
    rw [M.prod_unit_ne (Ne.symm hb), prod_zero_left', smul_zero]
  · simp

include laws in
/-- An element in the range of the left multiplication by a block projection has no coordinates at the other blocks. -/
theorem coord_eq_zero_of_blockUnit {c₁ b : Fin M.blocks} (hne : c₁ ≠ b) {x : R.Reg → L.K}
    (hx : R.prod (M.blockUnit c₁) x = x) (j k : Fin (M.size b)) : M.coord x b j k = 0 := by
  have e1 : R.prod (M.unit b j j) x = 0 := by
    rw [← hx, ← R.prod_assoc laws, M.unit_prod_blockUnit, ite_eq_right hne, prod_zero_left']
  have e := M.unit_sandwich b j j k k x
  rw [e1, prod_zero_left'] at e
  rcases smul_eq_zero.mp e.symm with h | h
  · exact h
  · exact absurd h (M.unit_ne b j k)

/-- A multiplicative matrix sending a block projection to another sends the matrix units of the first block into the
second. -/
theorem prod_blockUnit_mulVec_unit {χ : Matrix R.Reg R.Reg L.K}
    (hmul : ∀ u v, χ *ᵥ R.prod u v = R.prod (χ *ᵥ u) (χ *ᵥ v)) {b b₂ : Fin M.blocks}
    (hb : χ *ᵥ M.blockUnit b = M.blockUnit b₂) (j k : Fin (M.size b)) :
    R.prod (M.blockUnit b₂) (χ *ᵥ M.unit b j k) = χ *ᵥ M.unit b j k := by
  rw [← hb, ← hmul, M.blockUnit_prod_unit, ite_eq_left rfl]

end MoritaLines

/-! ## One line generates the lines of its pair of blocks -/

namespace WordLines

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} (W : WordLines M)
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **A line at a pair of blocks is moved into every other line of that pair** by the matrix units acting on the
left and, through the passage of the word, on the right (`line_left`, `line_right`). -/
theorem castLineL_eq_move (tw : TSel readers) (l : H) {u : List (Fin n)} (e : tw.letters = u) (b c : Fin M.blocks)
    (j₀ j : Fin (M.size b)) (k₀ k : Fin (M.size c)) :
    W.castLineL T readers hreaders tw l e b c j k =
      (leftMulR (R.regAlgebra laws) (M.unit b j j₀) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
        (passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l) (M.unit c k₀ k) *ᵥ
          W.castLineL T readers hreaders tw l e b c j₀ k₀) := by
  have h1 : passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l) (M.unit c k₀ k) *ᵥ
      W.castLineL T readers hreaders tw l e b c j₀ k₀ = W.castLineL T readers hreaders tw l e b c j₀ k := by
    rw [W.passRightAct_castLineL T readers hreaders]
    simp
  have h2 : (leftMulR (R.regAlgebra laws) (M.unit b j j₀) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
      W.castLineL T readers hreaders tw l e b c j₀ k = W.castLineL T readers hreaders tw l e b c j k := by
    rw [W.leftMul_castLineL T readers hreaders]
    simp
  rw [h1, h2]

/-- **A map twisted on both sides killing one line of a pair of blocks kills every line of that pair** (one line
generates the bimodule of the pair): the map intertwines the left multiplications up to `φ` and the right actions,
through the passages of the words, up to `χ`. -/
theorem image_castLineL_eq_zero {u v : List (Fin n)} {l : H} {P : RefPassage R.Reg (WordIdx T.dim v) L.K}
    {φ χ : Matrix R.Reg R.Reg L.K} {U : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim u) L.K}
    (hφ : R.TwistedBy laws φ U)
    (hU : ∀ z, U * passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l) z =
      passRightAct (R.regAlgebra laws) P (χ *ᵥ z) * U)
    (tw : TSel readers) (e : tw.letters = u) (b c : Fin M.blocks) (j₀ : Fin (M.size b)) (k₀ : Fin (M.size c))
    (h0 : U *ᵥ W.castLineL T readers hreaders tw l e b c j₀ k₀ = 0) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    U *ᵥ W.castLineL T readers hreaders tw l e b c j k = 0 := by
  have hr : U *ᵥ (passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l) (M.unit c k₀ k) *ᵥ
      W.castLineL T readers hreaders tw l e b c j₀ k₀) = 0 := by
    rw [Matrix.mulVec_mulVec, hU, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  rw [W.castLineL_eq_move T readers hreaders tw l e b c j₀ j k₀ k, Matrix.mulVec_mulVec, hφ, ← Matrix.mulVec_mulVec,
    hr, Matrix.mulVec_zero]

/-! ## The rows at lifts and the images of the lines -/

variable {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}

/-- The coefficient of zero is zero. -/
theorem coefOfL_zero (tw : TSel readers) (l : H) {u : List (Fin n)} (e : tw.letters = u) (b c : Fin M.blocks)
    (j : Fin (M.size b)) (k : Fin (M.size c)) : W.coefOfL T readers hreaders tw l e 0 b c j k = 0 := by
  unfold coefOfL coefOf
  simp [RecordDatum.inner]

/-- **The image of a line at lifts after the move of the input is generated by the line at the first input index**
of its block: `L_(φ ψ e_(b,j,j₀))` carries the one to the other, `φ = α_top A_t`, `ψ = α_h A_s`. -/
theorem image_castLineL_move (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (s : H) (tu : TSel readers) (l : H) (eu : tu.letters = u)
    (b c : Fin M.blocks) (j₀ j : Fin (M.size b)) (k : Fin (M.size c)) :
    T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
        (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders tu l eu b c j k) =
      (leftMulR (R.regAlgebra laws) (((R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) *
          (R.slotAction h * A s)) *ᵥ M.unit b j j₀) ⊗ₖ (1 : Matrix (WordIdx T.dim v) (WordIdx T.dim v) L.K)) *ᵥ
        (T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
          (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
            W.castLineL T readers hreaders tu l eu b c j₀ k)) := by
  have hline : W.castLineL T readers hreaders tu l eu b c j k =
      (leftMulR (R.regAlgebra laws) (M.unit b j j₀) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
        W.castLineL T readers hreaders tu l eu b c j₀ k := by
    rw [W.leftMul_castLineL T readers hreaders]
    simp
  have key := unitL_slot_leftMul T readers hreaders (laws := laws) (mat := mat) hA ρ e ℓ h s (M.unit b j j₀)
  rw [hline]
  simp only [Matrix.mulVec_mulVec]
  rw [key]

/-- **The full row of a node at lifts is nonzero exactly when the image of the line at the first input index of the
left block of its column is nonzero** (Section 14): the left block is the one the input selected word links to the
column, and the other input indices are moved into the first by the matrix units. -/
theorem fullRowOfL_ne_zero_iff (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act e) (h : R.Perms) (s : H) (tu : TSel readers)
    (eu : tu.letters = u)
    (ev : (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)).letters = v)
    (hl : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ), M.isLine x.1) (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev c ≠ 0 ↔
      ∃ b, M.leftOf (T.selWord readers hreaders tu (leftLift T.σ u ρ * s)) c = some b ∧
        T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
          (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
            W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c ⟨0, M.size_pos b⟩ ⟨0, hsize c⟩) ≠ 0 := by
  constructor
  · intro hne
    obtain ⟨⟨⟨b, j⟩, ⟨⟨b', j'⟩, ⟨c', k'⟩⟩⟩, hq⟩ := Function.ne_iff.mp hne
    have hrow : W.trueRowL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev b c j b' c' j' k' ≠ 0 := hq
    by_cases hb : M.leftOf (T.selWord readers hreaders tu (leftLift T.σ u ρ * s)) c = some b
    · refine ⟨b, hb, fun h0 => hrow ?_⟩
      unfold trueRowL
      rw [W.image_castLineL_move T readers hreaders hA ρ e ℓ h s tu _ eu b c ⟨0, M.size_pos b⟩ j, h0,
        Matrix.mulVec_zero, W.coefOfL_zero T readers hreaders]
    · exact absurd (W.trueRowL_input_off T readers hreaders hsize ρ e ℓ h s tu _ eu ev b c hb j b' c' j' k') hrow
  · rintro ⟨b, -, hne⟩ h0
    apply hne
    rw [W.image_expandL T readers hreaders hsize hA hT hR ρ e ℓ hc hs h s tu eu ev hl b c ⟨0, M.size_pos b⟩]
    refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun j' _ =>
      Finset.sum_eq_zero fun k' _ => ?_
    have h1 : W.trueRowL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev b c ⟨0, M.size_pos b⟩ b' c' j' k' = 0 :=
      congrFun h0 (⟨b, ⟨0, M.size_pos b⟩⟩, (⟨b', j'⟩, ⟨c', k'⟩))
    rw [h1, zero_smul]

/-! ## A line moved by a multiplicative matrix lies on the lines of one pair of blocks -/

/-- **A line moved by a multiplicative invertible matrix lies on the lines of the image pair of blocks**: when the
matrix sends the block projections of `b, c` to those of `b₂, c₂`, carries the passage of the word at the lift `l₁`
to that at `l₂`, and the moved line is selected at `l₂`, it is the combination of the lines of `(b₂, c₂)` with its
coefficients (it is fixed by the two corners `χ e_(b,j,j)` and `χ e_(c,k,k)`). -/
theorem twist_castLineL_eq_sum {χ χ' : Matrix R.Reg R.Reg L.K} (hχ : χ * R.mul = R.mul * (χ ⊗ₖ χ))
    (hinv : χ * χ' = 1) {u : List (Fin n)} (tw₁ tw₂ : TSel readers) (l₁ l₂ : H) (e₁ : tw₁.letters = u)
    (e₂ : tw₂.letters = u) (hl₂ : ∀ x ∈ T.selWord readers hreaders tw₂ l₂, M.isLine x.1)
    (hP : (wordPassageAt T.σ (T.passage laws) u l₂).c *
        (χ ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) =
      ((1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) ⊗ₖ χ) * (wordPassageAt T.σ (T.passage laws) u l₁).c)
    {b c b₂ c₂ : Fin M.blocks} (hb : χ *ᵥ M.blockUnit b = M.blockUnit b₂) (hc : χ *ᵥ M.blockUnit c = M.blockUnit c₂)
    (j : Fin (M.size b)) (k : Fin (M.size c))
    (hsel : T.selAtL laws u l₂ tw₂.pos *ᵥ ((χ ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
        W.castLineL T readers hreaders tw₁ l₁ e₁ b c j k) =
      (χ ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ W.castLineL T readers hreaders tw₁ l₁ e₁ b c j k) :
    (χ ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ W.castLineL T readers hreaders tw₁ l₁ e₁ b c j k =
      ∑ j', ∑ k', W.coefOfL T readers hreaders tw₂ l₂ e₂
          ((χ ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
            W.castLineL T readers hreaders tw₁ l₁ e₁ b c j k) b₂ c₂ j' k' •
        W.castLineL T readers hreaders tw₂ l₂ e₂ b₂ c₂ j' k' := by
  set y := (χ ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
    W.castLineL T readers hreaders tw₁ l₁ e₁ b c j k with hy
  have hmulv : ∀ p q, χ *ᵥ R.prod p q = R.prod (χ *ᵥ p) (χ *ᵥ q) := R.mulVec_prod_of_mul_eq laws hχ
  have hl' : (leftMulR (R.regAlgebra laws) (χ *ᵥ M.unit b j j) ⊗ₖ
      (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ y = y := by
    have hline : (leftMulR (R.regAlgebra laws) (M.unit b j j) ⊗ₖ
        (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ W.castLineL T readers hreaders tw₁ l₁ e₁ b c j k =
        W.castLineL T readers hreaders tw₁ l₁ e₁ b c j k := by
      rw [W.leftMul_castLineL T readers hreaders]
      simp
    rw [hy, Matrix.mulVec_mulVec, ← R.kron_leftMul_of_mul_eq laws hχ, ← Matrix.mulVec_mulVec, hline]
  have hr' : passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l₂) (χ *ᵥ M.unit c k k) *ᵥ y =
      y := by
    have hline : passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l₁) (M.unit c k k) *ᵥ
        W.castLineL T readers hreaders tw₁ l₁ e₁ b c j k = W.castLineL T readers hreaders tw₁ l₁ e₁ b c j k := by
      rw [W.passRightAct_castLineL T readers hreaders]
      simp
    rw [hy, Matrix.mulVec_mulVec, ← twist_passRightAct hP hχ, ← Matrix.mulVec_mulVec, hline]
  have hy' := T.selAt_typedView readers hreaders tw₂ l₂ y hsel
  have hl'' := congrArg (T.typedView l₂) hl'
  rw [← T.leftMul_typedView (laws := laws) l₂ y] at hl''
  have hr'' := congrArg (T.typedView l₂) hr'
  rw [← T.passRightAct_typedView (laws := laws) l₂ y] at hr''
  have corners := W.coefOf_corners (T.selWord readers hreaders tw₂ l₂) hl₂
    (T.letters_selWord readers hreaders tw₂ l₂ e₂) (T.typedView l₂ y) hy' _ _ hl'' hr''
    (fun w => ⟨_, M.mul_unit_corner hχ hinv b j w⟩) (fun w => ⟨_, M.mul_unit_corner hχ hinv c k w⟩)
  have hzero : ∀ (b' c' : Fin M.blocks) (j' : Fin (M.size b')) (k' : Fin (M.size c')), (b' ≠ b₂ ∨ c' ≠ c₂) →
      W.coefOfL T readers hreaders tw₂ l₂ e₂ y b' c' j' k' = 0 := by
    intro b' c' j' k' hbc
    rcases corners with h0 | ⟨μ, b₀, p, c₀, r, hμ⟩
    · exact h0 b' c' j' k'
    · refine (hμ b' c' j' k').trans ?_
      rcases hbc with hb' | hc'
      · have h1 : (if h : b₀ = b' then M.coord (χ *ᵥ M.unit b j j) b' j' (h ▸ p) else 0) = 0 := by
          split_ifs with h
          · exact M.coord_eq_zero_of_blockUnit (Ne.symm hb') (M.prod_blockUnit_mulVec_unit hmulv hb j j) _ _
          · rfl
        rw [h1, zero_mul, mul_zero]
      · have h1 : (if h : c₀ = c' then M.coord (χ *ᵥ M.unit c k k) c' (h ▸ r) k' else 0) = 0 := by
          split_ifs with h
          · exact M.coord_eq_zero_of_blockUnit (Ne.symm hc') (M.prod_blockUnit_mulVec_unit hmulv hc k k) _ _
          · rfl
        rw [h1, mul_zero, mul_zero]
  conv_lhs => rw [W.expand_coefOfL T readers hreaders tw₂ l₂ hl₂ e₂ y hsel]
  rw [Finset.sum_eq_single b₂]
  · rw [Finset.sum_eq_single c₂]
    · intro c' _ hc'
      refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_
      rw [hzero _ _ _ _ (Or.inr hc'), zero_smul]
    · simp
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_
    rw [hzero _ _ _ _ (Or.inl hb'), zero_smul]
  · simp

/-! ## The move of the input: the rows at `(h, s)` and at `(1, 1)` -/

/-- **The row of a node at the label `h` and the twist `s` is nonzero exactly when its row at the label `1` and the
twist `1`, on the input moved by `h`, is nonzero at the column moved by `α_h A_s`** (Lemmas 13.27 and 15.23: the move
of a selected word by its stored list). The move `α_h A_s` is multiplicative and invertible, so it permutes the blocks
(`MoritaLines.exists_blockPerm`, `τ`); it carries the lines of the input at the lift `(left lift) · s` and a pair of
blocks onto the lines of the moved input at the left lift and the image pair (`twist_castLineL_eq_sum`), its inverse
carries them back, and one line generates the lines of its pair (`image_castLineL_eq_zero`). -/
theorem fullRowOfL_ne_zero_iff_moved (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders) (ρ : H) {u v : List (Fin n)}
    (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act e) (h : R.Perms) (s : H) (tu : TSel readers)
    (eu : tu.letters = u)
    (ev : (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)).letters = v)
    (hl : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ), M.isLine x.1)
    (hlu : ∀ x ∈ T.selWord readers hreaders tu (leftLift T.σ u ρ * s), M.isLine x.1)
    (hlu' : ∀ x ∈ T.selWord readers hreaders (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)
      (leftLift T.σ u ρ), M.isLine x.1)
    (τ : Equiv.Perm (Fin M.blocks)) (hτ : ∀ c, (R.slotAction h * A s) *ᵥ M.blockUnit c = M.blockUnit (τ c))
    (ev' : (T.outSelL readers hreaders couponOutL ρ e ℓ (T.moveSel readers hreaders 1 (leftLift T.σ u ρ)
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu))).letters = v) (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev c ≠ 0 ↔
      W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ 1 1 (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu) _
        ((T.letters_moveSel readers hreaders h _ tu).trans eu) ev' (τ c) ≠ 0 := by
  have eu' : (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu).letters = u :=
    (T.letters_moveSel readers hreaders h _ tu).trans eu
  have hm1 : T.moveSel readers hreaders 1 (leftLift T.σ u ρ) (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu) =
      T.moveSel readers hreaders h (leftLift T.σ u ρ) tu := T.moveSel_one readers hreaders _ _
  have hl1 : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ u ρ) (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)))
      (leftLift T.σ v ρ), M.isLine x.1 := by
    rw [hm1]
    exact hl
  -- the move and its inverse
  have hψ : (R.slotAction h * A s) * R.mul = R.mul * ((R.slotAction h * A s) ⊗ₖ (R.slotAction h * A s)) :=
    R.mulHom_mul (R.slotAction_mul_eq laws h) (hA.mul_hom s)
  have hinv : (R.slotAction h * A s) * (A s⁻¹ * R.slotAction h⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A s), ← hA.mul, mul_inv_cancel, hA.one, Matrix.one_mul,
      ← laws.slotAction_mul, mul_inv_cancel, laws.slotAction_one]
  have hinv' : (A s⁻¹ * R.slotAction h⁻¹) * (R.slotAction h * A s) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.slotAction h⁻¹), ← laws.slotAction_mul, inv_mul_cancel,
      laws.slotAction_one, Matrix.one_mul, ← hA.mul, inv_mul_cancel, hA.one]
  have hψ' : (A s⁻¹ * R.slotAction h⁻¹) * R.mul =
      R.mul * ((A s⁻¹ * R.slotAction h⁻¹) ⊗ₖ (A s⁻¹ * R.slotAction h⁻¹)) :=
    R.mulHom_mul (hA.mul_hom s⁻¹) (R.slotAction_mul_eq laws h⁻¹)
  have hτ' : ∀ b', (A s⁻¹ * R.slotAction h⁻¹) *ᵥ M.blockUnit b' = M.blockUnit (τ.symm b') := by
    intro b'
    conv_lhs => rw [← τ.apply_symm_apply b', ← hτ (τ.symm b')]
    rw [Matrix.mulVec_mulVec, hinv', Matrix.one_mulVec]
  have hc' : (A s⁻¹ * R.slotAction h⁻¹) *ᵥ M.blockUnit (τ c) = M.blockUnit c := by
    rw [hτ', τ.symm_apply_apply]
  -- the passages of the input word at the two lifts
  have hP : (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ)).c *
      ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) =
      ((1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) ⊗ₖ (R.slotAction h * A s)) *
        (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ * s)).c := by
    have hp := passesAt_wordPassageAt T.σ (T.passage laws) (storedList R A h s) s
      (fun a b' d' hbd => by rw [← hbd]; exact passesAt_twistLetter hT hA a b' d' h) u
      (leftLift T.σ u ρ * s) (leftLift T.σ u ρ) (by rw [inv_mul_cancel_left])
    exact (passesAt_iff _ _ _).mp hp
  have hP' : (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ * s)).c *
      ((A s⁻¹ * R.slotAction h⁻¹) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) =
      ((1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) ⊗ₖ (A s⁻¹ * R.slotAction h⁻¹)) *
        (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ)).c := by
    calc (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ * s)).c *
          ((A s⁻¹ * R.slotAction h⁻¹) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))
        = (((1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) ⊗ₖ (A s⁻¹ * R.slotAction h⁻¹)) *
            ((1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) ⊗ₖ (R.slotAction h * A s))) *
            (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ * s)).c *
            ((A s⁻¹ * R.slotAction h⁻¹) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hinv', Matrix.one_kronecker_one, Matrix.one_mul]
      _ = ((1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) ⊗ₖ (A s⁻¹ * R.slotAction h⁻¹)) *
            ((wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ)).c *
              ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) *
            ((A s⁻¹ * R.slotAction h⁻¹) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) := by
          rw [hP]
          simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) ⊗ₖ (A s⁻¹ * R.slotAction h⁻¹)) *
            (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ)).c *
            (((R.slotAction h * A s) * (A s⁻¹ * R.slotAction h⁻¹)) ⊗ₖ
              ((1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) * 1)) := by
          rw [Matrix.mul_kronecker_mul]
          simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) ⊗ₖ (A s⁻¹ * R.slotAction h⁻¹)) *
            (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ)).c := by
          rw [hinv, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
  -- the moved lines are selected
  have hsel : ∀ (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)),
      T.selAtL laws u (leftLift T.σ u ρ) (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu).pos *ᵥ
        (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j k) =
        ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j k :=
    fun b c j k => W.twist_castLineL_sel T readers hreaders hA hT hR h s tu (leftLift T.σ u ρ * s)
      (leftLift T.σ u ρ) (by rw [inv_mul_cancel_left]) eu b c j k
  have hsel' : ∀ (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)),
      T.selAtL laws u (leftLift T.σ u ρ * s) tu.pos *ᵥ
        (((A s⁻¹ * R.slotAction h⁻¹) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu) (leftLift T.σ u ρ)
            eu' b c j k) =
        ((A s⁻¹ * R.slotAction h⁻¹) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu) (leftLift T.σ u ρ)
            eu' b c j k := by
    have htw := T.selAtL_twist hA hT hR h s u (leftLift T.σ u ρ * s) (leftLift T.σ u ρ)
      (by rw [inv_mul_cancel_left]) tu.pos
    rw [← T.pos_moveSel readers hreaders h (leftLift T.σ u ρ) tu eu] at htw
    have htw' : T.selAtL laws u (leftLift T.σ u ρ * s) tu.pos *
        ((A s⁻¹ * R.slotAction h⁻¹) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) =
        ((A s⁻¹ * R.slotAction h⁻¹) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *
          T.selAtL laws u (leftLift T.σ u ρ) (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu).pos := by
      calc T.selAtL laws u (leftLift T.σ u ρ * s) tu.pos *
            ((A s⁻¹ * R.slotAction h⁻¹) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))
          = (((A s⁻¹ * R.slotAction h⁻¹) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *
              ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) *
              T.selAtL laws u (leftLift T.σ u ρ * s) tu.pos *
              ((A s⁻¹ * R.slotAction h⁻¹) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) := by
            rw [← Matrix.mul_kronecker_mul, hinv', Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]
        _ = ((A s⁻¹ * R.slotAction h⁻¹) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *
              (T.selAtL laws u (leftLift T.σ u ρ) (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu).pos *
                ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) *
              ((A s⁻¹ * R.slotAction h⁻¹) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) := by
            rw [← htw]
            simp only [Matrix.mul_assoc]
        _ = ((A s⁻¹ * R.slotAction h⁻¹) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *
              T.selAtL laws u (leftLift T.σ u ρ) (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu).pos *
              (((R.slotAction h * A s) * (A s⁻¹ * R.slotAction h⁻¹)) ⊗ₖ
                ((1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) * 1)) := by
            rw [Matrix.mul_kronecker_mul]
            simp only [Matrix.mul_assoc]
        _ = ((A s⁻¹ * R.slotAction h⁻¹) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *
              T.selAtL laws u (leftLift T.σ u ρ) (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu).pos := by
            rw [hinv, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
    intro b c j k
    rw [Matrix.mulVec_mulVec, htw', ← Matrix.mulVec_mulVec,
      W.castLineL_sel T readers hreaders (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu) (leftLift T.σ u ρ) eu'
        b c j k]
  -- the value at the unit and the value after the move
  have hUφ := T.unitL_twistedBy (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ e ℓ
  have hUr : ∀ z, T.unitL laws mat A readers hreaders ρ e ℓ *
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ)) z =
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v ρ)) (1 *ᵥ z) *
        T.unitL laws mat A readers hreaders ρ e ℓ := by
    intro z
    rw [Matrix.one_mulVec]
    exact T.unitL_rightLin hA ρ e ℓ z
  have hU'φ : R.TwistedBy laws ((R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) * (R.slotAction h * A s))
      (T.unitL laws mat A readers hreaders ρ e ℓ *
        ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) := by
    intro z
    rw [Matrix.mul_assoc]
    exact unitL_slot_leftMul T readers hreaders (laws := laws) (mat := mat) hA ρ e ℓ h s z
  have hU'r : ∀ z, (T.unitL laws mat A readers hreaders ρ e ℓ *
      ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) *
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ * s)) z =
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v ρ))
        ((R.slotAction h * A s) *ᵥ z) *
        (T.unitL laws mat A readers hreaders ρ e ℓ *
          ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) := by
    intro z
    rw [Matrix.mul_assoc]
    exact unitL_slot_passRightAct T readers hreaders (mat := mat) hA hT ρ e ℓ h s z
  have hone : ((R.slotAction 1 * A 1) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) = 1 := by
    rw [laws.slotAction_one, hA.one, Matrix.one_mul, Matrix.one_kronecker_one]
  constructor
  · intro hne
    obtain ⟨b, -, himg⟩ :=
      (W.fullRowOfL_ne_zero_iff T readers hreaders hsize hA hT hR ρ e ℓ hc hs h s tu eu ev hl c).mp hne
    have hexp := W.twist_castLineL_eq_sum T readers hreaders hψ hinv tu
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu) (leftLift T.σ u ρ * s) (leftLift T.σ u ρ) eu eu' hlu' hP
      (hτ b) (hτ c) ⟨0, M.size_pos b⟩ ⟨0, hsize c⟩ (hsel _ _ _ _)
    have hex : ∃ j' k', T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
        W.castLineL T readers hreaders (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu) (leftLift T.σ u ρ) eu'
          (τ b) (τ c) j' k' ≠ 0 := by
      by_contra hall
      push Not at hall
      apply himg
      rw [hexp, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun k' _ => ?_
      rw [Matrix.mulVec_smul, hall j' k', smul_zero]
    obtain ⟨j', k', hjk⟩ := hex
    have hU0 : T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
        W.castLineL T readers hreaders (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu) (leftLift T.σ u ρ) eu'
          (τ b) (τ c) ⟨0, M.size_pos (τ b)⟩ ⟨0, hsize (τ c)⟩ ≠ 0 :=
      fun h0 => hjk (W.image_castLineL_eq_zero T readers hreaders hUφ hUr _ eu' (τ b) (τ c) _ _ h0 j' k')
    have hb' : M.leftOf (T.selWord readers hreaders (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)
        (leftLift T.σ u ρ)) (τ c) = some (τ b) := by
      by_contra hne'
      apply hU0
      rw [W.castLineL_off T readers hreaders _ _ eu' (τ b) (τ c) hne', Matrix.mulVec_zero]
    refine (W.fullRowOfL_ne_zero_iff T readers hreaders hsize hA hT hR ρ e ℓ hc hs 1 1 _ eu' ev' hl1 (τ c)).mpr
      ⟨τ b, ?_, ?_⟩
    · rw [mul_one]
      exact hb'
    · rw [hone, Matrix.one_mulVec, mul_one]
      exact hU0
  · intro hne
    obtain ⟨b', -, himg⟩ :=
      (W.fullRowOfL_ne_zero_iff T readers hreaders hsize hA hT hR ρ e ℓ hc hs 1 1 _ eu' ev' hl1 (τ c)).mp hne
    rw [hone, Matrix.one_mulVec, mul_one] at himg
    have hexp := W.twist_castLineL_eq_sum T readers hreaders hψ' hinv'
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu) tu (leftLift T.σ u ρ) (leftLift T.σ u ρ * s) eu' eu hlu hP'
      (hτ' b') hc' ⟨0, M.size_pos b'⟩ ⟨0, hsize (τ c)⟩ (hsel' _ _ _ _)
    have hback : W.castLineL T readers hreaders (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)
        (leftLift T.σ u ρ) eu' b' (τ c) ⟨0, M.size_pos b'⟩ ⟨0, hsize (τ c)⟩ =
        ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          (((A s⁻¹ * R.slotAction h⁻¹) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
            W.castLineL T readers hreaders (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)
              (leftLift T.σ u ρ) eu' b' (τ c) ⟨0, M.size_pos b'⟩ ⟨0, hsize (τ c)⟩) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, hinv, Matrix.one_mul, Matrix.one_kronecker_one,
        Matrix.one_mulVec]
    have hex : ∃ j' k', (T.unitL laws mat A readers hreaders ρ e ℓ *
        ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) *ᵥ
        W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu (τ.symm b') c j' k' ≠ 0 := by
      by_contra hall
      push Not at hall
      apply himg
      rw [hback, Matrix.mulVec_mulVec, hexp, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun k' _ => ?_
      rw [Matrix.mulVec_smul, hall j' k', smul_zero]
    obtain ⟨j', k', hjk⟩ := hex
    have hU0 : (T.unitL laws mat A readers hreaders ρ e ℓ *
        ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) *ᵥ
        W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu (τ.symm b') c ⟨0, M.size_pos (τ.symm b')⟩
          ⟨0, hsize c⟩ ≠ 0 :=
      fun h0 => hjk (W.image_castLineL_eq_zero T readers hreaders hU'φ hU'r tu eu (τ.symm b') c _ _ h0 j' k')
    have hb₁ : M.leftOf (T.selWord readers hreaders tu (leftLift T.σ u ρ * s)) c = some (τ.symm b') := by
      by_contra hne'
      apply hU0
      rw [W.castLineL_off T readers hreaders tu _ eu (τ.symm b') c hne', Matrix.mulVec_zero]
    refine (W.fullRowOfL_ne_zero_iff T readers hreaders hsize hA hT hR ρ e ℓ hc hs h s tu eu ev hl c).mpr
      ⟨τ.symm b', hb₁, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hU0

end WordLines

end SymPlGH.Evaluation.Odd.Record
