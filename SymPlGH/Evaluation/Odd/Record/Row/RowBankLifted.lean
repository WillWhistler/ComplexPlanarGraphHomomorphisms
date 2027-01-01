module

public import SymPlGH.Evaluation.Odd.Record.RowsEvalEq

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bank of the full rows at lifts

Lemmas 13.25, 13.27 and 15.23 and Theorem 13.30. A selected vector on the lines of a word
fixed on the left by a corner `q₁` and on the right by a corner `q₂` has its coefficients zero or a multiple of a
column of `q₁` times a row of `q₂`, at any reading of the letters of the word (`WordLines.coefOf_corners`). A
multiplicative invertible map sends the diagonal matrix units to corners (`MoritaLines.mul_unit_corner`).

At a node at lifts the value at the unit is twisted by its stored list `φ = α_top A_t` (`unitL_twistedBy`), and the
input line, at the lift `(left lift) · s`, is moved by `ψ = α_h A_s`, which passes the input word from that lift to
its left lift: the image of the line `(b, c, j, k)` is fixed on the left by the corner `φ ψ (e_(b,j,j))` and on the
right by the corner `ψ (e_(c,k,k))` (`WordLines.unitL_slot_leftMul`, `unitL_slot_passRightAct`), so its row is zero or a
multiple of a bank vector of these corners (`coefOfL_image_corners`), and the full row of the node is zero or a
multiple of a full bank vector (`fullRowOfL_twisted`). The products `φ ψ` and the moves `ψ` lie in the finite set of
the stored lists `α_g A_t` (`storedList_mul`): every bank containing the full bank vectors of the stored lists
contains every full row of a consistent node at lifts keeping the selected parts (`inLines_fullRowOfL`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- A multiplicative matrix of the reference is multiplicative on the product. -/
theorem RecordDatum.mulVec_prod_of_mul_eq (laws : R.Laws) {ψ : Matrix R.Reg R.Reg L.K}
    (hψ : ψ * R.mul = R.mul * (ψ ⊗ₖ ψ)) (u v : R.Reg → L.K) :
    ψ *ᵥ R.prod u v = R.prod (ψ *ᵥ u) (ψ *ᵥ v) := by
  rw [R.prod_eq_leftMul_mulVec, R.prod_eq_leftMul_mulVec, Matrix.mulVec_mulVec, ← R.leftMulR_eq laws,
    R.leftMul_of_mul_eq laws hψ, ← Matrix.mulVec_mulVec, R.leftMulR_eq laws]

/-- `(ψ ⊗ I)(L_z ⊗ I) = (L_(ψ z) ⊗ I)(ψ ⊗ I)` for a multiplicative `ψ`. -/
theorem RecordDatum.kron_leftMul_of_mul_eq (laws : R.Laws) {Y : Type} [Fintype Y] [DecidableEq Y]
    {ψ : Matrix R.Reg R.Reg L.K} (hψ : ψ * R.mul = R.mul * (ψ ⊗ₖ ψ)) (z : R.Reg → L.K) :
    (ψ ⊗ₖ (1 : Matrix Y Y L.K)) * (leftMulR (R.regAlgebra laws) z ⊗ₖ (1 : Matrix Y Y L.K)) =
      (leftMulR (R.regAlgebra laws) (ψ *ᵥ z) ⊗ₖ (1 : Matrix Y Y L.K)) * (ψ ⊗ₖ (1 : Matrix Y Y L.K)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, R.leftMul_of_mul_eq laws hψ]

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- **The bank vector of two corners**: the column `x` of `ψ₁(e_(x₀,x₀))` times the row `z` of `ψ₂(e_(z₀,z₀))`. -/
def bankVecM (ψ₁ ψ₂ : Matrix R.Reg R.Reg L.K) (x₀ z₀ x z : M.UnitIdx) : M.UnitIdx × M.UnitIdx → L.K :=
  fun p => M.leftCoef (ψ₁ *ᵥ M.unit x₀.1 x₀.2 x₀.2) p.1 x * M.rightCoef (ψ₂ *ᵥ M.unit z₀.1 z₀.2 z₀.2) z p.2

/-- **The full bank vector of two corners**: the input index `j` of the block of `x₀` moved by `ψ₁(e_(j,j₀))`. -/
def fullBankVecM (ψ₁ ψ₂ : Matrix R.Reg R.Reg L.K) (x₀ z₀ x z : M.UnitIdx) :
    M.UnitIdx × (M.UnitIdx × M.UnitIdx) → L.K :=
  fun q => if h : q.1.1 = x₀.1 then
      ∑ m : Fin (M.size q.2.1.1), M.coord (ψ₁ *ᵥ M.unit x₀.1 (h ▸ q.1.2) x₀.2) q.2.1.1 q.2.1.2 m *
        M.bankVecM ψ₁ ψ₂ x₀ z₀ x z (⟨q.2.1.1, m⟩, q.2.2)
    else 0

/-- The full bank vector of two permutations is the matrix full bank vector of their slot actions.
-/
theorem fullBankVec_eq_fullBankVecM (g₁ g₂ : R.Perms) (x₀ z₀ x z : M.UnitIdx) :
    M.fullBankVec g₁ g₂ x₀ z₀ x z = M.fullBankVecM (R.slotAction g₁) (R.slotAction g₂) x₀ z₀ x z := rfl

/-- **A multiplicative invertible map sends the diagonal matrix units to corners.** -/
theorem mul_unit_corner {ψ ψ' : Matrix R.Reg R.Reg L.K} (hψ : ψ * R.mul = R.mul * (ψ ⊗ₖ ψ))
    (hinv : ψ * ψ' = 1) (b : Fin M.blocks) (j : Fin (M.size b)) (w : R.Reg → L.K) :
    R.prod (R.prod (ψ *ᵥ M.unit b j j) w) (ψ *ᵥ M.unit b j j) =
      M.coord (ψ' *ᵥ w) b j j • (ψ *ᵥ M.unit b j j) := by
  have hw : w = ψ *ᵥ (ψ' *ᵥ w) := by rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  conv_lhs => rw [hw]
  rw [← R.mulVec_prod_of_mul_eq laws hψ, ← R.mulVec_prod_of_mul_eq laws hψ, M.unit_corner, Matrix.mulVec_smul]

end MoritaLines

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- A vector at a lift read in the coordinates of its typed word. -/
abbrev typedView {v : List (Fin n)} (l : H) (y : R.Reg × WordIdx T.dim v → L.K) :
    R.Reg × WordIdx R.letterDim (T.word v l) → L.K :=
  fun q => y (q.1, T.wordEquiv v l q.2)

/-- The selection at a lift fixes every typed view. -/
theorem selAt_typedView (tw : TSel readers) (l : H) {v : List (Fin n)} (y : R.Reg × WordIdx T.dim v → L.K)
    (hy : T.selAtL laws v l tw.pos *ᵥ y = y) :
    R.selAt laws (T.word v l) (R.posOf (T.selWord readers hreaders tw l)) *ᵥ T.typedView l y = T.typedView l y := by
  rw [T.posOf_selWord readers hreaders]
  have h2 := hy
  unfold LiftedLetters.selAtL at h2
  rw [show (Prod.map id ⇑(T.wordEquiv v l).symm : R.Reg × WordIdx T.dim v → _) =
      ⇑((Equiv.refl R.Reg).prodCongr (T.wordEquiv v l).symm) from rfl, Matrix.submatrix_mulVec_equiv] at h2
  funext q
  have h3 := congrFun h2 (q.1, T.wordEquiv v l q.2)
  simpa [Function.comp_def, Prod.map] using h3

/-- Left multiplication on a typed view is the typed view of the left multiplication. -/
theorem leftMul_typedView {v : List (Fin n)} (l : H) (y : R.Reg × WordIdx T.dim v → L.K) (w : R.Reg → L.K) :
    (leftMulR (R.regAlgebra laws) w ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim (T.word v l)) (WordIdx R.letterDim (T.word v l)) L.K)) *ᵥ
      T.typedView l y =
      T.typedView l ((leftMulR (R.regAlgebra laws) w ⊗ₖ (1 : Matrix (WordIdx T.dim v) (WordIdx T.dim v) L.K)) *ᵥ y) :=
  WordLines.kron_one_mulVec_comp _ (T.wordEquiv v l) y

/-- The right action on a typed view is the typed view of the right action through the passage. -/
theorem passRightAct_typedView {v : List (Fin n)} (l : H) (y : R.Reg × WordIdx T.dim v → L.K) (z : R.Reg → L.K) :
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word v l)) z *ᵥ T.typedView l y =
      T.typedView l (passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) v l) z *ᵥ y) := by
  rw [WordLines.passRightAct_wordPassage_view (laws := laws) T v l z, Matrix.submatrix_mulVec_equiv]
  funext q
  simp [Function.comp_def, Equiv.prodCongr_apply, LiftedLetters.typedView, Prod.map]

end LiftedLetters

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)

/-- Left multiplication by a matrix unit on a line read on letter lists (`line_left`). -/
theorem leftMul_castLine (sw : SelWord R) {u : List (Fin R.letters)} (e : sw.letters = u) (b c : Fin M.blocks)
    (j : Fin (M.size b)) (k : Fin (M.size c)) (b' : Fin M.blocks) (j' j'' : Fin (M.size b')) :
    (leftMulR (R.regAlgebra laws) (M.unit b' j' j'') ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ W.castLine sw e b c j k =
      if h : b' = b then (if (h ▸ j'') = j then W.castLine sw e b c (h ▸ j') k else 0) else 0 := by
  subst e
  unfold castLine
  simp only [castIdx_rfl, Prod.mk.eta]
  exact W.line_left sw b c j k b' j' j''

/-- The right action of a matrix unit on a line read on letter lists (`line_right`). -/
theorem passRightAct_castLine (sw : SelWord R) {u : List (Fin R.letters)} (e : sw.letters = u)
    (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) (c' : Fin M.blocks) (k' k'' : Fin (M.size c')) :
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (M.unit c' k' k'') *ᵥ
        W.castLine sw e b c j k =
      if h : c' = c then (if (h ▸ k') = k then W.castLine sw e b c j (h ▸ k'') else 0) else 0 := by
  subst e
  unfold castLine
  simp only [castIdx_rfl, Prod.mk.eta]
  exact W.line_right sw b c j k c' k' k''

/-- **A selected vector fixed by two corners lies on one line**, at any reading of the letters of the word
(`coef4_corners`). -/
theorem coefOf_corners (sw : SelWord R) (hv : ∀ s ∈ sw, M.isLine s.1) {u : List (Fin R.letters)}
    (e : sw.letters = u) (y : R.Reg × WordIdx R.letterDim u → L.K) (hy : R.selAt laws u (R.posOf sw) *ᵥ y = y)
    (q₁ q₂ : R.Reg → L.K)
    (hl : (leftMulR (R.regAlgebra laws) q₁ ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
      y = y)
    (hr : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) q₂ *ᵥ y = y)
    (c₁ : ∀ w, ∃ l : L.K, R.prod (R.prod q₁ w) q₁ = l • q₁)
    (c₂ : ∀ w, ∃ l : L.K, R.prod (R.prod q₂ w) q₂ = l • q₂) :
    (∀ b c j k, W.coefOf sw e y b c j k = 0) ∨
      ∃ (μ : L.K) (b₀ : Fin M.blocks) (p : Fin (M.size b₀)) (c₀ : Fin M.blocks) (r : Fin (M.size c₀)),
        ∀ b c j k, W.coefOf sw e y b c j k = μ * ((if h : b₀ = b then M.coord q₁ b j (h ▸ p) else 0) *
          (if h : c₀ = c then M.coord q₂ c (h ▸ r) k else 0)) := by
  subst e
  have hy' : selProj R laws sw *ᵥ y = y := by rw [R.selProj_eq_selAt laws sw]; exact hy
  exact W.coef4_corners sw hv y hy' q₁ q₂ hl hr c₁ c₂

/-- **Left multiplication on the coefficients** of a selected vector on line letters, at any reading of the letters
(`left_expand4`). -/
theorem coefOf_leftMul (sw : SelWord R) (hv : ∀ s ∈ sw, M.isLine s.1) {u : List (Fin R.letters)}
    (e : sw.letters = u) (y : R.Reg × WordIdx R.letterDim u → L.K) (hy : R.selAt laws u (R.posOf sw) *ᵥ y = y)
    (w : R.Reg → L.K) (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    W.coefOf sw e ((leftMulR (R.regAlgebra laws) w ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ y) b c j k =
      ∑ m, M.coord w b j m * W.coefOf sw e y b c m k := by
  subst e
  have hy' : selProj R laws sw *ᵥ y = y := by rw [R.selProj_eq_selAt laws sw]; exact hy
  have ex := W.expand4_coef4 sw hv y hy'
  show W.coef4 sw _ b c j k = ∑ m, M.coord w b j m * W.coef4 sw y b c m k
  conv_lhs => rw [ex]
  rw [W.left_expand4, W.coef4_expand4 sw hv _ (supp_left sw _ (W.coef4_supp sw _))]

/-! ## The rows at lifts in the bank -/

section Lifted

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}

/-- **Left multiplication by a matrix unit on a line at a lift** (`line_left`). -/
theorem leftMul_castLineL (tw : TSel readers) (l : H) {u : List (Fin n)} (e : tw.letters = u) (b c : Fin M.blocks)
    (j : Fin (M.size b)) (k : Fin (M.size c)) (b' : Fin M.blocks) (j' j'' : Fin (M.size b')) :
    (leftMulR (R.regAlgebra laws) (M.unit b' j' j'') ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
        W.castLineL T readers hreaders tw l e b c j k =
      if h : b' = b then (if (h ▸ j'') = j then W.castLineL T readers hreaders tw l e b c (h ▸ j') k else 0)
        else 0 := by
  have h1 := W.leftMul_castLine (T.selWord readers hreaders tw l) (T.letters_selWord readers hreaders tw l e) b c j k
    b' j' j''
  unfold castLineL
  rw [kron_one_mulVec_comp _ (T.wordEquiv u l).symm, h1]
  split_ifs <;> rfl

/-- **The right action of a matrix unit on a line at a lift**, through the passage of the word at the lift
(`line_right`). -/
theorem passRightAct_castLineL (tw : TSel readers) (l : H) {u : List (Fin n)} (e : tw.letters = u)
    (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) (c' : Fin M.blocks) (k' k'' : Fin (M.size c')) :
    passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l) (M.unit c' k' k'') *ᵥ
        W.castLineL T readers hreaders tw l e b c j k =
      if h : c' = c then (if (h ▸ k') = k then W.castLineL T readers hreaders tw l e b c j (h ▸ k'') else 0)
        else 0 := by
  have h1 := W.passRightAct_castLine (T.selWord readers hreaders tw l) (T.letters_selWord readers hreaders tw l e) b c
    j k c' k' k''
  have h2 := T.passRightAct_typedView (laws := laws) l (W.castLineL T readers hreaders tw l e b c j k)
    (M.unit c' k' k'')
  have h3 : T.typedView l (W.castLineL T readers hreaders tw l e b c j k) =
      W.castLine (T.selWord readers hreaders tw l) (T.letters_selWord readers hreaders tw l e) b c j k := by
    funext q
    simp [castLineL]
  rw [h3, h1] at h2
  funext q
  have h4 := congrFun h2 (q.1, (T.wordEquiv u l).symm q.2)
  simp only [LiftedLetters.typedView, Equiv.apply_symm_apply] at h4
  rw [← h4]
  split_ifs <;> simp [castLineL]

/-- **Left multiplication on the coefficients at a lift** of a selected vector on line letters (`coefOf_leftMul`). -/
theorem coefOfL_leftMul (tw : TSel readers) (l : H) (hv : ∀ x ∈ T.selWord readers hreaders tw l, M.isLine x.1)
    {v : List (Fin n)} (e : tw.letters = v) (y : R.Reg × WordIdx T.dim v → L.K)
    (hy : T.selAtL laws v l tw.pos *ᵥ y = y) (w : R.Reg → L.K) (b c : Fin M.blocks) (j : Fin (M.size b))
    (k : Fin (M.size c)) :
    W.coefOfL T readers hreaders tw l e
        ((leftMulR (R.regAlgebra laws) w ⊗ₖ (1 : Matrix (WordIdx T.dim v) (WordIdx T.dim v) L.K)) *ᵥ y) b c j k =
      ∑ m, M.coord w b j m * W.coefOfL T readers hreaders tw l e y b c m k := by
  have h := W.coefOf_leftMul (T.selWord readers hreaders tw l) hv (T.letters_selWord readers hreaders tw l e)
    (T.typedView l y) (T.selAt_typedView readers hreaders tw l y hy) w b c j k
  rw [T.leftMul_typedView (laws := laws)] at h
  exact h

/-- **The left action through a node at lifts after the move of its input**: the value at the unit after
`α_h A_s` intertwines `L_z` with `L_(φ ψ z)`, `φ = α_top A_t` the stored list of the node and `ψ = α_h A_s`. -/
theorem unitL_slot_leftMul (hA : TwistLaws R A act) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (s : H) (z : R.Reg → L.K) :
    T.unitL laws mat A readers hreaders ρ e ℓ *
        (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *
          (leftMulR (R.regAlgebra laws) z ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) =
      (leftMulR (R.regAlgebra laws)
          (((R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) * (R.slotAction h * A s)) *ᵥ z) ⊗ₖ
          (1 : Matrix (WordIdx T.dim v) (WordIdx T.dim v) L.K)) *
        (T.unitL laws mat A readers hreaders ρ e ℓ *
          ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) := by
  have hψ : (R.slotAction h * A s) * R.mul = R.mul * ((R.slotAction h * A s) ⊗ₖ (R.slotAction h * A s)) :=
    R.mulHom_mul (R.slotAction_mul_eq laws h) (hA.mul_hom s)
  rw [R.kron_leftMul_of_mul_eq laws hψ, ← Matrix.mul_assoc, T.unitL_twistedBy hA ρ e ℓ, Matrix.mul_assoc,
    Matrix.mulVec_mulVec]

/-- **The right action through a node at lifts after the move of its input**, the input at the lift
`(left lift) · s`. -/
theorem unitL_slot_passRightAct (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (s : H)
    (z : R.Reg → L.K) :
    T.unitL laws mat A readers hreaders ρ e ℓ *
        (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *
          passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ * s)) z) =
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v ρ))
          ((R.slotAction h * A s) *ᵥ z) *
        (T.unitL laws mat A readers hreaders ρ e ℓ *
          ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) := by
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
  rw [twist_passRightAct hP hψ, ← Matrix.mul_assoc, T.unitL_rightLin hA ρ e ℓ, Matrix.mul_assoc]

/-- **The image of a line at lifts is selected at the output positions** (`image_expandL`). -/
theorem image_selL (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders)
    (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act e) (h : R.Perms) (s : H) (tu : TSel readers)
    (eu : tu.letters = u) (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    T.selAtL laws v (leftLift T.σ v ρ) (T.outSelL readers hreaders couponOutL ρ e ℓ
        (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)).pos *ᵥ
      (T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
        (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j k)) =
      T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
        (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
          W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j k) := by
  have hm : (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu).letters = u := by
    rw [T.letters_moveSel, eu]
  have sm := hs ρ ℓ _ hm hc
  have hy := W.twist_castLineL_sel T readers hreaders hA hT hR h s tu (leftLift T.σ u ρ * s) (leftLift T.σ u ρ)
    (by rw [inv_mul_cancel_left]) eu b c j k
  rw [← hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, sm, ← Matrix.mulVec_mulVec]

/-- **The image of a line at lifts lies on one line of the output word** (Theorem 13.30 at lifts): its coefficients are
zero or a multiple of a column of the corner `φ ψ (e_(b,j,j))` times a row of the corner `ψ (e_(c,k,k))`, with
`φ = α_top A_t` the stored list of the node and `ψ = α_h A_s` the move of its input. -/
theorem coefOfL_image_corners (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act e) (h : R.Perms) (s : H) (tu : TSel readers)
    (eu : tu.letters = u)
    (ev : (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)).letters = v)
    (hl : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ), M.isLine x.1)
    (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    (∀ b' c' j' k', W.coefOfL T readers hreaders _ (leftLift T.σ v ρ) ev
        (T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
          (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
            W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j k)) b' c' j' k' = 0) ∨
      ∃ (μ : L.K) (b₀ : Fin M.blocks) (p : Fin (M.size b₀)) (c₀ : Fin M.blocks) (r : Fin (M.size c₀)),
        ∀ b' c' j' k', W.coefOfL T readers hreaders _ (leftLift T.σ v ρ) ev
          (T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
            (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
              W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j k)) b' c' j' k' =
          μ * ((if hb : b₀ = b' then M.coord (((R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) *
              (R.slotAction h * A s)) *ᵥ M.unit b j j) b' j' (hb ▸ p) else 0) *
            (if hc' : c₀ = c' then M.coord ((R.slotAction h * A s) *ᵥ M.unit c k k) c' (hc' ▸ r) k' else 0)) := by
  set Y := T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
    (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
      W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j k) with hYdef
  have hlineL : (leftMulR (R.regAlgebra laws) (M.unit b j j) ⊗ₖ
      (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
        W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j k =
      W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j k := by
    rw [W.leftMul_castLineL T readers hreaders]
    simp
  have hlineR : passRightAct (R.regAlgebra laws)
      (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ * s)) (M.unit c k k) *ᵥ
        W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j k =
      W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j k := by
    rw [W.passRightAct_castLineL T readers hreaders]
    simp
  have hYl : (leftMulR (R.regAlgebra laws) (((R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) *
      (R.slotAction h * A s)) *ᵥ M.unit b j j) ⊗ₖ (1 : Matrix (WordIdx T.dim v) (WordIdx T.dim v) L.K)) *ᵥ Y =
      Y := by
    have key := unitL_slot_leftMul T readers hreaders (laws := laws) (mat := mat) hA ρ e ℓ h s (M.unit b j j)
    conv_rhs => rw [hYdef, ← hlineL]
    rw [hYdef]
    simp only [Matrix.mulVec_mulVec]
    rw [← key]
  have hYr : passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v ρ))
      ((R.slotAction h * A s) *ᵥ M.unit c k k) *ᵥ Y = Y := by
    have key := unitL_slot_passRightAct T readers hreaders (mat := mat) hA hT ρ e ℓ h s (M.unit c k k)
    conv_rhs => rw [hYdef, ← hlineR]
    rw [hYdef]
    simp only [Matrix.mulVec_mulVec]
    rw [← key]
  have hφ : ∀ (g : R.Perms) (t : H), (R.slotAction g * A t) * R.mul =
      R.mul * ((R.slotAction g * A t) ⊗ₖ (R.slotAction g * A t)) :=
    fun g t => R.mulHom_mul (R.slotAction_mul_eq laws g) (hA.mul_hom t)
  have hinv : ∀ (g : R.Perms) (t : H), (R.slotAction g * A t) * (R.adj (A t) * R.slotAction g⁻¹) = 1 := by
    intro g t
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A t), hA.mul_adj, Matrix.one_mul, ← laws.slotAction_mul,
      mul_inv_cancel, laws.slotAction_one]
  have hinvφψ : ((R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) * (R.slotAction h * A s)) *
      ((R.adj (A s) * R.slotAction h⁻¹) *
        (R.adj (A (nodeTwist T.σ u v ρ)) * R.slotAction (Expr.top e ℓ)⁻¹)) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.slotAction h * A s), hinv, Matrix.one_mul, hinv]
  have hy := T.selAt_typedView readers hreaders _ (leftLift T.σ v ρ) Y
    (W.image_selL T readers hreaders hA hT hR ρ e ℓ hc hs h s tu eu b c j k)
  have hl' : (leftMulR (R.regAlgebra laws) (((R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) *
      (R.slotAction h * A s)) *ᵥ M.unit b j j) ⊗ₖ (1 : Matrix (WordIdx R.letterDim (T.word v (leftLift T.σ v ρ)))
        (WordIdx R.letterDim (T.word v (leftLift T.σ v ρ))) L.K)) *ᵥ T.typedView (leftLift T.σ v ρ) Y =
      T.typedView (leftLift T.σ v ρ) Y := by
    rw [T.leftMul_typedView (laws := laws), hYl]
  have hr' : passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word v (leftLift T.σ v ρ)))
      ((R.slotAction h * A s) *ᵥ M.unit c k k) *ᵥ T.typedView (leftLift T.σ v ρ) Y =
      T.typedView (leftLift T.σ v ρ) Y := by
    rw [T.passRightAct_typedView (laws := laws), hYr]
  exact W.coefOf_corners (T.selWord readers hreaders _ (leftLift T.σ v ρ)) hl
    (T.letters_selWord readers hreaders _ _ ev) _ hy _ _ hl' hr'
    (fun w => ⟨_, M.mul_unit_corner (R.mulHom_mul (hφ _ _) (hφ h s)) hinvφψ b j w⟩)
    (fun w => ⟨_, M.mul_unit_corner (hφ h s) (hinv h s) c k w⟩)

/-- **The full row of a node at lifts lies on one full bank vector** (Theorem 13.30 at lifts, with
the width of Lemma 15.23): it is zero, or a multiple of the full bank vector of the corners of `φ ψ`
and `ψ` at an input index of the left
block of the input word and the column. -/
theorem fullRowOfL_twisted (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
    (hs : T.KeepsSelL readers hreaders couponOutL laws mat A act e) (h : R.Perms) (s : H) (tu : TSel readers)
    (eu : tu.letters = u)
    (ev : (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)).letters = v)
    (hl : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ
      (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu)) (leftLift T.σ v ρ), M.isLine x.1) (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev c = 0 ∨
      ∃ (μ : L.K) (x₀ x z : M.UnitIdx),
        W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev c =
          μ • M.fullBankVecM ((R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) * (R.slotAction h * A s))
            (R.slotAction h * A s) x₀ ⟨c, ⟨0, hsize c⟩⟩ x z := by
  cases hb : M.leftOf (T.selWord readers hreaders tu (leftLift T.σ u ρ * s)) c with
  | none =>
      left
      funext q
      exact W.trueRowL_input_off T readers hreaders hsize ρ e ℓ h s tu _ eu ev q.1.1 c (by rw [hb]; simp) _ _ _ _ _
  | some b =>
      rcases Nat.eq_zero_or_pos (M.size b) with hb0 | hbpos
      · left
        funext q
        by_cases hq : q.1.1 = b
        · exact absurd (hq ▸ q.1.2).2 (by omega)
        · exact W.trueRowL_input_off T readers hreaders hsize ρ e ℓ h s tu _ eu ev q.1.1 c
            (by rw [hb]; exact fun e' => hq (Option.some.inj e').symm) _ _ _ _ _
      set j₀ : Fin (M.size b) := ⟨0, hbpos⟩
      have move : ∀ (j : Fin (M.size b)) (b' c' : Fin M.blocks) (j' : Fin (M.size b')) (k' : Fin (M.size c')),
          W.trueRowL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev b c j b' c' j' k' =
            ∑ m, M.coord (((R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) * (R.slotAction h * A s)) *ᵥ
                M.unit b j j₀) b' j' m *
              W.trueRowL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev b c j₀ b' c' m k' := by
        intro j b' c' j' k'
        have hline : W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j ⟨0, hsize c⟩ =
            (leftMulR (R.regAlgebra laws) (M.unit b j j₀) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
              W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j₀ ⟨0, hsize c⟩ := by
          rw [W.leftMul_castLineL T readers hreaders]
          simp
        have key := unitL_slot_leftMul T readers hreaders (laws := laws) (mat := mat) hA ρ e ℓ h s (M.unit b j j₀)
        have himg : T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
            (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
              W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j ⟨0, hsize c⟩) =
            (leftMulR (R.regAlgebra laws) (((R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) *
                (R.slotAction h * A s)) *ᵥ M.unit b j j₀) ⊗ₖ
              (1 : Matrix (WordIdx T.dim v) (WordIdx T.dim v) L.K)) *ᵥ
              (T.unitL laws mat A readers hreaders ρ e ℓ *ᵥ
                (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
                  W.castLineL T readers hreaders tu (leftLift T.σ u ρ * s) eu b c j₀ ⟨0, hsize c⟩)) := by
          rw [hline]
          simp only [Matrix.mulVec_mulVec]
          rw [key]
        unfold trueRowL
        rw [himg]
        exact W.coefOfL_leftMul T readers hreaders _ _ hl ev _
          (W.image_selL T readers hreaders hA hT hR ρ e ℓ hc hs h s tu eu b c j₀ ⟨0, hsize c⟩) _ b' c' j' k'
      rcases W.coefOfL_image_corners T readers hreaders hA hT hR ρ e ℓ hc hs h s tu eu ev hl b c j₀ ⟨0, hsize c⟩ with
        h0 | ⟨μ, b₀, p, c₀, r, hμ⟩
      · left
        funext ⟨⟨b', j⟩, pq⟩
        by_cases hq : b' = b
        · subst hq
          show W.trueRowL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev b' c j pq.1.1 pq.2.1 pq.1.2 pq.2.2 = 0
          rw [move j]
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [show W.trueRowL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev b' c j₀ pq.1.1 pq.2.1 m pq.2.2 = 0
            from h0 _ _ _ _, mul_zero]
        · exact W.trueRowL_input_off T readers hreaders hsize ρ e ℓ h s tu _ eu ev b' c
            (by rw [hb]; exact fun e' => hq (Option.some.inj e').symm) _ _ _ _ _
      · right
        refine ⟨μ, ⟨b, j₀⟩, ⟨b₀, p⟩, ⟨c₀, r⟩, ?_⟩
        funext ⟨⟨b', j⟩, ⟨⟨b'', j''⟩, ⟨c'', k''⟩⟩⟩
        by_cases hq : b' = b
        · subst hq
          simp only [fullRowOfL, MoritaLines.fullBankVecM, dite_true, Pi.smul_apply, smul_eq_mul]
          rw [move j]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [show W.trueRowL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev b' c j₀ b'' c'' m k'' = _
            from hμ _ _ _ _]
          simp only [MoritaLines.bankVecM, MoritaLines.leftCoef, MoritaLines.rightCoef]
          ring
        · have hz : W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu _ eu ev c
              (⟨b', j⟩, (⟨b'', j''⟩, ⟨c'', k''⟩)) = 0 :=
            W.trueRowL_input_off T readers hreaders hsize ρ e ℓ h s tu _ eu ev b' c
              (by rw [hb]; exact fun e' => hq (Option.some.inj e').symm) _ _ _ _ _
          rw [hz]
          simp [MoritaLines.fullBankVecM, hq]

/-- **Every bank of the full bank vectors of the stored lists contains the full rows of the nodes at lifts**
(Theorem 13.30 at lifts; Lemma 13.27): at a consistent node at lifts keeping the selected parts, with the
output selected word of line letters at its left lift, the full row at every column is zero or a nonzero multiple of a
representative. -/
theorem inLines_fullRowOfL (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) {N : ℕ} (rep : Fin N → M.FullRow)
    (hrep : ∀ (g₁ : R.Perms) (t₁ : H) (g₂ : R.Perms) (t₂ : H) (x₀ z₀ x z : M.UnitIdx) (μ : L.K),
      InRowBank rep (μ • M.fullBankVecM (storedList R A g₁ t₁) (storedList R A g₂ t₂) x₀ z₀ x z)) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (s : H)
      (tu tv : TSel readers) (eu : tu.letters = u) (ev : tv.letters = v) (c : Fin M.blocks),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ →
      T.KeepsSelL readers hreaders couponOutL laws mat A act e →
      (∀ x ∈ T.selWord readers hreaders tv (leftLift T.σ v ρ), M.isLine x.1) →
      tv = T.outSelL readers hreaders couponOutL ρ e ℓ (T.moveSel readers hreaders h (leftLift T.σ u ρ) tu) →
      InLines rep (W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev c) := by
  intro ρ u v e ℓ h s tu tv eu ev c hc hs hl htv
  subst htv
  rcases W.fullRowOfL_twisted T readers hreaders hsize hA hT hR ρ e ℓ hc hs h s tu eu ev hl c with
    h0 | ⟨μ, x₀, x, z, hμ⟩
  · exact Or.inl h0
  · rw [hμ]
    have hsl : (R.slotAction (Expr.top e ℓ) * A (nodeTwist T.σ u v ρ)) * (R.slotAction h * A s) =
        storedList R A (Expr.top e ℓ * act (nodeTwist T.σ u v ρ) h) (nodeTwist T.σ u v ρ * s) :=
      storedList_mul laws hA _ _ _ _
    rw [hsl]
    exact hrep _ _ h s x₀ _ x z μ

end Lifted

end WordLines

end SymPlGH.Evaluation.Odd.Record
