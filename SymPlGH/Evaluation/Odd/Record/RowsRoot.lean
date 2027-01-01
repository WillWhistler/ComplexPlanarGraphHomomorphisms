module

public import SymPlGH.Evaluation.Odd.Record.RowsExpr

/-!
# The record at the root from the row of the closed expression

Lemmas 14.34 and 14.37, with Lemma 13.28. A right-linear map `X` of the closed word is the left
multiplication by `γ = X(1)` (`closed_eq_leftMul`), so the root reading of its left extension is a fixed linear
functional of `γ` (`readRoot_leftExtend`, with the weights `rootWeight` of the datum), and a combination of the root
constants of the matrix units with the coefficients of the images of the lines of the empty word
(`WordLines.readRoot_eq_rows`). The value at the unit of a closed labelled term is such a map: the record is read from
the row of the closed expression (`recordOf_eq_weight`, `WordLines.recordOf_eq_rows`), and so is the record of a closed
expression at lifts from its row at lifts (`WordLines.liftRecord_eq_rows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordDatum

variable (R)

/-- The weight of a coordinate of `γ` in the root reading: `ζ(m(a ⊗ e_s b))` summed against
`m^*(h) = Σ a ⊗ b`. -/
def rootWeight (s : R.Reg) : L.K :=
  ∑ i, R.reading i * ∑ a, ∑ b, (∑ t, R.mul i (a,t) * R.mul t (s,b)) * ∑ j, R.comul (a,b) j * R.root j

/-- The unit of the reference as a vector of `F(Y_[])`. -/
def unitVec : R.Reg × WordIdx R.letterDim [] → L.K := fun q => R.unit q.1

variable {R}

/-- **The root reading of the left extension of a closed right-linear map is a linear functional of `γ = X(1)`.** -/
theorem readRoot_leftExtend (laws : R.Laws)
    (X : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K)
    (hX : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K) X) :
    Expr.readRoot R.comul R.root R.reading (leftExtend (R.regAlgebra laws) X) =
      ∑ s, (X *ᵥ R.unitVec) (s,()) * R.rootWeight s := by
  simp only [Expr.readRoot, LinearMap.coe_mk, AddHom.coe_mk, leftExtend, Matrix.of_apply, regAlgebra]
  have hγ : ∀ t b : R.Reg, X (t,()) (b,()) = ∑ s, R.mul t (s,b) * (X *ᵥ R.unitVec) (s,()) := by
    intro t b
    rw [R.closed_eq_leftMul laws hX t b]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    simp only [Matrix.mulVec, dotProduct, unitVec, Fintype.sum_prod_type, Fintype.sum_unique]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [hγ, rootWeight, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, i, 2, a, 2, b, 2, j]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, a, 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i, 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The record of a closed labelled expression is the root reading of the left extension of its value at the unit. -/
theorem recordOf_eq_readRoot (laws : R.Laws) (e : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount e) :
    R.recordOf laws e ℓ =
      Expr.readRoot R.comul R.root R.reading (leftExtend (R.regAlgebra laws) (R.unitOf laws e ℓ)) := by
  change Expr.readRoot R.comul R.root R.reading (R.termOf laws e ℓ) = _
  have ht : R.termOf laws e ℓ = leftExtend (R.regAlgebra laws) (R.unitOf laws e ℓ) :=
    eq_leftExtend_atUnit laws (R.term_leftLinear laws e ℓ)
  rw [ht]

/-- **The record of a closed labelled expression is a linear functional of `γ = X(1)`.** -/
theorem recordOf_eq_weight (laws : R.Laws) (e : Expr R.signature [] []) (ℓ : Expr.Labels R.Perms R.readerCount e) :
    R.recordOf laws e ℓ = ∑ s, (R.unitOf laws e ℓ *ᵥ R.unitVec) (s,()) * R.rootWeight s := by
  rw [R.recordOf_eq_readRoot laws e ℓ, R.readRoot_leftExtend laws _ (R.term_rightLin laws e ℓ)]

end RecordDatum

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K} {A : H → Matrix R.Reg R.Reg L.K}

/-- The term at lifts of an expression is the left extension of its value at the unit. -/
theorem liftTerm_eq_leftExtend (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
    Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution R A) readers
        (T.liftedReader readers hreaders) ρ e ℓ =
      leftExtend (R.regAlgebra laws) (T.unitL laws mat A readers hreaders ρ e ℓ) :=
  RecordDatum.eq_leftExtend_atUnit laws (R.liftTerm_leftLinear laws T.dim T.σ (T.passage laws) mat A readers
    (T.liftedReader readers hreaders) ρ e ℓ)

end LiftedLetters

namespace WordLines

variable {laws : R.Laws} {M : MoritaLines R laws} (W : WordLines M)

/-- The root constant of a matrix unit: the root reading of `γ = e_(c,j',j)`. -/
def rootConst (c : Fin M.blocks) (j' j : Fin (M.size c)) : L.K := ∑ s, M.unit c j' j s * R.rootWeight s

/-- The cast line of the empty word is the block unit when the blocks agree and zero otherwise. -/
theorem castLine_nil (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    W.castLine ([] : SelWord R) rfl b c j k =
      if h : b = c then (fun p => M.unit c (h ▸ j) k p.1) else (fun _ => 0) := by
  unfold castLine
  simp only [castIdx_rfl, Prod.mk.eta]
  rw [W.line_nil]

/-- **The root reading of a closed right-linear map from its row** (Lemmas 14.34 and 14.37): the root constants of the
matrix units against the coefficients of the images of the lines of the empty word, column by column. -/
theorem readRoot_eq_rows (hsize : ∀ b, 0 < M.size b)
    (X : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K)
    (hX : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K) X) :
    Expr.readRoot R.comul R.root R.reading (leftExtend (R.regAlgebra laws) X) =
      ∑ c, ∑ j, ∑ j', W.coefOf [] rfl (X *ᵥ W.castLine [] rfl c c j ⟨0,hsize c⟩) c c j' ⟨0,hsize c⟩ *
        rootConst c j' j := by
  -- the image of the line (c, c, j, 0) expands in the matrix units
  have img : ∀ (c : Fin M.blocks) (j : Fin (M.size c)), X *ᵥ W.castLine [] rfl c c j ⟨0,hsize c⟩ =
      ∑ b', ∑ c', ∑ j', ∑ k', W.coefOf [] rfl (X *ᵥ W.castLine [] rfl c c j ⟨0,hsize c⟩) b' c' j' k' •
        W.castLine [] rfl b' c' j' k' := by
    intro c j
    exact W.expand_coefOf [] (fun s hs => absurd hs List.not_mem_nil) rfl _ (by
      change (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K) *ᵥ _ = _
      rw [Matrix.one_mulVec])
  have move : ∀ (c : Fin M.blocks) (j : Fin (M.size c)), W.castLine [] rfl c c j j =
      passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (M.unit c ⟨0,hsize c⟩ j) *ᵥ
        W.castLine [] rfl c c j ⟨0,hsize c⟩ := by
    intro c j
    unfold castLine
    simp only [castIdx_rfl, Prod.mk.eta]
    have := W.line_right [] c c j ⟨0,hsize c⟩ c ⟨0,hsize c⟩ j
    simp only [↓reduceDIte, ↓reduceIte] at this
    exact this.symm
  have unitDecomp : R.unitVec = ∑ c, ∑ j, W.castLine [] rfl c c j j := by
    funext q
    simp only [RecordDatum.unitVec, Finset.sum_apply, W.castLine_nil, ↓reduceDIte]
    rw [← M.unit_sum]
    simp [Finset.sum_apply]
  have γ : X *ᵥ R.unitVec = ∑ c, ∑ j, ∑ j', W.coefOf [] rfl (X *ᵥ W.castLine [] rfl c c j ⟨0,hsize c⟩) c c j'
      ⟨0,hsize c⟩ • (fun p : R.Reg × WordIdx R.letterDim [] => M.unit c j' j p.1) := by
    rw [unitDecomp, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have rho : ∀ (b' c' : Fin M.blocks) (j' : Fin (M.size b')) (k' : Fin (M.size c')),
        passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (M.unit c ⟨0,hsize c⟩ j) *ᵥ
          W.castLine [] rfl b' c' j' k' =
        if h : c = c' then (if (h ▸ (⟨0,hsize c⟩ : Fin (M.size c))) = k' then W.castLine [] rfl b' c' j' (h ▸ j) else 0)
          else 0 := by
      intro b' c' j' k'
      unfold castLine
      simp only [castIdx_rfl, Prod.mk.eta]
      exact W.line_right [] b' c' j' k' c ⟨0,hsize c⟩ j
    conv_lhs => rw [move, Matrix.mulVec_mulVec, hX, ← Matrix.mulVec_mulVec, img]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, rho]
    have inner : ∀ b' : Fin M.blocks, (∑ c', ∑ j', ∑ k', W.coefOf [] rfl (X *ᵥ W.castLine [] rfl c c j ⟨0,hsize c⟩)
        b' c' j' k' • (if h : c = c' then (if (h ▸ (⟨0,hsize c⟩ : Fin (M.size c))) = k' then
          W.castLine [] rfl b' c' j' (h ▸ j) else 0) else 0)) =
        ∑ j', W.coefOf [] rfl (X *ᵥ W.castLine [] rfl c c j ⟨0,hsize c⟩) b' c j' ⟨0,hsize c⟩ •
          W.castLine [] rfl b' c j' j := by
      intro b'
      rw [Finset.sum_eq_single c]
      · refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_eq_single ⟨0,hsize c⟩]
        · simp
        · intro k' _ hk; simp [Ne.symm hk]
        · simp
      · intro c' _ hc'
        refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_
        simp [Ne.symm hc']
      · simp
    simp only [inner]
    rw [Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun j' _ => ?_
      rw [W.castLine_nil c c j' j]
      simp only [↓reduceDIte]
      rfl
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [W.castLine_nil b' c j' j]
      simp only [hb', ↓reduceDIte]
      exact smul_zero _
    · simp
  rw [R.readRoot_leftExtend laws X hX, γ]
  unfold rootConst
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun s _ => by ring

/-! ## The record at lifts -/

section Lifted

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}

/-- At the label and the twist `1` the row at lifts of a closed expression at the empty word is the coefficient of the
image of the line. -/
theorem trueRowL_nil (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (ρ : H) (E : Expr S [] [])
    (ℓ : Expr.Labels R.Perms readers E) (c : Fin M.blocks) (j j' : Fin (M.size c)) :
    W.trueRowL T readers hreaders mat A hsize ρ E ℓ 1 1 [] [] rfl rfl c c j c c j' ⟨0,hsize c⟩ =
      W.coefOf [] rfl (T.unitL laws mat A readers hreaders ρ E ℓ *ᵥ W.castLine [] rfl c c j ⟨0,hsize c⟩) c c j'
        ⟨0,hsize c⟩ := by
  unfold trueRowL
  simp only [mul_one, hA.one, laws.slotAction_one, Matrix.one_kronecker_one, Matrix.one_mulVec]
  rfl

end Lifted

end WordLines

end SymPlGH.Evaluation.Odd.Record
