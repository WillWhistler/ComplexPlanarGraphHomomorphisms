module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineExchange
public import SymPlGH.Evaluation.Ordinary.Palette.StateLineCups

/-!
# The line exchanges of the odd strand and the cups of a field line

See Lemmas 17.9, 17.19 and 17.8.

The line exchange of an odd strand carries its left action and its right action through the split through the
exchange `s` of the strand past the line (`exch_leftAct_lineSwap`, `exch_rightAct_lineSwap`, the identity on
both factors), checked in host coordinates on product vectors. The cup of a line and its dual and the cup of the dual
and the line (`exists_dualCup`) satisfy the zig-zag (`line_zigzag`) and close the line alike from both sides
(`line_cap_swap`), checked in the coordinates of the palette, where a field line has one coordinate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The line exchange of an odd strand carries its left action through the flip**, in host coordinates. -/
theorem exch_leftAct_host {n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] (J : Matrix (Fin n × Fin n) (Fin n) ℂ)
    (hJ : Jᴴ * J = 1) (t : Matrix γ (Fin 1) ℂ) (ht : tᴴ * t = 1) :
    exchHost (J * Jᴴ) t * Matrix.kroneckerMap (· * ·) (t * tᴴ)
        (J * (classCopy (n := n))ᴴ * (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) J)ᴴ) =
      Matrix.kroneckerMap (· * ·) (J * (classCopy (n := n))ᴴ *
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) J)ᴴ) (t * tᴴ) *
        (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) γ) * Matrix.kroneckerMap (· * ·)
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ)
            (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) (t * tᴴ))ᴴ *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) (exchHost (J * Jᴴ) t) *
        (ofEquiv (Equiv.prodAssoc (Fin n) γ (Fin n × Fin n)) * Matrix.kroneckerMap (· * ·)
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) (t * tᴴ))
            (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
        Matrix.kroneckerMap (· * ·) (exchHost (1 : Matrix (Fin n) (Fin n) ℂ) t)
          (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) *
        (ofEquiv (Equiv.prodAssoc γ (Fin n) (Fin n × Fin n)) * Matrix.kroneckerMap (· * ·)
          (Matrix.kroneckerMap (· * ·) (t * tᴴ) (1 : Matrix (Fin n) (Fin n) ℂ))
            (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))ᴴ := by
  have hTh : (t * tᴴ)ᴴ = t * tᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine Matrix.ext_of_mulVec_single fun q => ?_
  obtain ⟨y, a, x⟩ := q
  rw [single_vkron, single_vkron]
  have ttt : ∀ v : Fin 1 → ℂ, tᴴ *ᵥ (t *ᵥ v) = v := fun v => by rw [Matrix.mulVec_mulVec, ht, Matrix.one_mulVec]
  have hJJ : ∀ v : Fin n → ℂ, Jᴴ *ᵥ (J *ᵥ v) = v := iso_mulVec J hJ
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hTh, Matrix.conjTranspose_one]
  simp only [← Matrix.mulVec_mulVec, kron_mulVec_vkron, ofEquiv_mulVec_vkron, ofEquiv_adj_mulVec_vkron,
    exchHost_mulVec, Matrix.one_mulVec, ttt, hJJ]

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.lineLetterPass in
/-- **The line exchange of an odd strand carries its left action through the exchange of the strand past the line**
(Lemma 17.8). -/
theorem exch_leftAct_lineSwap (ℓ : LineLetter L.period) (o o' : Bool) :
    (statePalette P words).read' (.comp (.tensor (.id _) (leftActDiag P words o)) (exchDiagS P words ℓ o)) =
      (statePalette P words).read' (.comp (.adjoint (.assoc _ _ _))
        (.comp (.tensor (lineSwapDiag P words ℓ o') (.id _))
          (.comp (.assoc _ _ _) (.comp (.tensor (.id _) (exchDiagS P words ℓ o))
            (.comp (.adjoint (.assoc _ _ _)) (.tensor (leftActDiag P words o) (.id _))))))) := by
  apply stateExp_injective
  obtain ⟨r, d⟩ := ℓ
  simp only [stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_assoc, stateExp_lineSwapDiag, stateExp_exchDiagS, stateExp_leftActDiag, stateRange_line,
    stateRange_even, stateRange_odd]
  exact exch_leftAct_host _ (oddChartOf_iso P o) (lineCol P (r, d)) (lineCol_iso P r d)

/-- **The line exchange of an odd strand carries its right action through the flip**, in host coordinates. -/
theorem exch_rightAct_host {n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] (J : Matrix (Fin n × Fin n) (Fin n) ℂ)
    (hJ : Jᴴ * J = 1) (t : Matrix γ (Fin 1) ℂ) (ht : tᴴ * t = 1) :
    exchHost (J * Jᴴ) t * Matrix.kroneckerMap (· * ·) (t * tᴴ)
        (Matrix.kroneckerMap (· * ·) J (1 : Matrix (Fin n) (Fin n) ℂ) * classCopy (n := n) * Jᴴ)ᴴ =
      Matrix.kroneckerMap (· * ·)
          (Matrix.kroneckerMap (· * ·) J (1 : Matrix (Fin n) (Fin n) ℂ) * classCopy (n := n) * Jᴴ)ᴴ (t * tᴴ) *
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) γ) * Matrix.kroneckerMap (· * ·)
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
            (1 : Matrix (Fin n) (Fin n) ℂ)) (t * tᴴ))ᴴ *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
          (exchHost (1 : Matrix (Fin n) (Fin n) ℂ) t) *
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) γ (Fin n)) * Matrix.kroneckerMap (· * ·)
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (t * tᴴ))
            (1 : Matrix (Fin n) (Fin n) ℂ)) *
        Matrix.kroneckerMap (· * ·) (exchHost (J * Jᴴ) t) (1 : Matrix (Fin n) (Fin n) ℂ) *
        (ofEquiv (Equiv.prodAssoc γ (Fin n × Fin n) (Fin n)) * Matrix.kroneckerMap (· * ·)
          (Matrix.kroneckerMap (· * ·) (t * tᴴ) (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))
            (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ := by
  have hTh : (t * tᴴ)ᴴ = t * tᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine Matrix.ext_of_mulVec_single fun q => ?_
  obtain ⟨y, x, a⟩ := q
  rw [single_vkron, single_vkron]
  have ttt : ∀ v : Fin 1 → ℂ, tᴴ *ᵥ (t *ᵥ v) = v := fun v => by rw [Matrix.mulVec_mulVec, ht, Matrix.one_mulVec]
  have hJJ : ∀ v : Fin n → ℂ, Jᴴ *ᵥ (J *ᵥ v) = v := iso_mulVec J hJ
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hTh, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose]
  simp only [← Matrix.mulVec_mulVec, kron_mulVec_vkron, ofEquiv_mulVec_vkron, ofEquiv_adj_mulVec_vkron,
    exchHost_mulVec, Matrix.one_mulVec, ttt, hJJ]

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.lineLetterPass in
/-- **The line exchange of an odd strand carries its right action through the exchange of the strand past the line**
(Lemma 17.8). -/
theorem exch_rightAct_lineSwap (ℓ : LineLetter L.period) (o o' : Bool) :
    (statePalette P words).read' (.comp (.tensor (.id _) (.adjoint (splitDiagS P words o))) (exchDiagS P words ℓ o)) =
      (statePalette P words).read' (.comp (.adjoint (.assoc _ _ _))
        (.comp (.tensor (exchDiagS P words ℓ o) (.id _))
          (.comp (.assoc _ _ _) (.comp (.tensor (.id _) (lineSwapDiag P words ℓ o'))
            (.comp (.adjoint (.assoc _ _ _)) (.tensor (.adjoint (splitDiagS P words o)) (.id _))))))) := by
  apply stateExp_injective
  obtain ⟨r, d⟩ := ℓ
  simp only [stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_assoc, stateExp_lineSwapDiag, stateExp_exchDiagS, stateExp_splitDiagS, stateRange_line,
    stateRange_even, stateRange_odd]
  exact exch_rightAct_host _ (oddChartOf_iso P o) (lineCol P (r, d)) (lineCol_iso P r d)

/-- **The cup of a line and its dual line** as a generator. -/
abbrev lineCupGen (r : Fin L.period) (d : Bool) :
    (statePalette P words).Gen .empty
      (.tensor (.letter (some (CompiledLetter.line r d))) (.letter (some (CompiledLetter.line (-r) (!d))))) :=
  statePaletteGen P words (.lineCup (r, d))

/-- The line cup generator reads as the all-ones vector. -/
theorem lineCupGen_read (r : Fin L.period) (d : Bool) :
    (statePalette P words).read (lineCupGen P words r d) = Matrix.of fun _ _ => 1 :=
  stateLineCup_eq P words r d

/-- **The cup of the dual line and the line**, a generator reading as one. -/
theorem exists_dualCup (r : Fin L.period) (d : Bool) :
    ∃ c : (statePalette P words).Gen .empty
        (.tensor (.letter (some (CompiledLetter.line (-r) (!d)))) (.letter (some (CompiledLetter.line r d)))),
      (statePalette P words).read c = Matrix.of fun _ _ => 1 := by
  have h : ∃ c : (statePalette P words).Gen .empty
      (.tensor (.letter (some (CompiledLetter.line (-r) (!d)))) (.letter (some (CompiledLetter.line (-(-r)) (!(!d)))))),
      (statePalette P words).read c = Matrix.of fun _ _ => 1 :=
    ⟨lineCupGen P words (-r) (!d), lineCupGen_read P words (-r) (!d)⟩
  rw [neg_neg, Bool.not_not] at h
  exact h

/-- **The zig-zag of a field line** (Lemma 17.9: the line is invertible): the cup of the line and its dual beside
the line, closed by the adjoint cup of the dual and the line, is the identity of the line. -/
theorem line_zigzag (r : Fin L.period) (d : Bool)
    (c : (statePalette P words).Gen .empty
      (.tensor (.letter (some (CompiledLetter.line (-r) (!d)))) (.letter (some (CompiledLetter.line r d)))))
    (hc : (statePalette P words).read c = Matrix.of fun _ _ => 1) :
    (statePalette P words).read' (.comp (.adjoint (.unitL _)) (.comp (.tensor (.gen (lineCupGen P words r d)) (.id _))
      (.comp (.assoc _ _ _) (.comp (.tensor (.id _) (.adjoint (.gen c))) (.unitR _))))) =
      (statePalette P words).read' (.id (.letter (some (CompiledLetter.line r d)))) := by
  simp only [Alphabet.read', lineCupGen_read, hc]
  have : Unique (Index (statePalette P words).dim (.letter (some (CompiledLetter.line r d)))) :=
    (inferInstance : Unique (Fin 1))
  have : Unique (Index (statePalette P words).dim (.letter (some (CompiledLetter.line (-r) (!d))))) :=
    (inferInstance : Unique (Fin 1))
  ext i j
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Subsingleton.elim i j,
    Subsingleton.elim j default]

/-- **The two closings of a line by the cups agree** (Lemma 17.9): the adjoint cup of the dual and the line on the
right equals the adjoint cup of the line and its dual on the left. -/
theorem line_cap_swap (r : Fin L.period) (d : Bool)
    (c : (statePalette P words).Gen .empty
      (.tensor (.letter (some (CompiledLetter.line (-r) (!d)))) (.letter (some (CompiledLetter.line r d)))))
    (hc : (statePalette P words).read c = Matrix.of fun _ _ => 1) :
    (statePalette P words).read' (.comp (.tensor (.id (.letter (some (CompiledLetter.line r d)))) (.adjoint (.gen c)))
      (.unitR _)) =
      (statePalette P words).read' (.comp (.adjoint (.assoc _ _ _))
        (.comp (.tensor (.adjoint (.gen (lineCupGen P words r d))) (.id _)) (.unitL _))) := by
  simp only [Alphabet.read', lineCupGen_read, hc]
  have : Unique (Index (statePalette P words).dim (.letter (some (CompiledLetter.line r d)))) :=
    (inferInstance : Unique (Fin 1))
  have : Unique (Index (statePalette P words).dim (.letter (some (CompiledLetter.line (-r) (!d))))) :=
    (inferInstance : Unique (Fin 1))
  ext i j
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Subsingleton.elim i default, Subsingleton.elim j default]
  simp only [Unique.eq_default, ite_true]
  have hs : Subsingleton (Index (statePalette P words).dim (.tensor (.letter (some (CompiledLetter.line r d)))
      (.tensor (.letter (some (CompiledLetter.line (-r) (!d)))) (.letter (some (CompiledLetter.line r d)))))) :=
    (inferInstance : Subsingleton (Fin 1 × (Fin 1 × Fin 1)))
  rw [Finset.filter_true_of_mem (fun x _ => hs.elim _ _)]
  simp

end SymPlGH.Evaluation.Ordinary.Palette
