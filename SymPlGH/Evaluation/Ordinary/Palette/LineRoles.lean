module

public import SymPlGH.Evaluation.Ordinary.Palette.LineExtras
public import SymPlGH.Evaluation.Ordinary.Palette.ClassReads
public import SymPlGH.Evaluation.Ordinary.Record.LineStatesPresented

/-!
# The odd weights, the odd leaves and the line cups are generated with the extras

Lemma 17.8 (the restricted cup `R_w := (Q_wbar ⊗ Q_w) Omega_V` equals `wbar ⊗ w / <w, w>`),
Theorem 17.23 (the enlarged palette `P_+`: the line multiplications `m_w`, the cups `R_w`) and Lemma 17.9 (a
field `g` is the state `g` at an incoming end and the costate `conj(g)^*` at an outgoing end). On
the realization of the palette with each line on its line object,
the three line roles not treated in `LineExtras` expand as follows.

* The odd weight `oddField r o`: its host is `M (j W(r) ⊗ 1)` with `M` the adjoint of the split
  tilde on `X` (resp. COPY on the class strand of `Xᵛ`), and the presented moment vector `j W(r)`
  (resp. `jᵛ W(r)`) is a multiple `s t` of the state `t` of the line. So the expansion is
  `s · (j j*) M (Q_t ⊗ 1)` up to unitors (`hostGenerated_oddField`).
* The odd leaf `oddLeaf r o`: its host is the nested cap after `(jᵛ W(r)) ⊗ j` (resp. `(j W(r)) ⊗ jᵛ`),
  and the expansion is `s · cap (Q_t ⊗ (j j*))` up to a unitor (`hostGenerated_oddLeaf`).
* The cup of a line with its dual line `lineCup ℓ`: the expansion is `t ⊗ t'`, and
  `t ⊗ t' = (Q_t ⊗ Q_t') Ω` with `Ω` the class cup of the word of the line (the empty word, the
  class diagonal on one strand, the nested cup on the pair), since `⟨t ⊗ t', Ω⟩ = ‖t‖² = 1`: the state
  of the dual line is the conjugate state on the reversed word (`hostGenerated_lineCup`).

With these, every generator of the palette is generated with the extras (`paletteHostsGenerated`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Odd (TypedRealization)
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## Reindexing identities -/

section Reindex

variable {n : ℕ} {β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- The expansion of a read map `line ⊗ A → Y` by the charts: the chart `A` of the output, the
state column `T` of the line. -/
theorem field_reindex (A : Matrix β (Fin n) ℂ) (cf : Matrix (Fin n) (Unit × Fin n) ℂ)
    (T : Matrix γ Unit ℂ) :
    (((1 : Matrix β β ℂ) * A) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        cf.submatrix (Equiv.prodUnique (Fin n) Unit) (lineIdx (α := Fin n)) *
        ((T * (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ)) ⊗ₖ
          (((1 : Matrix (Fin n) (Fin n) ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ
            (1 : Matrix Unit Unit ℂ)))ᴴ =
      (ofEquiv (Equiv.prodUnique β Unit))ᴴ *
        (A * cf * (Tᴴ ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n) Unit))) := by
  ext ⟨p, u⟩ ⟨x, b, u'⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_mul, Matrix.submatrix_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique,
    ofEquiv_apply, Matrix.one_apply, Equiv.prodUnique_apply, lineIdx, Equiv.prodUnique_symm_apply]
  simp [apply_ite (starRingEnd ℂ), ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mul_sum]
  conv_rhs => rw [Finset.sum_eq_single p (fun y _ hy => by simp [hy]) (by simp)]
  conv_rhs => rw [Finset.sum_eq_single b (fun y _ hy => by simp [hy]) (by simp)]
  simp only [ite_true, map_one, mul_one]
  ring

/-- The expansion of a read map `line ⊗ Z → 1` by the charts: the chart `A` of `Z`, the state
column `T` of the line. -/
theorem leaf_reindex (cl : Matrix Unit (Unit × Fin n) ℂ) (A : Matrix β (Fin n) ℂ) (T : Matrix γ Unit ℂ) :
    (1 : Matrix Unit Unit ℂ) * cl.submatrix id (lineIdx (α := Fin n)) *
        ((T * (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ)) ⊗ₖ
          (((1 : Matrix β β ℂ) * A) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ =
      cl * (Tᴴ ⊗ₖ (Aᴴ * ofEquiv (Equiv.prodUnique β Unit))) := by
  ext u ⟨x, p, u'⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_mul, Matrix.submatrix_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique,
    ofEquiv_apply, Matrix.one_apply, Equiv.prodUnique_apply, lineIdx, id]
  simp [mul_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, star_mul']
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single p (fun z _ hz => by simp [hz]) (by simp)]
  simp only [ite_true, mul_one]

/-- The line state of a presented moment vector: `M (V ⊗ 1)` against `T*`, with `V = s T`. -/
theorem field_scale {σ : Type} [Fintype σ]
    (M : Matrix β (γ × Fin n) ℂ) (V T : Matrix γ Unit ℂ) (s : ℂ) (hV : V = s • T)
    (R : Matrix (Fin n) σ ℂ) :
    M * (V ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (Tᴴ ⊗ₖ R) = s • (M * ((T * Tᴴ) ⊗ₖ R)) := by
  subst hV
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.smul_kronecker, Matrix.mul_smul]

/-- The line state of a presented moment vector in a leaf: `C (V ⊗ A)` against `T* ⊗ A* R`. -/
theorem leaf_scale {σ : Type} [Fintype σ]
    (C : Matrix Unit (γ × β) ℂ) (V T : Matrix γ Unit ℂ) (s : ℂ) (hV : V = s • T)
    (A : Matrix β (Fin n) ℂ) (R : Matrix β σ ℂ) :
    C * (V ⊗ₖ A) * (Tᴴ ⊗ₖ (Aᴴ * R)) = s • (C * ((T * Tᴴ) ⊗ₖ ((A * Aᴴ) * R))) := by
  subst hV
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.smul_mul, Matrix.smul_kronecker,
    Matrix.mul_smul, Matrix.mul_assoc A]

end Reindex

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "Ast" => (Word.letter () : Word Unit)
local notation "Pr" => (Word.tensor (Word.letter ()) (Word.letter ()) : Word Unit)

/-! ## The presented moment vectors are multiples of the line states -/

/-- The weight of a residue is the moment vector at the representative `r + N`. -/
theorem wt_eq_period (r : Fin L.period) : wt (L := L) r = fun a => liftMoment L a ((r : ℕ) + L.period) :=
  funext fun a => by
    change liftMoment L a (r : ℕ) = _
    rw [← liftMoment_mod L (lift_rowPhase_pow_period L) a ((r : ℕ) + L.period), Nat.add_mod_right,
      Nat.mod_eq_of_lt r.isLt]

/-- **The odd line is the presented moment vector** (Lemma 17.9): `j W(d)` is a multiple of the
normalised line state `lineT r₀ d`. -/
theorem lineOdd_moment {d : ℕ} (hW : ∃ a, liftMoment L a d ≠ 0) :
    ∃ s : ℂ, lineOdd P.tri P.φ₀ (fun a => liftMoment L a d) =
      s • (Matrix.of fun p (_ : Unit) => lineT L P.r₀ d p) := by
  have hpos := lineNorm_pos L P.live₀ hW
  have hs : ((Real.sqrt (lineNorm L P.r₀ d) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hc := P.c₀_ne_zero
  refine ⟨P.c₀⁻¹ * ((Real.sqrt L.order : ℂ))⁻¹ * ((Real.sqrt (lineNorm L P.r₀ d) : ℝ) : ℂ), ?_⟩
  ext ⟨a, b⟩ u
  simp only [lineOdd, Matrix.mul_apply, oddIso, vecCol, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, lineT, lineG,
    triangleDataOfLift, PaletteData.φ₀, PaletteData.tri]
  rw [TypedRecord.liftPhi_fieldV]
  field_simp

/-- **The dual odd line is the dual presentation of the moment vector**: `jᵛ W(d)` is a multiple of
the dual line state `dualLineT r₀ (dualRep d)`. -/
theorem lineOddDual_moment {d : ℕ} (hW : ∃ a, liftMoment L a d ≠ 0) :
    ∃ s : ℂ, lineOddDual P.tri P.φ₀ (fun a => liftMoment L a d) =
      s • (Matrix.of fun p (_ : Unit) => dualLineT L P.r₀ (TypedRecord.dualRep L d) p) := by
  have hW' := TypedRecord.dualRep_live L hW
  have hpos := lineNorm_pos L P.live₀ hW'
  have hs : ((Real.sqrt (lineNorm L P.r₀ (TypedRecord.dualRep L d)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hc := P.c₀_ne_zero
  have hc₀ := P.c₀_star
  have hn : star ((Real.sqrt L.order : ℂ)) = (Real.sqrt L.order : ℂ) := Complex.conj_ofReal _
  have hsr : star (((Real.sqrt (lineNorm L P.r₀ (TypedRecord.dualRep L d)) : ℝ) : ℂ)) =
      ((Real.sqrt (lineNorm L P.r₀ (TypedRecord.dualRep L d)) : ℝ) : ℂ) := Complex.conj_ofReal _
  refine ⟨P.c₀⁻¹ * ((Real.sqrt L.order : ℂ))⁻¹ *
    ((Real.sqrt (lineNorm L P.r₀ (TypedRecord.dualRep L d)) : ℝ) : ℂ), ?_⟩
  ext ⟨b, a⟩ u
  simp only [lineOddDual, Matrix.mul_apply, oddDualIso, vecCol, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, dualLineT, lineT, lineG,
    triangleDataOfLift, PaletteData.φ₀, PaletteData.tri, star_mul', star_inv₀, star_star,
    TypedRecord.liftMoment_dualRep, hsr]
  rw [TypedRecord.liftPhi_fieldV, star_mul', star_mul', star_inv₀, star_inv₀, hc₀, hn]
  field_simp

/-! ## The odd weights and leaves on the pair -/

section Cores

variable {P words}

local notation "F" => lineExtAlph P words

/-- **The expansion of an odd weight is generated**: `R* (A (A* M (V ⊗ 1)) (T* ⊗ R))` with `V = s T`
is `s R* (A A*) M (T T* ⊗ R)`. -/
theorem field_core_mem (A : Matrix (Fin L.order × Fin L.order) (Fin L.order) ℂ)
    (Mh : Matrix (Fin L.order × Fin L.order) ((Fin L.order × Fin L.order) × Fin L.order) ℂ)
    (V T : Matrix (Fin L.order × Fin L.order) Unit ℂ) (s : ℂ) (hV : V = s • T)
    (hA : A * Aᴴ ∈ (F).homSpan Pr Pr) (hM : Mh ∈ (F).homSpan (.tensor Pr Ast) Pr)
    (hQ : T * Tᴴ ∈ (F).homSpan Pr Pr) :
    (ofEquiv (Equiv.prodUnique (Fin L.order × Fin L.order) Unit))ᴴ *
        (A * (Aᴴ * Mh * (V ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ))) *
          (Tᴴ ⊗ₖ ofEquiv (Equiv.prodUnique (Fin L.order) Unit))) ∈
      (F).homSpan (.tensor Pr (.tensor Ast .empty)) (.tensor Pr .empty) := by
  have e : A * (Aᴴ * Mh * (V ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ))) *
      (Tᴴ ⊗ₖ ofEquiv (Equiv.prodUnique (Fin L.order) Unit)) =
      s • ((A * Aᴴ) * (Mh * ((T * Tᴴ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin L.order) Unit)))) := by
    have h := field_scale (n := L.order) Mh V T s hV (ofEquiv (Equiv.prodUnique (Fin L.order) Unit))
    calc _ = (A * Aᴴ) * (Mh * (V ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) *
          (Tᴴ ⊗ₖ ofEquiv (Equiv.prodUnique (Fin L.order) Unit))) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_smul]
  rw [e, Matrix.mul_smul]
  exact Submodule.smul_mem _ _ ((F).comp_mem ((F).comp_mem ((F).comp_mem
    ((F).tensor_mem hQ (unitR_memF Ast)) hM) hA) ((F).adjoint_mem (unitR_memF Pr)))

/-- **The expansion of an odd leaf is generated**: `C (V ⊗ A) (T* ⊗ A* R)` with `V = s T` is
`s C (T T* ⊗ (A A*) R)`. -/
theorem leaf_core_mem (A : Matrix (Fin L.order × Fin L.order) (Fin L.order) ℂ)
    (C : Matrix Unit ((Fin L.order × Fin L.order) × (Fin L.order × Fin L.order)) ℂ)
    (V T : Matrix (Fin L.order × Fin L.order) Unit ℂ) (s : ℂ) (hV : V = s • T)
    (hA : A * Aᴴ ∈ (F).homSpan Pr Pr) (hC : C ∈ (F).homSpan (.tensor Pr Pr) .empty)
    (hQ : T * Tᴴ ∈ (F).homSpan Pr Pr) :
    C * (V ⊗ₖ A) * (Tᴴ ⊗ₖ (Aᴴ * ofEquiv (Equiv.prodUnique (Fin L.order × Fin L.order) Unit))) ∈
      (F).homSpan (.tensor Pr (.tensor Pr .empty)) .empty := by
  rw [leaf_scale (n := L.order) C V T s hV A (ofEquiv (Equiv.prodUnique (Fin L.order × Fin L.order) Unit))]
  exact Submodule.smul_mem _ _ ((F).comp_mem
    ((F).tensor_mem hQ ((F).comp_mem (unitR_memF Pr) hA)) hC)

end Cores

/-! ## The odd weights and leaves -/

/-- An odd residue has an odd representative `r + N`. -/
theorem not_even_add_period {r : Fin L.period} (hr : Odd (r : ℕ)) : ¬ Even ((r : ℕ) + L.period) :=
  Nat.not_even_iff_odd.mpr (hr.add_even (lift_period_even L))

/-- With vanishing moments the weight vanishes. -/
theorem wt_eq_zero {r : Fin L.period} (hW : ¬ ∃ a, liftMoment L a ((r : ℕ) + L.period) ≠ 0) :
    wt (L := L) r = 0 := by
  rw [wt_eq_period]
  funext a
  by_contra h
  exact hW ⟨a, h⟩

/-- The class field of zero is zero. -/
theorem classField_zero {n : ℕ} : classField (0 : Fin n → ℂ) = 0 := by
  ext C p; simp [classField]

/-- The class leaf of zero is zero. -/
theorem classLeaf_zero {n : ℕ} : classLeaf (0 : Fin n → ℂ) = 0 := by
  ext C p; simp [classLeaf]

section Dispatch

variable (lp : TypedRecord.LetterPass L P.hdiag P.frt)

local notation "Tlp" => (Matrix.of fun x (_ : Unit) => lp.state x : Matrix (Index (fun _ : Unit => L.order) lp.word) Unit ℂ)

/-- The odd field role of orientation `true` lies in the extended span. -/
theorem oddField_true_mem_of (r : Fin L.period) (hr : Odd (r : ℕ))
    (hQ : Tlp * (Tlp)ᴴ ∈ (lineExtAlph P words).homSpan lp.word lp.word)
    (hcase : lp = TypedRecord.lineLetterPass L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ (r, false)) :
    (((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) * oddIso P.tri P.φ₀) ⊗ₖ
          (1 : Matrix Unit Unit ℂ)) *
        (classField (wt (L := L) r)).submatrix (Equiv.prodUnique (Fin L.order) Unit) (lineIdx (α := Fin L.order)) *
        ((Tlp * (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ)) ⊗ₖ
          (((1 : Matrix (Fin L.order) (Fin L.order) ℂ) * (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) ⊗ₖ
            (1 : Matrix Unit Unit ℂ)))ᴴ ∈
      (lineExtAlph P words).homSpan (.tensor lp.word (.tensor Ast .empty)) (.tensor Pr .empty) := by
  refine mem_of_eq_mem P words (field_reindex _ _ _) ?_
  by_cases hW : ∃ a, liftMoment L a ((r : ℕ) + L.period) ≠ 0
  · obtain ⟨ch, ps, e⟩ := TypedRecord.lineLetterPass_eq_odd L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀
      (r, false) hW (not_even_add_period hr) rfl
    rw [e] at hcase
    subst hcase
    obtain ⟨s, hs⟩ := lineOdd_moment P hW
    rw [← wt_eq_period] at hs
    rw [← oddField_compress P.tri P.φ₀_norm (wt (L := L) r)]
    exact field_core_mem (oddIso P.tri P.φ₀) (splitTilde P.tri P.φ₀)ᴴ _ _ s hs
      (iotaProj_mem P words (some (.odd true)))
      ((lineExtAlph P words).adjoint_mem (oddExtra_mem_ext P words OddExtra.split)) hQ
  · rw [wt_eq_zero hW, classField_zero]
    refine mem_of_eq_mem P words (b := 0) ?_ (Submodule.zero_mem _)
    rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero]
    rfl

/-- The odd field role of orientation `false` lies in the extended span. -/
theorem oddField_false_mem_of (r : Fin L.period) (hr : Odd (r : ℕ))
    (hQ : Tlp * (Tlp)ᴴ ∈ (lineExtAlph P words).homSpan lp.word lp.word)
    (hcase : lp = TypedRecord.lineLetterPass L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ (r, true)) :
    (((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) * oddDualIso P.tri P.φ₀) ⊗ₖ
          (1 : Matrix Unit Unit ℂ)) *
        (classField (wt (L := L) r)).submatrix (Equiv.prodUnique (Fin L.order) Unit) (lineIdx (α := Fin L.order)) *
        ((Tlp * (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ)) ⊗ₖ
          (((1 : Matrix (Fin L.order) (Fin L.order) ℂ) * (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) ⊗ₖ
            (1 : Matrix Unit Unit ℂ)))ᴴ ∈
      (lineExtAlph P words).homSpan (.tensor lp.word (.tensor Ast .empty)) (.tensor Pr .empty) := by
  refine mem_of_eq_mem P words (field_reindex _ _ _) ?_
  by_cases hW : ∃ a, liftMoment L a ((r : ℕ) + L.period) ≠ 0
  · obtain ⟨ch, ps, e⟩ := TypedRecord.lineLetterPass_eq_dual L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀
      (r, true) hW (not_even_add_period hr) rfl
    rw [e] at hcase
    subst hcase
    obtain ⟨s, hs⟩ := lineOddDual_moment P hW
    rw [← wt_eq_period] at hs
    rw [← oddFieldDual_compress P.tri P.φ₀_norm (wt (L := L) r)]
    exact field_core_mem (oddDualIso P.tri P.φ₀) (splitDualTilde (n := L.order))ᴴ _ _ s hs
      (iotaProj_mem P words (some (.odd false)))
      ((lineExtAlph P words).adjoint_mem (structural_mem_ext P words (splitDualTilde_mem P.tri))) hQ
  · rw [wt_eq_zero hW, classField_zero]
    refine mem_of_eq_mem P words (b := 0) ?_ (Submodule.zero_mem _)
    rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero]
    rfl

/-- The odd leaf role of orientation `true` lies in the extended span. -/
theorem oddLeaf_true_mem_of (r : Fin L.period) (hr : Odd (r : ℕ))
    (hQ : Tlp * (Tlp)ᴴ ∈ (lineExtAlph P words).homSpan lp.word lp.word)
    (hcase : lp = TypedRecord.lineLetterPass L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ (r, true)) :
    (1 : Matrix Unit Unit ℂ) * (classLeaf (wt (L := L) r)).submatrix id (lineIdx (α := Fin L.order)) *
        ((Tlp * (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ)) ⊗ₖ
          (((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) * oddIso P.tri P.φ₀) ⊗ₖ
            (1 : Matrix Unit Unit ℂ)))ᴴ ∈
      (lineExtAlph P words).homSpan (.tensor lp.word (.tensor Pr .empty)) .empty := by
  refine mem_of_eq_mem P words (leaf_reindex _ _ _) ?_
  by_cases hW : ∃ a, liftMoment L a ((r : ℕ) + L.period) ≠ 0
  · obtain ⟨ch, ps, e⟩ := TypedRecord.lineLetterPass_eq_dual L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀
      (r, true) hW (not_even_add_period hr) rfl
    rw [e] at hcase
    subst hcase
    obtain ⟨s, hs⟩ := lineOddDual_moment P hW
    rw [← wt_eq_period] at hs
    rw [← oddLeaf_compress P.tri P.φ₀_norm (wt (L := L) r)]
    exact leaf_core_mem (oddIso P.tri P.φ₀) (capDualTilde (n := L.order)) _ _ s hs
      (iotaProj_mem P words (some (.odd true))) (structural_mem_ext P words (capDualTilde_mem P.tri)) hQ
  · rw [wt_eq_zero hW, classLeaf_zero]
    refine mem_of_eq_mem P words (b := 0) ?_ (Submodule.zero_mem _)
    rw [Matrix.zero_mul]
    rfl

/-- The odd leaf role of orientation `false` lies in the extended span. -/
theorem oddLeaf_false_mem_of (r : Fin L.period) (hr : Odd (r : ℕ))
    (hQ : Tlp * (Tlp)ᴴ ∈ (lineExtAlph P words).homSpan lp.word lp.word)
    (hcase : lp = TypedRecord.lineLetterPass L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ (r, false)) :
    (1 : Matrix Unit Unit ℂ) * (classLeaf (wt (L := L) r)).submatrix id (lineIdx (α := Fin L.order)) *
        ((Tlp * (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ)) ⊗ₖ
          (((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) * oddDualIso P.tri P.φ₀) ⊗ₖ
            (1 : Matrix Unit Unit ℂ)))ᴴ ∈
      (lineExtAlph P words).homSpan (.tensor lp.word (.tensor Pr .empty)) .empty := by
  refine mem_of_eq_mem P words (leaf_reindex _ _ _) ?_
  by_cases hW : ∃ a, liftMoment L a ((r : ℕ) + L.period) ≠ 0
  · obtain ⟨ch, ps, e⟩ := TypedRecord.lineLetterPass_eq_odd L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀
      (r, false) hW (not_even_add_period hr) rfl
    rw [e] at hcase
    subst hcase
    obtain ⟨s, hs⟩ := lineOdd_moment P hW
    rw [← wt_eq_period] at hs
    rw [← oddLeafDual_compress P.tri P.φ₀_norm (wt (L := L) r)]
    exact leaf_core_mem (oddDualIso P.tri P.φ₀) (capTilde (n := L.order)) _ _ s hs
      (iotaProj_mem P words (some (.odd false))) (structural_mem_ext P words (capTilde_mem P.tri)) hQ
  · rw [wt_eq_zero hW, classLeaf_zero]
    refine mem_of_eq_mem P words (b := 0) ?_ (Submodule.zero_mem _)
    rw [Matrix.zero_mul]
    rfl

end Dispatch

/-- **The odd weight is generated** (Lemma 17.19, the line multiplication on `X` and `Xᵛ`): its expansion
is `s R* (j j*) M (Q_w ⊗ R)` with `M` the adjoint of the split tilde on `X` (of COPY on the class
strand of `Xᵛ`), or zero when the moments vanish. -/
theorem hostGenerated_oddField (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W)) :
    HostGenerated P words (PalGen.role (.oddField r o) hk) := by
  unfold HostGenerated expandGen
  rw [read_oddField]
  cases o
  · exact oddField_false_mem_of P words (linePass P (r, true)) r hk (lineProj_mem P words (r, true)) rfl
  · exact oddField_true_mem_of P words (linePass P (r, false)) r hk (lineProj_mem P words (r, false)) rfl

/-- **The odd leaf is generated**: its expansion is `s cap (Q_w ⊗ (j j*) R)`, with the nested cap
of the pair, or zero when the moments vanish. -/
theorem hostGenerated_oddLeaf (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddLeaf r o : CompiledRole L.period W)) :
    HostGenerated P words (PalGen.role (.oddLeaf r o) hk) := by
  unfold HostGenerated expandGen
  rw [read_oddLeaf]
  cases o
  · exact oddLeaf_false_mem_of P words (linePass P (r, false)) r hk (lineProj_mem P words (r, false)) rfl
  · exact oddLeaf_true_mem_of P words (linePass P (r, true)) r hk (lineProj_mem P words (r, true)) rfl

/-! ## The cup of a line with its dual line -/

/-- **The restricted cup** (Lemma 17.9): if `⟨T₁ ⊗ T₂, Ω⟩ = 1`, then `(Q₁ ⊗ Q₂) Ω = T₁ ⊗ T₂`. -/
theorem cup_core {α β : Type} [Fintype α] [Fintype β] (T₁ : α → ℂ) (T₂ : β → ℂ) (Ω : Matrix (α × β) Unit ℂ)
    (h : ∑ p : α × β, star (T₁ p.1) * star (T₂ p.2) * Ω p () = 1) :
    (Matrix.of fun (p : α × β) (_ : Unit) => T₁ p.1 * T₂ p.2) =
      (((Matrix.of fun x (_ : Unit) => T₁ x) * (Matrix.of fun x (_ : Unit) => T₁ x)ᴴ) ⊗ₖ
        ((Matrix.of fun x (_ : Unit) => T₂ x) * (Matrix.of fun x (_ : Unit) => T₂ x)ᴴ)) * Ω := by
  ext ⟨a, b⟩ u
  rw [Matrix.of_apply, ← mul_one (T₁ a * T₂ b), ← h, Finset.mul_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_unique]
  obtain ⟨⟩ := u
  ring

/-- Expanding a cup of two columns `A` and `B` through the one-point index gives the column with
    entries `A p.1 () * B p.2 ()`. -/
theorem cup_expand {α β : Type} [Fintype α] [Fintype β] (A : Matrix α Unit ℂ) (B : Matrix β Unit ℂ) :
    ((A * (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ)) ⊗ₖ (B * (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ))) *
        ((((Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ) ⊗ₖ (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ))ᴴ *
          (Matrix.of fun _ _ => 1 : Matrix (Unit × Unit) Unit ℂ)) * (1 : Matrix Unit Unit ℂ)) *
        (1 : Matrix Unit Unit ℂ)ᴴ =
      Matrix.of fun (p : α × β) (_ : Unit) => A p.1 () * B p.2 () := by
  ext ⟨a, b⟩ u
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]

/-- The expansion of the line cup generator is the pairing of each line state with its dual line
    state. -/
theorem expand_lineCup (ℓ : LineLetter L.period) :
    expandGen P words (PalGen.lineCup ℓ) =
      Matrix.of fun (p : Index (fun _ : Unit => L.order) (palLineWord P ℓ) ×
          Index (fun _ : Unit => L.order) (palLineWord P (dualLine ℓ))) (_ : Unit) =>
        (linePass P ℓ).state p.1 * (linePass P (dualLine ℓ)).state p.2 :=
  cup_expand (palLineState P ℓ) (palLineState P (dualLine ℓ))

/-- The pairing of a state on the pair with the nested cup is the norm of the reversed state. -/
theorem nestedCup_pair {n : ℕ} (t t' : Fin n × Fin n → ℂ) :
    ∑ p : (Fin n × Fin n) × (Fin n × Fin n), star (t p.1) * star (t' p.2) * nestedCupDual (n := n) p () =
      ∑ a : Fin n × Fin n, star (t a) * star (t' (a.2, a.1)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (a.2, a.1)]
  · simp [nestedCupDual]
  · intro b _ hb
    simp only [nestedCupDual]
    split_ifs with hc
    · exact absurd (Prod.ext hc.1.symm hc.2.symm) hb
    · rw [mul_zero]
  · simp

section CupDispatch

variable (lp₁ lp₂ : TypedRecord.LetterPass L P.hdiag P.frt)

/-- **The cup of a line with its dual line is generated** for the states of a line letter and of its
dual line letter Lemma 17.9. -/
theorem lineCup_mem_of (ℓ : LineLetter L.period)
    (hQ₁ : (Matrix.of fun x (_ : Unit) => lp₁.state x : Matrix (Index (fun _ : Unit => L.order) lp₁.word) Unit ℂ) *
        (Matrix.of fun x (_ : Unit) => lp₁.state x : Matrix (Index (fun _ : Unit => L.order) lp₁.word) Unit ℂ)ᴴ ∈
      (lineExtAlph P words).homSpan lp₁.word lp₁.word)
    (hQ₂ : (Matrix.of fun x (_ : Unit) => lp₂.state x : Matrix (Index (fun _ : Unit => L.order) lp₂.word) Unit ℂ) *
        (Matrix.of fun x (_ : Unit) => lp₂.state x : Matrix (Index (fun _ : Unit => L.order) lp₂.word) Unit ℂ)ᴴ ∈
      (lineExtAlph P words).homSpan lp₂.word lp₂.word)
    (h₁ : lp₁ = TypedRecord.lineLetterPass L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ ℓ)
    (h₂ : lp₂ = TypedRecord.lineLetterPass L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ (dualLine ℓ)) :
    (Matrix.of fun (p : Index (fun _ : Unit => L.order) lp₁.word × Index (fun _ : Unit => L.order) lp₂.word)
        (_ : Unit) => lp₁.state p.1 * lp₂.state p.2) ∈
      (lineExtAlph P words).homSpan .empty (.tensor lp₁.word lp₂.word) := by
  suffices key : ∃ Ω : Matrix (Index (fun _ : Unit => L.order) lp₁.word × Index (fun _ : Unit => L.order) lp₂.word)
      Unit ℂ, Ω ∈ (lineExtAlph P words).homSpan .empty (.tensor lp₁.word lp₂.word) ∧
      ∑ p, star (lp₁.state p.1) * star (lp₂.state p.2) * Ω p () = 1 by
    obtain ⟨Ω, hΩ, h⟩ := key
    exact mem_of_eq_mem P words (cup_core lp₁.state lp₂.state Ω h)
      ((lineExtAlph P words).comp_mem hΩ ((lineExtAlph P words).tensor_mem hQ₁ hQ₂))
  obtain ⟨r, d⟩ := ℓ
  by_cases hW : ∃ a, liftMoment L a ((r : ℕ) + L.period) ≠ 0
  · have hW' := (live_neg_iff L r).mpr hW
    by_cases hd : Even ((r : ℕ) + L.period)
    · have hd' := (even_neg_iff L r).mpr hd
      obtain ⟨ch, ps, e⟩ := TypedRecord.lineLetterPass_eq_even L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀
        (r, d) hW hd
      obtain ⟨ch', ps', e'⟩ := TypedRecord.lineLetterPass_eq_even L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀
        (dualLine (r, d)) hW' hd'
      rw [e] at h₁
      rw [e'] at h₂
      subst h₁ h₂
      refine ⟨classDiag (n := L.order), classDiag_memF, ?_⟩
      change ∑ p : Fin L.order × Fin L.order, star (evenLineT L ((r : ℕ) + L.period) p.1) *
        star (evenLineT L (((-r : Fin L.period) : ℕ) + L.period) p.2) * classDiag p () = 1
      rw [evenLineT_conj L (liftMoment_neg L r), Fintype.sum_prod_type]
      simp only [classDiag, star_star, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
      exact evenLineT_norm L hW
    · have hd' : ¬ Even (((-r : Fin L.period) : ℕ) + L.period) := fun h => hd ((even_neg_iff L r).mp h)
      cases d
      · obtain ⟨ch, ps, e⟩ := TypedRecord.lineLetterPass_eq_odd L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀
          (r, false) hW hd rfl
        obtain ⟨ch', ps', e'⟩ := TypedRecord.lineLetterPass_eq_dual L P.hdiag P.scale P.frt P.odd₀ P.lt₀
          P.live₀ (dualLine (r, false)) hW' hd' rfl
        rw [e] at h₁
        rw [e'] at h₂
        subst h₁ h₂
        refine ⟨nestedCupDual (n := L.order), structural_mem_ext P words (nestedCupDual_mem P.tri), ?_⟩
        change ∑ p : (Fin L.order × Fin L.order) × (Fin L.order × Fin L.order),
          star (lineT L P.r₀ ((r : ℕ) + L.period) p.1) *
            star (dualLineT L P.r₀ (TypedRecord.dualRep L (((-r : Fin L.period) : ℕ) + L.period)) p.2) *
              nestedCupDual p () = 1
        rw [nestedCup_pair]
        unfold dualLineT
        rw [lineT_congr L (liftMoment_dualRep_neg L r)]
        simp only [star_star]
        exact lineT_norm L P.live₀ hW
      · obtain ⟨ch, ps, e⟩ := TypedRecord.lineLetterPass_eq_dual L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀
          (r, true) hW hd rfl
        obtain ⟨ch', ps', e'⟩ := TypedRecord.lineLetterPass_eq_odd L P.hdiag P.scale P.frt P.odd₀ P.lt₀
          P.live₀ (dualLine (r, true)) hW' hd' rfl
        rw [e] at h₁
        rw [e'] at h₂
        subst h₁ h₂
        refine ⟨nestedCupDual (n := L.order), structural_mem_ext P words (nestedCupDual_mem P.tri), ?_⟩
        change ∑ p : (Fin L.order × Fin L.order) × (Fin L.order × Fin L.order),
          star (dualLineT L P.r₀ (TypedRecord.dualRep L ((r : ℕ) + L.period)) p.1) *
            star (lineT L P.r₀ (((-r : Fin L.period) : ℕ) + L.period) p.2) * nestedCupDual p () = 1
        rw [nestedCup_pair]
        have hm : ∀ a, liftMoment L a (TypedRecord.dualRep L ((r : ℕ) + L.period)) =
            liftMoment L a (((-r : Fin L.period) : ℕ) + L.period) := fun a => by
          rw [TypedRecord.liftMoment_dualRep, liftMoment_neg]
        unfold dualLineT
        rw [lineT_congr L hm]
        simp only [star_star]
        rw [← lineT_norm L P.live₀ hW']
        rw [← (Equiv.prodComm (Fin L.order) (Fin L.order)).sum_comp]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · have hW' : ¬ ∃ a, liftMoment L a (((-r : Fin L.period) : ℕ) + L.period) ≠ 0 :=
      fun h => hW ((live_neg_iff L r).mp h)
    obtain ⟨ch, ps, e⟩ := TypedRecord.lineLetterPass_eq_vanish L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀
      (r, d) hW
    obtain ⟨ch', ps', e'⟩ := TypedRecord.lineLetterPass_eq_vanish L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀
      (dualLine (r, d)) hW'
    rw [e] at h₁
    rw [e'] at h₂
    subst h₁ h₂
    refine ⟨(ofEquiv (Equiv.prodUnique Unit Unit))ᴴ, (lineExtAlph P words).adjoint_mem (unitR_memF .empty), ?_⟩
    simp [ofEquiv_adj]

end CupDispatch

/-- **The cup of a line with its dual line is generated** (Lemma 17.9, the restricted cup `R_w`):
its expansion `t ⊗ t'` is `(Q_t ⊗ Q_t') Ω` with `Ω` the class cup of the word of the line. -/
theorem hostGenerated_lineCup (ℓ : LineLetter L.period) : HostGenerated P words (PalGen.lineCup ℓ) := by
  unfold HostGenerated
  rw [expand_lineCup]
  exact lineCup_mem_of P words (linePass P ℓ) (linePass P (dualLine ℓ)) ℓ (lineProj_mem P words ℓ)
    (lineProj_mem P words (dualLine ℓ)) rfl rfl

/-- **Every generator of the palette is generated with the extras** (for Lemma 43.2): on the
realization with each line on its line object, the expansion of every generator by the charts is a
generated map of the code alphabet of the lift with the extras of the palette. -/
theorem paletteHostsGenerated :
    ∀ {X Y : Word (PLetter L.period)} (g : PalGen L.period words X Y), HostGenerated P words g :=
  hostGenerated_all P words (fun r o hk => hostGenerated_oddField P words r o hk)
    (fun r o hk => hostGenerated_oddLeaf P words r o hk) (fun ℓ => hostGenerated_lineCup P words ℓ)

end SymPlGH.Evaluation.Ordinary.Palette
