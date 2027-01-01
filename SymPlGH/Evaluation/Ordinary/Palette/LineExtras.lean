module

public import SymPlGH.Evaluation.Ordinary.Palette.LineRealization
public import SymPlGH.Evaluation.Ordinary.Palette.CodeWiring
public import SymPlGH.Evaluation.Ordinary.ClassOddExtras
public import SymPlGH.Evaluation.Symmetric.CodeRealizationExtensionAdjoint
public import SymPlGH.Evaluation.Ordinary.WordCrossing
public import SymPlGH.Evaluation.Ordinary.Palette.FlatSpan
public import SymPlGH.Evaluation.Ordinary.OddExtrasHZ

/-!
# The extras of the palette with the line projections

Theorem 17.23 (the enlarged palette `P_+`, consisting of the core, the projections `Q_w` and the
inclusions of `L_w`), Lemma 17.8 (`Q_w` is natural). The extras of the lift are the odd extras (`OddExtra`:
the normalised odd field states, the split tilde, the left action tilde) together with the
projection `Q_w = w w*` onto the state of every line letter (`LineExtra`, `lineExtraMat`). The
states `w` themselves are not extras: the code passes a line state only up to its charge,
`c(z ⊗ w) = w ⊗ Π_w z`, while it passes `Q_w` literally.

On the realization of the palette with each line on its line object (`linePaletteRealization`),
every generator, expanded by the charts, is a generated map of the code alphabet with these
extras (`HostGenerated`). For the passage of the code past a line the expansion is the cabled
passage of the code pair past the word of the state, cut down by `P_K ⊗ Q_w`
(`hostGenerated_crossKY_line`, from `cpair_palLineState`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Symmetric
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- The realized word of a word of the palette, each line on its line object. -/
abbrev rL (X : Word (PLetter L.period)) : Word Unit := (linePaletteRealization P words).realize X

/-- The expansion of a generator by the charts of the realization with lines on their line objects. -/
abbrev expandGen {X Y : Word (PLetter L.period)} (g : PalGen L.period words X Y) :
    Matrix (Index (fun _ : Unit => L.order) (rL P words Y)) (Index (fun _ : Unit => L.order) (rL P words X)) ℂ :=
  chartL P words Y * (palette P words).read g * (chartL P words X)ᴴ

/-- **The extras of the palette** (Lemma 17.19, the enlarged palette `P_+`): the odd extras, the
projection `Q_w` onto the state of every line letter, the neutral whole blocks of lines (product
states of a collected word), and the literal exchanges of a line past another line and past an odd
strand, restricted to the line objects. -/
inductive LineExtra : Word Unit → Word Unit → Type
  | odd {X Y : Word Unit} (g : OddExtra L X Y) : LineExtra X Y
  | proj (ℓ : LineLetter L.period) : LineExtra (palLineWord P ℓ) (palLineWord P ℓ)
  | block (w : W) : LineExtra (rL P words (roleWord [CompiledLetter.even]))
      (rL P words (roleWord ((words w).map CompiledLetter.ofLine ++ [CompiledLetter.even])))
  | swap (ℓ ℓ' : LineLetter L.period) : LineExtra
      (rL P words (roleWord [CompiledLetter.ofLine ℓ, CompiledLetter.ofLine ℓ']))
      (rL P words (roleWord [CompiledLetter.ofLine ℓ', CompiledLetter.ofLine ℓ]))
  | exch (ℓ : LineLetter L.period) (o : Bool) : LineExtra
      (rL P words (roleWord [CompiledLetter.ofLine ℓ, CompiledLetter.odd o]))
      (rL P words (roleWord [CompiledLetter.odd o, CompiledLetter.ofLine ℓ]))

/-- The matrices of the extras of the palette. -/
def lineExtraMat : {X Y : Word Unit} → LineExtra P words X Y → Mat (liftAlph L P.hdiag P.frt).dim X Y
  | _, _, .odd g => oddExtraMat L P.hdiag P.frt P.r₀ P.c₀ g
  | _, _, .proj ℓ => palLineState P ℓ * (palLineState P ℓ)ᴴ
  | _, _, .block w => expandGen P words (PalGen.role (.block w) trivial)
  | _, _, .swap ℓ ℓ' => expandGen P words (PalGen.role (.swap ℓ ℓ') trivial)
  | _, _, .exch ℓ o => expandGen P words (PalGen.role (.exch ℓ o) trivial)

/-- The code alphabet of the lift with the extras of the palette. -/
abbrev lineExtAlph : Alphabet Unit :=
  extendAlphabet (liftAlph L P.hdiag P.frt) (LineExtra P words) (lineExtraMat P words)

/-- Every code map of the lift lies in the span of the alphabet extended by the line projections. -/
theorem code_mem_ext {X Y : Word Unit} {f : Mat (liftAlph L P.hdiag P.frt).dim X Y}
    (hf : f ∈ (liftAlph L P.hdiag P.frt).homSpan X Y) : f ∈ (lineExtAlph P words).homSpan X Y :=
  homSpan_le_extend X Y hf

/-- The projection onto each line state lies in the extended span. -/
theorem lineProj_mem (ℓ : LineLetter L.period) :
    palLineState P ℓ * (palLineState P ℓ)ᴴ ∈ (lineExtAlph P words).homSpan (palLineWord P ℓ) (palLineWord P ℓ) :=
  extra_mem (E := LineExtra P words) (t := lineExtraMat P words) (LineExtra.proj ℓ)

/-- Each odd extra lies in the extended span. -/
theorem oddExtra_mem_ext {X Y : Word Unit} (g : OddExtra L X Y) :
    oddExtraMat L P.hdiag P.frt P.r₀ P.c₀ g ∈ (lineExtAlph P words).homSpan X Y :=
  extra_mem (E := LineExtra P words) (t := lineExtraMat P words) (LineExtra.odd g)

/-- **A generator of the palette is generated with the extras**: its expansion by the charts of the
realization with lines on their line objects is a generated map of the code alphabet with the
extras of the palette. -/
def HostGenerated {X Y : Word (PLetter L.period)} (g : PalGen L.period words X Y) : Prop :=
  expandGen P words g ∈ (lineExtAlph P words).homSpan (rL P words X) (rL P words Y)

/-- The chart of a line letter: its state as a column. -/
abbrev lineVec (ℓ : LineLetter L.period) :
    Matrix (Index (fun _ : Unit => L.order) (palLineWord P ℓ)) (Fin 1) ℂ :=
  palLineState P ℓ * (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ)

/-- The range projection of the line vector is that of the line state. -/
theorem lineVec_mul_adj (ℓ : LineLetter L.period) :
    lineVec P ℓ * (lineVec P ℓ)ᴴ = palLineState P ℓ * (palLineState P ℓ)ᴴ := by
  rw [lineVec, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ)]
  congr 2
  ext u v
  simp [Matrix.mul_apply]

/-- The cabled passage of the code pair past the word of the state of a line. -/
abbrev lineCpair (ℓ : LineLetter L.period) :
    Matrix (Index (fun _ : Unit => L.order) (palLineWord P ℓ) × (Fin L.order × Fin L.order))
      ((Fin L.order × Fin L.order) × Index (fun _ : Unit => L.order) (palLineWord P ℓ)) ℂ :=
  Matrix.of fun a b => cpair P.tri (codePK P.atoms) (palLineWord P ℓ) a b

/-- The cabled passage of the code pair past the state of a line, in matrix form:
`c (U ⊗ w) = (w ⊗ U) Π`. -/
theorem cpairM_lineVec (ℓ : LineLetter L.period) :
    lineCpair P ℓ * (codeIso P.atoms ⊗ₖ lineVec P ℓ) =
      (lineVec P ℓ ⊗ₖ codeIso P.atoms) *
        (Matrix.of fun p i => if p.2 = lineCodePerm P ℓ i.1 then (1 : ℂ) else 0 :
          Matrix (Fin 1 × P.atoms.A) (P.atoms.A × Fin 1) ℂ) := by
  ext ⟨y, x'⟩ ⟨a, u⟩
  have h := cpair_palLineState P ℓ a y x'
  fin_cases u
  simp only [lineCpair, lineVec, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Fintype.sum_prod_type, palLineState, Fintype.sum_unique, mul_one]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← h, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y₁ _ =>
    Finset.sum_congr rfl fun x₁ _ => (mul_assoc _ _ _).symm

/-- The line code pair lies in the extended span. -/
theorem lineCpair_mem (ℓ : LineLetter L.period) :
    lineCpair P ℓ ∈ (lineExtAlph P words).homSpan (.tensor pair (palLineWord P ℓ)) (.tensor (palLineWord P ℓ) pair) := by
  apply code_mem_ext
  exact crossing_mem (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms))
    (fun ℓ ℓ' => structural_mem P.tri (codePK P.atoms) (structuralCross_mem P.tri ℓ ℓ')) pair (palLineWord P ℓ)

/-- Membership in the extended span is invariant under equality of maps. -/
theorem mem_of_eq_mem {X Y : Word Unit} {a b : Mat (lineExtAlph P words).dim X Y} (h : a = b)
    (hb : b ∈ (lineExtAlph P words).homSpan X Y) : a ∈ (lineExtAlph P words).homSpan X Y := h ▸ hb

/-- If `C * (U ⊗ₖ v) = (v ⊗ₖ U) * Pm`, then `(v ⊗ₖ U) * Pm * (U ⊗ₖ v)ᴴ = C * ((U * Uᴴ) ⊗ₖ (v *
    vᴴ))`. -/
theorem kron_sandwich {w p o A : Type} [Fintype w] [Fintype p] [Fintype o] [Fintype A]
    [DecidableEq w] [DecidableEq p] [DecidableEq o] [DecidableEq A]
    (C : Matrix (w × p) (p × w) ℂ) (U U' : Matrix p A ℂ) (v : Matrix w o ℂ) (Pm : Matrix (o × A) (A × o) ℂ)
    (hU : U' = U) (h : C * (U ⊗ₖ v) = (v ⊗ₖ U) * Pm) :
    (v ⊗ₖ U') * Pm * (U' ⊗ₖ v)ᴴ = C * ((U * Uᴴ) ⊗ₖ (v * vᴴ)) := by
  subst hU
  rw [← h, Matrix.mul_assoc, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]

/-- **The passage of the code past a line is generated** (for Lemma 43.2): its expansion is
the cabled passage of the code pair past the word of the state, cut down by `P_K ⊗ Q_w`. -/
theorem hostGenerated_crossKY_line (r : Fin L.period) (d : Bool) :
    HostGenerated P words (PalGen.crossKY (.line r d)) := by
  have mem := (lineExtAlph P words).comp_mem ((lineExtAlph P words).tensor_mem (code_mem_ext P words (code_mem _ _))
    (lineProj_mem P words (r, d))) (lineCpair_mem P words (r, d))
  rw [← lineVec_mul_adj] at mem
  unfold HostGenerated expandGen
  rw [crossKY_line_eq]
  exact mem_of_eq_mem P words (kron_sandwich _ _ _ _ _ (Matrix.one_mul _) (cpairM_lineVec P (r, d))) mem

/-- The host map of a block role is generated. -/
theorem hostGenerated_block (w : W) (hk : RoleParity (CompiledRole.block w : CompiledRole L.period W)) :
    HostGenerated P words (PalGen.role (.block w) hk) :=
  extra_mem (E := LineExtra P words) (t := lineExtraMat P words) (LineExtra.block w)

/-- The host map of a swap role is generated. -/
theorem hostGenerated_swap (ℓ ℓ' : LineLetter L.period)
    (hk : RoleParity (CompiledRole.swap ℓ ℓ' : CompiledRole L.period W)) :
    HostGenerated P words (PalGen.role (.swap ℓ ℓ') hk) :=
  extra_mem (E := LineExtra P words) (t := lineExtraMat P words) (LineExtra.swap ℓ ℓ')

/-- The host map of an exchange role is generated. -/
theorem hostGenerated_exch (ℓ : LineLetter L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.exch ℓ o : CompiledRole L.period W)) :
    HostGenerated P words (PalGen.role (.exch ℓ o) hk) :=
  extra_mem (E := LineExtra P words) (t := lineExtraMat P words) (LineExtra.exch ℓ o)

/-- The line multiplication on one strand, as a matrix identity: the even weight against the
column of a state proportional to it is the adjoint of COPY after `Q ⊗ 1`. -/
theorem evenField_matrix {n : ℕ} (w t : Fin n → ℂ) (c : ℂ) (hw : ∀ a, w a = c * t a) :
    ((1 * 1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        (diagW w).submatrix (Equiv.prodUnique (Fin n) Unit) (fun p : Fin 1 × (Fin n × Unit) => p.2.1) *
        (((Matrix.of fun x (_ : Unit) => t x) * (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ)) ⊗ₖ
          ((1 * 1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ =
      c • ((ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ * (copyMatrix (Fin n))ᴴ *
        (((Matrix.of fun x (_ : Unit) => t x) * (Matrix.of fun x (_ : Unit) => t x)ᴴ) ⊗ₖ
          ofEquiv (Equiv.prodUnique (Fin n) Unit))) := by
  ext ⟨a, u⟩ ⟨x, b, u'⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_mul, Matrix.submatrix_apply,
    Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Fintype.sum_unique, diagW, copyMatrix, ofEquiv_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Equiv.prodUnique_apply, apply_ite (starRingEnd ℂ), apply_ite star, star_one, star_zero,
    map_one, map_zero, ite_true, mul_one, one_mul,
    ite_mul, mul_ite, zero_mul, mul_zero, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, star_mul']
  by_cases h : b = a
  · subst h
    simp [hw, Finset.sum_ite_eq, Finset.sum_ite_eq']
    rw [Finset.sum_eq_single b (fun y _ hy => by simp [hy]) (by simp)]
    simp
    ring
  · simp [h, Ne.symm h, Finset.sum_ite_eq, Finset.sum_ite_eq']
    right
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : y = a
    · subst hy
      simp [Ne.symm h]
    · simp [hy]

/-- The copy matrix lies in the extended span. -/
theorem copy_mem_ext :
    (copyMatrix (Fin L.order) : Mat (lineExtAlph P words).dim (.letter ()) (.tensor (.letter ()) (.letter ()))) ∈
      (lineExtAlph P words).homSpan (.letter ()) (.tensor (.letter ()) (.letter ())) :=
  code_mem_ext P words (structural_mem P.tri (codePK P.atoms) ((structuralAlphabet P.tri).gen_mem StructuralGen.copy))

/-- The right unitor lies in the extended span. -/
theorem unitR_mem_ext (X : Word Unit) :
    (ofEquiv (Equiv.prodUnique (Index (lineExtAlph P words).dim X) Unit) :
        Mat (lineExtAlph P words).dim (.tensor X .empty) X) ∈ (lineExtAlph P words).homSpan (.tensor X .empty) X :=
  (lineExtAlph P words).read_mem (.unitR X)

/-- The even field role of an even residue lies in the extended span. -/
theorem evenField_mem_of (r : Fin L.period) (hr : Even (r : ℕ)) (lp : TypedRecord.LetterPass L P.hdiag P.frt)
    (hQ : (Matrix.of fun x (_ : Unit) => lp.state x : Matrix (Index (fun _ : Unit => L.order) lp.word) Unit ℂ) *
        (Matrix.of fun x (_ : Unit) => lp.state x : Matrix (Index (fun _ : Unit => L.order) lp.word) Unit ℂ)ᴴ ∈
      (lineExtAlph P words).homSpan lp.word lp.word)
    (hcase : lp = TypedRecord.lineLetterPass L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ (r, false)) :
    (((1 : Matrix (Fin L.order) (Fin L.order) ℂ) * (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) ⊗ₖ
        (1 : Matrix Unit Unit ℂ)) *
      (diagW (wt (L := L) r)).submatrix (Equiv.prodUnique (Fin L.order) Unit)
        (fun p : Fin 1 × (Fin L.order × Unit) => p.2.1) *
      (((Matrix.of fun x (_ : Unit) => lp.state x : Matrix (Index (fun _ : Unit => L.order) lp.word) Unit ℂ) *
          (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ)) ⊗ₖ
        (((1 : Matrix (Fin L.order) (Fin L.order) ℂ) * (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) ⊗ₖ
          (1 : Matrix Unit Unit ℂ)))ᴴ ∈
      (lineExtAlph P words).homSpan (.tensor lp.word (.tensor (.letter ()) .empty)) (.tensor (.letter ()) .empty) := by
  have hper : ∀ a, liftMoment L a (r : ℕ) = liftMoment L a ((r : ℕ) + L.period) := fun a => by
    rw [← liftMoment_mod L (lift_rowPhase_pow_period L) a ((r : ℕ) + L.period), Nat.add_mod_right,
      Nat.mod_eq_of_lt r.isLt]
  by_cases hW : ∃ a, liftMoment L a ((r : ℕ) + L.period) ≠ 0
  · have hd : Even ((r : ℕ) + L.period) := Nat.even_add.mpr (iff_of_true hr (lift_period_even L))
    obtain ⟨ch, ps, e⟩ :=
      TypedRecord.lineLetterPass_eq_even L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀ (r, false) hW hd
    rw [e] at hcase
    subst hcase
    have hpos := evenLineNorm_pos L hW
    have hs : ((Real.sqrt (evenLineNorm L ((r : ℕ) + L.period)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    refine mem_of_eq_mem P words (evenField_matrix (wt (L := L) r) (evenLineT L ((r : ℕ) + L.period))
      ((Real.sqrt (evenLineNorm L ((r : ℕ) + L.period)) : ℝ) : ℂ) (fun a => ?_)) ?_
    · change liftMoment L a (r : ℕ) = _ * (((Real.sqrt (evenLineNorm L ((r : ℕ) + L.period)) : ℝ) : ℂ)⁻¹ *
        liftMoment L a ((r : ℕ) + L.period))
      rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul, hper]
    · exact Submodule.smul_mem _ _ ((lineExtAlph P words).comp_mem
        ((lineExtAlph P words).tensor_mem hQ (unitR_mem_ext P words (.letter ())))
        ((lineExtAlph P words).comp_mem ((lineExtAlph P words).adjoint_mem (copy_mem_ext P words))
          ((lineExtAlph P words).adjoint_mem (unitR_mem_ext P words (.letter ())))))
  · have h0 : wt (L := L) r = 0 := funext fun a => by
      change liftMoment L a (r : ℕ) = 0
      rw [hper]
      by_contra h
      exact hW ⟨a, h⟩
    refine mem_of_eq_mem P words (b := 0) ?_ (Submodule.zero_mem _)
    ext y x
    simp [Matrix.mul_apply, diagW, h0]
    rfl

/-- **The even weight is generated** (Lemma 17.19, the line multiplication `m_w`): its expansion is
`‖W(r)‖ copy* (Q_w ⊗ 1)`, or zero when the moments vanish. -/
theorem hostGenerated_evenField (r : Fin L.period)
    (hk : RoleParity (CompiledRole.evenField r : CompiledRole L.period W)) :
    HostGenerated P words (PalGen.role (.evenField r) hk) := by
  unfold HostGenerated expandGen
  rw [read_evenField]
  exact evenField_mem_of P words r hk (linePass P (r, false)) (lineProj_mem P words (r, false)) rfl

/-- The expansion of a generator through the old charts and the states of the lines. -/
theorem expandGen_eq {X Y : Word (PLetter L.period)} (g : PalGen L.period words X Y) :
    expandGen P words g = spreadW P words Y * (chartE P words Y * (palette P words).read g *
      (chartE P words X)ᴴ) * (spreadW P words X)ᴴ := by
  unfold expandGen
  rw [lineChart_eq, lineChart_eq, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- A compression sandwiched by identities. -/
theorem sandwich_one {a b c e : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype e]
    [DecidableEq a] [DecidableEq c]
    (SY : Matrix a a ℂ) (SX : Matrix c c ℂ) (cY : Matrix a b ℂ) (cX : Matrix c e ℂ) (H : Matrix a c ℂ)
    (hSY : SY = 1) (hSX : SX = 1) :
    SY * (cY * (cYᴴ * H * cX) * cXᴴ) * SXᴴ = (cY * cYᴴ) * H * (cX * cXᴴ) := by
  subst hSY hSX
  simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_assoc]

/-- A triple product of members of the extended span is a member. -/
theorem mem_three {X Y : Word Unit} {pY : Mat (lineExtAlph P words).dim Y Y} {H : Mat (lineExtAlph P words).dim X Y}
    {pX : Mat (lineExtAlph P words).dim X X} (hY : pY ∈ (lineExtAlph P words).homSpan Y Y)
    (hH : H ∈ (lineExtAlph P words).homSpan X Y) (hX : pX ∈ (lineExtAlph P words).homSpan X X) :
    pY * H * pX ∈ (lineExtAlph P words).homSpan X Y :=
  (lineExtAlph P words).comp_mem hX ((lineExtAlph P words).comp_mem hH hY)

/-- The range projection of a Kronecker product is the Kronecker product of the range projections. -/
theorem kron_proj {a b c e : Type} [Fintype b] [Fintype e] (A : Matrix a b ℂ) (B : Matrix c e ℂ) :
    (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = (A * Aᴴ) ⊗ₖ (B * Bᴴ) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]

/-- The range of the chart of a letter is generated. -/
theorem iotaProj_mem : ∀ a : PLetter L.period,
    iota P a * (iota P a)ᴴ ∈ (lineExtAlph P words).homSpan (letterWord a) (letterWord a)
  | some .even => by
    refine mem_of_eq_mem P words (b := 1) ?_ ((lineExtAlph P words).one_mem _)
    change (1 : Matrix (Fin L.order) (Fin L.order) ℂ) * (1 : Matrix (Fin L.order) (Fin L.order) ℂ)ᴴ = 1
    simp
  | some (.odd true) => by
    refine mem_of_eq_mem P words (splitTilde_gram P.tri P.φ₀_norm).symm ?_
    exact (lineExtAlph P words).comp_mem (oddExtra_mem_ext P words OddExtra.split)
      ((lineExtAlph P words).adjoint_mem (oddExtra_mem_ext P words OddExtra.split))
  | some (.odd false) => by
    refine mem_of_eq_mem P words (leftActDualTilde_cogram P.tri P.φ₀_norm).symm ?_
    exact (lineExtAlph P words).comp_mem
      ((lineExtAlph P words).adjoint_mem (oddExtra_mem_ext P words OddExtra.leftAct))
      (oddExtra_mem_ext P words OddExtra.leftAct)
  | some (.line _ _) => by
    refine mem_of_eq_mem P words (b := 1) ?_ ((lineExtAlph P words).one_mem _)
    change (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ) * (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ)ᴴ =
      (1 : Matrix Unit Unit ℂ)
    ext u v
    simp [Matrix.mul_apply]
  | none => code_mem_ext P words (code_mem _ _)

/-- **The range of the chart of every word is generated.** -/
theorem chartProj_mem : ∀ X : Word (PLetter L.period),
    chartE P words X * (chartE P words X)ᴴ ∈
      (lineExtAlph P words).homSpan ((paletteRealization P words).realize X) ((paletteRealization P words).realize X)
  | .empty => by
    refine mem_of_eq_mem P words (b := 1) ?_ ((lineExtAlph P words).one_mem _)
    change (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ = 1
    simp
  | .letter a => iotaProj_mem P words a
  | .tensor X Y => by
    refine mem_of_eq_mem P words (kron_proj (chartE P words X) (chartE P words Y)) ?_
    exact (lineExtAlph P words).tensor_mem (chartProj_mem X) (chartProj_mem Y)

/-- Every structural map lies in the extended span. -/
theorem structural_mem_ext {X Y : Word Unit} {f : Mat (fun _ : Unit => L.order) X Y}
    (hf : f ∈ (structuralAlphabet P.tri).homSpan X Y) : f ∈ (lineExtAlph P words).homSpan X Y :=
  code_mem_ext P words (structural_mem P.tri (codePK P.atoms) hf)

/-- The spreading of a word without lines is the identity. -/
theorem one_kron_one' {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [DecidableEq (a × b)] : (1 : Matrix a a ℂ) ⊗ₖ (1 : Matrix b b ℂ) = 1 := by
  convert Matrix.one_kronecker_one (α := ℂ) (m := a) (n := b)

/-- A Kronecker product of identities is the identity. -/
theorem one_kron_one₂ {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
    [DecidableEq c] [DecidableEq (b × c)] [DecidableEq (a × (b × c))] :
    (1 : Matrix a a ℂ) ⊗ₖ ((1 : Matrix b b ℂ) ⊗ₖ (1 : Matrix c c ℂ)) = 1 := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- A word of the palette without lines. -/
def lineFreeW : Word (PLetter L.period) → Bool
  | .empty => true
  | .letter (some (.line _ _)) => false
  | .letter _ => true
  | .tensor X Y => lineFreeW X && lineFreeW Y

/-- A matrix between two words that is the identity once the words agree. -/
def IsCastOne {d : Unit → ℕ} {a b : Word Unit} (S : Matrix (Index d a) (Index d b) ℂ) : Prop :=
  ∃ _ : a = b, HEq S (1 : Matrix (Index d b) (Index d b) ℂ)

theorem isCastOne_kron {d : Unit → ℕ} {a b c e : Word Unit} {S : Matrix (Index d a) (Index d b) ℂ}
    {T : Matrix (Index d c) (Index d e) ℂ} (hS : IsCastOne S) (hT : IsCastOne T) :
    IsCastOne (a := .tensor a c) (b := .tensor b e) (S ⊗ₖ T) := by
  obtain ⟨rfl, hS⟩ := hS
  obtain ⟨rfl, hT⟩ := hT
  refine ⟨rfl, heq_of_eq ?_⟩
  rw [eq_of_heq hS, eq_of_heq hT]
  exact one_kron_one'

/-- A map between two words, spread by identities, stays generated. -/
theorem isCastOne_sandwich_mem {A : Alphabet Unit} {X Y X' Y' : Word Unit}
    {SY : Matrix (Index A.dim Y') (Index A.dim Y) ℂ} {SX : Matrix (Index A.dim X') (Index A.dim X) ℂ}
    {M : Mat A.dim X Y} (hSY : IsCastOne SY) (hSX : IsCastOne SX) (hM : M ∈ A.homSpan X Y) :
    SY * M * SXᴴ ∈ A.homSpan X' Y' := by
  obtain ⟨rfl, hSY⟩ := hSY
  obtain ⟨rfl, hSX⟩ := hSX
  rw [eq_of_heq hSY, eq_of_heq hSX, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  exact hM

/-- **The spreading of a word without lines is the identity.** -/
theorem spreadW_isCastOne : ∀ X : Word (PLetter L.period), lineFreeW X = true →
    IsCastOne (spreadW P words X)
  | .empty, _ => ⟨rfl, heq_of_eq (by ext i j; rfl)⟩
  | .letter (some .even), _ => ⟨rfl, HEq.rfl⟩
  | .letter (some (.odd _)), _ => ⟨rfl, HEq.rfl⟩
  | .letter (some (.line _ _)), h => absurd h (by simp [lineFreeW])
  | .letter none, _ => ⟨rfl, HEq.rfl⟩
  | .tensor X Y, h => by
    rw [lineFreeW, Bool.and_eq_true] at h
    exact isCastOne_kron (spreadW_isCastOne X h.1) (spreadW_isCastOne Y h.2)

theorem one_heq_one {d : Unit → ℕ} {a b : Word Unit} (e : a = b) :
    HEq (1 : Matrix (Index d a) (Index d a) ℂ) (1 : Matrix (Index d b) (Index d b) ℂ) := by
  subst e; rfl

/-- The spreading of a word without lines is the identity, on the coordinates of the realization
with lines on their line objects. -/
theorem spreadW_eq_one (X : Word (PLetter L.period)) (h : lineFreeW X = true) :
    HEq (spreadW P words X)
      (1 : Matrix (Index (fun _ : Unit => L.order) ((linePaletteRealization P words).realize X))
        (Index (fun _ : Unit => L.order) ((linePaletteRealization P words).realize X)) ℂ) :=
  (spreadW_isCastOne P words X h).2.trans (one_heq_one (spreadW_isCastOne P words X h).1.symm)

/-- Two identity matrices on one index type agree, whatever their decidable equalities. -/
theorem one_eq_one_any {a : Type} {i₁ i₂ : DecidableEq a} :
    @OfNat.ofNat (Matrix a a ℂ) 1 (@One.toOfNat1 _ (@Matrix.one a ℂ i₁ _ _)) =
      @OfNat.ofNat (Matrix a a ℂ) 1 (@One.toOfNat1 _ (@Matrix.one a ℂ i₂ _ _)) := by
  congr; exact Subsingleton.elim _ _

/-- The Kronecker product of two identities is the identity on the product, whatever the decidable equalities of
the factors: these are read off the factors, never synthesized and compared. -/
theorem one_kron_one_inst {a b : Type} {i₁ : DecidableEq a} {i₂ : DecidableEq b} :
    kroneckerMap (fun x y : ℂ => x * y) (@OfNat.ofNat (Matrix a a ℂ) 1 (@One.toOfNat1 _ (@Matrix.one a ℂ i₁ _ _)))
        (@OfNat.ofNat (Matrix b b ℂ) 1 (@One.toOfNat1 _ (@Matrix.one b ℂ i₂ _ _))) =
      @OfNat.ofNat (Matrix (a × b) (a × b) ℂ) 1
        (@One.toOfNat1 _ (@Matrix.one (a × b) ℂ (@instDecidableEqProd a b i₁ i₂) _ _)) :=
  Matrix.one_kronecker_one

/-- The spreadings and the identities of the expansions are the identities: a line-free spreading by
`spreadW_eq_one`; a Kronecker product of identities, at any index types and decidable equalities, by collapsing it
with `one_kron_one_inst` and comparing the identities with `one_eq_one_any`. -/
macro "spread_one" : tactic =>
  `(tactic| first | exact eq_of_heq (spreadW_eq_one _ _ _ rfl) |
    ((try simp only [one_kron_one_inst]); exact one_eq_one_any) |
    with_reducible rfl | exact one_kron_one₂ | exact one_kron_one' | rfl)

/-- A compression between the ranges of the charts. -/
theorem lineChart_sandwich {a b c e : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype e]
    (cY : Matrix a b ℂ) (cX : Matrix c e ℂ) (H : Matrix a c ℂ) :
    cY * (cYᴴ * H * cX) * cXᴴ = (cY * cYᴴ) * H * (cX * cXᴴ) := by
  simp only [Matrix.mul_assoc]

/-- A line-free generator is generated once its host is: the states of the lines are absent, and
the expansion is the host between the ranges of the charts. -/
macro "line_free" P:term:max words:term:max Y:term:max X:term:max hH:term : tactic => `(tactic| (
  unfold HostGenerated
  rw [expandGen_eq]
  exact isCastOne_sandwich_mem (spreadW_isCastOne $P $words $Y rfl)
    (spreadW_isCastOne $P $words $X rfl)
    (mem_of_eq_mem $P $words (lineChart_sandwich _ _ _)
      (mem_three $P $words (chartProj_mem $P $words $Y) $hH (chartProj_mem $P $words $X)))))

/-- The host map of the code unit is generated. -/
theorem hostGenerated_kUnit : HostGenerated P words PalGen.kUnit := by
  line_free P words (.letter none) .empty (structural_mem_ext P words (classDiag_mem P.tri))

/-! ## The hosts without lines -/

local notation "Ast" => (Word.letter () : Word Unit)
local notation "Pr" => (Word.tensor (Word.letter ()) (Word.letter ()) : Word Unit)

section LineFree

variable {P words}

local notation "F" => lineExtAlph P words

/-- Identities lie in the span. -/
theorem one_memF (X : Word Unit) : (1 : Mat (F).dim X X) ∈ (F).homSpan X X := (F).one_mem X

/-- The associator lies in the span. -/
theorem assoc_memF (X Y Z : Word Unit) :
    ofEquiv (Equiv.prodAssoc (Index (F).dim X) (Index (F).dim Y) (Index (F).dim Z)) ∈
      (F).homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)) := (F).read_mem (.assoc X Y Z)

/-- The right unitor lies in the span. -/
theorem unitR_memF (X : Word Unit) :
    ofEquiv (Equiv.prodUnique (Index (F).dim X) Unit) ∈ (F).homSpan (.tensor X .empty) X :=
  (F).read_mem (.unitR X)

/-- Flat-port-preserving reindexings lie in the span. -/
theorem flatPres_memF {X Y : Word Unit} {h : wlen X = wlen Y}
    {e : Index (fun _ : Unit => L.order) X ≃ Index (fun _ : Unit => L.order) Y} (he : FlatPres h e) :
    ofEquiv e ∈ (F).homSpan X Y :=
  flatPres_mem (D := P.tri) (PK := codePK P.atoms) (E := LineExtra P words) (t := lineExtraMat P words) he

/-- The four-cycle lies in the span. -/
theorem four_memF : fourCycle P.tri ∈ (F).homSpan Pr Pr := structural_mem_ext P words (four_mem_s P.tri)

/-- The class diagonal lies in the span. -/
theorem classDiag_memF : classDiag (n := L.order) ∈ (F).homSpan .empty Pr :=
  structural_mem_ext P words (classDiag_mem P.tri)

/-- The pair crossing lies in the span. -/
theorem pairCrossM_memF : pairCrossM P.tri ∈ (F).homSpan (.tensor Pr Ast) (.tensor Ast Pr) := by
  have e : pairCrossM P.tri = ofEquiv (Equiv.prodAssoc (Fin L.order) (Fin L.order) (Fin L.order)) *
      ((fourCycle P.tri ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) *
        ((ofEquiv (Equiv.prodAssoc (Fin L.order) (Fin L.order) (Fin L.order)))ᴴ *
          (((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ fourCycle P.tri) *
            ofEquiv (Equiv.prodAssoc (Fin L.order) (Fin L.order) (Fin L.order))))) := by
    ext ⟨y, a₁, a₂⟩ ⟨⟨b₁, b₂⟩, y₀⟩
    read_simp [pairCrossM, ofEquiv_adj]
  rw [e]
  exact (F).comp_mem ((F).comp_mem ((F).comp_mem ((F).comp_mem (assoc_memF Ast Ast Ast)
    ((F).tensor_mem (one_memF Ast) four_memF)) ((F).adjoint_mem (assoc_memF Ast Ast Ast)))
    ((F).tensor_mem four_memF (one_memF Ast))) (assoc_memF Ast Ast Ast)

/-- The action map lies in the span. -/
theorem actM_memF : actM (n := L.order) ∈ (F).homSpan (.tensor Pr Ast) Ast :=
  (F).comp_mem ((F).comp_mem (assoc_memF Ast Ast Ast)
    ((F).tensor_mem (one_memF Ast) ((F).adjoint_mem classDiag_memF))) (unitR_memF Ast)

/-- The addition map lies in the span. -/
theorem addM_memF : addM P.tri ∈ (F).homSpan (.tensor Pr Pr) Pr := by
  have e₁ : ofEquiv (addEq₁ (n := L.order)) ∈ (F).homSpan (.tensor (.tensor Pr Pr) (.tensor Pr Ast))
      (.tensor Pr (.tensor (.tensor Pr Ast) Pr)) :=
    flatPres_memF (X := (.tensor (.tensor Pr Pr) (.tensor Pr Ast))) (Y := (.tensor Pr (.tensor (.tensor Pr Ast) Pr))) (h := rfl) (e := addEq₁ (n := L.order))
      (fun x => by funext i; fin_cases i <;> rfl)
  have e₂ : ofEquiv (addEq₂ (n := L.order)) ∈ (F).homSpan (.tensor Pr (.tensor (.tensor Ast Pr) Pr))
      (.tensor (.tensor (.tensor Pr Ast) (.tensor Pr Ast)) Ast) :=
    flatPres_memF (X := (.tensor Pr (.tensor (.tensor Ast Pr) Pr))) (Y := (.tensor (.tensor (.tensor Pr Ast) (.tensor Pr Ast)) Ast)) (h := rfl) (e := addEq₂ (n := L.order))
      (fun x => by funext i; fin_cases i <;> rfl)
  exact (F).comp_mem ((F).comp_mem ((F).comp_mem ((F).comp_mem ((F).comp_mem ((F).comp_mem
    ((F).comp_mem ((F).adjoint_mem (unitR_memF (.tensor Pr Pr)))
      ((F).tensor_mem (one_memF (.tensor Pr Pr)) classDiag_memF))
      ((F).tensor_mem (one_memF (.tensor Pr Pr)) ((F).tensor_mem (copy_mem_ext P words) (one_memF Ast)))) e₁)
      ((F).tensor_mem (one_memF Pr) ((F).tensor_mem pairCrossM_memF (one_memF Pr)))) e₂)
      ((F).tensor_mem ((F).tensor_mem actM_memF actM_memF) (one_memF Ast)))
      ((F).tensor_mem ((F).adjoint_mem (copy_mem_ext P words)) (one_memF Ast))

/-- The crossing of two pairs lies in the span. -/
theorem crossPairM_memF : crossPairM P.tri ∈ (F).homSpan (.tensor Pr Pr) (.tensor Pr Pr) :=
  (F).comp_mem ((F).comp_mem ((F).comp_mem ((F).comp_mem ((F).adjoint_mem (assoc_memF Pr Ast Ast))
    ((F).tensor_mem pairCrossM_memF (one_memF Ast))) (assoc_memF Ast Pr Ast))
    ((F).tensor_mem (one_memF Ast) pairCrossM_memF)) ((F).adjoint_mem (assoc_memF Ast Ast Pr))

/-- The atom reader lies in the span. -/
theorem readAM_memF : readAM P.atoms ∈ (F).homSpan Ast (.tensor Pr Ast) :=
  (F).comp_mem ((F).comp_mem ((F).comp_mem ((F).adjoint_mem (unitR_memF Ast))
    ((F).tensor_mem (one_memF Ast) classDiag_memF)) ((F).adjoint_mem (assoc_memF Ast Ast Ast)))
    ((F).tensor_mem (code_mem_ext P words (code_mem _ _)) (one_memF Ast))

/-- The cross reader lies in the span. -/
theorem readXM_memF : readXM P.tri P.atoms ∈ (F).homSpan Pr (.tensor Pr Pr) := by
  have e₁ : ofEquiv (readEq₁ (n := L.order)) ∈ (F).homSpan (.tensor (.tensor Pr Ast) (.tensor Pr Ast))
      (.tensor Pr (.tensor (.tensor Ast Pr) Ast)) :=
    flatPres_memF (X := (.tensor (.tensor Pr Ast) (.tensor Pr Ast))) (Y := (.tensor Pr (.tensor (.tensor Ast Pr) Ast))) (h := rfl) (e := readEq₁ (n := L.order))
      (fun x => by funext i; fin_cases i <;> rfl)
  have e₂ : ofEquiv (readEq₂ (n := L.order)) ∈ (F).homSpan (.tensor Pr (.tensor (.tensor Pr Ast) Ast))
      (.tensor (.tensor Pr Pr) (.tensor Ast Ast)) :=
    flatPres_memF (X := (.tensor Pr (.tensor (.tensor Pr Ast) Ast))) (Y := (.tensor (.tensor Pr Pr) (.tensor Ast Ast))) (h := rfl) (e := readEq₂ (n := L.order))
      (fun x => by funext i; fin_cases i <;> rfl)
  exact (F).comp_mem ((F).comp_mem ((F).comp_mem ((F).comp_mem ((F).tensor_mem readAM_memF readAM_memF) e₁)
    ((F).tensor_mem (one_memF Pr) ((F).tensor_mem ((F).adjoint_mem pairCrossM_memF) (one_memF Ast)))) e₂)
    ((F).tensor_mem addM_memF (one_memF Pr))

/-- The span is closed under retyping between words of the same lengths. -/
theorem retype_memF {X Y X' Y' : Word Unit} (hX : wlen X' = wlen X) (hY : wlen Y' = wlen Y)
    {N : Matrix (Index (fun _ : Unit => L.order) Y) (Index (fun _ : Unit => L.order) X) ℂ}
    (hN : N ∈ (F).homSpan X Y) : retype hX hY N ∈ (F).homSpan X' Y' :=
  retype_mem (D := P.tri) (PK := codePK P.atoms) (E := LineExtra P words) (t := lineExtraMat P words) hX hY hN

/-- The dual cup lies in the span. -/
theorem cupDualM_memF : cupDualM P.tri P.φ₀ ∈ (F).homSpan Ast (.tensor Pr Pr) :=
  (F).comp_mem ((F).comp_mem ((F).comp_mem ((F).adjoint_mem (unitR_memF Ast))
    ((F).tensor_mem (one_memF Ast) (structural_mem_ext P words (nestedCupDual_mem P.tri))))
    ((F).adjoint_mem (assoc_memF Ast Pr Pr)))
    ((F).tensor_mem (oddExtra_mem_ext P words OddExtra.leftAct) (one_memF Pr))

end LineFree

/-! ## The line-free generators -/

/-- The host map of the code multiplication is generated. -/
theorem hostGenerated_kMul : HostGenerated P words PalGen.kMul := by
  line_free P words (.letter none) (.tensor (.letter none) (.letter none))
    (code_mem_ext P words (matProd_mem _ _))

/-- The host map of the code addition is generated. -/
theorem hostGenerated_kAdd : HostGenerated P words PalGen.kAdd := by
  line_free P words (.letter none) (.tensor (.letter none) (.letter none)) addM_memF

/-- The host map of the atom reader is generated. -/
theorem hostGenerated_readA : HostGenerated P words PalGen.readA := by
  line_free P words (.tensor (.letter none) (.letter (some .even))) (.letter (some .even)) readAM_memF

/-- The host map of the odd reader is generated. -/
theorem hostGenerated_readX (o : Bool) : HostGenerated P words (PalGen.readX o) := by
  cases o
  · line_free P words (.tensor (.letter none) (.letter (some (.odd false)))) (.letter (some (.odd false)))
      readXM_memF
  · line_free P words (.tensor (.letter none) (.letter (some (.odd true)))) (.letter (some (.odd true)))
      readXM_memF

/-- The host map of the code crossing past the strand is generated. -/
theorem hostGenerated_crossKY_even : HostGenerated P words (PalGen.crossKY .even) := by
  line_free P words (.tensor (.letter (some .even)) (.letter none))
    (.tensor (.letter none) (.letter (some .even))) pairCrossM_memF

/-- The host map of the code crossing past an odd letter is generated. -/
theorem hostGenerated_crossKY_odd (o : Bool) : HostGenerated P words (PalGen.crossKY (.odd o)) := by
  line_free P words (.tensor (.letter (some (.odd o))) (.letter none))
    (.tensor (.letter none) (.letter (some (.odd o)))) crossPairM_memF

/-- The host map of the code crossing past itself is generated. -/
theorem hostGenerated_crossKK : HostGenerated P words PalGen.crossKK := by
  line_free P words (.tensor (.letter none) (.letter none)) (.tensor (.letter none) (.letter none))
    crossPairM_memF

/-! ## The structural roles -/

/-- The host map of the root role is generated. -/
theorem hostGenerated_root (hk : RoleParity (CompiledRole.root : CompiledRole L.period W)) :
    HostGenerated P words (PalGen.role CompiledRole.root hk) := by
  have hH : host P words (PalGen.role CompiledRole.root hk) ∈ (lineExtAlph P words).homSpan
      ((letterRealization P).realize (roleWord (CompiledRole.input CompiledRole.root)))
      ((letterRealization P).realize (roleWord (CompiledRole.output words CompiledRole.root))) :=
    retype_memF (X := .empty) (Y := Ast)
      (X' := (letterRealization P).realize (roleWord (CompiledRole.input CompiledRole.root)))
      (Y' := (letterRealization P).realize (roleWord (CompiledRole.output words CompiledRole.root))) rfl rfl (structural_mem_ext P words (unit_mem_s P.tri))
  line_free P words (roleWord (CompiledRole.output words CompiledRole.root)) (roleWord (CompiledRole.input CompiledRole.root)) hH

/-- The host map of the copy role is generated. -/
theorem hostGenerated_copy (hk : RoleParity (CompiledRole.copy : CompiledRole L.period W)) :
    HostGenerated P words (PalGen.role CompiledRole.copy hk) := by
  have hH : host P words (PalGen.role CompiledRole.copy hk) ∈ (lineExtAlph P words).homSpan
      ((letterRealization P).realize (roleWord (CompiledRole.input CompiledRole.copy)))
      ((letterRealization P).realize (roleWord (CompiledRole.output words CompiledRole.copy))) :=
    retype_memF (X := Ast) (Y := Pr)
      (X' := (letterRealization P).realize (roleWord (CompiledRole.input CompiledRole.copy)))
      (Y' := (letterRealization P).realize (roleWord (CompiledRole.output words CompiledRole.copy))) rfl rfl (structural_mem_ext P words (copy_mem_s P.tri))
  line_free P words (roleWord (CompiledRole.output words CompiledRole.copy)) (roleWord (CompiledRole.input CompiledRole.copy)) hH

/-- The host map of the counit role is generated. -/
theorem hostGenerated_counit (hk : RoleParity (CompiledRole.counit : CompiledRole L.period W)) :
    HostGenerated P words (PalGen.role CompiledRole.counit hk) := by
  have hH : host P words (PalGen.role CompiledRole.counit hk) ∈ (lineExtAlph P words).homSpan
      ((letterRealization P).realize (roleWord (CompiledRole.input CompiledRole.counit)))
      ((letterRealization P).realize (roleWord (CompiledRole.output words CompiledRole.counit))) :=
    retype_memF (X := Ast) (Y := .empty)
      (X' := (letterRealization P).realize (roleWord (CompiledRole.input CompiledRole.counit)))
      (Y' := (letterRealization P).realize (roleWord (CompiledRole.output words CompiledRole.counit))) rfl rfl ((lineExtAlph P words).adjoint_mem (structural_mem_ext P words (unit_mem_s P.tri)))
  line_free P words (roleWord (CompiledRole.output words CompiledRole.counit)) (roleWord (CompiledRole.input CompiledRole.counit)) hH

/-- The host map of the split role of orientation `false` is generated. -/
theorem hostGenerated_split_false (hk : RoleParity ((CompiledRole.split false) : CompiledRole L.period W)) :
    HostGenerated P words (PalGen.role (CompiledRole.split false) hk) := by
  have hH : host P words (PalGen.role (CompiledRole.split false) hk) ∈ (lineExtAlph P words).homSpan
      ((letterRealization P).realize (roleWord (CompiledRole.input (CompiledRole.split false))))
      ((letterRealization P).realize (roleWord (CompiledRole.output words (CompiledRole.split false)))) :=
    retype_memF (X := Pr) (Y := (.tensor Pr Ast))
      (X' := (letterRealization P).realize (roleWord (CompiledRole.input (CompiledRole.split false))))
      (Y' := (letterRealization P).realize (roleWord (CompiledRole.output words (CompiledRole.split false)))) rfl rfl (structural_mem_ext P words (splitDualTilde_mem P.tri))
  line_free P words (roleWord (CompiledRole.output words (CompiledRole.split false))) (roleWord (CompiledRole.input (CompiledRole.split false))) hH

/-- The host map of the split role of orientation `true` is generated. -/
theorem hostGenerated_split_true (hk : RoleParity ((CompiledRole.split true) : CompiledRole L.period W)) :
    HostGenerated P words (PalGen.role (CompiledRole.split true) hk) := by
  have hH : host P words (PalGen.role (CompiledRole.split true) hk) ∈ (lineExtAlph P words).homSpan
      ((letterRealization P).realize (roleWord (CompiledRole.input (CompiledRole.split true))))
      ((letterRealization P).realize (roleWord (CompiledRole.output words (CompiledRole.split true)))) :=
    retype_memF (X := Pr) (Y := (.tensor Pr Ast))
      (X' := (letterRealization P).realize (roleWord (CompiledRole.input (CompiledRole.split true))))
      (Y' := (letterRealization P).realize (roleWord (CompiledRole.output words (CompiledRole.split true)))) rfl rfl (oddExtra_mem_ext P words OddExtra.split)
  line_free P words (roleWord (CompiledRole.output words (CompiledRole.split true))) (roleWord (CompiledRole.input (CompiledRole.split true))) hH

/-- The host map of the cup role of orientation `false` is generated. -/
theorem hostGenerated_cup_false (hk : RoleParity ((CompiledRole.cup false) : CompiledRole L.period W)) :
    HostGenerated P words (PalGen.role (CompiledRole.cup false) hk) := by
  have hH : host P words (PalGen.role (CompiledRole.cup false) hk) ∈ (lineExtAlph P words).homSpan
      ((letterRealization P).realize (roleWord (CompiledRole.input (CompiledRole.cup false))))
      ((letterRealization P).realize (roleWord (CompiledRole.output words (CompiledRole.cup false)))) :=
    retype_memF (X := Ast) (Y := (.tensor Pr Pr))
      (X' := (letterRealization P).realize (roleWord (CompiledRole.input (CompiledRole.cup false))))
      (Y' := (letterRealization P).realize (roleWord (CompiledRole.output words (CompiledRole.cup false)))) rfl rfl cupDualM_memF
  line_free P words (roleWord (CompiledRole.output words (CompiledRole.cup false))) (roleWord (CompiledRole.input (CompiledRole.cup false))) hH

/-- The host map of the cup role of orientation `true` is generated. -/
theorem hostGenerated_cup_true (hk : RoleParity ((CompiledRole.cup true) : CompiledRole L.period W)) :
    HostGenerated P words (PalGen.role (CompiledRole.cup true) hk) := by
  have hH : host P words (PalGen.role (CompiledRole.cup true) hk) ∈ (lineExtAlph P words).homSpan
      ((letterRealization P).realize (roleWord (CompiledRole.input (CompiledRole.cup true))))
      ((letterRealization P).realize (roleWord (CompiledRole.output words (CompiledRole.cup true)))) :=
    retype_memF (X := Ast) (Y := (.tensor Pr Pr))
      (X' := (letterRealization P).realize (roleWord (CompiledRole.input (CompiledRole.cup true))))
      (Y' := (letterRealization P).realize (roleWord (CompiledRole.output words (CompiledRole.cup true)))) rfl rfl (structural_mem_ext P words (cupTilde_mem P.tri))
  line_free P words (roleWord (CompiledRole.output words (CompiledRole.cup true))) (roleWord (CompiledRole.input (CompiledRole.cup true))) hH

/-- The host map of the edge role of orientation `false` is generated. -/
theorem hostGenerated_edge_false (hk : RoleParity ((CompiledRole.edge false) : CompiledRole L.period W)) :
    HostGenerated P words (PalGen.role (CompiledRole.edge false) hk) := by
  have hH : host P words (PalGen.role (CompiledRole.edge false) hk) ∈ (lineExtAlph P words).homSpan
      ((letterRealization P).realize (roleWord (CompiledRole.input (CompiledRole.edge false))))
      ((letterRealization P).realize (roleWord (CompiledRole.output words (CompiledRole.edge false)))) :=
    retype_memF (X := Pr) (Y := Pr)
      (X' := (letterRealization P).realize (roleWord (CompiledRole.input (CompiledRole.edge false))))
      (Y' := (letterRealization P).realize (roleWord (CompiledRole.output words (CompiledRole.edge false)))) rfl rfl (structural_mem_ext P words (edgeDualTilde_mem P.tri))
  line_free P words (roleWord (CompiledRole.output words (CompiledRole.edge false))) (roleWord (CompiledRole.input (CompiledRole.edge false))) hH

/-- The host map of the edge role of orientation `true` is generated. -/
theorem hostGenerated_edge_true (hk : RoleParity ((CompiledRole.edge true) : CompiledRole L.period W)) :
    HostGenerated P words (PalGen.role (CompiledRole.edge true) hk) := by
  have hH : host P words (PalGen.role (CompiledRole.edge true) hk) ∈ (lineExtAlph P words).homSpan
      ((letterRealization P).realize (roleWord (CompiledRole.input (CompiledRole.edge true))))
      ((letterRealization P).realize (roleWord (CompiledRole.output words (CompiledRole.edge true)))) :=
    retype_memF (X := Pr) (Y := Pr)
      (X' := (letterRealization P).realize (roleWord (CompiledRole.input (CompiledRole.edge true))))
      (Y' := (letterRealization P).realize (roleWord (CompiledRole.output words (CompiledRole.edge true)))) rfl rfl (structural_mem_ext P words (edgeTilde_mem P.tri))
  line_free P words (roleWord (CompiledRole.output words (CompiledRole.edge true))) (roleWord (CompiledRole.input (CompiledRole.edge true))) hH

/-- The host map of the cap role of orientation `false` is generated. -/
theorem hostGenerated_cap_false (hk : RoleParity ((CompiledRole.cap false) : CompiledRole L.period W)) :
    HostGenerated P words (PalGen.role (CompiledRole.cap false) hk) := by
  have hH : host P words (PalGen.role (CompiledRole.cap false) hk) ∈ (lineExtAlph P words).homSpan
      ((letterRealization P).realize (roleWord (CompiledRole.input (CompiledRole.cap false))))
      ((letterRealization P).realize (roleWord (CompiledRole.output words (CompiledRole.cap false)))) :=
    retype_memF (X := (.tensor Pr Pr)) (Y := .empty)
      (X' := (letterRealization P).realize (roleWord (CompiledRole.input (CompiledRole.cap false))))
      (Y' := (letterRealization P).realize (roleWord (CompiledRole.output words (CompiledRole.cap false)))) rfl rfl (structural_mem_ext P words (capDualTilde_mem P.tri))
  line_free P words (roleWord (CompiledRole.output words (CompiledRole.cap false))) (roleWord (CompiledRole.input (CompiledRole.cap false))) hH

/-- The host map of the cap role of orientation `true` is generated. -/
theorem hostGenerated_cap_true (hk : RoleParity ((CompiledRole.cap true) : CompiledRole L.period W)) :
    HostGenerated P words (PalGen.role (CompiledRole.cap true) hk) := by
  have hH : host P words (PalGen.role (CompiledRole.cap true) hk) ∈ (lineExtAlph P words).homSpan
      ((letterRealization P).realize (roleWord (CompiledRole.input (CompiledRole.cap true))))
      ((letterRealization P).realize (roleWord (CompiledRole.output words (CompiledRole.cap true)))) :=
    retype_memF (X := (.tensor Pr Pr)) (Y := .empty)
      (X' := (letterRealization P).realize (roleWord (CompiledRole.input (CompiledRole.cap true))))
      (Y' := (letterRealization P).realize (roleWord (CompiledRole.output words (CompiledRole.cap true)))) rfl rfl (structural_mem_ext P words (capTilde_mem P.tri))
  line_free P words (roleWord (CompiledRole.output words (CompiledRole.cap true))) (roleWord (CompiledRole.input (CompiledRole.cap true))) hH

/-! ## All generators -/

/-- **Every generator of the palette is generated with the extras** (for Lemma 43.2), given the
three line roles: the odd weight, the odd leaf and the cup of a line with its dual. -/
theorem hostGenerated_all
    (hOF : ∀ r o (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W)),
      HostGenerated P words (PalGen.role (.oddField r o) hk))
    (hOL : ∀ r o (hk : RoleParity (CompiledRole.oddLeaf r o : CompiledRole L.period W)),
      HostGenerated P words (PalGen.role (.oddLeaf r o) hk))
    (hLC : ∀ ℓ, HostGenerated P words (PalGen.lineCup ℓ)) :
    ∀ {X Y : Word (PLetter L.period)} (g : PalGen L.period words X Y), HostGenerated P words g
  | _, _, .role k hk => by
    cases k with
    | root => exact hostGenerated_root P words hk
    | copy => exact hostGenerated_copy P words hk
    | counit => exact hostGenerated_counit P words hk
    | split o => cases o
                 · exact hostGenerated_split_false P words hk
                 · exact hostGenerated_split_true P words hk
    | cup o => cases o
               · exact hostGenerated_cup_false P words hk
               · exact hostGenerated_cup_true P words hk
    | edge o => cases o
                · exact hostGenerated_edge_false P words hk
                · exact hostGenerated_edge_true P words hk
    | cap o => cases o
               · exact hostGenerated_cap_false P words hk
               · exact hostGenerated_cap_true P words hk
    | evenField r => exact hostGenerated_evenField P words r hk
    | oddField r o => exact hOF r o hk
    | oddLeaf r o => exact hOL r o hk
    | exch ℓ o => exact hostGenerated_exch P words ℓ o hk
    | swap ℓ ℓ' => exact hostGenerated_swap P words ℓ ℓ' hk
    | block w => exact hostGenerated_block P words w hk
  | _, _, .lineCup ℓ => hLC ℓ
  | _, _, .readA => hostGenerated_readA P words
  | _, _, .readX o => hostGenerated_readX P words o
  | _, _, .kUnit => hostGenerated_kUnit P words
  | _, _, .kMul => hostGenerated_kMul P words
  | _, _, .kAdd => hostGenerated_kAdd P words
  | _, _, .crossKY .even => hostGenerated_crossKY_even P words
  | _, _, .crossKY (.odd o) => hostGenerated_crossKY_odd P words o
  | _, _, .crossKY (.line r d) => hostGenerated_crossKY_line P words r d
  | _, _, .crossKK => hostGenerated_crossKK P words

end SymPlGH.Evaluation.Ordinary.Palette
