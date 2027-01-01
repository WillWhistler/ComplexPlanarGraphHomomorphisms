module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsCup

/-!
# The exchange of the strand past a field line

The state exchange `S_w` is an actual planar map with `S_w(x ⊗ w) = w ⊗ x`, and the inverse direction of the
restricted state exchange, `s : L ⊗ V → V ⊗ L`, is `s(l ⊗ x) = x ⊗ l` natively (Lemmas 17.8 and 17.9).

The exchange `s` of the strand past a field line is a diagram of the palette (`lineSwapDiag`): the strand is cupped
into an odd letter and its dual, the line is exchanged past both by the line exchanges of the odd letters, and the cup
is closed again. In host coordinates it is the flip of the strand and the line on the range of the line
(`stateExp_lineSwapDiag`, from the host of the odd exchange `stateExp_exchDiagS`). Hence `s` is unitary
(`lineSwap_unitary`) and natural for every map of the strand, every map from two strands to one and every state of the
strand (`lineSwap_natural`, `lineSwap_natural₂`, `lineSwap_natural₀`, the identities), and the even and the odd
weight of a line satisfy `μ (l ⊗ I) = μ (I ⊗ l) s` (`evenField_lineSwap`, `oddField_lineSwap`, the identity).

The host identities are checked on product vectors (`vkron`): each factor acts on a tensor product of vectors as the
tensor product of its actions. The ranges of the words absorb every generator (`stateRange_mul_gen`,
`gen_mul_stateRange`).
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

/-- **The exchange of a line past an odd letter** as a generator between its right-nested words. -/
def exchGenS (ℓ : LineLetter L.period) (o : Bool) :
    (statePalette P words).Gen
      (.tensor (.letter (some (CompiledLetter.line ℓ.1 ℓ.2))) (.tensor (.letter (some (CompiledLetter.odd o))) .empty))
      (.tensor (.letter (some (CompiledLetter.odd o)))
        (.tensor (.letter (some (CompiledLetter.line ℓ.1 ℓ.2))) .empty)) :=
  statePaletteGen P words (PalGen.role (.exch ℓ o) trivial)

/-- The chart of a field line: the column of its state. -/
abbrev lineCol (ℓ : LineLetter L.period) :
    Matrix (Index (fun _ : Unit => L.order) (palLineWord P ℓ)) (Fin 1) ℂ :=
  fun x _ => (linePass P ℓ).state x

/-- The state range projection of a line letter is the projection onto its line column. -/
theorem stateRange_line (r : Fin L.period) (d : Bool) :
    stateRange P words (.letter (some (CompiledLetter.line r d))) = lineCol P (r, d) * (lineCol P (r, d))ᴴ :=
  rfl

/-- The chart of a letter on its line object is the chart of the letter with lines on states. -/
theorem stateIota_eq_iotaL_line (r : Fin L.period) (d : Bool) :
    stateIota P words (some (CompiledLetter.line r d)) = iotaL P (some (CompiledLetter.line r d)) := by
  ext x u
  simp only [stateIota, iotaL, spreadL, iota]
  change _ = ∑ v : Unit, palLineState P (r, d) x v * 1
  simp [palLineState]

/-- The chart of a line letter of the state palette is its spread. -/
theorem stateIota_eq_spread (r : Fin L.period) (d : Bool) :
    stateIota P words (some (CompiledLetter.line r d)) =
      spreadL P (some (CompiledLetter.line r d)) * iota P (some (CompiledLetter.line r d)) :=
  stateIota_eq_iotaL_line P words r d

/-- The range projection `C * Cᴴ` of an isometry `C` fixes `C`: `C * Cᴴ * C = C`. -/
theorem proj_mul_self {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (C : Matrix α β ℂ) (h : Cᴴ * C = 1) :
    C * Cᴴ * C = C := by
  rw [Matrix.mul_assoc, h, Matrix.mul_one]

/-- **The range of the chart of a letter contains the chart with lines on their line objects.** -/
theorem stateRange_mul_letterL : ∀ a : PLetter L.period,
    stateRange P words (.letter a) * @id (Matrix (Index (lineExtAlph P words).dim (rL P words (.letter a)))
      (Fin (pdim P a)) ℂ) (spreadL P a * iota P a) =
      @id (Matrix (Index (lineExtAlph P words).dim (rL P words (.letter a))) (Fin (pdim P a)) ℂ)
        (spreadL P a * iota P a)
  | some .even => by rw [stateRange_even, Matrix.one_mul]
  | some (.odd o) => by rw [stateRange_odd, Matrix.one_mul]
  | some (.line r d) => by
    rw [← stateIota_eq_spread]
    exact proj_mul_self _ (stateIota_iso P words _)
  | none => by
    rw [show spreadL P none * iota P none = stateIota P words none from Matrix.one_mul _]
    exact proj_mul_self _ (stateIota_iso P words none)

/-- **The range of the chart of a word contains the chart with lines on their line objects.** -/
theorem stateRange_mul_lineL : ∀ X : Word (PLetter L.period),
    stateRange P words X * @id (Matrix (Index (lineExtAlph P words).dim (rL P words X)) (Index (palette P words).dim X)
      ℂ) (spreadW P words X * chartE P words X) =
      @id (Matrix (Index (lineExtAlph P words).dim (rL P words X)) (Index (palette P words).dim X) ℂ)
        (spreadW P words X * chartE P words X)
  | .empty => by rw [stateRange_empty, Matrix.one_mul]
  | .letter a => stateRange_mul_letterL P words a
  | .tensor X Y => by
    rw [stateRange_tensor]
    change (stateRange P words X ⊗ₖ stateRange P words Y) *
      @id (Matrix (Index (lineExtAlph P words).dim (rL P words X) × Index (lineExtAlph P words).dim (rL P words Y))
        (Index (palette P words).dim X × Index (palette P words).dim Y) ℂ)
          ((spreadW P words X ⊗ₖ spreadW P words Y) * (chartE P words X ⊗ₖ chartE P words Y)) =
      @id (Matrix (Index (lineExtAlph P words).dim (rL P words X) × Index (lineExtAlph P words).dim (rL P words Y))
        (Index (palette P words).dim X × Index (palette P words).dim Y) ℂ)
          ((spreadW P words X ⊗ₖ spreadW P words Y) * (chartE P words X ⊗ₖ chartE P words Y))
    rw [← Matrix.mul_kronecker_mul]
    change (stateRange P words X ⊗ₖ stateRange P words Y) *
      (@id (Matrix (Index (lineExtAlph P words).dim (rL P words X)) (Index (palette P words).dim X) ℂ)
          (spreadW P words X * chartE P words X) ⊗ₖ
        @id (Matrix (Index (lineExtAlph P words).dim (rL P words Y)) (Index (palette P words).dim Y) ℂ)
          (spreadW P words Y * chartE P words Y)) =
      @id (Matrix (Index (lineExtAlph P words).dim (rL P words X)) (Index (palette P words).dim X) ℂ)
          (spreadW P words X * chartE P words X) ⊗ₖ
        @id (Matrix (Index (lineExtAlph P words).dim (rL P words Y)) (Index (palette P words).dim Y) ℂ)
          (spreadW P words Y * chartE P words Y)
    rw [← Matrix.mul_kronecker_mul, stateRange_mul_lineL X, stateRange_mul_lineL Y]

/-- The state range projections are self-adjoint. -/
theorem stateRange_conjTranspose (X : Word (PLetter L.period)) : (stateRange P words X)ᴴ = stateRange P words X := by
  unfold stateRange
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- **The range of the output word absorbs a generator of the palette.** -/
theorem stateRange_mul_gen {X Y : Word (PLetter L.period)} (g : PalGen L.period words X Y) :
    stateRange P words Y * (statePaletteGen P words g).1 = (statePaletteGen P words g).1 := by
  change stateRange P words Y * @id (Word.Mat (lineExtAlph P words).dim (rL P words X) (rL P words Y))
    (expandGen P words g) = @id (Word.Mat (lineExtAlph P words).dim (rL P words X) (rL P words Y))
      (expandGen P words g)
  rw [expandGen_eq, show spreadW P words Y * (chartE P words Y * (palette P words).read g * (chartE P words X)ᴴ) *
      (spreadW P words X)ᴴ = spreadW P words Y * chartE P words Y * (palette P words).read g *
        (spreadW P words X * chartE P words X)ᴴ by simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul]]
  change stateRange P words Y * (@id (Matrix (Index (lineExtAlph P words).dim (rL P words Y))
      (Index (palette P words).dim Y) ℂ) (spreadW P words Y * chartE P words Y) * (palette P words).read g *
      @id (Matrix (Index (palette P words).dim X) (Index (lineExtAlph P words).dim (rL P words X)) ℂ)
        ((spreadW P words X * chartE P words X)ᴴ)) =
    @id (Matrix (Index (lineExtAlph P words).dim (rL P words Y)) (Index (palette P words).dim Y) ℂ)
        (spreadW P words Y * chartE P words Y) * (palette P words).read g *
      @id (Matrix (Index (palette P words).dim X) (Index (lineExtAlph P words).dim (rL P words X)) ℂ)
        ((spreadW P words X * chartE P words X)ᴴ)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, stateRange_mul_lineL]

/-- **The range of the input word absorbs a generator of the palette.** -/
theorem gen_mul_stateRange {X Y : Word (PLetter L.period)} (g : PalGen L.period words X Y) :
    (statePaletteGen P words g).1 * stateRange P words X = (statePaletteGen P words g).1 := by
  have h := congrArg Matrix.conjTranspose (stateRange_mul_lineL P words X)
  rw [Matrix.conjTranspose_mul, stateRange_conjTranspose] at h
  change @id (Word.Mat (lineExtAlph P words).dim (rL P words X) (rL P words Y)) (expandGen P words g) *
    stateRange P words X = @id (Word.Mat (lineExtAlph P words).dim (rL P words X) (rL P words Y))
      (expandGen P words g)
  rw [expandGen_eq, show spreadW P words Y * (chartE P words Y * (palette P words).read g * (chartE P words X)ᴴ) *
      (spreadW P words X)ᴴ = spreadW P words Y * chartE P words Y * (palette P words).read g *
        (spreadW P words X * chartE P words X)ᴴ by simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul]]
  change @id (Matrix (Index (lineExtAlph P words).dim (rL P words Y)) (Index (palette P words).dim Y) ℂ)
        (spreadW P words Y * chartE P words Y) * (palette P words).read g *
      (@id (Matrix (Index (lineExtAlph P words).dim (rL P words X)) (Index (palette P words).dim X) ℂ)
        (spreadW P words X * chartE P words X))ᴴ * stateRange P words X =
    @id (Matrix (Index (lineExtAlph P words).dim (rL P words Y)) (Index (palette P words).dim Y) ℂ)
        (spreadW P words Y * chartE P words Y) * (palette P words).read g *
      (@id (Matrix (Index (lineExtAlph P words).dim (rL P words X)) (Index (palette P words).dim X) ℂ)
        (spreadW P words X * chartE P words X))ᴴ
  rw [Matrix.mul_assoc _ _ (stateRange P words X), h]

/-- The exchange of a line past a word, in host coordinates: the range projection of the word beside that of the
line, exchanged. -/
def exchHost {α γ : Type} [Fintype α] [Fintype γ] (Pw : Matrix α α ℂ) (t : Matrix γ (Fin 1) ℂ) :
    Matrix (α × γ) (γ × α) ℂ :=
  Matrix.of fun p q => Pw p.1 q.2 * (t * tᴴ) p.2 q.1

/-- A Kronecker product splits as a product with identities. -/
theorem kron_mul_split {a a' b c e : Type} [Fintype a] [Fintype a'] [Fintype b] [Fintype c] [DecidableEq a]
    (A : Matrix a a' ℂ) (U : Matrix b c ℂ) (B : Matrix c e ℂ) :
    A ⊗ₖ (U * B) = ((1 : Matrix a a ℂ) ⊗ₖ U) * (A ⊗ₖ B) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The range of a right-nested word of two letters. -/
theorem stateRange_two (X Y : Word (PLetter L.period)) :
    stateRange P words (.tensor X (.tensor Y .empty)) =
      stateRange P words X ⊗ₖ (stateRange P words Y ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  rw [stateRange_tensor, stateRange_tensor, stateRange_empty]
  rfl

/-- The unitor of the second of two letters, beside the first, in host coordinates. -/
abbrev unitorTwo (X Y : Word (PLetter L.period)) :
    Word.Mat (lineExtAlph P words).dim (rL P words (.tensor X (.tensor Y .empty))) (rL P words (.tensor X Y)) :=
  (1 : Matrix (Index (lineExtAlph P words).dim (rL P words X)) (Index (lineExtAlph P words).dim (rL P words X)) ℂ)
    ⊗ₖ ofEquiv (Equiv.prodUnique (Index (lineExtAlph P words).dim (rL P words Y)) Unit)

/-- The unitor of a right-nested word of one letter, in host coordinates. -/
abbrev unitorOne (X : Word (PLetter L.period)) :
    Word.Mat (lineExtAlph P words).dim (rL P words (.tensor X .empty)) (rL P words X) :=
  ofEquiv (Equiv.prodUnique (Index (lineExtAlph P words).dim (rL P words X)) Unit)

/-- The state expansion of the right unitor diagram. -/
theorem stateExp_unitR' (X : Word (PLetter L.period)) :
    stateExp P words ((statePalette P words).read' (.unitR X)) =
      unitorOne P words X * stateRange P words (.tensor X .empty) := by
  rw [stateExp_read'_unitR, stateRange_tensor, stateRange_empty]
  rfl

/-- **A letter beside the unitor of a second, expanded**: the unitor after the range of the right-nested word. -/
theorem stateExp_id_unitR (X Y : Word (PLetter L.period)) :
    stateExp P words ((statePalette P words).read' (.tensor (.id X) (.unitR Y))) =
      unitorTwo P words X Y * stateRange P words (.tensor X (.tensor Y .empty)) := by
  rw [stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_unitR, stateRange_two]
  exact kron_mul_split _ _ _

/-- **The exchange of a line past an odd letter** as a diagram between the letters. -/
def exchDiagS (ℓ : LineLetter L.period) (o : Bool) :
    Diagram (statePalette P words).Gen
      (.tensor (.letter (some (CompiledLetter.line ℓ.1 ℓ.2))) (.letter (some (CompiledLetter.odd o))))
      (.tensor (.letter (some (CompiledLetter.odd o))) (.letter (some (CompiledLetter.line ℓ.1 ℓ.2)))) :=
  .comp (.adjoint (.tensor (.id _) (.unitR _))) (.comp (.gen (exchGenS P words ℓ o)) (.tensor (.id _) (.unitR _)))

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.lineLetterPass in
/-- The state expansion of the exchange diagram is the exchange host map. -/
theorem stateExp_exchDiagS (ℓ : LineLetter L.period) (o : Bool) :
    stateExp P words ((statePalette P words).read' (exchDiagS P words ℓ o)) =
      exchHost (oddChartOf P o * (oddChartOf P o)ᴴ) (lineCol P ℓ) := by
  obtain ⟨r, d⟩ := ℓ
  have hY : stateRange P words (.tensor (.letter (some (CompiledLetter.odd o)))
      (.tensor (.letter (some (CompiledLetter.line r d))) .empty)) * (exchGenS P words (r, d) o).1 =
      (exchGenS P words (r, d) o).1 := stateRange_mul_gen P words (PalGen.role (.exch (r, d) o) trivial)
  have hX : (exchGenS P words (r, d) o).1 * stateRange P words (.tensor (.letter (some (CompiledLetter.line r d)))
      (.tensor (.letter (some (CompiledLetter.odd o))) .empty)) = (exchGenS P words (r, d) o).1 :=
    gen_mul_stateRange P words (PalGen.role (.exch (r, d) o) trivial)
  have hY' : ∀ {κ : Type} [Fintype κ] (Z : Matrix (Index (lineExtAlph P words).dim (rL P words
      (.tensor (.letter (some (CompiledLetter.line r d))) (.tensor (.letter (some (CompiledLetter.odd o))) .empty))))
      κ ℂ), stateRange P words (.tensor (.letter (some (CompiledLetter.odd o)))
      (.tensor (.letter (some (CompiledLetter.line r d))) .empty)) * ((exchGenS P words (r, d) o).1 * Z) =
      (exchGenS P words (r, d) o).1 * Z := fun Z => by rw [← Matrix.mul_assoc, hY]
  have hX' : ∀ {κ : Type} [Fintype κ] (Z : Matrix (Index (lineExtAlph P words).dim (rL P words
      (.tensor (.letter (some (CompiledLetter.line r d))) (.tensor (.letter (some (CompiledLetter.odd o))) .empty))))
      κ ℂ), (exchGenS P words (r, d) o).1 * (stateRange P words (.tensor (.letter (some (CompiledLetter.line r d)))
      (.tensor (.letter (some (CompiledLetter.odd o))) .empty)) * Z) = (exchGenS P words (r, d) o).1 * Z :=
    fun Z => by rw [← Matrix.mul_assoc, hX]
  simp only [exchDiagS, stateExp_read'_comp, stateExp_read'_adjoint, stateExp_id_unitR, stateExp_read'_gen,
    Matrix.conjTranspose_mul, stateRange_conjTranspose]
  rw [hY, hX, Matrix.mul_assoc, Matrix.mul_assoc, hY', hX']
  rw [show (exchGenS P words (r, d) o).1 = expandGen P words (PalGen.role (.exch (r, d) o) trivial) from rfl,
    expandGen_eq, read_exch P words (r, d) o trivial]
  rw [show spreadW P words (roleWord (CompiledRole.output words (CompiledRole.exch (r, d) o))) =
      (1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ
        (palLineState P (r, d) ⊗ₖ (1 : Matrix Unit Unit ℂ)) from rfl,
    show spreadW P words (roleWord (CompiledRole.exch (r, d) o).input) =
      palLineState P (r, d) ⊗ₖ ((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ
        (1 : Matrix Unit Unit ℂ)) from rfl,
    show chartE P words (roleWord (CompiledRole.output words (CompiledRole.exch (r, d) o))) =
      oddChartOf P o ⊗ₖ ((Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ) ⊗ₖ
        (1 : Matrix Unit Unit ℂ)) by cases o <;> rfl,
    show chartE P words (roleWord (CompiledRole.exch (r, d) o).input) =
      (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ) ⊗ₖ (oddChartOf P o ⊗ₖ
        (1 : Matrix Unit Unit ℂ)) by cases o <;> rfl]
  change ((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ
      ofEquiv (Equiv.prodUnique (Index (fun _ : Unit => L.order) (palLineWord P (r, d))) Unit)) *
    ((((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ
        (palLineState P (r, d) ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
      ((oddChartOf P o ⊗ₖ ((Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
          (1 : Matrix (Fin L.order) (Fin L.order) ℂ).submatrix (fun p : Fin L.order × (Fin 1 × Unit) => p.1)
            (fun p : Fin 1 × (Fin L.order × Unit) => p.2.1) *
        ((Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ) ⊗ₖ (oddChartOf P o ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ) *
      (palLineState P (r, d) ⊗ₖ ((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ
        (1 : Matrix Unit Unit ℂ)))ᴴ) *
      ((1 : Matrix (Index (fun _ : Unit => L.order) (palLineWord P (r, d)))
          (Index (fun _ : Unit => L.order) (palLineWord P (r, d))) ℂ) ⊗ₖ
        ofEquiv (Equiv.prodUnique (Fin L.order × Fin L.order) Unit))ᴴ) =
    exchHost (oddChartOf P o * (oddChartOf P o)ᴴ) (lineCol P (r, d))
  ext ⟨x, y'⟩ ⟨y, x'⟩
  simp [exchHost, lineCol, palLineState, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.conjTranspose_apply, mul_ite, ite_mul,
    apply_ite (starRingEnd ℂ)]
  rw [Finset.sum_eq_single y' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [← Fintype.sum_prod_type']
  rw [Finset.sum_eq_single x' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp
  ring

section VecKron

variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- The tensor product of two vectors. -/
def vkron (u : α → ℂ) (w : β → ℂ) : α × β → ℂ := fun p => u p.1 * w p.2

/-- A Kronecker product applied to a tensor of vectors is the tensor of the images. -/
theorem kron_mulVec_vkron {α' β' : Type} (A : Matrix α' α ℂ) (B : Matrix β' β ℂ) (u : α → ℂ) (w : β → ℂ) :
    (A ⊗ₖ B) *ᵥ vkron u w = vkron (A *ᵥ u) (B *ᵥ w) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, vkron, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The matrix of an equivalence reindexes vectors. -/
theorem ofEquiv_mulVec' {X Y : Type} [Fintype X] [DecidableEq Y] (e : X ≃ Y) (f : X → ℂ) :
    ofEquiv e *ᵥ f = fun y => f (e.symm y) := by
  ext y
  simp only [Matrix.mulVec, dotProduct, ofEquiv_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (e.symm y) (fun b _ hb => ite_eq_right (fun h => hb (by rw [h, Equiv.symm_apply_apply])))
    (by simp)]
  simp

/-- The adjoint of the matrix of `e` reindexes vectors along `e`. -/
theorem ofEquiv_adj_mulVec' {X Y : Type} [Fintype Y] [DecidableEq Y] (e : X ≃ Y) (f : Y → ℂ) :
    (ofEquiv e)ᴴ *ᵥ f = fun x => f (e x) := by
  ext x
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, ofEquiv_apply, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (e x) (fun b _ hb => ite_eq_right hb) (by simp)]
  simp

/-- The associator reassociates tensors of vectors. -/
theorem ofEquiv_mulVec_vkron [DecidableEq α] [DecidableEq β] [DecidableEq γ] (u : α → ℂ) (v : β → ℂ) (w : γ → ℂ) :
    ofEquiv (Equiv.prodAssoc α β γ) *ᵥ vkron (vkron u v) w = vkron u (vkron v w) := by
  rw [ofEquiv_mulVec']
  ext ⟨i, j, k⟩
  simp [vkron, mul_assoc]

/-- The inverse associator reassociates tensors of vectors. -/
theorem ofEquiv_adj_mulVec_vkron [DecidableEq α] [DecidableEq β] [DecidableEq γ] (u : α → ℂ) (v : β → ℂ)
    (w : γ → ℂ) : (ofEquiv (Equiv.prodAssoc α β γ))ᴴ *ᵥ vkron u (vkron v w) = vkron (vkron u v) w := by
  rw [ofEquiv_adj_mulVec']
  ext ⟨⟨i, j⟩, k⟩
  simp [vkron, mul_assoc]

/-- The exchange host map applied to a tensor of vectors. -/
theorem exchHost_mulVec (Pw : Matrix α α ℂ) (t : Matrix γ (Fin 1) ℂ) (w : γ → ℂ) (u : α → ℂ) :
    exchHost Pw t *ᵥ vkron w u = vkron (Pw *ᵥ u) ((t * tᴴ) *ᵥ w) := by
  ext ⟨x, y⟩
  simp only [Matrix.mulVec, dotProduct, exchHost, Matrix.of_apply, vkron, Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The basis vector at `(a, b)` is the tensor of the basis vectors. -/
theorem single_vkron [DecidableEq α] [DecidableEq β] (a : α) (b : β) :
    (Pi.single (a, b) (1 : ℂ) : α × β → ℂ) = vkron (Pi.single a 1) (Pi.single b 1) := by
  ext ⟨i, j⟩
  simp only [vkron, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : i = a <;> by_cases h2 : j = b <;> simp [h1, h2]

/-- The class copy followed by `J₁ ⊗ₖ J₂` sends the basis vector of `c` to the tensor of the
    columns. -/
theorem copy_mulVec_single {n : ℕ} (J₁ J₂ : Matrix α (Fin n) ℂ) (c : Fin n) :
    ((J₁ ⊗ₖ J₂) * classCopy (n := n)) *ᵥ Pi.single c 1 = vkron (J₁ *ᵥ Pi.single c 1) (J₂ *ᵥ Pi.single c 1) := by
  rw [← Matrix.mulVec_mulVec, ← kron_mulVec_vkron]
  congr 1
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, classCopy, vkron, Pi.single_apply]
  by_cases h1 : i = c <;> by_cases h2 : j = c <;> simp [h1, h2]

/-- The adjoint class copy after two isometries sends a tensor of columns to a column. -/
theorem copy_adj_mulVec {n : ℕ} (J₁ J₂ : Matrix α (Fin n) ℂ) (h₁ : J₁ᴴ * J₁ = 1) (h₂ : J₂ᴴ * J₂ = 1) (c : Fin n) :
    ((J₁ ⊗ₖ J₂) * classCopy (n := n))ᴴ *ᵥ vkron (J₁ *ᵥ Pi.single c 1) (J₂ *ᵥ Pi.single c 1) = Pi.single c 1 := by
  rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, Matrix.conjTranspose_kronecker, kron_mulVec_vkron,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h₁, h₂, Matrix.one_mulVec]
  ext b
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, classCopy, vkron, Pi.single_apply,
    Fintype.sum_prod_type]
  by_cases h : b = c
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- An isometry followed by its adjoint is the identity on vectors. -/
theorem iso_mulVec {α' : Type} [Fintype α'] [DecidableEq α'] (J : Matrix α α' ℂ) (h : Jᴴ * J = 1) (v : α' → ℂ) :
    Jᴴ *ᵥ (J *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

/-- The right unitor sends the tensor of `w` with a vector `v` on `Unit` to `v () • w`. -/
theorem prodUnique_mulVec_vkron [DecidableEq α] (w : α → ℂ) (v : Unit → ℂ) :
    ofEquiv (Equiv.prodUnique α Unit) *ᵥ vkron w v = v () • w := by
  rw [ofEquiv_mulVec']
  ext y
  simp [vkron, mul_comm]

/-- The adjoint left unitor tensors a vector with the unit. -/
theorem uniqueProd_adj_mulVec [DecidableEq α] (w : α → ℂ) :
    (ofEquiv (Equiv.uniqueProd α Unit))ᴴ *ᵥ w = vkron (fun _ : Unit => (1 : ℂ)) w := by
  rw [ofEquiv_adj_mulVec']
  ext ⟨u, y⟩
  simp [vkron]

end VecKron

/-- **The exchange of the strand past a field line, in host coordinates**: the cup into the pair, the exchanges of the
line past both odd charts and the closing cup give the flip of the strand and the line. -/
theorem swap_host {n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] (J₁ J₂ : Matrix (Fin n × Fin n) (Fin n) ℂ)
    (h₁ : J₁ᴴ * J₁ = 1) (h₂ : J₂ᴴ * J₂ = 1) (t : Matrix γ (Fin 1) ℂ) (ht : tᴴ * t = 1) :
    Matrix.kroneckerMap (· * ·) ((Matrix.kroneckerMap (· * ·) J₁ J₂) * classCopy (n := n))ᴴ (t * tᴴ) *
      (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) γ) *
        Matrix.kroneckerMap (· * ·) (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
          (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) (t * tᴴ))ᴴ *
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (exchHost (J₂ * J₂ᴴ) t) *
      (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) γ (Fin n × Fin n)) *
        Matrix.kroneckerMap (· * ·) (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
          (t * tᴴ)) (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
      Matrix.kroneckerMap (· * ·) (exchHost (J₁ * J₁ᴴ) t) (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) *
      (ofEquiv (Equiv.prodAssoc γ (Fin n × Fin n) (Fin n × Fin n)) *
        Matrix.kroneckerMap (· * ·) (Matrix.kroneckerMap (· * ·) (t * tᴴ) (1 : Matrix (Fin n × Fin n) (Fin n × Fin n)
          ℂ)) (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))ᴴ *
      Matrix.kroneckerMap (· * ·) (t * tᴴ) ((Matrix.kroneckerMap (· * ·) J₁ J₂) * classCopy (n := n)) =
    exchHost (1 : Matrix (Fin n) (Fin n) ℂ) t := by
  have hT : (t * tᴴ) * (t * tᴴ) = t * tᴴ := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc tᴴ, ht, Matrix.one_mul]
  have hTh : (t * tᴴ)ᴴ = t * tᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hP₁ : (J₁ * J₁ᴴ) * J₁ = J₁ := by rw [Matrix.mul_assoc, h₁, Matrix.mul_one]
  have hP₂ : (J₂ * J₂ᴴ) * J₂ = J₂ := by rw [Matrix.mul_assoc, h₂, Matrix.mul_one]
  refine Matrix.ext_of_mulVec_single fun q => ?_
  obtain ⟨y, a⟩ := q
  have hC := copy_mulVec_single J₁ J₂ a
  have hCa := copy_adj_mulVec J₁ J₂ h₁ h₂ a
  rw [single_vkron]
  generalize hTd : t * tᴴ = T at hT hTh ⊢
  generalize hCd : (J₁ ⊗ₖ J₂) * classCopy (n := n) = C at hC hCa ⊢
  generalize hP₁d : J₁ * J₁ᴴ = P₁ at hP₁ ⊢
  generalize hP₂d : J₂ * J₂ᴴ = P₂ at hP₂ ⊢
  generalize hj₁ : J₁ *ᵥ Pi.single a (1 : ℂ) = j₁ at hC hCa
  generalize hj₂ : J₂ *ᵥ Pi.single a (1 : ℂ) = j₂ at hC hCa
  have hTv : ∀ w : γ → ℂ, T *ᵥ (T *ᵥ w) = T *ᵥ w := fun w => by rw [Matrix.mulVec_mulVec, hT]
  have hPj₁ : P₁ *ᵥ j₁ = j₁ := by rw [← hj₁, Matrix.mulVec_mulVec, hP₁]
  have hPj₂ : P₂ *ᵥ j₂ = j₂ := by rw [← hj₂, Matrix.mulVec_mulVec, hP₂]
  have htv : ∀ v : γ → ℂ, t *ᵥ (tᴴ *ᵥ v) = T *ᵥ v := fun v => by rw [Matrix.mulVec_mulVec, hTd]
  simp only [← Matrix.mulVec_mulVec, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hTh,
    Matrix.conjTranspose_one, kron_mulVec_vkron, ofEquiv_mulVec_vkron, ofEquiv_adj_mulVec_vkron, exchHost_mulVec,
    hC, Matrix.one_mulVec, hTv, hPj₁, hPj₂, hCa, htv]

/-- **The exchange of the strand past a field line** (Lemmas 17.9 and 17.19: the inverse direction `s` of the restricted
state exchange): the strand is cupped into an odd letter and its dual, the line is exchanged past both, and the cup is
closed again. -/
def lineSwapDiag (ℓ : LineLetter L.period) (o : Bool) :
    Diagram (statePalette P words).Gen
      (.tensor (.letter (some (CompiledLetter.line ℓ.1 ℓ.2))) (.letter (some CompiledLetter.even)))
      (.tensor (.letter (some CompiledLetter.even)) (.letter (some (CompiledLetter.line ℓ.1 ℓ.2)))) :=
  .comp (.tensor (.id _) (cupDiagS P words o))
    (.comp (.adjoint (.assoc _ _ _))
      (.comp (.tensor (exchDiagS P words ℓ o) (.id _))
        (.comp (.assoc _ _ _)
          (.comp (.tensor (.id _) (exchDiagS P words ℓ (!o)))
            (.comp (.adjoint (.assoc _ _ _)) (.tensor (.adjoint (cupDiagS P words o)) (.id _)))))))

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.lineLetterPass in
/-- The state expansion of the line swap diagram is the exchange host map with the identity. -/
theorem stateExp_lineSwapDiag (ℓ : LineLetter L.period) (o : Bool) :
    stateExp P words ((statePalette P words).read' (lineSwapDiag P words ℓ o)) =
      exchHost (1 : Matrix (Fin L.order) (Fin L.order) ℂ) (lineCol P ℓ) := by
  obtain ⟨r, d⟩ := ℓ
  simp only [lineSwapDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_assoc, stateExp_cupDiagS, stateExp_exchDiagS, stateRange_odd, stateRange_line]
  have hlc : (lineCol P (r, d))ᴴ * lineCol P (r, d) = 1 := by
    have h := congrFun (congrFun (palLineState_isometry P (r, d)) ()) ()
    ext i j
    fin_cases i
    fin_cases j
    simpa [Matrix.mul_apply, palLineState] using h
  exact swap_host (oddChartOf P o) (oddChartOf P (!o)) (oddChartOf_iso P o) (oddChartOf_iso P (!o)) (lineCol P (r, d))
    hlc

/-- Each line column is an isometry. -/
theorem lineCol_iso (r : Fin L.period) (d : Bool) : (lineCol P (r, d))ᴴ * lineCol P (r, d) = 1 := by
  have h := congrFun (congrFun (palLineState_isometry P (r, d)) ()) ()
  ext i j
  fin_cases i
  fin_cases j
  simpa [Matrix.mul_apply, palLineState] using h

/-- **The flip of a field line is natural for a map of the strand**, in host coordinates. -/
theorem swap_nat_host {n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] (Φ : Matrix (Fin n) (Fin n) ℂ)
    (t : Matrix γ (Fin 1) ℂ) (ht : tᴴ * t = 1) :
    exchHost (1 : Matrix (Fin n) (Fin n) ℂ) t * Matrix.kroneckerMap (· * ·) (t * tᴴ) Φ =
      Matrix.kroneckerMap (· * ·) Φ (t * tᴴ) * exchHost (1 : Matrix (Fin n) (Fin n) ℂ) t := by
  have hT : (t * tᴴ) * (t * tᴴ) = t * tᴴ := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc tᴴ, ht, Matrix.one_mul]
  refine Matrix.ext_of_mulVec_single fun q => ?_
  obtain ⟨y, a⟩ := q
  rw [single_vkron]
  simp only [← Matrix.mulVec_mulVec, kron_mulVec_vkron, exchHost_mulVec, Matrix.one_mulVec]

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.lineLetterPass in

/-- **The flip of a field line is natural for a map from two strands to one**, in host coordinates. -/
theorem swap_nat₂_host {n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] (Φ : Matrix (Fin n) (Fin n × Fin n) ℂ)
    (t : Matrix γ (Fin 1) ℂ) (ht : tᴴ * t = 1) :
    exchHost (1 : Matrix (Fin n) (Fin n) ℂ) t * Matrix.kroneckerMap (· * ·) (t * tᴴ) Φ =
      Matrix.kroneckerMap (· * ·) Φ (t * tᴴ) *
        (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) γ) * Matrix.kroneckerMap (· * ·)
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ)) (t * tᴴ))ᴴ *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) (exchHost (1 : Matrix (Fin n) (Fin n) ℂ) t) *
        (ofEquiv (Equiv.prodAssoc (Fin n) γ (Fin n)) * Matrix.kroneckerMap (· * ·)
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) (t * tᴴ)) (1 : Matrix (Fin n) (Fin n) ℂ)) *
        Matrix.kroneckerMap (· * ·) (exchHost (1 : Matrix (Fin n) (Fin n) ℂ) t) (1 : Matrix (Fin n) (Fin n) ℂ) *
        (ofEquiv (Equiv.prodAssoc γ (Fin n) (Fin n)) * Matrix.kroneckerMap (· * ·)
          (Matrix.kroneckerMap (· * ·) (t * tᴴ) (1 : Matrix (Fin n) (Fin n) ℂ)) (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ := by
  have hT : (t * tᴴ) * (t * tᴴ) = t * tᴴ := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc tᴴ, ht, Matrix.one_mul]
  have hTh : (t * tᴴ)ᴴ = t * tᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine Matrix.ext_of_mulVec_single fun q => ?_
  obtain ⟨y, x, z⟩ := q
  rw [single_vkron, single_vkron]
  have ttt : ∀ v : Fin 1 → ℂ, tᴴ *ᵥ (t *ᵥ v) = v := fun v => by rw [Matrix.mulVec_mulVec, ht, Matrix.one_mulVec]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hTh, Matrix.conjTranspose_one]
  simp only [← Matrix.mulVec_mulVec, kron_mulVec_vkron, ofEquiv_mulVec_vkron, ofEquiv_adj_mulVec_vkron,
    exchHost_mulVec, Matrix.one_mulVec, ttt]

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.lineLetterPass in
/-- **The exchange of the strand past a field line is natural for every map from two strands to one** (Lemma 17.19,
(4.1) for the product). -/
theorem lineSwap_natural₂ (ℓ : LineLetter L.period) (o : Bool)
    (φ : Diagram (statePalette P words).Gen
      (.tensor (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even)))
      (.letter (some CompiledLetter.even))) :
    (statePalette P words).read' (.comp (.tensor (.id _) φ) (lineSwapDiag P words ℓ o)) =
      (statePalette P words).read' (.comp (.adjoint (.assoc _ _ _)) (.comp (.tensor (lineSwapDiag P words ℓ o) (.id _))
        (.comp (.assoc _ _ _) (.comp (.tensor (.id _) (lineSwapDiag P words ℓ o))
          (.comp (.adjoint (.assoc _ _ _)) (.tensor φ (.id _))))))) := by
  apply stateExp_injective
  obtain ⟨r, d⟩ := ℓ
  simp only [stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_assoc, stateExp_lineSwapDiag, stateRange_line, stateRange_even]
  exact swap_nat₂_host _ (lineCol P (r, d)) (lineCol_iso P r d)

/-- **The flip of a field line is natural for a state of the strand**, in host coordinates. -/
theorem swap_nat₀_host {n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] (Φ : Matrix (Fin n) Unit ℂ)
    (t : Matrix γ (Fin 1) ℂ) (ht : tᴴ * t = 1) :
    exchHost (1 : Matrix (Fin n) (Fin n) ℂ) t * Matrix.kroneckerMap (· * ·) (t * tᴴ) Φ =
      Matrix.kroneckerMap (· * ·) Φ (t * tᴴ) *
        (ofEquiv (Equiv.uniqueProd γ Unit) * Matrix.kroneckerMap (· * ·) (1 : Matrix Unit Unit ℂ) (t * tᴴ))ᴴ *
        (ofEquiv (Equiv.prodUnique γ Unit) * Matrix.kroneckerMap (· * ·) (t * tᴴ) (1 : Matrix Unit Unit ℂ)) := by
  have hTh : (t * tᴴ)ᴴ = t * tᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine Matrix.ext_of_mulVec_single fun q => ?_
  obtain ⟨y, u⟩ := q
  rw [single_vkron, show (Pi.single u (1 : ℂ) : Unit → ℂ) = fun _ => 1 by ext v; simp]
  have ttt : ∀ v : Fin 1 → ℂ, tᴴ *ᵥ (t *ᵥ v) = v := fun v => by rw [Matrix.mulVec_mulVec, ht, Matrix.one_mulVec]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hTh, Matrix.conjTranspose_one]
  simp only [← Matrix.mulVec_mulVec, kron_mulVec_vkron, exchHost_mulVec, Matrix.one_mulVec, ttt,
    prodUnique_mulVec_vkron, uniqueProd_adj_mulVec, Matrix.mulVec_smul]
  simp

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.lineLetterPass in
/-- **The exchange of the strand past a field line is natural for every state of the strand** (Lemma 17.8). -/
theorem lineSwap_natural₀ (ℓ : LineLetter L.period) (o : Bool)
    (φ : Diagram (statePalette P words).Gen .empty (.letter (some CompiledLetter.even))) :
    (statePalette P words).read' (.comp (.tensor (.id _) φ) (lineSwapDiag P words ℓ o)) =
      (statePalette P words).read' (.comp (.unitR _) (.comp (.adjoint (.unitL _)) (.tensor φ (.id _)))) := by
  apply stateExp_injective
  obtain ⟨r, d⟩ := ℓ
  simp only [stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_unitR, stateExp_read'_unitL, stateExp_lineSwapDiag, stateRange_line]
  exact swap_nat₀_host _ (lineCol P (r, d)) (lineCol_iso P r d)

/-- **The even weight of a line** as a generator between its right-nested words. -/
def evenFieldGenS (r : Fin L.period) (hk : RoleParity (CompiledRole.evenField r : CompiledRole L.period W)) :
    (statePalette P words).Gen
      (.tensor (.letter (some (CompiledLetter.line r false))) (.tensor (.letter (some CompiledLetter.even)) .empty))
      (.tensor (.letter (some CompiledLetter.even)) .empty) :=
  statePaletteGen P words (PalGen.role (.evenField r) hk)

/-- **The even weight of a line** as a diagram from the line and the strand to the strand. -/
def evenFieldDiagS (r : Fin L.period) (hk : RoleParity (CompiledRole.evenField r : CompiledRole L.period W)) :
    Diagram (statePalette P words).Gen
      (.tensor (.letter (some (CompiledLetter.line r false))) (.letter (some CompiledLetter.even)))
      (.letter (some CompiledLetter.even)) :=
  .comp (.adjoint (.tensor (.id _) (.unitR _))) (.comp (.gen (evenFieldGenS P words r hk)) (.unitR _))

/-- The multiplication of the strand by the weight of a line, in host coordinates: the costate of the line beside
the diagonal of the weight. -/
def fieldHost {n : ℕ} {γ : Type} (w : Fin n → ℂ) (t : Matrix γ (Fin 1) ℂ) : Matrix (Fin n) (γ × Fin n) ℂ :=
  Matrix.of fun a q => star (t q.1 0) * (if q.2 = a then w a else 0)

/-- The field host map applied to a tensor of vectors. -/
theorem fieldHost_mulVec {n : ℕ} {γ : Type} [Fintype γ] (w : Fin n → ℂ) (t : Matrix γ (Fin 1) ℂ) (u : γ → ℂ)
    (v : Fin n → ℂ) : fieldHost w t *ᵥ vkron u v = (tᴴ *ᵥ u) 0 • fun a => w a * v a := by
  ext a
  simp only [Matrix.mulVec, dotProduct, fieldHost, Matrix.of_apply, vkron, Fintype.sum_prod_type, mul_ite, ite_mul,
    mul_zero, zero_mul, Pi.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [ite_eq_right hb]) (by simp), ite_eq_left rfl]
  ring

/-- The adjoint class copy multiplies two vectors entrywise. -/
theorem copyAdj_vkron {n : ℕ} (u v : Fin n → ℂ) :
    (classCopy (n := n))ᴴ *ᵥ vkron u v = fun a => u a * v a := by
  ext a
  simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, classCopy, vkron, Fintype.sum_prod_type, ite_and,
    apply_ite (starRingEnd ℂ), ite_mul]

/-- **The weight of a line commutes with the product through the flip of the strand and the line**, in host
coordinates. -/
theorem field_swap_host {n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] (w : Fin n → ℂ) (t : Matrix γ (Fin 1) ℂ)
    (ht : tᴴ * t = 1) :
    fieldHost w t * Matrix.kroneckerMap (· * ·) (t * tᴴ) ((1 : Matrix (Fin n) (Fin n) ℂ) * (classCopy (n := n))ᴴ *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (1 : Matrix (Fin n) (Fin n) ℂ) * (classCopy (n := n))ᴴ *
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) (fieldHost w t) *
        (ofEquiv (Equiv.prodAssoc (Fin n) γ (Fin n)) * Matrix.kroneckerMap (· * ·)
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) (t * tᴴ)) (1 : Matrix (Fin n) (Fin n) ℂ)) *
        Matrix.kroneckerMap (· * ·) (exchHost (1 : Matrix (Fin n) (Fin n) ℂ) t) (1 : Matrix (Fin n) (Fin n) ℂ) *
        (ofEquiv (Equiv.prodAssoc γ (Fin n) (Fin n)) * Matrix.kroneckerMap (· * ·)
          (Matrix.kroneckerMap (· * ·) (t * tᴴ) (1 : Matrix (Fin n) (Fin n) ℂ)) (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ := by
  have hTh : (t * tᴴ)ᴴ = t * tᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine Matrix.ext_of_mulVec_single fun q => ?_
  obtain ⟨y, x, z⟩ := q
  rw [single_vkron, single_vkron]
  have ttt : ∀ v : Fin 1 → ℂ, tᴴ *ᵥ (t *ᵥ v) = v := fun v => by rw [Matrix.mulVec_mulVec, ht, Matrix.one_mulVec]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hTh, Matrix.conjTranspose_one]
  simp only [← Matrix.mulVec_mulVec, kron_mulVec_vkron, ofEquiv_mulVec_vkron, ofEquiv_adj_mulVec_vkron,
    exchHost_mulVec, Matrix.one_mulVec, ttt, fieldHost_mulVec, copyAdj_vkron]
  ext a
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.lineLetterPass in
/-- The state expansion of the even field diagram is the field host map. -/
theorem stateExp_evenFieldDiagS (r : Fin L.period)
    (hk : RoleParity (CompiledRole.evenField r : CompiledRole L.period W)) :
    stateExp P words ((statePalette P words).read' (evenFieldDiagS P words r hk)) =
      fieldHost (wt (L := L) r) (lineCol P (r, false)) := by
  have hY : stateRange P words (.tensor (.letter (some CompiledLetter.even)) .empty) *
      (evenFieldGenS P words r hk).1 = (evenFieldGenS P words r hk).1 :=
    stateRange_mul_gen P words (PalGen.role (.evenField r) hk)
  have hX : (evenFieldGenS P words r hk).1 * stateRange P words (.tensor (.letter (some (CompiledLetter.line r false)))
      (.tensor (.letter (some CompiledLetter.even)) .empty)) = (evenFieldGenS P words r hk).1 :=
    gen_mul_stateRange P words (PalGen.role (.evenField r) hk)
  simp only [evenFieldDiagS, stateExp_read'_comp, stateExp_read'_adjoint, stateExp_id_unitR, stateExp_read'_gen,
    stateExp_unitR', Matrix.conjTranspose_mul, stateRange_conjTranspose]
  have hX' : ∀ {κ : Type} [Fintype κ] (Z : Matrix (Index (lineExtAlph P words).dim (rL P words
      (.tensor (.letter (some (CompiledLetter.line r false))) (.tensor (.letter (some CompiledLetter.even)) .empty))))
      κ ℂ), (evenFieldGenS P words r hk).1 * (stateRange P words (.tensor (.letter (some (CompiledLetter.line r false)))
      (.tensor (.letter (some CompiledLetter.even)) .empty)) * Z) = (evenFieldGenS P words r hk).1 * Z :=
    fun Z => by rw [← Matrix.mul_assoc, hX]
  have hY' : ∀ {κ : Type} [Fintype κ] (Z : Matrix (Index (lineExtAlph P words).dim (rL P words
      (.tensor (.letter (some (CompiledLetter.line r false))) (.tensor (.letter (some CompiledLetter.even)) .empty))))
      κ ℂ), stateRange P words (.tensor (.letter (some CompiledLetter.even)) .empty) *
      ((evenFieldGenS P words r hk).1 * Z) = (evenFieldGenS P words r hk).1 * Z :=
    fun Z => by rw [← Matrix.mul_assoc, hY]
  rw [hY, hX, Matrix.mul_assoc, Matrix.mul_assoc, hY', hX']
  rw [show (evenFieldGenS P words r hk).1 = expandGen P words (PalGen.role (.evenField r) hk) from rfl,
    expandGen_eq, read_evenField P words r hk]
  change ofEquiv (Equiv.prodUnique (Fin L.order) Unit) *
    ((((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      (((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
          (diagW (wt (L := L) r)).submatrix (Equiv.prodUnique (Fin L.order) Unit)
            (fun p : Fin 1 × (Fin L.order × Unit) => p.2.1) *
        ((Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ) ⊗ₖ ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ
          (1 : Matrix Unit Unit ℂ)))ᴴ) *
      (palLineState P (r, false) ⊗ₖ ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ) *
      ((1 : Matrix (Index (fun _ : Unit => L.order) (palLineWord P (r, false)))
          (Index (fun _ : Unit => L.order) (palLineWord P (r, false))) ℂ) ⊗ₖ
        ofEquiv (Equiv.prodUnique (Fin L.order) Unit))ᴴ) = fieldHost (wt (L := L) r) (lineCol P (r, false))
  ext a ⟨y, b⟩
  simp [fieldHost, lineCol, palLineState, diagW, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.conjTranspose_apply, mul_ite, ite_mul]
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  by_cases h : b = a
  · subst h
    simp
    ring
  · simp [h]

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.lineLetterPass in
/-- **The even weight of a line commutes with the product through the exchange of the strand past
the line** (Lemmas 17.19 and 17.8: `mu (l (x) I) = mu (I (x) l) s`). -/
theorem evenField_lineSwap (r : Fin L.period) (hk : RoleParity (CompiledRole.evenField r : CompiledRole L.period W))
    (o : Bool) :
    (statePalette P words).read' (.comp (.tensor (.id _) (.gen (mulAGen P words))) (evenFieldDiagS P words r hk)) =
      (statePalette P words).read' (.comp (.adjoint (.assoc _ _ _))
        (.comp (.tensor (lineSwapDiag P words (r, false) o) (.id _))
          (.comp (.assoc _ _ _) (.comp (.tensor (.id _) (evenFieldDiagS P words r hk))
            (.gen (mulAGen P words)))))) := by
  apply stateExp_injective
  simp only [stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_assoc, stateExp_read'_gen, stateExp_lineSwapDiag, stateExp_evenFieldDiagS, mulAGen_val,
    stateRange_line, stateRange_even, stateRange_tensor]
  exact field_swap_host _ (lineCol P (r, false)) (lineCol_iso P r false)

/-- **The odd weight of a line** as a generator between its right-nested words. -/
def oddFieldGenS (r : Fin L.period) (o : Bool) (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W)) :
    (statePalette P words).Gen
      (.tensor (.letter (some (CompiledLetter.line r (!o)))) (.tensor (.letter (some CompiledLetter.even)) .empty))
      (.tensor (.letter (some (CompiledLetter.odd o))) .empty) :=
  statePaletteGen P words (PalGen.role (.oddField r o) hk)

/-- **The odd weight of a line** as a diagram from the line and the strand to the odd letter. -/
def oddFieldDiagS (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W)) :
    Diagram (statePalette P words).Gen
      (.tensor (.letter (some (CompiledLetter.line r (!o)))) (.letter (some CompiledLetter.even)))
      (.letter (some (CompiledLetter.odd o))) :=
  .comp (.adjoint (.tensor (.id _) (.unitR _))) (.comp (.gen (oddFieldGenS P words r o hk)) (.unitR _))

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.lineLetterPass in
/-- The state expansion of the odd field diagram is the odd chart applied after the field host map. -/
theorem stateExp_oddFieldDiagS (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W)) :
    stateExp P words ((statePalette P words).read' (oddFieldDiagS P words r o hk)) =
      oddChartOf P o * fieldHost (wt (L := L) r) (lineCol P (r, !o)) := by
  have hY : stateRange P words (.tensor (.letter (some (CompiledLetter.odd o))) .empty) *
      (oddFieldGenS P words r o hk).1 = (oddFieldGenS P words r o hk).1 :=
    stateRange_mul_gen P words (PalGen.role (.oddField r o) hk)
  have hX : (oddFieldGenS P words r o hk).1 * stateRange P words (.tensor (.letter (some (CompiledLetter.line r (!o))))
      (.tensor (.letter (some CompiledLetter.even)) .empty)) = (oddFieldGenS P words r o hk).1 :=
    gen_mul_stateRange P words (PalGen.role (.oddField r o) hk)
  simp only [oddFieldDiagS, stateExp_read'_comp, stateExp_read'_adjoint, stateExp_id_unitR, stateExp_read'_gen,
    stateExp_unitR', Matrix.conjTranspose_mul, stateRange_conjTranspose]
  have hX' : ∀ {κ : Type} [Fintype κ] (Z : Matrix (Index (lineExtAlph P words).dim (rL P words
      (.tensor (.letter (some (CompiledLetter.line r (!o)))) (.tensor (.letter (some CompiledLetter.even)) .empty))))
      κ ℂ), (oddFieldGenS P words r o hk).1 * (stateRange P words
      (.tensor (.letter (some (CompiledLetter.line r (!o)))) (.tensor (.letter (some CompiledLetter.even)) .empty)) * Z)
      = (oddFieldGenS P words r o hk).1 * Z :=
    fun Z => by rw [← Matrix.mul_assoc, hX]
  have hY' : ∀ {κ : Type} [Fintype κ] (Z : Matrix (Index (lineExtAlph P words).dim (rL P words
      (.tensor (.letter (some (CompiledLetter.line r (!o)))) (.tensor (.letter (some CompiledLetter.even)) .empty))))
      κ ℂ), stateRange P words (.tensor (.letter (some (CompiledLetter.odd o))) .empty) *
      ((oddFieldGenS P words r o hk).1 * Z) = (oddFieldGenS P words r o hk).1 * Z :=
    fun Z => by rw [← Matrix.mul_assoc, hY]
  rw [hY, hX, Matrix.mul_assoc, Matrix.mul_assoc, hY', hX']
  rw [show (oddFieldGenS P words r o hk).1 = expandGen P words (PalGen.role (.oddField r o) hk) from rfl,
    expandGen_eq, read_oddField P words r o hk]
  rw [show chartE P words (roleWord (CompiledRole.output words (CompiledRole.oddField r o))) =
      oddChartOf P o ⊗ₖ (1 : Matrix Unit Unit ℂ) by cases o <;> rfl]
  change ofEquiv (Equiv.prodUnique (Fin L.order × Fin L.order) Unit) *
    ((((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      ((oddChartOf P o ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
          (classField (wt (L := L) r)).submatrix (Equiv.prodUnique (Fin L.order) Unit)
            (fun p : Fin 1 × (Fin L.order × Unit) => ((), p.2.1)) *
        ((Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ) ⊗ₖ ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ
          (1 : Matrix Unit Unit ℂ)))ᴴ) *
      (palLineState P (r, !o) ⊗ₖ ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ) *
      ((1 : Matrix (Index (fun _ : Unit => L.order) (palLineWord P (r, !o)))
          (Index (fun _ : Unit => L.order) (palLineWord P (r, !o))) ℂ) ⊗ₖ
        ofEquiv (Equiv.prodUnique (Fin L.order) Unit))ᴴ) =
      oddChartOf P o * fieldHost (wt (L := L) r) (lineCol P (r, !o))
  ext x ⟨y, b⟩
  simp [fieldHost, lineCol, palLineState, classField, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.conjTranspose_apply, mul_ite, ite_mul]
  simp only [← Fintype.sum_prod_type']
  rw [Finset.sum_eq_single x (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp only [Prod.mk.eta, ite_true, one_mul]
  rw [Finset.sum_eq_single b (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp
  ring

/-- **The odd weight of a line carries the product into the left action through the flip**, in host coordinates. -/
theorem oddField_swap_host {n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] (J : Matrix (Fin n × Fin n) (Fin n) ℂ)
    (hJ : Jᴴ * J = 1) (w : Fin n → ℂ) (t : Matrix γ (Fin 1) ℂ) (ht : tᴴ * t = 1) :
    J * fieldHost w t * Matrix.kroneckerMap (· * ·) (t * tᴴ) ((1 : Matrix (Fin n) (Fin n) ℂ) *
        (classCopy (n := n))ᴴ * Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ)
          (1 : Matrix (Fin n) (Fin n) ℂ)) =
      J * (classCopy (n := n))ᴴ * (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) J)ᴴ *
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) (J * fieldHost w t) *
        (ofEquiv (Equiv.prodAssoc (Fin n) γ (Fin n)) * Matrix.kroneckerMap (· * ·)
          (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) (t * tᴴ)) (1 : Matrix (Fin n) (Fin n) ℂ)) *
        Matrix.kroneckerMap (· * ·) (exchHost (1 : Matrix (Fin n) (Fin n) ℂ) t) (1 : Matrix (Fin n) (Fin n) ℂ) *
        (ofEquiv (Equiv.prodAssoc γ (Fin n) (Fin n)) * Matrix.kroneckerMap (· * ·)
          (Matrix.kroneckerMap (· * ·) (t * tᴴ) (1 : Matrix (Fin n) (Fin n) ℂ)) (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ := by
  have hTh : (t * tᴴ)ᴴ = t * tᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine Matrix.ext_of_mulVec_single fun q => ?_
  obtain ⟨y, x, z⟩ := q
  rw [single_vkron, single_vkron]
  have ttt : ∀ v : Fin 1 → ℂ, tᴴ *ᵥ (t *ᵥ v) = v := fun v => by rw [Matrix.mulVec_mulVec, ht, Matrix.one_mulVec]
  have hJJ : ∀ v : Fin n → ℂ, Jᴴ *ᵥ (J *ᵥ v) = v := iso_mulVec J hJ
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hTh, Matrix.conjTranspose_one]
  simp only [← Matrix.mulVec_mulVec, kron_mulVec_vkron, ofEquiv_mulVec_vkron, ofEquiv_adj_mulVec_vkron,
    exchHost_mulVec, Matrix.one_mulVec, ttt, fieldHost_mulVec, copyAdj_vkron, hJJ]
  congr 1
  ext a
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.lineLetterPass in
/-- **The odd weight of a line carries the product into the left action through the exchange of the strand past the
line** Lemmas 17.19 and 17.8. -/
theorem oddField_lineSwap (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W)) (o' : Bool) :
    (statePalette P words).read' (.comp (.tensor (.id _) (.gen (mulAGen P words))) (oddFieldDiagS P words r o hk)) =
      (statePalette P words).read' (.comp (.adjoint (.assoc _ _ _))
        (.comp (.tensor (lineSwapDiag P words (r, !o) o') (.id _))
          (.comp (.assoc _ _ _) (.comp (.tensor (.id _) (oddFieldDiagS P words r o hk))
            (leftActDiag P words o))))) := by
  apply stateExp_injective
  simp only [stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_assoc, stateExp_read'_gen, stateExp_lineSwapDiag, stateExp_oddFieldDiagS, mulAGen_val,
    stateExp_leftActDiag, stateRange_line, stateRange_even, stateRange_tensor]
  exact oddField_swap_host _ (oddChartOf_iso P o) _ (lineCol P (r, !o)) (lineCol_iso P r (!o))

/-- The adjoint exchange host map applied to a tensor of vectors. -/
theorem exchHost_adj_mulVec {n : ℕ} {γ : Type} [Fintype γ] (t : Matrix γ (Fin 1) ℂ) (u : Fin n → ℂ) (w : γ → ℂ) :
    (exchHost (1 : Matrix (Fin n) (Fin n) ℂ) t)ᴴ *ᵥ vkron u w = vkron ((t * tᴴ) *ᵥ w) u := by
  ext ⟨y, x⟩
  simp [Matrix.mulVec, dotProduct, exchHost, vkron, Fintype.sum_prod_type, Matrix.one_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The flip of a field line is unitary on the ranges**, in host coordinates. -/
theorem swap_unitary_host {n : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ] (t : Matrix γ (Fin 1) ℂ)
    (ht : tᴴ * t = 1) :
    (exchHost (1 : Matrix (Fin n) (Fin n) ℂ) t)ᴴ * exchHost (1 : Matrix (Fin n) (Fin n) ℂ) t =
      Matrix.kroneckerMap (· * ·) (t * tᴴ) (1 : Matrix (Fin n) (Fin n) ℂ) ∧
    exchHost (1 : Matrix (Fin n) (Fin n) ℂ) t * (exchHost (1 : Matrix (Fin n) (Fin n) ℂ) t)ᴴ =
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) (t * tᴴ) := by
  have ttt : ∀ v : Fin 1 → ℂ, tᴴ *ᵥ (t *ᵥ v) = v := fun v => by rw [Matrix.mulVec_mulVec, ht, Matrix.one_mulVec]
  constructor
  · refine Matrix.ext_of_mulVec_single fun q => ?_
    obtain ⟨y, a⟩ := q
    rw [single_vkron]
    simp only [← Matrix.mulVec_mulVec, exchHost_mulVec, exchHost_adj_mulVec, kron_mulVec_vkron, Matrix.one_mulVec,
      ttt]
  · refine Matrix.ext_of_mulVec_single fun q => ?_
    obtain ⟨a, y⟩ := q
    rw [single_vkron]
    simp only [← Matrix.mulVec_mulVec, exchHost_mulVec, exchHost_adj_mulVec, kron_mulVec_vkron, Matrix.one_mulVec,
      ttt]

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.lineLetterPass in
/-- **The exchange of the strand past a field line is unitary** (Lemma 17.8). -/
theorem lineSwap_unitary (ℓ : LineLetter L.period) (o : Bool) :
    (statePalette P words).read' (.comp (lineSwapDiag P words ℓ o) (.adjoint (lineSwapDiag P words ℓ o))) =
        (statePalette P words).read' (.id _) ∧
      (statePalette P words).read' (.comp (.adjoint (lineSwapDiag P words ℓ o)) (lineSwapDiag P words ℓ o)) =
        (statePalette P words).read' (.id _) := by
  obtain ⟨r, d⟩ := ℓ
  have h := swap_unitary_host (n := L.order) (lineCol P (r, d)) (lineCol_iso P r d)
  constructor
  · apply stateExp_injective
    simp only [stateExp_read'_comp, stateExp_read'_adjoint, stateExp_read'_id, stateExp_lineSwapDiag,
      stateRange_tensor, stateRange_line, stateRange_even]
    exact h.1
  · apply stateExp_injective
    simp only [stateExp_read'_comp, stateExp_read'_adjoint, stateExp_read'_id, stateExp_lineSwapDiag,
      stateRange_tensor, stateRange_line, stateRange_even]
    exact h.2

end SymPlGH.Evaluation.Ordinary.Palette
