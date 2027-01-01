module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXSplit
public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteMaps
public import SymPlGH.Evaluation.Ordinary.Palette.ClassReads
public import SymPlGH.Evaluation.Ordinary.Record.WordLastLetter

/-!
# The collected block as the state of its lines beside the strand

Lemma 17.9.

In the coordinates of the palette with every line on its state the lines have one coordinate, and the collected block
of a list of lines is the identity of `A` beside the unique coordinate of the lines (`blockGen_read`): split off the
strand by the reassociation `splitD` (a permutation, `read'_splitD`), it is the state `1` of the lines beside the
identity of `A` (`splitD_block`). The state of the lines is a map of the palette: the block applied to the unit of the
strand, split, and closed by the adjoint unit, is `n` times it (`read'_blockStateD`, `n` the order of the lift). Hence
at every reading `n` times the block followed by the splitting is the left unitor followed by the state of the lines
beside the strand (`blockRead_split`), and a morphism acting at the last letter passes the block
(`blockRead_wordLast`): the block is `β ⊗ id_A`, so it commutes with every endomorphism of `A` by interchange.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter wordLast wordLast_one
  wordLast_cons)
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- The output word of the block of a list of lines. -/
abbrev blockOut (ls : List (LineLetter L.period)) : Word (PLetter L.period) :=
  roleWord (ls.map CompiledLetter.ofLine ++ [CompiledLetter.even])

/-- **The splitting of the word of a block** into the word of its lines and the word of the strand. -/
def splitD : ∀ ls : List (LineLetter L.period),
    Diagram (statePalette P words).Gen (blockOut ls)
      (.tensor (roleWord (ls.map CompiledLetter.ofLine)) (roleWord [CompiledLetter.even]))
  | [] => .adjoint (.unitL _)
  | _ :: ls => .comp (.tensor (.id _) (splitD ls)) (.adjoint (.assoc _ _ _))

/-- The coordinates of the splitting of the word of a block. -/
def splitE : ∀ ls : List (LineLetter L.period),
    Index (statePalette P words).dim (blockOut ls) ≃
      Index (statePalette P words).dim (roleWord (ls.map CompiledLetter.ofLine)) ×
        Index (statePalette P words).dim (roleWord [CompiledLetter.even])
  | [] => (Equiv.uniqueProd _ Unit).symm
  | _ :: ls => ((Equiv.refl _).prodCongr (splitE ls)).trans (Equiv.prodAssoc _ _ _).symm

/-- The splitting of the word of a block reads as the permutation of its coordinates. -/
theorem read'_splitD : ∀ ls : List (LineLetter L.period),
    (statePalette P words).read' (splitD P words ls) = ofEquiv (splitE P words ls)
  | [] => ofEquiv_adj _
  | _ :: ls => by
    change (ofEquiv (Equiv.prodAssoc _ _ _))ᴴ * ((1 : Matrix _ _ ℂ) ⊗ₖ (statePalette P words).read' (splitD P words ls))
      = _
    rw [read'_splitD ls, ← ofEquiv_refl, ofEquiv_prod, ofEquiv_adj]
    exact ofEquiv_trans _ _

/-- The coordinate of `A` in the word of a block. -/
def blockAS : ∀ ls : List (LineLetter L.period),
    Index (statePalette P words).dim (blockOut ls) → Index (statePalette P words).dim αA
  | [], y => y.1
  | _ :: ls, y => blockAS ls y.2

/-- The split of the block state, entrywise. -/
theorem splitE_blockAS : ∀ (ls : List (LineLetter L.period)) (y : Index (statePalette P words).dim (blockOut ls)),
    ((splitE P words ls y).2).1 = blockAS P words ls y
  | [], _ => rfl
  | _ :: ls, y => splitE_blockAS ls y.2

/-- The comparison of the coordinates of `A` of the two palettes. -/
abbrev evenIdx : Index (statePalette P words).dim αA ≃ Fin L.order :=
  wordPaletteIdx P words (.letter (some CompiledLetter.even))

/-- The chart of a word of the palette, with lines on their line objects, typed by the code alphabet with the extras. -/
abbrev chartLX (X : Word (PLetter L.period)) :
    Matrix (Index (lineExtAlph P words).dim (rL P words X)) (Index (palette P words).dim X) ℂ :=
  chartL P words X

/-- The chart of a letter of the palette, with lines on their line objects, typed by the code alphabet with the
extras. -/
abbrev iotaLX (a : PLetter L.period) :
    Matrix (Index (lineExtAlph P words).dim (letterWordL P a)) (Fin (pdim P a)) ℂ :=
  iotaL P a

/-- The comparison of the coordinates of the word of a block of the two palettes. -/
def blockCmp : ∀ ls : List (LineLetter L.period),
    Index (statePalette P words).dim (blockOut ls) ≃ Index (palette P words).dim (blockOut ls)
  | [] => (evenIdx P words).prodCongr (Equiv.refl Unit)
  | _ :: ls => (Equiv.refl (Fin 1)).prodCongr (blockCmp ls)

/-- The block state as a compressed block. -/
theorem blockAP_blockCmp : ∀ (ls : List (LineLetter L.period)) (y : Index (statePalette P words).dim (blockOut ls)),
    blockAP P ls (blockCmp P words ls y) = evenIdx P words (blockAS P words ls y)
  | [], _ => rfl
  | _ :: ls, y => blockAP_blockCmp ls y.2

omit [Field K] in
/-- A Kronecker product with the adjoint of the matrix of an equivalence. -/
theorem kron_ofEquiv_adj {α β γ δ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] [Fintype δ] [DecidableEq δ] (e : α ≃ β) (f : γ ≃ δ) :
    (ofEquiv e)ᴴ ⊗ₖ (ofEquiv f)ᴴ = (ofEquiv (e.prodCongr f))ᴴ := by
  rw [← Matrix.conjTranspose_kronecker, ofEquiv_prod]

omit [Field K] in
/-- The adjoint of a product with the matrix of an equivalence. -/
theorem adj_mul_mul_ofEquiv {α β γ δ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] [Fintype δ] [DecidableEq δ] (e : α ≃ β) (M : Matrix β γ ℂ) (f : δ ≃ γ) :
    (ofEquiv e)ᴴ * M * ofEquiv f = M.submatrix e f := by
  rw [ofEquiv_adj, ofEquiv_mul, mul_ofEquiv]
  rfl

omit [Field K] in
/-- Compression commutes with reindexing by equivalences. -/
theorem compress_ofEquiv {X Y Z V X₀ U : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype V] [DecidableEq V] [Fintype X₀] [Fintype U] [DecidableEq U] (S : Matrix X Y ℂ) (C : Matrix X Z ℂ)
    (Rp : Matrix Z V ℂ) (C₀ : Matrix X₀ V ℂ) (S₀ : Matrix X₀ U ℂ) (e : Y ≃ Z) (f : U ≃ V)
    (h₁ : Sᴴ * C = (ofEquiv e)ᴴ) (h₂ : C₀ᴴ * S₀ = ofEquiv f) :
    Sᴴ * (C * Rp * C₀ᴴ) * S₀ = Rp.submatrix e f := by
  rw [show Sᴴ * (C * Rp * C₀ᴴ) * S₀ = (Sᴴ * C) * Rp * (C₀ᴴ * S₀) by simp only [Matrix.mul_assoc], h₁, h₂]
  exact adj_mul_mul_ofEquiv e Rp f

omit [Field K] in
/-- The adjoint of a compression. -/
theorem adj_cmp_of_cmp {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (S : Matrix X Y ℂ) (C : Matrix X Z ℂ) (e : Y ≃ Z) (h : Sᴴ * C = (ofEquiv e)ᴴ) : Cᴴ * S = ofEquiv e := by
  rw [← Matrix.conjTranspose_conjTranspose (ofEquiv e), ← h, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

omit [Field K] in
/-- The norm of the unit, reindexed. -/
theorem unit_norm_ofEquiv {α X : Type} [Fintype α] [DecidableEq α] [Fintype X] [DecidableEq X] (S : Matrix X α ℂ)
    (hS : S * Sᴴ = 1)
    (u : Matrix X Unit ℂ) (S₀ : Matrix Unit Unit ℂ) (hS₀ : S₀ = 1) :
    ((ofEquiv (Equiv.prodUnique α Unit))ᴴ * (Sᴴ * u * S₀))ᴴ * ((ofEquiv (Equiv.prodUnique α Unit))ᴴ * (Sᴴ * u * S₀)) =
      uᴴ * u := by
  subst hS₀
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_one, Matrix.conjTranspose_one,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (ofEquiv (Equiv.prodUnique α Unit)), ofEquiv_mul_adj_self, Matrix.one_mul,
    ← Matrix.mul_assoc S, hS, Matrix.one_mul]

omit [Field K] in
/-- The squared norm of the unit is `n`. -/
theorem unitMatrix_norm (n : ℕ) :
    (unitMatrix (n := n))ᴴ * unitMatrix (n := n) = (n : ℂ) • (1 : Matrix Unit Unit ℂ) := by
  ext u v
  simp [unitMatrix, Matrix.mul_apply]

omit [Field K] in
/-- The block state, reindexed. -/
theorem blockState_ofEquiv {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] (e : γ ≃ α × β) (B : Matrix γ β ℂ) (O : Matrix α Unit ℂ) (U : Matrix β Unit ℂ)
    (hB : ofEquiv e * B = (O ⊗ₖ (1 : Matrix β β ℂ)) * (ofEquiv (Equiv.uniqueProd β Unit))ᴴ) :
    ofEquiv (Equiv.prodUnique α Unit) * ((1 : Matrix α α ℂ) ⊗ₖ Uᴴ) * ofEquiv e * B * U = (Uᴴ * U) () () • O := by
  rw [Matrix.mul_assoc _ (ofEquiv e), hB, Matrix.mul_assoc (ofEquiv _), ← Matrix.mul_assoc ((1 : Matrix α α ℂ) ⊗ₖ Uᴴ),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ofEquiv_adj, mul_ofEquiv, ofEquiv_mul]
  ext a v
  cases v
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.conjTranspose_apply, id, Equiv.prodUnique_symm_apply, Equiv.uniqueProd_symm_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The adjoint state chart of a line letter times its chart is the identity on `Fin 1`. -/
theorem line_chart_cmp (ℓ : LineLetter L.period) :
    (stateIota P words (some (CompiledLetter.ofLine ℓ)))ᴴ * iotaLX P words (some (CompiledLetter.ofLine ℓ)) =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have h := congrFun (congrFun (palLineState_isometry P ℓ) ()) ()
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  ext ⟨i, hi⟩ ⟨j, hj⟩
  change i < 1 at hi
  change j < 1 at hj
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  change ∑ x, star ((linePass P ℓ).state x) * (∑ u : Unit, palLineState P ℓ x u * (1 : ℂ)) = (1 : ℂ)
  simp only [Fintype.univ_unit, Finset.sum_singleton, mul_one]
  exact h

/-- The charts of the word of a block of the two palettes differ by the comparison of coordinates. -/
theorem blockChart_cmp : ∀ ls : List (LineLetter L.period),
    (stateChartL P words (blockOut ls))ᴴ * chartLX P words (blockOut ls) = (ofEquiv (blockCmp P words ls))ᴴ
  | [] => by
    change (stateIota P words (some CompiledLetter.even) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ *
      (iotaLX P words (some CompiledLetter.even) ⊗ₖ (1 : Matrix Unit Unit ℂ)) = _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul]
    have h1 : (stateIota P words (some CompiledLetter.even))ᴴ * iotaLX P words (some CompiledLetter.even) =
        (ofEquiv (evenIdx P words))ᴴ := by
      change (ofEquiv (evenIdx P words))ᴴ * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) *
        (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) = _
      simp only [Matrix.mul_one]
    rw [h1, ← Matrix.conjTranspose_one, ← ofEquiv_refl]
    exact kron_ofEquiv_adj _ _
  | ℓ :: ls => by
    change (stateIota P words (some (CompiledLetter.ofLine ℓ)) ⊗ₖ stateChartL P words (blockOut ls))ᴴ *
      (iotaLX P words (some (CompiledLetter.ofLine ℓ)) ⊗ₖ chartLX P words (blockOut ls)) = _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, line_chart_cmp, blockChart_cmp ls]
    exact (congrArg (· ⊗ₖ (ofEquiv (blockCmp P words ls))ᴴ)
      (by rw [ofEquiv_refl, Matrix.conjTranspose_one] : (ofEquiv (Equiv.refl (Fin 1)))ᴴ = 1)).symm.trans
      (kron_ofEquiv_adj _ _)

/-- The palette matrix of the identity of `A` beside the unique coordinate of the lines. -/
def blockMat (ls : List (LineLetter L.period)) :
    Matrix (Index (statePalette P words).dim (blockOut ls))
      (Index (statePalette P words).dim (roleWord [CompiledLetter.even])) ℂ :=
  Matrix.of fun y x => if blockAS P words ls y = x.1 then 1 else 0

/-- **The collected block in the coordinates of the palette with every line on its state** is the identity of `A`
beside the unique coordinate of the lines. -/
theorem blockGen_read (w : W) (hk : RoleParity (CompiledRole.block w : CompiledRole L.period W)) :
    (statePalette P words).read (statePaletteGen P words (PalGen.role (.block w) hk)) = blockMat P words (words w) := by
  have h0 := adj_cmp_of_cmp _ _ _ (blockChart_cmp P words [])
  refine (compress_ofEquiv (stateChartL P words (blockOut (words w))) (chartLX P words (blockOut (words w)))
    ((palette P words).read (PalGen.role (.block w) hk)) (chartLX P words (roleWord [CompiledLetter.even]))
    (stateChartL P words (roleWord [CompiledLetter.even])) (blockCmp P words (words w)) (blockCmp P words [])
    (blockChart_cmp P words _) h0).trans ?_
  ext y x
  rw [Matrix.submatrix_apply]
  erw [read_block]
  show (if blockAP P (words w) (blockCmp P words (words w) y) = evenIdx P words x.1 then (1 : ℂ) else 0) =
    blockMat P words (words w) y x
  exact (congrArg (fun t => if t = evenIdx P words x.1 then (1 : ℂ) else 0) (blockAP_blockCmp P words _ y)).trans
    (if_congr (evenIdx P words).apply_eq_iff_eq rfl rfl)

/-- The state `1` of the lines of a list of lines, in the coordinates of the palette with every line on its state. -/
def linesOne (ls : List (LineLetter L.period)) :
    Matrix (Index (statePalette P words).dim (roleWord (ls.map CompiledLetter.ofLine))) Unit ℂ :=
  Matrix.of fun _ _ => 1

/-- **The block split off the strand is the state `1` of the lines beside the identity of `A`.** -/
theorem splitD_block (ls : List (LineLetter L.period)) :
    ofEquiv (splitE P words ls) * blockMat P words ls =
      (linesOne P words ls ⊗ₖ (1 : Matrix (Index (statePalette P words).dim (roleWord [CompiledLetter.even]))
        (Index (statePalette P words).dim (roleWord [CompiledLetter.even])) ℂ)) *
        (ofEquiv (Equiv.uniqueProd (Index (statePalette P words).dim (roleWord [CompiledLetter.even])) Unit))ᴴ := by
  rw [ofEquiv_mul, ofEquiv_adj, mul_ofEquiv]
  ext ⟨p, x'⟩ x
  have h := splitE_blockAS P words ls ((splitE P words ls).symm (p, x'))
  rw [Equiv.apply_symm_apply] at h
  simp only [Matrix.submatrix_apply, id, blockMat, Matrix.of_apply, ← h, Matrix.kroneckerMap_apply, linesOne,
    one_mul, Matrix.one_apply]
  obtain ⟨a, u⟩ := x'
  obtain ⟨b, v⟩ := x
  change Unit at u v
  cases u
  cases v
  show (if a = b then (1 : ℂ) else 0) = if ((a, ()) : Index (statePalette P words).dim αA × Unit) = (b, ()) then 1
    else 0
  simp

/-- The unit of the strand as a diagram into the word of `A`. -/
def unitWordD : Diagram (statePalette P words).Gen .empty (roleWord [CompiledLetter.even]) :=
  .comp (.gen (unitAGen P words)) (.adjoint (.unitR αA))

/-- **The state of the lines of a block as a map of the palette**: the block applied to the unit of the strand, split,
and closed by the adjoint unit. -/
def blockStateD (w : W) (hk : RoleParity (CompiledRole.block w : CompiledRole L.period W)) :
    Diagram (statePalette P words).Gen .empty (roleWord ((words w).map CompiledLetter.ofLine)) :=
  .comp (unitWordD P words) (.comp (.gen (statePaletteGen P words (PalGen.role (.block w) hk)))
    (.comp (splitD P words (words w)) (.comp (.tensor (.id _) (.adjoint (unitWordD P words))) (.unitR _))))

/-- The squared norm of the unit word reading is the library order. -/
theorem unitWord_norm :
    ((statePalette P words).read' (unitWordD P words))ᴴ * (statePalette P words).read' (unitWordD P words) =
      (L.order : ℂ) • (1 : Matrix Unit Unit ℂ) :=
  (unit_norm_ofEquiv (stateChartL P words αA) (ofEquiv_mul_adj_self _) (unitAGen P words).1
    (stateChartL P words .empty) rfl).trans (unitMatrix_norm L.order)

/-- **The state of the lines of a block is `n` times the state `1` of the lines.** -/
theorem read'_blockStateD (w : W) (hk : RoleParity (CompiledRole.block w : CompiledRole L.period W)) :
    (statePalette P words).read' (blockStateD P words w hk) = (L.order : ℂ) • linesOne P words (words w) := by
  have hn := unitWord_norm P words
  change ofEquiv (Equiv.prodUnique _ Unit) * ((1 : Matrix _ _ ℂ) ⊗ₖ ((statePalette P words).read'
      (unitWordD P words))ᴴ) * (statePalette P words).read' (splitD P words (words w)) *
      (statePalette P words).read (statePaletteGen P words (PalGen.role (.block w) hk)) *
      (statePalette P words).read' (unitWordD P words) = _
  rw [read'_splitD, blockGen_read]
  refine (blockState_ofEquiv (splitE P words (words w)) _ (linesOne P words (words w)) _
    (splitD_block P words (words w))).trans ?_
  rw [hn]
  ext p u
  simp

end SymPlGH.Evaluation.Ordinary.Palette
