module

public import SymPlGH.Evaluation.Symmetric.RoutedDiagram
public import SymPlGH.Evaluation.Ordinary.Palette.StateReadProj
public import SymPlGH.Evaluation.Ordinary.Palette.StateCodePassage
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutReaders

/-!
# The total grade reader of an odd strand routed through its pair

See Section 14. In the palette with field lines on states an
odd strand keeps its whole pair, and its read projection `P_X` is the range projection of its physical chart. The
total grade reader of the strand is a diagram of maps of the palette (`stateReadX_route`): the read projection into
the pair (`pairOpenG`), the grade readers of both strands, the passage back of the second code leg across the first
strand (the adjoint of the passage of the code past the strand), the group law of the code, and the read projection
back from the pair (`pairCloseG`).

The proof expands the maps of the palette through the charts (`stateExp`, a functor on products, Kronecker products,
adjoints and associators) and compares the expansions in host coordinates (`routedReadX_host`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "κ" => (Word.letter (none : PLetter L.period))

/-! ## The expansion of the maps of the palette -/

/-- **The chart of a word of the palette**, typed by the coordinates of the palette. -/
abbrev stateChartS (X : Word (PLetter L.period)) :
    Matrix (Index (lineExtAlph P words).dim (rL P words X)) (Index (statePalette P words).dim X) ℂ :=
  stateChartL P words X

/-- The state chart of every word is an isometry. -/
theorem stateChartS_isometry (X : Word (PLetter L.period)) :
    (stateChartS P words X)ᴴ * stateChartS P words X = 1 :=
  stateChartL_isometry P words X

/-- **The range projection of the chart of a word.** -/
def stateRange (X : Word (PLetter L.period)) : Mat (lineExtAlph P words).dim (rL P words X) (rL P words X) :=
  stateChartS P words X * (stateChartS P words X)ᴴ

/-- **The expansion of a map of the palette** through the charts, a map of the code alphabet with the extras. -/
def stateExp {X Y : Word (PLetter L.period)} (f : Mat (statePalette P words).dim X Y) :
    Mat (lineExtAlph P words).dim (rL P words X) (rL P words Y) :=
  stateChartS P words Y * f * (stateChartS P words X)ᴴ

/-- Compressing the state expansion of `f` by the state charts recovers `f`. -/
theorem stateExp_compress {X Y : Word (PLetter L.period)} (f : Mat (statePalette P words).dim X Y) :
    (stateChartS P words Y)ᴴ * stateExp P words f * stateChartS P words X = f := by
  unfold stateExp
  simp only [Matrix.mul_assoc]
  rw [stateChartS_isometry, Matrix.mul_one, ← Matrix.mul_assoc, stateChartS_isometry, Matrix.one_mul]

/-- The state expansion is injective. -/
theorem stateExp_injective {X Y : Word (PLetter L.period)} {f g : Mat (statePalette P words).dim X Y}
    (h : stateExp P words f = stateExp P words g) : f = g := by
  rw [← stateExp_compress P words f, h, stateExp_compress]

/-- The state expansion preserves composition. -/
theorem stateExp_mul {X Y Z : Word (PLetter L.period)} (f : Mat (statePalette P words).dim X Y)
    (g : Mat (statePalette P words).dim Y Z) :
    stateExp P words (g * f) = stateExp P words g * stateExp P words f := by
  unfold stateExp
  have h := stateChartS_isometry P words Y
  calc stateChartS P words Z * (g * f) * (stateChartS P words X)ᴴ
      = stateChartS P words Z * g * ((stateChartS P words Y)ᴴ * stateChartS P words Y) * f *
          (stateChartS P words X)ᴴ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The state expansion preserves Kronecker products. -/
theorem stateExp_kron {X Y Z W' : Word (PLetter L.period)} (f : Mat (statePalette P words).dim X Y)
    (g : Mat (statePalette P words).dim Z W') :
    stateExp P words (X := .tensor X Z) (Y := .tensor Y W') (f ⊗ₖ g) = stateExp P words f ⊗ₖ stateExp P words g := by
  unfold stateExp
  change (stateChartS P words Y ⊗ₖ stateChartS P words W') * (f ⊗ₖ g) *
    (stateChartS P words X ⊗ₖ stateChartS P words Z)ᴴ = _
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- The state expansion preserves adjoints. -/
theorem stateExp_conjTranspose {X Y : Word (PLetter L.period)} (f : Mat (statePalette P words).dim X Y) :
    stateExp P words (X := Y) (Y := X) fᴴ = (stateExp P words f)ᴴ := by
  unfold stateExp
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The state expansion of an identity is the state range projection of the word. -/
theorem stateExp_one (X : Word (PLetter L.period)) :
    stateExp P words (1 : Mat (statePalette P words).dim X X) = stateRange P words X := by
  unfold stateExp stateRange
  rw [Matrix.mul_one]

/-- The state expansion of the associator is the associator on the expanded words. -/
theorem stateExp_assoc (X Y Z : Word (PLetter L.period)) :
    stateExp P words (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
        (ofEquiv (Equiv.prodAssoc (Index (statePalette P words).dim X) (Index (statePalette P words).dim Y)
          (Index (statePalette P words).dim Z))) =
      ofEquiv (Equiv.prodAssoc (Index (lineExtAlph P words).dim (rL P words X))
          (Index (lineExtAlph P words).dim (rL P words Y)) (Index (lineExtAlph P words).dim (rL P words Z))) *
        ((stateRange P words X ⊗ₖ stateRange P words Y) ⊗ₖ stateRange P words Z) := by
  unfold stateExp stateRange
  change (stateChartS P words X ⊗ₖ (stateChartS P words Y ⊗ₖ stateChartS P words Z)) *
      ofEquiv (Equiv.prodAssoc (Index (statePalette P words).dim X) (Index (statePalette P words).dim Y)
        (Index (statePalette P words).dim Z)) *
      ((stateChartS P words X ⊗ₖ stateChartS P words Y) ⊗ₖ stateChartS P words Z)ᴴ = _
  rw [← SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker, Matrix.mul_assoc,
    conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- The state expansion of a generator is its value sandwiched between the state range projections. -/
theorem stateExp_read {X Y : Word (PLetter L.period)} (g : (statePalette P words).Gen X Y) :
    stateExp P words ((statePalette P words).read g) = stateRange P words Y * g.1 * stateRange P words X := by
  unfold stateExp stateRange
  change stateChartS P words Y * ((stateChartS P words Y)ᴴ * g.1 * stateChartS P words X) *
    (stateChartS P words X)ᴴ = _
  simp only [Matrix.mul_assoc]

/-! ## The expansion of the diagrams of the palette -/

/-- The state expansion of a generator diagram. -/
theorem stateExp_read'_gen {X Y : Word (PLetter L.period)} (g : (statePalette P words).Gen X Y) :
    stateExp P words ((statePalette P words).read' (.gen g)) = stateRange P words Y * g.1 * stateRange P words X :=
  stateExp_read P words g

/-- The state expansion of an identity diagram is the state range projection. -/
theorem stateExp_read'_id (X : Word (PLetter L.period)) :
    stateExp P words ((statePalette P words).read' (.id X)) = stateRange P words X :=
  stateExp_one P words X

/-- The state expansion of a composite diagram is the product of the expansions. -/
theorem stateExp_read'_comp {X Y Z : Word (PLetter L.period)} (g : Diagram (statePalette P words).Gen X Y)
    (h : Diagram (statePalette P words).Gen Y Z) :
    stateExp P words ((statePalette P words).read' (.comp g h)) =
      stateExp P words ((statePalette P words).read' h) * stateExp P words ((statePalette P words).read' g) :=
  stateExp_mul P words ((statePalette P words).read' g) ((statePalette P words).read' h)

/-- The state expansion of a tensor diagram is the Kronecker product of the expansions. -/
theorem stateExp_read'_tensor {X Y Z W' : Word (PLetter L.period)} (g : Diagram (statePalette P words).Gen X Y)
    (h : Diagram (statePalette P words).Gen Z W') :
    stateExp P words ((statePalette P words).read' (.tensor g h)) =
      stateExp P words ((statePalette P words).read' g) ⊗ₖ stateExp P words ((statePalette P words).read' h) :=
  stateExp_kron P words ((statePalette P words).read' g) ((statePalette P words).read' h)

/-- The state expansion of an adjoint diagram is the adjoint of the expansion. -/
theorem stateExp_read'_adjoint {X Y : Word (PLetter L.period)} (g : Diagram (statePalette P words).Gen X Y) :
    stateExp P words ((statePalette P words).read' (.adjoint g)) =
      (stateExp P words ((statePalette P words).read' g))ᴴ :=
  stateExp_conjTranspose P words ((statePalette P words).read' g)

/-- The state expansion of an associator diagram. -/
theorem stateExp_read'_assoc (X Y Z : Word (PLetter L.period)) :
    stateExp P words ((statePalette P words).read' (.assoc X Y Z)) =
      ofEquiv (Equiv.prodAssoc (Index (lineExtAlph P words).dim (rL P words X))
          (Index (lineExtAlph P words).dim (rL P words Y)) (Index (lineExtAlph P words).dim (rL P words Z))) *
        ((stateRange P words X ⊗ₖ stateRange P words Y) ⊗ₖ stateRange P words Z) :=
  stateExp_assoc P words X Y Z

/-- The state expansion of the right unitor is the right unitor of the expanded word. -/
theorem stateExp_unitR (X : Word (PLetter L.period)) :
    stateExp P words (X := .tensor X .empty) (Y := X)
        (ofEquiv (Equiv.prodUnique (Index (statePalette P words).dim X) Unit)) =
      ofEquiv (Equiv.prodUnique (Index (lineExtAlph P words).dim (rL P words X)) Unit) *
        (stateRange P words X ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  unfold stateExp stateRange
  change stateChartS P words X * ofEquiv (Equiv.prodUnique (Index (statePalette P words).dim X) Unit) *
      (stateChartS P words X ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ = _
  rw [← SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_prodUnique_kronecker, Matrix.mul_assoc,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]

/-- The state expansion of the left unitor. -/
theorem stateExp_unitL (X : Word (PLetter L.period)) :
    stateExp P words (X := .tensor .empty X) (Y := X)
        (ofEquiv (Equiv.uniqueProd (Index (statePalette P words).dim X) Unit)) =
      ofEquiv (Equiv.uniqueProd (Index (lineExtAlph P words).dim (rL P words X)) Unit) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ stateRange P words X) := by
  unfold stateExp stateRange
  change stateChartS P words X * ofEquiv (Equiv.uniqueProd (Index (statePalette P words).dim X) Unit) *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ stateChartS P words X)ᴴ = _
  rw [← SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_uniqueProd_kronecker, Matrix.mul_assoc,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]

/-- The state expansion of a right unitor diagram. -/
theorem stateExp_read'_unitR (X : Word (PLetter L.period)) :
    stateExp P words ((statePalette P words).read' (.unitR X)) =
      ofEquiv (Equiv.prodUnique (Index (lineExtAlph P words).dim (rL P words X)) Unit) *
        (stateRange P words X ⊗ₖ (1 : Matrix Unit Unit ℂ)) :=
  stateExp_unitR P words X

/-- The state expansion of a left unitor diagram. -/
theorem stateExp_read'_unitL (X : Word (PLetter L.period)) :
    stateExp P words ((statePalette P words).read' (.unitL X)) =
      ofEquiv (Equiv.uniqueProd (Index (lineExtAlph P words).dim (rL P words X)) Unit) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ stateRange P words X) :=
  stateExp_unitL P words X

/-! ## The range projections of the charts -/

/-- The state range projection of a tensor word is the Kronecker product of the projections. -/
theorem stateRange_tensor (X Y : Word (PLetter L.period)) :
    stateRange P words (.tensor X Y) = stateRange P words X ⊗ₖ stateRange P words Y :=
  kron_proj (stateChartS P words X) (stateChartS P words Y)

/-- The state range projection of the strand letter is the identity. -/
theorem stateRange_even : stateRange P words αA = 1 :=
  ofEquiv_mul_adj_self _

/-- The state range projection of an odd letter is the identity. -/
theorem stateRange_odd (o : Bool) : stateRange P words (.letter (some (CompiledLetter.odd o))) = 1 :=
  ofEquiv_mul_adj_self _

/-- The state range projection of the code letter is the code projection. -/
theorem stateRange_none : stateRange P words κ = codePK P.atoms :=
  rfl

/-- The state range projection of the empty word is the identity. -/
theorem stateRange_empty : stateRange P words .empty = 1 := by
  unfold stateRange
  change (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ = 1
  rw [conjTranspose_one, Matrix.mul_one]

/-! ## The routing in host coordinates -/

section Host

variable {n : ℕ}

/-- Reindexing a Kronecker product through the inverse associator. -/
theorem ofEquiv_assoc_symm_kronecker {α β γ α' β' γ' : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype α'] [Fintype β'] [Fintype γ']
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ']
    (A : Matrix α' α ℂ) (B : Matrix β' β ℂ) (C : Matrix γ' γ ℂ) :
    ((A ⊗ₖ B) ⊗ₖ C) * ofEquiv (Equiv.prodAssoc α β γ).symm =
      ofEquiv (Equiv.prodAssoc α' β' γ').symm * (A ⊗ₖ (B ⊗ₖ C)) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩
  simp [kroneckerMap_apply, mul_assoc]

/-- The first reordering of the total grade reader is two associators. -/
theorem readEq₁_eq :
    ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
        ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)).symm) *
      ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) ((Fin n × Fin n) × Fin n)) =
      ofEquiv (readEq₁ (n := n)) := by
  rw [mul_ofEquiv]
  ext ⟨k, ⟨a, k'⟩, b⟩ ⟨⟨k₁, a₁⟩, ⟨k₂, b₂⟩⟩
  simp only [kroneckerMap_apply, readEq₁, Matrix.one_apply, Matrix.submatrix_apply, ofEquiv_apply,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.coe_fn_mk, id, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The second reordering of the total grade reader is two associators. -/
theorem readEq₂_eq :
    ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)).symm *
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
        ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n))) =
      ofEquiv (readEq₂ (n := n)) := by
  rw [ofEquiv_mul]
  ext ⟨⟨k₁, k₂⟩, ⟨a, b⟩⟩ ⟨k, ⟨k', a'⟩, b'⟩
  simp only [kroneckerMap_apply, readEq₂, Matrix.one_apply, Matrix.submatrix_apply, ofEquiv_apply,
    Equiv.prodAssoc_apply, Equiv.symm_symm, Equiv.coe_fn_mk, id, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The first reordering of the total grade reader carries Kronecker products. -/
theorem readEq₁_kronecker (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (E : Matrix (Fin n) (Fin n) ℂ) :
    ofEquiv (readEq₁ (n := n)) * ((A ⊗ₖ B) ⊗ₖ (C ⊗ₖ E)) = (A ⊗ₖ ((B ⊗ₖ C) ⊗ₖ E)) * ofEquiv (readEq₁ (n := n)) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨k, ⟨a, k'⟩, b⟩ ⟨⟨k₁, a₁⟩, ⟨k₂, b₂⟩⟩
  simp [kroneckerMap_apply, readEq₁, mul_assoc]

variable (D : TriangleData n) (C : CodeAtoms (Fin n))

/-- **The total grade reader of the pair, routed through the code range** Lemma 17.8: with the code projection on
the code legs, the reader of the pair is the grade readers of both strands, the second code leg passed back across
the first strand, and the group law, in the order of the routing diagram. -/
theorem routedReadX_host (PX : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (hnat : pairCrossM D * (codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C) * pairCrossM D) :
    (codePK C ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * ((codePK C ⊗ₖ PX) * readXM D C * PX) *
        (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) =
      (codePK C ⊗ₖ ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) * PX *
          ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) *
        ((codePK C * (codePK C * addM D * (codePK C ⊗ₖ codePK C)) * (codePK C ⊗ₖ codePK C)) ⊗ₖ
          ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
        ((ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)) *
              ((codePK C ⊗ₖ codePK C) ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))))ᴴ *
            (codePK C ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) *
              ((codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) *
            (codePK C ⊗ₖ ((((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C) *
                (pairCrossM D * (codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
                (codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
            (codePK C ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)) *
              (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ codePK C) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))ᴴ) *
            (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) ((Fin n × Fin n) × Fin n)) *
              ((codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ (codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))))) *
        (((codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ((codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * readAM C) *
            (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ
          ((codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ((codePK C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * readAM C) *
            (1 : Matrix (Fin n) (Fin n) ℂ))) *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * PX *
          (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) := by
  set I := (1 : Matrix (Fin n) (Fin n) ℂ) with hI
  set I2 := (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) with hI2
  set PK := codePK C with hPKdef
  set RA := readAM C with hRAdef
  set XC := pairCrossM D with hXCdef
  have hPK : PK * PK = PK := (codePK_proj C).idempotent
  have hPKh : PKᴴ = PK := (codePK_proj C).hermitian
  have hII : I ⊗ₖ I = I2 := Matrix.one_kronecker_one
  have hRA : (PK ⊗ₖ I) * RA = RA := by
    rw [hRAdef, readAM, ← Matrix.mul_assoc, ← mul_kronecker_mul, hPK, Matrix.mul_one]
  have hIh : Iᴴ = I := by rw [hI]; exact conjTranspose_one
  have hnatH : (PK ⊗ₖ I) * XCᴴ = XCᴴ * (I ⊗ₖ PK) := by
    have h := congrArg Matrix.conjTranspose hnat
    simp only [conjTranspose_mul, conjTranspose_kronecker, hIh, hPKh] at h
    exact h
  -- the trivial factors of the expansion
  have hA : (PK ⊗ₖ I) * ((PK ⊗ₖ I) * RA) * I = RA := by rw [hRA, hRA, Matrix.mul_one]
  have hX1 : I2 * PX * (I ⊗ₖ I) = PX := by rw [hII, Matrix.one_mul, Matrix.mul_one]
  have hX2 : (I ⊗ₖ I) * PX * I2 = PX := by rw [hII, Matrix.one_mul, Matrix.mul_one]
  have hAD : PK * (PK * addM D * (PK ⊗ₖ PK)) * (PK ⊗ₖ PK) = PK * addM D * (PK ⊗ₖ PK) := by
    simp only [← Matrix.mul_assoc]
    rw [hPK, Matrix.mul_assoc _ (PK ⊗ₖ PK) (PK ⊗ₖ PK), ← mul_kronecker_mul, hPK]
  have hB : ((I ⊗ₖ PK) * (XC * (PK ⊗ₖ I)) * (PK ⊗ₖ I))ᴴ = XCᴴ * (I ⊗ₖ PK) := by
    have e : (I ⊗ₖ PK) * (XC * (PK ⊗ₖ I)) * (PK ⊗ₖ I) = (I ⊗ₖ PK) * XC := by
      calc (I ⊗ₖ PK) * (XC * (PK ⊗ₖ I)) * (PK ⊗ₖ I) = (I ⊗ₖ PK) * (XC * ((PK ⊗ₖ I) * (PK ⊗ₖ I))) := by
            simp only [Matrix.mul_assoc]
        _ = (I ⊗ₖ PK) * ((I ⊗ₖ PK) * XC) := by rw [← mul_kronecker_mul, hPK, Matrix.mul_one, hnat]
        _ = (I ⊗ₖ PK) * XC := by rw [← Matrix.mul_assoc, ← mul_kronecker_mul, hPK, Matrix.mul_one]
    rw [e, conjTranspose_mul, conjTranspose_kronecker, hIh, hPKh]
  have h5 : (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)) *
      ((PK ⊗ₖ PK) ⊗ₖ (I ⊗ₖ I)))ᴴ =
      ((PK ⊗ₖ PK) ⊗ₖ I2) * ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)).symm := by
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_kronecker, hPKh,
      hIh, hII, ofEquiv_adj]
  have h2 : (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)) * ((I ⊗ₖ PK) ⊗ₖ I))ᴴ =
      ((I ⊗ₖ PK) ⊗ₖ I) * ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)).symm := by
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, hPKh, hIh, ofEquiv_adj]
  rw [hA, hX1, hX2, hAD, hB, h5, h2, hII]
  -- the left side: the code projection is absorbed
  have hL : (PK ⊗ₖ I2) * ((PK ⊗ₖ PX) * readXM D C * PX) * I2 = (PK ⊗ₖ PX) * readXM D C * PX := by
    rw [Matrix.mul_one, ← Matrix.mul_assoc (PK ⊗ₖ I2), ← Matrix.mul_assoc (PK ⊗ₖ I2), ← mul_kronecker_mul, hPK,
      Matrix.one_mul PX]
  -- the group law: its code projections move to the routing
  have hF : (PK ⊗ₖ PX) * ((PK * addM D * (PK ⊗ₖ PK)) ⊗ₖ I2) =
      (PK ⊗ₖ PX) * (addM D ⊗ₖ I2) * ((PK ⊗ₖ PK) ⊗ₖ I2) := by
    have l : (PK ⊗ₖ PX) * ((PK * addM D * (PK ⊗ₖ PK)) ⊗ₖ I2) = (PK * addM D * (PK ⊗ₖ PK)) ⊗ₖ PX := by
      rw [← mul_kronecker_mul, Matrix.mul_one PX]
      congr 1
      simp only [← Matrix.mul_assoc]
      rw [hPK]
    have r : (PK ⊗ₖ PX) * (addM D ⊗ₖ I2) * ((PK ⊗ₖ PK) ⊗ₖ I2) = (PK * addM D * (PK ⊗ₖ PK)) ⊗ₖ PX := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one PX, Matrix.mul_one PX]
    exact l.trans r.symm
  have hR : readXM D C = (addM D ⊗ₖ I2) * (ofEquiv (readEq₂ (n := n)) *
      ((I2 ⊗ₖ (XCᴴ ⊗ₖ I)) * (ofEquiv (readEq₁ (n := n)) * (RA ⊗ₖ RA)))) := rfl
  rw [hL, hF, hR]
  simp only [Matrix.mul_assoc]
  set V := (RA ⊗ₖ RA) * PX with hV
  -- the routing with the code projections on code legs read from the strands
  have hQV : ((PK ⊗ₖ I) ⊗ₖ (PK ⊗ₖ I)) * V = V := by
    rw [hV, ← Matrix.mul_assoc, ← mul_kronecker_mul, hRA]
  have hQ1 : ofEquiv (readEq₁ (n := n)) * (((PK ⊗ₖ I) ⊗ₖ (PK ⊗ₖ I)) * V) = ofEquiv (readEq₁ (n := n)) * V := by
    rw [hQV]
  have k2 : (PK ⊗ₖ (((I ⊗ₖ PK) ⊗ₖ I) * ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)).symm)) *
      (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) ((Fin n × Fin n) × Fin n)) * V) =
      ofEquiv (readEq₁ (n := n)) * V := by
    have e : PK ⊗ₖ (((I ⊗ₖ PK) ⊗ₖ I) * ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)).symm) =
        (PK ⊗ₖ ((I ⊗ₖ PK) ⊗ₖ I)) * (I2 ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)).symm) := by
      rw [← mul_kronecker_mul, Matrix.mul_one PK]
    rw [e, Matrix.mul_assoc (PK ⊗ₖ ((I ⊗ₖ PK) ⊗ₖ I)),
      ← Matrix.mul_assoc (I2 ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n)).symm), readEq₁_eq,
      ← Matrix.mul_assoc (PK ⊗ₖ ((I ⊗ₖ PK) ⊗ₖ I)), ← readEq₁_kronecker, Matrix.mul_assoc, hQV]
  have k3 : (PK ⊗ₖ ((XCᴴ * (I ⊗ₖ PK)) ⊗ₖ I)) * (ofEquiv (readEq₁ (n := n)) * V) =
      (I2 ⊗ₖ (XCᴴ ⊗ₖ I)) * (ofEquiv (readEq₁ (n := n)) * V) := by
    have e : PK ⊗ₖ ((XCᴴ * (I ⊗ₖ PK)) ⊗ₖ I) = (I2 ⊗ₖ (XCᴴ ⊗ₖ I)) * (PK ⊗ₖ ((I ⊗ₖ PK) ⊗ₖ I)) := by
      rw [← mul_kronecker_mul I2, ← mul_kronecker_mul XCᴴ, Matrix.one_mul PK, Matrix.mul_one I]
    rw [e, Matrix.mul_assoc (I2 ⊗ₖ (XCᴴ ⊗ₖ I)), ← Matrix.mul_assoc (PK ⊗ₖ ((I ⊗ₖ PK) ⊗ₖ I)),
      ← readEq₁_kronecker, Matrix.mul_assoc, hQV]
  have k4 : (PK ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) * ((PK ⊗ₖ I) ⊗ₖ I))) *
      ((I2 ⊗ₖ (XCᴴ ⊗ₖ I)) * (ofEquiv (readEq₁ (n := n)) * V)) =
      (I2 ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n))) *
        ((I2 ⊗ₖ (XCᴴ ⊗ₖ I)) * (ofEquiv (readEq₁ (n := n)) * V)) := by
    have e : PK ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) * ((PK ⊗ₖ I) ⊗ₖ I)) =
        (I2 ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n))) * (PK ⊗ₖ ((PK ⊗ₖ I) ⊗ₖ I)) := by
      rw [← mul_kronecker_mul, Matrix.one_mul PK]
    have e2 : (PK ⊗ₖ ((PK ⊗ₖ I) ⊗ₖ I)) * (I2 ⊗ₖ (XCᴴ ⊗ₖ I)) = PK ⊗ₖ ((XCᴴ * (I ⊗ₖ PK)) ⊗ₖ I) := by
      rw [← mul_kronecker_mul PK, ← mul_kronecker_mul (PK ⊗ₖ I), Matrix.mul_one PK, Matrix.mul_one I, hnatH]
    rw [e, Matrix.mul_assoc (I2 ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n))),
      ← Matrix.mul_assoc (PK ⊗ₖ ((PK ⊗ₖ I) ⊗ₖ I)), e2, k3]
  have hPP : ((PK ⊗ₖ PK) ⊗ₖ I2) * ((PK ⊗ₖ PK) ⊗ₖ I2) = (PK ⊗ₖ PK) ⊗ₖ I2 := by
    rw [← mul_kronecker_mul (PK ⊗ₖ PK), ← mul_kronecker_mul PK, hPK, Matrix.mul_one I2]
  have h4' : (PK ⊗ₖ I2) * ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) =
      ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) * ((PK ⊗ₖ I) ⊗ₖ I) := by
    rw [← hII]
    exact (SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker PK I I).symm
  rw [hQV, k2, k3, k4, ← Matrix.mul_assoc ((PK ⊗ₖ PK) ⊗ₖ I2) ((PK ⊗ₖ PK) ⊗ₖ I2), hPP,
    ← Matrix.mul_assoc ((PK ⊗ₖ PK) ⊗ₖ I2), ofEquiv_assoc_symm_kronecker,
    Matrix.mul_assoc (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)).symm),
    ← Matrix.mul_assoc (PK ⊗ₖ (PK ⊗ₖ I2)), ← mul_kronecker_mul PK, h4', Matrix.mul_one PK, k4,
    ← Matrix.mul_assoc (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)).symm),
    readEq₂_eq]

end Host

/-! ## The maps of the routing -/

/-- **The passage of the code past the strand**, as a generator: the braiding of the code range. -/
def passKAG : (statePalette P words).Gen (.tensor κ αA) (.tensor αA κ) :=
  ⟨stateCodePassMat P words αA, stateCodePassMat_mem P words αA⟩

/-- **The routed total grade reader of an odd strand**: into the pair, the grade readers of both strands, the
second code leg passed back across the first strand, the group law of the code, back from the pair. -/
def routedReadXDiag (o : Bool) :
    Diagram (statePalette P words).Gen (.letter (some (CompiledLetter.odd o)))
      (.tensor κ (.letter (some (CompiledLetter.odd o)))) :=
  .comp (.gen (pairOpenG P words o))
    (.comp (.tensor (.gen (statePaletteGen P words .readA)) (.gen (statePaletteGen P words .readA)))
      (.comp (GeneratedReading.routeDiag κ αA (.adjoint (.gen (passKAG P words))))
        (.comp (.tensor (.gen (statePaletteGen P words .kAdd)) (.id (.tensor αA αA)))
          (.tensor (.id κ) (.gen (pairCloseG P words o))))))

/-! ## The host values of the maps of the routing -/

/-- The chart of an odd strand in host coordinates. -/
abbrev hostChartX (o : Bool) : Matrix (Fin L.order × Fin L.order) (Fin L.order) ℂ :=
  iota P (some (CompiledLetter.odd o))

/-- The read projection of an odd strand in host coordinates: the range projection of its chart. -/
abbrev hostProjX (o : Bool) : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ :=
  hostChartX P o * (hostChartX P o)ᴴ

/-- The pair opening generator of an odd strand is its host projection. -/
theorem pairOpenG_val (o : Bool) : (pairOpenG P words o).1 = hostProjX P o :=
  rfl

/-- The pair closing generator of an odd strand is its host projection. -/
theorem pairCloseG_val (o : Bool) : (pairCloseG P words o).1 = hostProjX P o :=
  rfl

/-- The code projection on the first factor is absorbed by the atom reader. -/
theorem readAM_codePK : (codePK P.atoms ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) * readAM P.atoms =
    readAM P.atoms := by
  rw [readAM, ← Matrix.mul_assoc, ← mul_kronecker_mul, (codePK_proj P.atoms).idempotent, Matrix.mul_one]

/-- The atom reader generator of the state palette is the atom reader with the code projection on
    its first factor. -/
theorem statePaletteGen_readA_val :
    (statePaletteGen P words PalGen.readA).1 =
      (codePK P.atoms ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) * readAM P.atoms := by
  change expandGen P words PalGen.readA = _
  rw [expandGen_eq]
  refine (sandwich_one _ _ _ _ _ (by spread_one) (by spread_one)).trans ?_
  change ((Structural.codeIso P.atoms ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) *
      (Structural.codeIso P.atoms ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ))ᴴ) * readAM P.atoms *
      ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) * (1 : Matrix (Fin L.order) (Fin L.order) ℂ)ᴴ) = _
  simp only [kron_proj, conjTranspose_one, Matrix.mul_one]
  rfl

/-- The code addition generator of the state palette is the addition sandwiched between code
    projections. -/
theorem statePaletteGen_kAdd_val :
    (statePaletteGen P words PalGen.kAdd).1 =
      codePK P.atoms * addM P.tri * (codePK P.atoms ⊗ₖ codePK P.atoms) := by
  change expandGen P words PalGen.kAdd = _
  rw [expandGen_eq]
  refine (sandwich_one _ _ _ _ _ (by spread_one) (by spread_one)).trans ?_
  change (Structural.codeIso P.atoms * (Structural.codeIso P.atoms)ᴴ) * addM P.tri *
      ((Structural.codeIso P.atoms ⊗ₖ Structural.codeIso P.atoms) *
        (Structural.codeIso P.atoms ⊗ₖ Structural.codeIso P.atoms)ᴴ) = _
  rw [kron_proj]
  rfl

/-- The odd reader generator of the state palette. -/
theorem statePaletteGen_readX_val (o : Bool) :
    (statePaletteGen P words (PalGen.readX o)).1 =
      (codePK P.atoms ⊗ₖ hostProjX P o) * readXM P.tri P.atoms * hostProjX P o := by
  change expandGen P words (PalGen.readX o) = _
  rw [expandGen_eq]
  refine (sandwich_one _ _ _ _ _ (by spread_one) (by spread_one)).trans ?_
  cases o
  · change ((Structural.codeIso P.atoms ⊗ₖ hostChartX P false) *
        (Structural.codeIso P.atoms ⊗ₖ hostChartX P false)ᴴ) * readXM P.tri P.atoms * hostProjX P false = _
    rw [kron_proj]
    rfl
  · change ((Structural.codeIso P.atoms ⊗ₖ hostChartX P true) *
        (Structural.codeIso P.atoms ⊗ₖ hostChartX P true)ᴴ) * readXM P.tri P.atoms * hostProjX P true = _
    rw [kron_proj]
    rfl

/-- **The passage of the code past the strand is natural for the code projection.** -/
theorem pairCrossM_codePK :
    pairCrossM P.tri * (codePK P.atoms ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) =
      ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK P.atoms) * pairCrossM P.tri := by
  rw [pairCrossM_eq_crossing P.tri (codePK P.atoms)]
  exact (liftTypedFamily L P.hdiag P.scale P.frt).passage.natural_left
    (liftCodeOpeningInput L P.hdiag P.scale P.frt).code_mem (Word.letter ())

/-- The generator passing the code past the strand is the pair crossing with the code projection on
    its first factor. -/
theorem passKAG_val : (passKAG P words).1 =
    pairCrossM P.tri * (codePK P.atoms ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) := by
  rw [pairCrossM_eq_crossing P.tri (codePK P.atoms)]
  exact codePassK_eq (liftTypedFamily L P.hdiag P.scale P.frt) (liftCodeOpeningInput L P.hdiag P.scale P.frt)
    (Word.letter ())

/-- The reader of an odd strand has the same reading as its routed diagram through the pair. -/
theorem stateReadX_route (o : Bool) :
    (statePalette P words).read (statePaletteGen P words (.readX o)) =
      (statePalette P words).read' (routedReadXDiag P words o) := by
  apply stateExp_injective
  rw [stateExp_read]
  simp only [routedReadXDiag, GeneratedReading.routeDiag, stateExp_read'_gen, stateExp_read'_id,
    stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_adjoint, stateExp_read'_assoc, stateRange_tensor,
    stateRange_even, stateRange_odd, stateRange_none]
  rw [statePaletteGen_readX_val, statePaletteGen_readA_val, statePaletteGen_kAdd_val, passKAG_val, pairOpenG_val,
    pairCloseG_val]
  exact routedReadX_host P.tri P.atoms (hostProjX P o) (pairCrossM_codePK P)

end SymPlGH.Evaluation.Ordinary.Palette
