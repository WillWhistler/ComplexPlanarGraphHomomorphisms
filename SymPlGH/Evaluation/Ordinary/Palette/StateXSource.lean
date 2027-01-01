module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXLeftAct
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordX
public import SymPlGH.Evaluation.Ordinary.Palette.StateXSourceHost

/-!
# The source conjugates of the two actions of the strand on an odd strand

Lemma 17.20, the source relations of the two actions. In the palette with field lines on states the edge of an
odd strand expands to the source `U = S / s` between the charts (`stateExp_edgeDiagS`), and the crossing of the strand
past the odd strand is the cabled four-cycle of its realized words (`stateLetterCross`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- A triple Kronecker product of identities is the identity. -/
theorem one_kron_one₃ {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
    [DecidableEq c] [DecidableEq (a × b)] [DecidableEq ((a × b) × c)] :
    ((1 : Matrix a a ℂ) ⊗ₖ (1 : Matrix b b ℂ)) ⊗ₖ (1 : Matrix c c ℂ) = 1 := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The identities of the expansions of the coherence diagrams. -/
macro "spread_one'" : tactic =>
  `(tactic| first | spread_one | exact one_kron_one₃)

/-! ## The edge of an odd strand -/

/-- **The edge of an odd strand** as a generator between its right-nested words. -/
def edgeGenS (o : Bool) :
    (statePalette P words).Gen (.tensor (.letter (some (CompiledLetter.odd o))) .empty)
      (.tensor (.letter (some (CompiledLetter.odd o))) .empty) :=
  statePaletteGen P words (PalGen.role (.edge o) trivial)

/-- **The edge of an odd strand** as a diagram of the palette. -/
def edgeDiagS (o : Bool) :
    Diagram (statePalette P words).Gen (.letter (some (CompiledLetter.odd o)))
      (.letter (some (CompiledLetter.odd o))) :=
  .comp (.adjoint (.unitR _)) (.comp (.gen (edgeGenS P words o)) (.unitR _))

/-- The edge generator of an odd strand through the odd chart and the source matrix. -/
theorem edgeGenS_val (o : Bool) :
    (edgeGenS P words o).1 =
      (oddChartOf P o ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        (sourceMat P.tri).submatrix (Equiv.prodUnique (Fin L.order) Unit) (Equiv.prodUnique (Fin L.order) Unit) *
        (oddChartOf P o ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ := by
  change expandGen P words (PalGen.role (.edge o) trivial) = _
  rw [expandGen_eq]
  refine (sandwich_one' _ _ _ _ _ (by spread_one) (by spread_one)).trans ?_
  rw [read_edge P words o trivial]
  cases o <;> rfl

/-- The edge between right-nested words, regrouped by the unitors, is its compression. -/
theorem edge_reshape {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
    (S₁ S₂ : Matrix ((Fin n × Fin n) × Unit) ((Fin n × Fin n) × Unit) ℂ) (h₁ : S₁ = 1) (h₂ : S₂ = 1) :
    ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) *
        (S₁ * ((J ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
          V.submatrix (Equiv.prodUnique (Fin n) Unit) (Equiv.prodUnique (Fin n) Unit) *
          (J ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ) * S₂) *
      (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ = J * V * Jᴴ := by
  subst h₁ h₂
  rw [Matrix.one_mul, Matrix.mul_one]
  have e1 : ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) * (J ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      J * ofEquiv (Equiv.prodUnique (Fin n) Unit) :=
    SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_prodUnique_kronecker J
  have e2 : (J ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ * (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ =
      (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ * Jᴴ := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, e1]
  have e3 : ofEquiv (Equiv.prodUnique (Fin n) Unit) *
      V.submatrix (Equiv.prodUnique (Fin n) Unit) (Equiv.prodUnique (Fin n) Unit) *
      (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ = V := by
    rw [ofEquiv_adj, ofEquiv_mul, mul_ofEquiv]
    ext a b
    simp
  calc ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) *
        ((J ⊗ₖ (1 : Matrix Unit Unit ℂ)) * V.submatrix (Equiv.prodUnique (Fin n) Unit) (Equiv.prodUnique (Fin n) Unit) *
          (J ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ) * (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ
      = (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) * (J ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
          V.submatrix (Equiv.prodUnique (Fin n) Unit) (Equiv.prodUnique (Fin n) Unit) *
          ((J ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ * (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = J * (ofEquiv (Equiv.prodUnique (Fin n) Unit) *
          V.submatrix (Equiv.prodUnique (Fin n) Unit) (Equiv.prodUnique (Fin n) Unit) *
          (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ) * Jᴴ := by
        rw [e1, e2]
        simp only [Matrix.mul_assoc]
    _ = J * V * Jᴴ := by rw [e3]

/-- **The edge expands to the source `U = S / s` between the charts.** -/
theorem stateExp_edgeDiagS (o : Bool) :
    stateExp P words ((statePalette P words).read' (edgeDiagS P words o)) =
      oddChartOf P o * sourceMat P.tri * (oddChartOf P o)ᴴ := by
  simp only [edgeDiagS, stateExp_read'_comp, stateExp_read'_adjoint, stateExp_read'_unitR, stateExp_read'_gen,
    stateRange_tensor, stateRange_odd, stateRange_empty, Matrix.one_kronecker_one, Matrix.mul_one]
  rw [edgeGenS_val]
  exact edge_reshape (oddChartOf P o) (sourceMat P.tri) _ _ (by spread_one) (by spread_one)

/-! ## The crossing of the strand past an odd strand -/

/-- **The crossing of the strand past an odd strand** as a generator: the cabled four-cycle of the realized words. -/
def crossGenAX (o : Bool) :
    (statePalette P words).Gen (.tensor αA (.letter (some (CompiledLetter.odd o))))
      (.tensor (.letter (some (CompiledLetter.odd o))) αA) :=
  ⟨crossing (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms)) (letterWordL P (some CompiledLetter.even))
      (letterWordL P (some (CompiledLetter.odd o))),
    code_mem_ext P words (crossing_mem (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms))
      (fun ℓ ℓ' => structural_mem P.tri (codePK P.atoms) (structuralCross_mem P.tri ℓ ℓ'))
      (letterWordL P (some CompiledLetter.even)) (letterWordL P (some (CompiledLetter.odd o))))⟩

/-- The matrix of the crossing of the strand past an odd strand, typed by the coordinates of the pairs. -/
def crossMatAX (o : Bool) :
    Matrix ((Fin L.order × Fin L.order) × Fin L.order) (Fin L.order × (Fin L.order × Fin L.order)) ℂ :=
  (crossGenAX P words o).1

/-- **The crossing of the strand past `X` in the class coordinates of `X`**: `(j* ⊗ 1) c (1 ⊗ j)`. -/
def crossClassX (o : Bool) : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ :=
  ((oddChartOf P o)ᴴ ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) * crossMatAX P words o *
    ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ oddChartOf P o)

/-- **The source conjugate of the right action in class coordinates**: `U ρ (U* ⊗ 1) c̃`. -/
def sourceRightClass : Matrix (Fin L.order) (Fin L.order × Fin L.order) ℂ :=
  sourceMat P.tri * (classCopy (n := L.order))ᴴ * ((sourceMat P.tri)ᴴ ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) *
    crossClassX P words true

/-- **The source conjugate of the right action of `X` after the crossing** (Lemma 17.20): the read projection
on `X`, the crossing of the strand past `X`, the adjoint edge on `X`, the right action through the split, the edge. -/
def sourceRightDiag :
    Diagram (statePalette P words).Gen (.tensor αA (.letter (some (CompiledLetter.odd true))))
      (.letter (some (CompiledLetter.odd true))) :=
  .comp (.tensor (.id αA) (projDiagX P words true))
    (.comp (.gen (crossGenAX P words true))
      (.comp (.tensor (.adjoint (edgeDiagS P words true)) (.id αA))
        (.comp (.adjoint (splitDiagS P words true)) (edgeDiagS P words true))))

/-- The source conjugate in host coordinates: the compression of its class form by the chart. -/
theorem sourceRight_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1)
    (V : Matrix (Fin n) (Fin n) ℂ) (C0 : Matrix ((Fin n × Fin n) × Fin n) (Fin n × (Fin n × Fin n)) ℂ)
    (S₁ : Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) ℂ)
    (S₂ : Matrix (Fin n × (Fin n × Fin n)) (Fin n × (Fin n × Fin n)) ℂ)
    (T₀ T₁ T₂ T₃ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (hS₁ : S₁ = 1) (hS₂ : S₂ = 1) (hT₀ : T₀ = 1) (hT₁ : T₁ = 1) (hT₂ : T₂ = 1) (hT₃ : T₃ = 1) :
    J * V * Jᴴ * ((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ)ᴴ *
          ((J * V * Jᴴ)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (S₁ * C0 * S₂) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (T₀ * (J * Jᴴ) * T₁ * (T₂ * (J * Jᴴ) * T₃))) =
      J * (V * (classCopy (n := n))ᴴ * (Vᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        ((Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C0 * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J))) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ) := by
  subst hS₁ hS₂ hT₀ hT₁ hT₂ hT₃
  simp only [Matrix.one_mul, Matrix.mul_one]
  have e1 : ((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ)ᴴ =
      J * (classCopy (n := n))ᴴ * (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      Matrix.mul_assoc]
  have e2 : (J * V * Jᴴ)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) =
      (J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (Vᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
  have e3 : (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (J * Jᴴ * (J * Jᴴ)) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ) := by
    rw [show J * Jᴴ * (J * Jᴴ) = J * Jᴴ by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul],
      ← mul_kronecker_mul, Matrix.one_mul]
  have hJJ : ∀ {k : Type} (Y : Matrix (Fin n) k ℂ), Jᴴ * (J * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have hJJk : ∀ {k : Type} (Y : Matrix (Fin n × Fin n) k ℂ),
      (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, hJ, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]
  rw [e1, e2, e3]
  simp only [Matrix.mul_assoc, hJJ, hJJk]

/-- The state expansion of the right source diagram is the odd chart conjugate of the right source
    class map. -/
theorem stateExp_sourceRightDiag :
    stateExp P words ((statePalette P words).read' (sourceRightDiag P words)) =
      oddChartOf P true * sourceRightClass P words *
        ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (oddChartOf P true)ᴴ) := by
  simp only [sourceRightDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_gen, stateExp_edgeDiagS, stateExp_splitDiagS, projDiagX, stateRange_tensor, stateRange_even,
    stateRange_odd, pairOpenG_val', pairCloseG_val']
  exact sourceRight_host (oddChartOf P true) (oddChartOf_iso P true) (sourceMat P.tri) (crossGenAX P words true).1
    _ _ _ _ _ _ (by spread_one) (by spread_one) (by spread_one) (by spread_one) (by spread_one) (by spread_one)

/-! ## The plane construction of the diagonal -/

/-- **The cup of an odd strand with the strand input** as a generator between right-nested words. -/
def cupGenS :
    (statePalette P words).Gen (.tensor αA .empty)
      (.tensor (.letter (some (CompiledLetter.odd true)))
        (.tensor (.letter (some (CompiledLetter.odd false))) .empty)) :=
  statePaletteGen P words (PalGen.role (.cup true) trivial)

/-- The cup generator through the odd charts. -/
theorem cupGenS_val :
    (cupGenS P words).1 =
      (oddChartOf P true ⊗ₖ (oddChartOf P false ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
        (classCopy (n := L.order)).submatrix (pu (Fin L.order) (Fin L.order)) (Equiv.prodUnique (Fin L.order) Unit) *
        ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ := by
  change expandGen P words (PalGen.role (.cup true) trivial) = _
  rw [expandGen_eq]
  refine (sandwich_one' _ _ _ _ _ (by spread_one) (by spread_one)).trans ?_
  rw [read_cup P words true trivial]
  rfl

/-- **The cup of the odd strand with the strand input**, `A → X X̄`: `e_C ↦ j e_C ⊗ j̄ e_C`. -/
def cupADiag :
    Diagram (statePalette P words).Gen αA
      (.tensor (.letter (some (CompiledLetter.odd true))) (.letter (some (CompiledLetter.odd false)))) :=
  .comp (.adjoint (.unitR αA)) (.comp (.gen (cupGenS P words)) (.tensor (.id _) (.unitR _)))

/-- The cup between right-nested words, regrouped by the unitors, is the compressed COPY. -/
theorem cup_reshape {n : ℕ} (J J' : Matrix (Fin n × Fin n) (Fin n) ℂ)
    (T₀ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (T₁ : Matrix ((Fin n × Fin n) × Unit) ((Fin n × Fin n) × Unit) ℂ)
    (T₂ : Matrix ((Fin n × Fin n) × ((Fin n × Fin n) × Unit)) ((Fin n × Fin n) × ((Fin n × Fin n) × Unit)) ℂ)
    (T₃ T₄ T₅ : Matrix (Fin n × Unit) (Fin n × Unit) ℂ)
    (h₀ : T₀ = 1) (h₁ : T₁ = 1) (h₂ : T₂ = 1) (h₃ : T₃ = 1) (h₄ : T₄ = 1) (h₅ : T₅ = 1) :
    (T₀ ⊗ₖ (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) * T₁)) *
        (T₂ * ((J ⊗ₖ (J' ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
          (classCopy (n := n)).submatrix (pu (Fin n) (Fin n)) (Equiv.prodUnique (Fin n) Unit) * T₅ᴴ) * T₃) *
        (ofEquiv (Equiv.prodUnique (Fin n) Unit) * T₄)ᴴ =
      (J ⊗ₖ J') * classCopy (n := n) := by
  subst h₀ h₁ h₂ h₃ h₄ h₅
  simp only [Matrix.one_mul, Matrix.mul_one, conjTranspose_one]
  have e1 : ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit)) *
      (J ⊗ₖ (J' ⊗ₖ (1 : Matrix Unit Unit ℂ))) =
      (J ⊗ₖ J') * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n) Unit)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_prodUnique_kronecker]
  have e2 : ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n) Unit)) *
      (classCopy (n := n)).submatrix (pu (Fin n) (Fin n)) (Equiv.prodUnique (Fin n) Unit) =
      (classCopy (n := n)).submatrix id (Equiv.prodUnique (Fin n) Unit) := by
    ext ⟨a, b⟩ ⟨c, u⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]
    rw [Finset.sum_eq_single b (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp
  have e4 : (classCopy (n := n)).submatrix id (Equiv.prodUnique (Fin n) Unit) *
      (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ = classCopy (n := n) := by
    rw [ofEquiv_adj, mul_ofEquiv]
    ext p C
    simp
  calc ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit)) *
        ((J ⊗ₖ (J' ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
          (classCopy (n := n)).submatrix (pu (Fin n) (Fin n)) (Equiv.prodUnique (Fin n) Unit)) *
        (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ
      = (J ⊗ₖ J') * (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodUnique (Fin n) Unit)) *
          (classCopy (n := n)).submatrix (pu (Fin n) (Fin n)) (Equiv.prodUnique (Fin n) Unit)) *
          (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ := by
        rw [← Matrix.mul_assoc, e1, Matrix.mul_assoc (J ⊗ₖ J')]
    _ = (J ⊗ₖ J') * classCopy (n := n) := by rw [e2, Matrix.mul_assoc, e4]

/-- The state expansion of the strand cup diagram. -/
theorem stateExp_cupADiag :
    stateExp P words ((statePalette P words).read' (cupADiag P words)) =
      (oddChartOf P true ⊗ₖ oddChartOf P false) * classCopy (n := L.order) := by
  simp only [cupADiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_gen, stateExp_read'_unitR, stateRange_tensor, stateRange_even, stateRange_odd, stateRange_empty]
  rw [cupGenS_val]
  exact cup_reshape (oddChartOf P true) (oddChartOf P false) _ _ _ _ _ _ (by spread_one) (by spread_one)
    (by spread_one) (by spread_one) (by spread_one) (by spread_one)

/-- **The plane construction of the diagonal of a map `A ⊗ X → X`** (Lemma 17.20): the cup of the odd
strand beside the strand, the map on the strand and the first leg of the cup, the adjoint of the cup with the strand
input. -/
def planeRightDiag
    (F : Diagram (statePalette P words).Gen (.tensor αA (.letter (some (CompiledLetter.odd true))))
      (.letter (some (CompiledLetter.odd true)))) :
    Diagram (statePalette P words).Gen αA αA :=
  .comp (.adjoint (.unitR αA))
    (.comp (.tensor (.id αA) (.comp (.gen (unitAGen P words)) (cupADiag P words)))
      (.comp (.adjoint (.assoc αA _ _)) (.comp (.tensor F (.id _)) (.adjoint (cupADiag P words)))))

/-- The inverse associator moves a Kronecker product of three maps. -/
theorem assoc_adj_kronecker {α β γ α' β' γ' : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Fintype α'] [Fintype β'] [Fintype γ']
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ']
    (A : Matrix α' α ℂ) (B : Matrix β' β ℂ) (C : Matrix γ' γ ℂ) :
    (ofEquiv (Equiv.prodAssoc α' β' γ'))ᴴ * (A ⊗ₖ (B ⊗ₖ C)) =
      ((A ⊗ₖ B) ⊗ₖ C) * (ofEquiv (Equiv.prodAssoc α β γ))ᴴ := by
  rw [ofEquiv_adj, ofEquiv_adj, ofEquiv_mul, mul_ofEquiv]
  ext ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩
  simp [kroneckerMap_apply, mul_assoc]

/-- COPY applied to the unit vector is the pure class cup. -/
theorem classCopy_mul_unitMatrix {n : ℕ} : classCopy (n := n) * unitMatrix (n := n) = classDiag (n := n) := by
  ext ⟨a, b⟩ u
  rw [Matrix.mul_apply, Finset.sum_eq_single a (fun c _ hc => by
      simp only [classCopy, unitMatrix, mul_one]
      exact ite_eq_right fun h => hc h.1.symm)
    (fun h => absurd (Finset.mem_univ a) h)]
  simp only [classCopy, unitMatrix, classDiag, mul_one, true_and]
  by_cases h : b = a
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]

/-- The diagonal extracted by the plane construction, in class coordinates. -/
theorem plane_class {n : ℕ} (Fc : Matrix (Fin n) (Fin n × Fin n) ℂ) :
    (classCopy (n := n))ᴴ * ((Fc ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n) * unitMatrix (n := n))) *
          (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ))) =
      Matrix.of fun c b => Fc c (b, c) := by
  rw [classCopy_mul_unitMatrix, ofEquiv_adj, ofEquiv_adj, mul_ofEquiv, ofEquiv_mul]
  ext c b
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, classCopy, classDiag, Matrix.one_apply]
  rw [Finset.sum_eq_single c (fun x _ hx => Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hx h.1)
      (fun h => absurd (Finset.mem_univ c) h),
    Finset.sum_eq_single c (fun y _ hy => ite_eq_right fun h => hy h.2) (fun h => absurd (Finset.mem_univ c) h)]
  exact ite_eq_left ⟨rfl, rfl⟩

/-- The plane construction of the diagonal in host coordinates. -/
theorem plane_host {n : ℕ} (J J' : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1) (hJ' : J'ᴴ * J' = 1)
    (Fc : Matrix (Fin n) (Fin n × Fin n) ℂ)
    (T₀ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (T₁ : Matrix ((Fin n × (Fin n × Fin n)) × (Fin n × Fin n)) ((Fin n × (Fin n × Fin n)) × (Fin n × Fin n)) ℂ)
    (T₂ T₃ : Matrix (Fin n) (Fin n) ℂ) (T₄ : Matrix Unit Unit ℂ) (T₅ : Matrix (Fin n × Unit) (Fin n × Unit) ℂ)
    (h₀ : T₀ = 1) (h₁ : T₁ = 1) (h₂ : T₂ = 1) (h₃ : T₃ = 1) (h₄ : T₄ = 1) (h₅ : T₅ = 1) :
    ((J ⊗ₖ J') * classCopy (n := n))ᴴ * ((J * Fc * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ)) ⊗ₖ T₀) *
        (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n × Fin n)) * T₁)ᴴ *
        (T₂ ⊗ₖ ((J ⊗ₖ J') * classCopy (n := n) * (T₃ * unitMatrix (n := n) * T₄))) *
        (ofEquiv (Equiv.prodUnique (Fin n) Unit) * T₅)ᴴ =
      Matrix.of fun c b => Fc c (b, c) := by
  subst h₀ h₁ h₂ h₃ h₄ h₅
  simp only [Matrix.one_mul, Matrix.mul_one]
  have e3 : (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((J ⊗ₖ J') * classCopy (n := n) * unitMatrix (n := n)) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (J ⊗ₖ J')) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n) * unitMatrix (n := n))) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
  have r1 : ∀ {k : Type} (Y : Matrix ((Fin n × (Fin n × Fin n)) × (Fin n × Fin n)) k ℂ),
      (Jᴴ ⊗ₖ J'ᴴ) * (((J * (Fc * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ))) ⊗ₖ
        (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * Y) =
        ((Fc * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ)) ⊗ₖ J'ᴴ) * Y := by
    intro k Y
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul, Matrix.mul_one]
  have r2 : ∀ {k : Type} (Y : Matrix (Fin n × (Fin n × Fin n)) k ℂ),
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n × Fin n)))ᴴ *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (J ⊗ₖ J')) * Y) =
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J) ⊗ₖ J') *
          ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ * Y) := by
    intro k Y
    rw [← Matrix.mul_assoc, assoc_adj_kronecker, Matrix.mul_assoc]
  have r3 : ∀ {k : Type} (Y : Matrix ((Fin n × Fin n) × Fin n) k ℂ),
      ((Fc * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ)) ⊗ₖ J'ᴴ) *
        ((((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J) ⊗ₖ J') * Y) =
        (Fc ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * Y := by
    intro k Y
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, hJ', Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hJ,
      Matrix.one_kronecker_one, Matrix.mul_one]
  rw [e3, conjTranspose_mul, conjTranspose_kronecker]
  simp only [Matrix.mul_assoc]
  rw [r1, r2, r3]
  exact plane_class Fc

/-- A plane diagram reading a class map `Fc` on the right expands to the odd chart conjugate of
    `Fc`. -/
theorem stateExp_planeRightDiag
    (F : Diagram (statePalette P words).Gen (.tensor αA (.letter (some (CompiledLetter.odd true))))
      (.letter (some (CompiledLetter.odd true))))
    (Fc : Matrix (Fin L.order) (Fin L.order × Fin L.order) ℂ)
    (hF : stateExp P words ((statePalette P words).read' F) =
      oddChartOf P true * Fc * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ (oddChartOf P true)ᴴ)) :
    stateExp P words ((statePalette P words).read' (planeRightDiag P words F)) = Matrix.of fun c b => Fc c (b, c) := by
  simp only [planeRightDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_gen, stateExp_read'_unitR, stateExp_read'_assoc, stateRange_even, stateRange_odd,
    stateRange_empty, unitAGen_val, stateExp_cupADiag, hF]
  exact plane_host (oddChartOf P true) (oddChartOf P false) (oddChartOf_iso P true) (oddChartOf_iso P false) Fc
    _ _ _ _ _ _ (by spread_one') (by spread_one') (by spread_one') (by spread_one') (by spread_one') (by spread_one')

/-! ## The source relation on `X` as an identity of maps of the palette -/

/-- The host matrix of a map of the strand, typed by the class coordinates. -/
def hostA (f : (statePalette P words).homSpan αA αA) : Matrix (Fin L.order) (Fin L.order) ℂ :=
  stateExp P words f.1

/-- **The source conjugate of the right action of `X` after the crossing**, as a map of the palette. -/
def sourceRightH :
    (statePalette P words).homSpan (.tensor αA (.letter (some (CompiledLetter.odd true))))
      (.letter (some (CompiledLetter.odd true))) :=
  ⟨(statePalette P words).read' (sourceRightDiag P words), (statePalette P words).read_mem _⟩

/-- **The map `Ψ` of the source relation of the right action**: the diagonal of the source conjugate of the right
action of `X` after the crossing, by the plane construction. -/
def psiRightH : (statePalette P words).homSpan αA αA :=
  ⟨(statePalette P words).read' (planeRightDiag P words (sourceRightDiag P words)), (statePalette P words).read_mem _⟩

/-- The left action of the strand on an odd strand, as a map of the palette. -/
def leftActH (o : Bool) :
    (statePalette P words).homSpan (.tensor αA (.letter (some (CompiledLetter.odd o))))
      (.letter (some (CompiledLetter.odd o))) :=
  ⟨(statePalette P words).read' (leftActDiag P words o), (statePalette P words).read_mem _⟩

/-- The host form of the source relation of the right action on `X`: the diagonal source conjugate on the range of `Q`
is the left action of `Ψ Q`. -/
theorem sourceRight_palette_host {n : ℕ} (D : TriangleData n) (J : Matrix (Fin n × Fin n) (Fin n) ℂ)
    (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (S : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (hS : S = 1)
    (hblock : ∀ y x, fourBlock D y x * oddPassBlock C y x * Q = oddPassBlock C y x * Q) :
    J * (sourceMat D * (classCopy (n := n))ᴴ * ((sourceMat D)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ) * (Q ⊗ₖ S) =
      J * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ *
          (Matrix.of (fun c b => (sourceMat D * (classCopy (n := n))ᴴ *
            ((sourceMat D)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C) c (b, c)) ⊗ₖ S) * (Q ⊗ₖ S) := by
  subst hS
  set Fc := sourceMat D * (classCopy (n := n))ᴴ * ((sourceMat D)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C with hFc
  have hoff : ∀ l a x, l ≠ x → (Fc * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) l (a, x) = 0 :=
    fun l a x h => sourceRight_offDiag_core D C Q hblock l a x h
  have heq := eq_leftAct_of_offDiag (Fc * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) hoff
  have hΘ : Matrix.of (fun x a => (Fc * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) x (a, x)) =
      Matrix.of (fun c b => Fc c (b, c)) * Q := by
    ext x a
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hΘ] at heq
  have k1 : ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ) * (Q ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) =
      (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have k2 : ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ *
      (Matrix.of (fun c b => Fc c (b, c)) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
      (Q ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) =
      ((Matrix.of (fun c b => Fc c (b, c)) * Q) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
  calc J * Fc * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ) * (Q ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))
      = J * (Fc * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ) := by
        rw [Matrix.mul_assoc (J * Fc), k1]
        simp only [Matrix.mul_assoc]
    _ = J * (classCopy (n := n))ᴴ * ((Matrix.of (fun c b => Fc c (b, c)) * Q) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
          ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ) := by
        rw [heq]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ, k2]

/-- **The source relation on `X`** (Lemma 17.20), as an identity of maps of the palette: on the range of a map `Q`
of the strand on which the blocks of the crossing have their range in the four-cycle blocks (Lemma 17.7), the
source conjugate of the right action after the crossing is the left action of `Ψ`. -/
theorem sourceRight_palette (Q : (statePalette P words).homSpan αA αA)
    (hblock : ∀ y x, fourBlock P.tri y x * oddPassBlock (crossClassX P words true) y x * hostA P words Q =
      oddPassBlock (crossClassX P words true) y x * hostA P words Q) :
    hcomp P words (htens P words Q (hid P words (.letter (some (CompiledLetter.odd true))))) (sourceRightH P words) =
      hcomp P words (htens P words Q (hid P words (.letter (some (CompiledLetter.odd true)))))
        (hcomp P words (htens P words (psiRightH P words) (hid P words (.letter (some (CompiledLetter.odd true)))))
          (leftActH P words true)) := by
  apply Subtype.ext
  apply stateExp_injective
  change stateExp P words ((sourceRightH P words).1 * (Q.1 ⊗ₖ (1 : Mat (statePalette P words).dim _ _))) =
    stateExp P words ((leftActH P words true).1 *
      ((psiRightH P words).1 ⊗ₖ (1 : Mat (statePalette P words).dim _ _)) *
        (Q.1 ⊗ₖ (1 : Mat (statePalette P words).dim _ _)))
  rw [stateExp_mul, stateExp_mul, stateExp_mul, stateExp_kron, stateExp_kron, stateExp_one]
  simp only [sourceRightH, psiRightH, leftActH]
  rw [stateExp_sourceRightDiag, stateExp_planeRightDiag P words _ (sourceRightClass P words)
    (stateExp_sourceRightDiag P words), stateExp_leftActDiag]
  exact sourceRight_palette_host P.tri (oddChartOf P true) (crossClassX P words true) (hostA P words Q) _
    (stateRange_odd P words true) hblock

/-! ## The mirror on the dual strand -/

/-- **The source conjugate of the left action in class coordinates on the dual strand**: `U* λ (1 ⊗ U) c̃*`. -/
def sourceLeftClass : Matrix (Fin L.order) (Fin L.order × Fin L.order) ℂ :=
  (sourceMat P.tri)ᴴ * (classCopy (n := L.order))ᴴ * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ sourceMat P.tri) *
    (crossClassX P words false)ᴴ

/-- **The source conjugate of the left action of `X̄` after the inverse crossing** (Section 17): the read
projection on `X̄`, the adjoint crossing of the strand past `X̄`, the edge on `X̄`, the left action, the adjoint
edge. -/
def sourceLeftDiag :
    Diagram (statePalette P words).Gen (.tensor (.letter (some (CompiledLetter.odd false))) αA)
      (.letter (some (CompiledLetter.odd false))) :=
  .comp (.tensor (projDiagX P words false) (.id αA))
    (.comp (.adjoint (.gen (crossGenAX P words false)))
      (.comp (.tensor (.id αA) (edgeDiagS P words false))
        (.comp (leftActDiag P words false) (.adjoint (edgeDiagS P words false)))))

/-- The mirrored source conjugate in host coordinates: the compression of its class form by the chart. -/
theorem sourceLeft_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1)
    (V : Matrix (Fin n) (Fin n) ℂ) (C0 : Matrix ((Fin n × Fin n) × Fin n) (Fin n × (Fin n × Fin n)) ℂ)
    (S₁ : Matrix ((Fin n × Fin n) × Fin n) ((Fin n × Fin n) × Fin n) ℂ)
    (S₂ : Matrix (Fin n × (Fin n × Fin n)) (Fin n × (Fin n × Fin n)) ℂ)
    (T₀ T₁ T₂ T₃ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (hS₁ : S₁ = 1) (hS₂ : S₂ = 1) (hT₀ : T₀ = 1) (hT₁ : T₁ = 1) (hT₂ : T₂ = 1) (hT₃ : T₃ = 1) :
    (J * V * Jᴴ)ᴴ * (J * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J)ᴴ) *
          ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (J * V * Jᴴ)) * (S₁ * C0 * S₂)ᴴ *
        ((T₀ * (J * Jᴴ) * T₁ * (T₂ * (J * Jᴴ) * T₃)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      J * (Vᴴ * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V) *
        ((Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * C0 * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J))ᴴ) *
        (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  subst hS₁ hS₂ hT₀ hT₁ hT₂ hT₃
  simp only [Matrix.one_mul, Matrix.mul_one]
  have e0 : J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]
  have e1 : (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (J * V * Jᴴ) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ V) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  have e2 : (J * Jᴴ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) =
      (J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have hJJ : ∀ {k : Type} (Y : Matrix (Fin n) k ℂ), Jᴴ * (J * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have hJJk : ∀ {k : Type} (Y : Matrix (Fin n × Fin n) k ℂ),
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Jᴴ) * (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J) * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, hJ, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]
  rw [e0, e1, e2, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc, hJJ, hJJk]

/-- The state expansion of the left source diagram is the odd chart conjugate of the left source
    class map. -/
theorem stateExp_sourceLeftDiag :
    stateExp P words ((statePalette P words).read' (sourceLeftDiag P words)) =
      oddChartOf P false * sourceLeftClass P words *
        ((oddChartOf P false)ᴴ ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) := by
  simp only [sourceLeftDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_gen, stateExp_edgeDiagS, stateExp_leftActDiag, projDiagX, stateRange_tensor, stateRange_even,
    stateRange_odd, pairOpenG_val', pairCloseG_val']
  exact sourceLeft_host (oddChartOf P false) (oddChartOf_iso P false) (sourceMat P.tri) (crossGenAX P words false).1
    _ _ _ _ _ _ (by spread_one) (by spread_one) (by spread_one) (by spread_one) (by spread_one) (by spread_one)

/-- **The plane construction of the diagonal of a map `X̄ ⊗ A → X̄`**: the cup of the odd strand beside the strand, the
map on the second leg of the cup and the strand, the adjoint of the cup with the strand input. -/
def planeLeftDiag
    (G : Diagram (statePalette P words).Gen (.tensor (.letter (some (CompiledLetter.odd false))) αA)
      (.letter (some (CompiledLetter.odd false)))) :
    Diagram (statePalette P words).Gen αA αA :=
  .comp (.adjoint (.unitL αA))
    (.comp (.tensor (.comp (.gen (unitAGen P words)) (cupADiag P words)) (.id αA))
      (.comp (.assoc _ _ αA) (.comp (.tensor (.id _) G) (.adjoint (cupADiag P words)))))

/-- The diagonal extracted by the mirrored plane construction, in class coordinates. -/
theorem planeLeft_class {n : ℕ} (Gc : Matrix (Fin n) (Fin n × Fin n) ℂ) :
    (classCopy (n := n))ᴴ * (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Gc) *
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
        (((classCopy (n := n) * unitMatrix (n := n)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (ofEquiv (Equiv.uniqueProd (Fin n) Unit))ᴴ))) =
      Matrix.of fun y b => Gc y (y, b) := by
  rw [classCopy_mul_unitMatrix, ofEquiv_adj, mul_ofEquiv, ofEquiv_mul]
  ext y b
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, classCopy, classDiag, Matrix.one_apply]
  rw [Finset.sum_eq_single y (fun x _ hx => Finset.sum_eq_zero fun z _ => ite_eq_right fun h => hx h.1)
      (fun h => absurd (Finset.mem_univ y) h),
    Finset.sum_eq_single y (fun z _ hz => ite_eq_right fun h => hz h.2) (fun h => absurd (Finset.mem_univ y) h)]
  exact ite_eq_left ⟨rfl, rfl⟩

/-- The mirrored plane construction of the diagonal in host coordinates. -/
theorem planeLeft_host {n : ℕ} (J J' : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1) (hJ' : J'ᴴ * J' = 1)
    (Gc : Matrix (Fin n) (Fin n × Fin n) ℂ)
    (T₀ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (T₁ : Matrix (((Fin n × Fin n) × (Fin n × Fin n)) × Fin n) (((Fin n × Fin n) × (Fin n × Fin n)) × Fin n) ℂ)
    (T₂ : Matrix (Fin n) (Fin n) ℂ) (T₃ : Matrix Unit Unit ℂ) (T₄ : Matrix (Fin n) (Fin n) ℂ)
    (T₅ : Matrix (Unit × Fin n) (Unit × Fin n) ℂ)
    (h₀ : T₀ = 1) (h₁ : T₁ = 1) (h₂ : T₂ = 1) (h₃ : T₃ = 1) (h₄ : T₄ = 1) (h₅ : T₅ = 1) :
    ((J ⊗ₖ J') * classCopy (n := n))ᴴ * (T₀ ⊗ₖ (J' * Gc * (J'ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) *
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)) * T₁) *
        (((J ⊗ₖ J') * classCopy (n := n) * (T₂ * unitMatrix (n := n) * T₃)) ⊗ₖ T₄) *
        (ofEquiv (Equiv.uniqueProd (Fin n) Unit) * T₅)ᴴ =
      Matrix.of fun y b => Gc y (y, b) := by
  subst h₀ h₁ h₂ h₃ h₄ h₅
  simp only [Matrix.one_mul, Matrix.mul_one]
  have e3 : ((J ⊗ₖ J') * classCopy (n := n) * unitMatrix (n := n)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) =
      ((J ⊗ₖ J') ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        ((classCopy (n := n) * unitMatrix (n := n)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
  have r1 : ∀ {k : Type} (Y : Matrix ((Fin n × Fin n) × ((Fin n × Fin n) × Fin n)) k ℂ),
      (Jᴴ ⊗ₖ J'ᴴ) * (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
        (J' * (Gc * (J'ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))))) * Y) =
        (Jᴴ ⊗ₖ (Gc * (J'ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) * Y := by
    intro k Y
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, ← Matrix.mul_assoc J'ᴴ J', hJ', Matrix.one_mul, Matrix.mul_one]
  have r2 : ∀ {k : Type} (Y : Matrix ((Fin n × Fin n) × Fin n) k ℂ),
      ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)) *
        (((J ⊗ₖ J') ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * Y) =
        (J ⊗ₖ (J' ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) * (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) * Y) := by
    intro k Y
    rw [← Matrix.mul_assoc, SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker, Matrix.mul_assoc]
  have r3 : ∀ {k : Type} (Y : Matrix (Fin n × (Fin n × Fin n)) k ℂ),
      (Jᴴ ⊗ₖ (Gc * (J'ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) * ((J ⊗ₖ (J' ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) * Y) =
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Gc) * Y := by
    intro k Y
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, hJ, Matrix.mul_assoc, ← mul_kronecker_mul, hJ', Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.mul_one]
  rw [e3, conjTranspose_mul, conjTranspose_kronecker]
  simp only [Matrix.mul_assoc]
  rw [r1, r2, r3]
  exact planeLeft_class Gc

/-- A plane diagram reading a class map `Gc` on the left expands to the odd chart conjugate of
    `Gc`. -/
theorem stateExp_planeLeftDiag
    (G : Diagram (statePalette P words).Gen (.tensor (.letter (some (CompiledLetter.odd false))) αA)
      (.letter (some (CompiledLetter.odd false))))
    (Gc : Matrix (Fin L.order) (Fin L.order × Fin L.order) ℂ)
    (hG : stateExp P words ((statePalette P words).read' G) =
      oddChartOf P false * Gc * ((oddChartOf P false)ᴴ ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ))) :
    stateExp P words ((statePalette P words).read' (planeLeftDiag P words G)) = Matrix.of fun y b => Gc y (y, b) := by
  simp only [planeLeftDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_gen, stateExp_read'_unitL, stateExp_read'_assoc, stateRange_even, stateRange_odd,
    stateRange_empty, unitAGen_val, stateExp_cupADiag, hG]
  exact planeLeft_host (oddChartOf P true) (oddChartOf P false) (oddChartOf_iso P true) (oddChartOf_iso P false) Gc
    _ _ _ _ _ _ (by spread_one') (by spread_one') (by spread_one') (by spread_one') (by spread_one') (by spread_one')

/-! ## The edge is unitary on the range of the read projection -/

/-- The host form of the edge followed by its adjoint. -/
theorem edge_unit_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1)
    (V : Matrix (Fin n) (Fin n) ℂ) (hV : Vᴴ * V = 1) (T₀ T₁ T₂ T₃ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (h₀ : T₀ = 1) (h₁ : T₁ = 1) (h₂ : T₂ = 1) (h₃ : T₃ = 1) :
    (J * V * Jᴴ)ᴴ * (J * V * Jᴴ) = T₀ * (J * Jᴴ) * T₁ * (T₂ * (J * Jᴴ) * T₃) := by
  subst h₀ h₁ h₂ h₃
  simp only [Matrix.one_mul, Matrix.mul_one]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul,
    ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]

/-- The edge followed by its adjoint reads as the pair projection. -/
theorem edgeUnit_route (o : Bool) :
    (statePalette P words).read' (.comp (edgeDiagS P words o) (.adjoint (edgeDiagS P words o))) =
      (statePalette P words).read' (projDiagX P words o) := by
  apply stateExp_injective
  simp only [stateExp_read'_comp, stateExp_read'_adjoint, stateExp_edgeDiagS, projDiagX, stateExp_read'_gen,
    stateRange_tensor, stateRange_even, stateRange_odd, pairOpenG_val', pairCloseG_val']
  exact edge_unit_host (oddChartOf P o) (oddChartOf_iso P o) (sourceMat P.tri) (sourceMat_conjTranspose_mul P.tri)
    _ _ _ _ (by spread_one) (by spread_one) (by spread_one) (by spread_one)

/-- The host form of the adjoint edge followed by the edge. -/
theorem edge_unit'_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1)
    (V : Matrix (Fin n) (Fin n) ℂ) (hV : V * Vᴴ = 1) (T₀ T₁ T₂ T₃ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (h₀ : T₀ = 1) (h₁ : T₁ = 1) (h₂ : T₂ = 1) (h₃ : T₃ = 1) :
    (J * V * Jᴴ) * (J * V * Jᴴ)ᴴ = T₀ * (J * Jᴴ) * T₁ * (T₂ * (J * Jᴴ) * T₃) := by
  subst h₀ h₁ h₂ h₃
  simp only [Matrix.one_mul, Matrix.mul_one]
  have hl : (J * V * Jᴴ) * (J * V * Jᴴ)ᴴ = J * Jᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul, ← Matrix.mul_assoc V Vᴴ, hV, Matrix.one_mul]
  have hr : J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]
  rw [hl, hr]

/-- A map absorbing the read projection on its input absorbs its expansion. -/
theorem proj_absorb_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ)
    (Wm : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (hW : Wm * (J * Jᴴ) = Wm)
    (T₀ T₁ T₂ T₃ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (h₀ : T₀ = 1) (h₁ : T₁ = 1) (h₂ : T₂ = 1) (h₃ : T₃ = 1) :
    Wm * (T₀ * (J * Jᴴ) * T₁ * (T₂ * (J * Jᴴ) * T₃)) = Wm := by
  subst h₀ h₁ h₂ h₃
  simp only [Matrix.one_mul, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hW, hW]

/-- The host form of the pair projection followed by the edge. -/
theorem edge_proj_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1)
    (V : Matrix (Fin n) (Fin n) ℂ) : J * V * Jᴴ * (J * Jᴴ) = J * V * Jᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]

/-- The adjoint edge followed by the edge reads as the pair projection. -/
theorem edgeUnit'_route (o : Bool) :
    (statePalette P words).read' (.comp (.adjoint (edgeDiagS P words o)) (edgeDiagS P words o)) =
      (statePalette P words).read' (projDiagX P words o) := by
  apply stateExp_injective
  simp only [stateExp_read'_comp, stateExp_read'_adjoint, stateExp_edgeDiagS, projDiagX, stateExp_read'_gen,
    stateRange_tensor, stateRange_even, stateRange_odd, pairOpenG_val', pairCloseG_val']
  exact edge_unit'_host (oddChartOf P o) (oddChartOf_iso P o) (sourceMat P.tri) (sourceMat_mul_conjTranspose P.tri)
    _ _ _ _ (by spread_one) (by spread_one) (by spread_one) (by spread_one)

/-- The pair projection followed by the edge reads as the edge. -/
theorem projEdge_route (o : Bool) :
    (statePalette P words).read' (.comp (projDiagX P words o) (edgeDiagS P words o)) =
      (statePalette P words).read' (edgeDiagS P words o) := by
  apply stateExp_injective
  simp only [stateExp_read'_comp, stateExp_edgeDiagS, projDiagX, stateExp_read'_gen, stateRange_tensor,
    stateRange_even, stateRange_odd, pairOpenG_val', pairCloseG_val']
  exact proj_absorb_host (oddChartOf P o) _ (edge_proj_host (oddChartOf P o) (oddChartOf_iso P o) (sourceMat P.tri))
    _ _ _ _ (by spread_one) (by spread_one) (by spread_one) (by spread_one)

/-- The pair projection followed by the adjoint edge reads as the adjoint edge. -/
theorem projEdgeAdj_route (o : Bool) :
    (statePalette P words).read' (.comp (projDiagX P words o) (.adjoint (edgeDiagS P words o))) =
      (statePalette P words).read' (.adjoint (edgeDiagS P words o)) := by
  apply stateExp_injective
  simp only [stateExp_read'_comp, stateExp_read'_adjoint, stateExp_edgeDiagS, projDiagX, stateExp_read'_gen,
    stateRange_tensor, stateRange_even, stateRange_odd, pairOpenG_val', pairCloseG_val']
  have h := edge_proj_host (oddChartOf P o) (oddChartOf_iso P o) (sourceMat P.tri)ᴴ
  rw [show oddChartOf P o * (sourceMat P.tri)ᴴ * (oddChartOf P o)ᴴ =
      (oddChartOf P o * sourceMat P.tri * (oddChartOf P o)ᴴ)ᴴ by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]] at h
  exact proj_absorb_host (oddChartOf P o) _ h _ _ _ _ (by spread_one) (by spread_one) (by spread_one) (by spread_one)

/-! ## The source relation on `X̄` as an identity of maps of the palette -/

/-- **The source conjugate of the left action of `X̄` after the inverse crossing**, as a map of the palette. -/
def sourceLeftH :
    (statePalette P words).homSpan (.tensor (.letter (some (CompiledLetter.odd false))) αA)
      (.letter (some (CompiledLetter.odd false))) :=
  ⟨(statePalette P words).read' (sourceLeftDiag P words), (statePalette P words).read_mem _⟩

/-- **The map `Φ` of the source relation of the left action on `X̄`**: the diagonal of the source conjugate of its
left action after the inverse crossing, by the mirrored plane construction. -/
def phiLeftH : (statePalette P words).homSpan αA αA :=
  ⟨(statePalette P words).read' (planeLeftDiag P words (sourceLeftDiag P words)), (statePalette P words).read_mem _⟩

/-- The right action of the strand on an odd strand through the split, as a map of the palette. -/
def rightActH (o : Bool) :
    (statePalette P words).homSpan (.tensor (.letter (some (CompiledLetter.odd o))) αA)
      (.letter (some (CompiledLetter.odd o))) :=
  ⟨(statePalette P words).read' (.adjoint (splitDiagS P words o)), (statePalette P words).read_mem _⟩

/-- The host form of the source relation of the left action on `X̄`: the diagonal source conjugate on the range of `Q`
is the right action of `Φ Q`. -/
theorem sourceLeft_palette_host {n : ℕ} (D : TriangleData n) (J : Matrix (Fin n × Fin n) (Fin n) ℂ)
    (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (S : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (hS : S = 1)
    (hblock : ∀ y x, fourBlock D y x * (oddPassBlock C y x)ᴴ * Q = (oddPassBlock C y x)ᴴ * Q) :
    J * ((sourceMat D)ᴴ * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sourceMat D) * Cᴴ) *
        (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (S ⊗ₖ Q) =
      ((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ)ᴴ *
          (S ⊗ₖ Matrix.of (fun y b => ((sourceMat D)ᴴ * (classCopy (n := n))ᴴ *
            ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sourceMat D) * Cᴴ) y (y, b))) * (S ⊗ₖ Q) := by
  subst hS
  set Gc := (sourceMat D)ᴴ * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ sourceMat D) * Cᴴ with hGc
  have hoff : ∀ l y b, l ≠ y → (Gc * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q)) l (y, b) = 0 :=
    fun l y b h => sourceLeft_offDiag D C Q hblock l y b h
  have heq := eq_rightAct_of_offDiag (Gc * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q)) hoff
  have hΘ : Matrix.of (fun y b => (Gc * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q)) y (y, b)) =
      Matrix.of (fun y b => Gc y (y, b)) * Q := by
    ext y b
    rw [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
    rw [Finset.sum_eq_single y (fun x _ hx => Finset.sum_eq_zero fun z _ => by
        rw [kroneckerMap_apply, Matrix.one_apply_ne hx, zero_mul, mul_zero])
      (fun h => absurd (Finset.mem_univ y) h)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.of_apply]
  rw [hΘ] at heq
  have k1 : (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ Q) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q) * (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
  have k2 : ((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ)ᴴ =
      J * (classCopy (n := n))ᴴ * (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      Matrix.mul_assoc]
  have k3 : (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ Matrix.of (fun y b => Gc y (y, b))) *
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ Q) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (Matrix.of (fun y b => Gc y (y, b)) * Q)) *
        (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
  rw [k2]
  calc J * Gc * (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ Q)
      = J * (Gc * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q)) * (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        rw [Matrix.mul_assoc (J * Gc), k1]
        simp only [Matrix.mul_assoc]
    _ = J * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (Matrix.of (fun y b => Gc y (y, b)) * Q)) *
          (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        rw [heq]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Jᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)), k3]

/-- **The source relation on `X̄`** (Lemma 17.20), as an identity of maps of the palette: on the range of a map `Q`
of the strand on which the adjoint blocks of the crossing have their range in the four-cycle blocks (Lemma
17.7), the source conjugate of the left action after the inverse crossing is the right action of `Φ`. -/
theorem sourceLeft_palette (Q : (statePalette P words).homSpan αA αA)
    (hblock : ∀ y x, fourBlock P.tri y x * (oddPassBlock (crossClassX P words false) y x)ᴴ * hostA P words Q =
      (oddPassBlock (crossClassX P words false) y x)ᴴ * hostA P words Q) :
    hcomp P words (htens P words (hid P words (.letter (some (CompiledLetter.odd false)))) Q) (sourceLeftH P words) =
      hcomp P words (htens P words (hid P words (.letter (some (CompiledLetter.odd false)))) Q)
        (hcomp P words (htens P words (hid P words (.letter (some (CompiledLetter.odd false)))) (phiLeftH P words))
          (rightActH P words false)) := by
  apply Subtype.ext
  apply stateExp_injective
  change stateExp P words ((sourceLeftH P words).1 * ((1 : Mat (statePalette P words).dim _ _) ⊗ₖ Q.1)) =
    stateExp P words ((rightActH P words false).1 *
      ((1 : Mat (statePalette P words).dim _ _) ⊗ₖ (phiLeftH P words).1) *
        ((1 : Mat (statePalette P words).dim _ _) ⊗ₖ Q.1))
  rw [stateExp_mul, stateExp_mul, stateExp_mul, stateExp_kron, stateExp_kron, stateExp_one]
  simp only [sourceLeftH, phiLeftH, rightActH]
  rw [stateExp_sourceLeftDiag, stateExp_planeLeftDiag P words _ (sourceLeftClass P words)
    (stateExp_sourceLeftDiag P words), stateExp_read'_adjoint, stateExp_splitDiagS]
  exact sourceLeft_palette_host P.tri (oddChartOf P false) (crossClassX P words false) (hostA P words Q) _
    (stateRange_odd P words false) hblock

/-! ## The crossing is unitary -/

/-- An isometry sandwiched by identities is an isometry. -/
theorem isometry_sandwich {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (g : Matrix a b ℂ)
    (hg : gᴴ * g = 1) (S₁ : Matrix a a ℂ) (S₂ S₃ : Matrix b b ℂ) (h₁ : S₁ = 1) (h₂ : S₂ = 1) (h₃ : S₃ = 1) :
    (S₁ * g * S₂)ᴴ * (S₁ * g * S₂) = S₃ := by
  subst h₁ h₂ h₃
  rw [Matrix.one_mul, Matrix.mul_one, hg]

/-- **The crossing of the strand past an odd strand is an isometry** in the palette. -/
theorem crossGenAX_isometry (o : Bool) :
    ((statePalette P words).read (crossGenAX P words o))ᴴ * (statePalette P words).read (crossGenAX P words o) = 1 := by
  apply stateExp_injective
  rw [stateExp_mul, stateExp_conjTranspose, stateExp_read, stateExp_one, stateRange_tensor, stateRange_tensor,
    stateRange_even, stateRange_odd]
  have hc : ((crossGenAX P words o).1)ᴴ * (crossGenAX P words o).1 = 1 :=
    cable_unitary (c := fun ℓ' => codeCross P.tri (codePK P.atoms) () ℓ') (fun _ => fourCycle_unitary P.tri)
      (letterWordL P (some (CompiledLetter.odd o)))
  exact isometry_sandwich _ hc _ _ _ (by spread_one) (by spread_one) (by spread_one)

end SymPlGH.Evaluation.Ordinary.Palette
