module

public import SymPlGH.Evaluation.Ordinary.Palette.StateAExchange
public import SymPlGH.Evaluation.Ordinary.Palette.StateXEdgePair
public import SymPlGH.Evaluation.Ordinary.Palette.StateXGradedPair
public import SymPlGH.Evaluation.Ordinary.Palette.StateXNeutralRight
public import SymPlGH.Evaluation.Ordinary.Palette.StateXComponents

@[expose] public section

attribute [local simp] Function.swap

/-!
# The total grade reader of an odd strand commutes with the edge

Theorem 17.23 (the host product respects total grade, its crossing exchanging the two structural grades; `E_k`
commutes with `U` and `U*`, by the same argument with `T* vec(U) = R* Ω_A`, of total grade zero). At
every reading of the palette with field lines on states:

* the palette exchanges of the grade reader (`exchL_route`, `exchR_route`) read as the exchanges of the readers
  (`exchL_read`, `exchR_read`); pinned at an opened point, through the literal passage of the code on both sides
  (`codePassR_pt`, from the completeness and orthonormality of the opened points, and `passBackR_pt`), the crossing of
  the strand past the strand exchanges the two pinned grade readers (`pin_crossAR`);
* the edge of an odd strand passes the read projections of its pair as the scale times the product on the pair
  (`edgeReadX_pairOpenR`, `pairCloseR_edgeReadX` and their adjoints), left multiplication by `R* Ω_A` in
  `(μ ⊗ μ)(1 ⊗ R* ⊗ 1)` on `X` (`edgePairR_true`) and right multiplication by `Ω_A` in `(μ ⊗ μ)(1 ⊗ R ⊗ 1)` on the dual
  (`edgePairR_false`);
* these multiplications preserve the total grade (`pairLeftMul_totalPres`, `pairRightMul_totalPres`), so the routed
  total grade reader commutes with the edge and with its adjoint (`pinned_readX_comm_edgeReadX`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "κ" => (Word.letter (none : PLetter L.period))

section Reading

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- The adjoint of the inverse associator is the associator. -/
theorem dagger_associator_inv (X Y Z : Q) : d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← d.adjoint_associator, d.adjoint_adjoint]

/-- **The crossing of the strand past the strand** at a reading. -/
def crossAR : R.w αA ⊗ R.w αA ⟶ R.w αA ⊗ R.w αA :=
  (R.e αA αA).inv ≫ R.G (stateGenH P words (crossAAGen P words)) ≫ (R.e αA αA).hom

/-- **The grade reader of the strand** at a reading, `A → K ⊗ A`. -/
def readAR : R.w αA ⟶ R.w κ ⊗ R.w αA := R.G (stateReadA P words) ≫ (R.e κ αA).hom

/-- **The passage of the code past the strand** at a reading. -/
def codePassR : R.w κ ⊗ R.w αA ⟶ R.w αA ⊗ R.w κ :=
  (R.e κ αA).inv ≫ R.G (stateCodePassage P words αA) ≫ (R.e αA κ).hom

/-- **The reader of the first strand passed across the second**, at a reading. -/
theorem exchL_read :
    (readAR P words R ▷ R.w αA) ≫ (α_ _ _ _).hom ≫ (R.w κ ◁ crossAR P words R) ≫ (α_ _ _ _).inv ≫
        (codePassR P words R ▷ R.w αA) ≫ (α_ _ _ _).hom =
      crossAR P words R ≫ (R.w αA ◁ readAR P words R) := by
  have h := diag_eq_of_read' P words R (exchL_route P words)
  simp only [exchLDiag, crossReadRDiag, GeneratedReading.diag, d.adjoint_comp, R.e_unitary, adjoint_e_inv P words R,
    d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc, tensorHom_id, id_tensorHom] at h
  rw [← cancel_epi (R.e αA αA).hom, ← cancel_mono ((R.w αA ◁ (R.e κ αA).inv) ≫ (R.e αA (.tensor κ αA)).inv)]
  simp only [readAR, crossAR, codePassR, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_hom_inv_assoc,
    MonoidalCategory.hom_inv_whiskerRight_assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc,
    MonoidalCategory.inv_hom_whiskerRight_assoc]
  exact h

/-- **The reader of the second strand passed across the first**, at a reading. -/
theorem exchR_read :
    (R.w αA ◁ readAR P words R) ≫ (α_ _ _ _).inv ≫ (d.adjoint (codePassR P words R) ▷ R.w αA) ≫ (α_ _ _ _).hom ≫
        (R.w κ ◁ crossAR P words R) ≫ (α_ _ _ _).inv =
      crossAR P words R ≫ (readAR P words R ▷ R.w αA) := by
  have h := diag_eq_of_read' P words R (exchR_route P words)
  simp only [exchRDiag, crossReadLDiag, GeneratedReading.diag, d.adjoint_comp, R.e_unitary, adjoint_e_inv P words R,
    d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc, tensorHom_id, id_tensorHom, dagger_associator_inv] at h
  rw [← cancel_epi (R.e αA αA).hom, ← cancel_mono (((R.e κ αA).inv ▷ R.w αA) ≫ (R.e (.tensor κ αA) αA).inv)]
  simp only [readAR, crossAR, codePassR, d.adjoint_comp, R.e_unitary, adjoint_e_inv P words R, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_hom_inv_assoc, MonoidalCategory.hom_inv_whiskerRight_assoc,
    MonoidalCategory.whiskerLeft_inv_hom_assoc, MonoidalCategory.inv_hom_whiskerRight_assoc]
  exact h

/-- The adjoint of the code passage is the passage back. -/
theorem adjoint_codePassR : d.adjoint (codePassR P words R) = passBackR P words R := by
  rw [codePassR, passBackR, d.adjoint_comp, d.adjoint_comp, R.e_unitary, adjoint_e_inv P words R, Category.assoc]

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D)

/-- **The passage of the code past the strand is literal on its output** at every opened point, when the opened points
pass it literally on its input: by the completeness and the orthonormality of the opened points. -/
theorem codePassR_pt (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) (j : Fin D) :
    codePassR P words R ≫ (R.w αA ◁ d.adjoint (O.pt j)) =
      (d.adjoint (O.pt j) ▷ R.w αA) ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  have hp : ∀ i, (O.pt i ▷ R.w αA) ≫ codePassR P words R = (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w αA ◁ O.pt i) :=
    fun i => hpass i
  calc codePassR P words R ≫ (R.w αA ◁ d.adjoint (O.pt j))
      = ((∑ i, d.adjoint (O.pt i) ≫ O.pt i) ▷ R.w αA) ≫ codePassR P words R ≫ (R.w αA ◁ d.adjoint (O.pt j)) := by
        rw [O.complete, id_whiskerRight, Category.id_comp]
    _ = ∑ i, (d.adjoint (O.pt i) ▷ R.w αA) ≫ ((O.pt i ▷ R.w αA) ≫ codePassR P words R) ≫
          (R.w αA ◁ d.adjoint (O.pt j)) := by
        rw [sum_whiskerRight, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [comp_whiskerRight]
        simp only [Category.assoc]
    _ = ∑ i, (d.adjoint (O.pt i) ▷ R.w αA) ≫ (λ_ _).hom ≫ (ρ_ _).inv ≫
          (R.w αA ◁ (O.pt i ≫ d.adjoint (O.pt j))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hp i]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    _ = (d.adjoint (O.pt j) ▷ R.w αA) ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
        rw [Finset.sum_eq_single j]
        · rw [O.orth j j]
          simp
        · intro i _ hij
          rw [O.orth j i]
          simp [Ne.symm hij]
        · intro hj
          exact absurd (Finset.mem_univ j) hj

/-- The pinned atom reader at tag `t` is the atom reader, followed by the adjoint of the `t`-th
    point and the left unitor. -/
theorem pinned_readAR (t : Fin D) :
    R.pinned O (stateReadA P words) t = readAR P words R ≫ (d.adjoint (O.pt t) ▷ R.w αA) ≫ (λ_ _).hom := by
  unfold GeneratedReading.pinned readAR
  simp only [Category.assoc]

/-- **The crossing carries the pinned grade reader of the first strand to the second.** -/
theorem pin_crossAR_left (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) (t : Fin D) :
    (R.pinned O (stateReadA P words) t ▷ R.w αA) ≫ crossAR P words R =
      crossAR P words R ≫ (R.w αA ◁ R.pinned O (stateReadA P words) t) := by
  rw [pinned_readAR]
  exact pin_exchange_left (readAR P words R) (crossAR P words R) (codePassR P words R) (d.adjoint (O.pt t))
    (exchL_read P words R) (codePassR_pt P words R O hpass t)

/-- **The crossing carries the pinned grade reader of the second strand to the first.** -/
theorem pin_crossAR_right (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) (t : Fin D) :
    (R.w αA ◁ R.pinned O (stateReadA P words) t) ≫ crossAR P words R =
      crossAR P words R ≫ (R.pinned O (stateReadA P words) t ▷ R.w αA) := by
  rw [pinned_readAR]
  refine pin_exchange_right (readAR P words R) (crossAR P words R) (d.adjoint (codePassR P words R))
    (d.adjoint (O.pt t)) (exchR_read P words R) ?_
  rw [adjoint_codePassR]
  exact passBackR_pt P words R O hpass t

/-- **The crossing of the strand past the strand exchanges the two pinned grades** Theorem 17.23. -/
theorem pin_crossAR (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) (g h : Fin D) :
    (R.pinned O (stateReadA P words) g ⊗ₘ R.pinned O (stateReadA P words) h) ≫ crossAR P words R =
      crossAR P words R ≫ (R.pinned O (stateReadA P words) h ⊗ₘ R.pinned O (stateReadA P words) g) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, pin_crossAR_right P words R O hpass, ← Category.assoc,
    pin_crossAR_left P words R O hpass, Category.assoc, ← MonoidalCategory.tensorHom_def']

/-- **The edge of an odd strand as a product on its pair**, at a reading. -/
def edgePairR (o : Bool) : R.w αA ⊗ R.w αA ⟶ R.w αA ⊗ R.w αA :=
  (R.e αA αA).inv ≫ R.diag (fun g => stateGenH P words g) (edgePairDiag P words o) ≫ (R.e αA αA).hom

/-- The reading of the pair multiplication diagram. -/
theorem diag_pairMulDiag (c : Diagram (statePalette P words).Gen (.tensor αA αA) (.tensor αA αA)) :
    R.diag (fun g => stateGenH P words g) (pairMulDiag P words c) =
      (R.e (.tensor αA αA) (.tensor αA αA)).hom ≫ ((R.e αA αA).hom ⊗ₘ (R.e αA αA).hom) ≫
        pairHostMul (mulReadA P words R)
          ((R.e αA αA).inv ≫ R.diag (fun g => stateGenH P words g) c ≫ (R.e αA αA).hom) ≫ (R.e αA αA).inv := by
  rw [pairMulDiag, GeneratedReading.diag_comp, GeneratedReading.diag_routeDiag]
  simp only [GeneratedReading.diag, pairHostMul, pairHostMid, routeCode, mulReadA, Category.assoc, Iso.inv_hom_id_assoc,
    tensorHom_comp_tensorHom_assoc, stateMulA_eq]

/-- The edge pair of orientation `true` is the left pair multiplication. -/
theorem edgePairR_true : edgePairR P words R true =
    pairLeftMul (mulReadA P words R) (d.adjoint (crossAR P words R))
      ((unitReadA P words R ≫ d.adjoint (mulReadA P words R)) ≫ d.adjoint (crossAR P words R)) := by
  unfold edgePairR
  rw [edgePairDiag, GeneratedReading.diag_comp, GeneratedReading.diag_comp, diag_pairMulDiag]
  simp only [GeneratedReading.diag, hostUnitDiag, cupStrandDiag, pairLeftMul, mulReadA, unitReadA, crossAR,
    d.adjoint_comp, R.e_unitary, adjoint_e_inv P words R, R.adjoint_e₀_inv, d.adjoint_whiskerRight,
    OpenedPoints.adjoint_leftUnitor_inv, d.adjoint_leftUnitor, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc, stateMulA_eq, stateUnitA_eq, R.e₀_unitary, Iso.inv_hom_id, Category.comp_id]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.id_comp, Category.assoc]
  rw [MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]

/-- The edge pair of orientation `false` is the right pair multiplication. -/
theorem edgePairR_false : edgePairR P words R false =
    pairRightMul (mulReadA P words R) (crossAR P words R) (unitReadA P words R ≫ d.adjoint (mulReadA P words R)) := by
  unfold edgePairR
  rw [edgePairDiag, GeneratedReading.diag_comp, GeneratedReading.diag_comp, diag_pairMulDiag]
  simp only [GeneratedReading.diag, cupStrandDiag, pairRightMul, mulReadA, unitReadA, crossAR,
    d.adjoint_comp, R.e_unitary, adjoint_e_inv P words R, R.adjoint_e₀_inv, d.adjoint_whiskerLeft,
    d.adjoint_rightUnitor, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc, stateMulA_eq, stateUnitA_eq, R.e₀_unitary, Iso.inv_hom_id, Category.comp_id]
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.id_comp, Category.assoc]
  rw [MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rw [← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]

/-! ## The edge through the read projections at a reading -/

/-- Diagrams whose readings are proportional have proportional readings in the category. -/
theorem diag_eq_smul_of_read' {X Y : Word (PLetter L.period)} {D₁ D₂ : Diagram (statePalette P words).Gen X Y}
    (c : ℂ) (h : (statePalette P words).read' D₁ = c • (statePalette P words).read' D₂) :
    R.diag (fun g => stateGenH P words g) D₁ = c • R.diag (fun g => stateGenH P words g) D₂ := by
  rw [← R.G_read' _ D₁, ← R.G_read' _ D₂, ← R.G_smul]
  exact R.G_congr h

/-- **`j` intertwines the edge with the product on the pair** Theorem 17.23: `U ≫ P_X = P_X ≫ s Ũ`. -/
theorem edgeReadX_pairOpenR (o : Bool) :
    edgeReadX P words R o ≫ pairOpenR P words R o = P.tri.scale • (pairOpenR P words R o ≫ edgePairR P words R o) := by
  have h := diag_eq_smul_of_read' P words R P.tri.scale (edge_pairOpen_route P words o)
  simp only [GeneratedReading.diag_comp, GeneratedReading.diag_gen] at h
  unfold edgeReadX pairOpenR edgePairR
  rw [← Category.assoc, h, Linear.smul_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- **The read projection back from the pair intertwines the edge with the product on the pair.** -/
theorem pairCloseR_edgeReadX (o : Bool) :
    pairCloseR P words R o ≫ edgeReadX P words R o =
      P.tri.scale • (edgePairR P words R o ≫ pairCloseR P words R o) := by
  have h := diag_eq_smul_of_read' P words R P.tri.scale (pairClose_edge_route P words o)
  simp only [GeneratedReading.diag_comp, GeneratedReading.diag_gen] at h
  unfold edgeReadX pairCloseR edgePairR
  rw [Category.assoc, h, Linear.comp_smul]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The adjoint edge reader followed by the pair opening is `P.tri.scale` times the pair opening
    followed by the adjoint edge pair. -/
theorem adjoint_edgeReadX_pairOpenR (o : Bool) :
    d.adjoint (edgeReadX P words R o) ≫ pairOpenR P words R o =
      P.tri.scale • (pairOpenR P words R o ≫ d.adjoint (edgePairR P words R o)) := by
  have h := congrArg d.adjoint (pairCloseR_edgeReadX P words R o)
  rw [d.adjoint_comp, map_smulₛₗ, d.adjoint_comp, pairCloseR_eq_adjoint, d.adjoint_adjoint] at h
  rw [h, starRingEnd_apply, P.tri.scale_real]

/-- The pair closing followed by the adjoint edge reader is `P.tri.scale` times the adjoint edge
    pair followed by the pair closing. -/
theorem pairCloseR_adjoint_edgeReadX (o : Bool) :
    pairCloseR P words R o ≫ d.adjoint (edgeReadX P words R o) =
      P.tri.scale • (d.adjoint (edgePairR P words R o) ≫ pairCloseR P words R o) := by
  have h := congrArg d.adjoint (edgeReadX_pairOpenR P words R o)
  rw [d.adjoint_comp, map_smulₛₗ, d.adjoint_comp, ← pairCloseR_eq_adjoint] at h
  rw [h, starRingEnd_apply, P.tri.scale_real]

/-! ## The total grade reader commutes with the edge -/

/-- **The total grade reader of an odd strand commutes with the edge and its adjoint** (Theorem 17.23: `E_k`
commutes with `U` and `U*`, since `T* vec(U) = R* Ω_A` has total grade zero). On `X` the edge is
`j`-conjugate to left multiplication by `R* Ω_A` in the host product `(μ ⊗ μ)(1 ⊗ R* ⊗ 1)` of the pair, on the dual to
right multiplication by `Ω_A` in `(μ ⊗ μ)(1 ⊗ R ⊗ 1)`; the crossing exchanges the pinned grades, the product is
graded, and `Ω_A = μ* η` has total grade `e`, the unit `η` lying in the grade `e` of a cancellative law; so these
multiplications preserve the total grade and commute with `Σ_(g + h = k) p_g ⊗ p_h`. -/
theorem pinned_readX_comm_edgeReadX_ofF (o : Bool)
    {cg : ℂ}
    (HG : GradeFactorsA P words R (fun t => cg • statePinA P words R O t)) {add : Fin D → Fin D → Fin D}
    (hgm : GradedMulR P words R (fun t => cg • statePinA P words R O t) add) (hcomm : ∀ g h, add g h = add h g)
    (hassoc : ∀ g h k, add (add g h) k = add g (add h k)) {e : Fin D} (he : ∀ k, add e k = k)
    (hcancel : ∀ g h k, add g k = add h k → g = h)
    (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ} (hc : c ≠ 0)
    (hadd : AddPassLiteral P words R O c add) (k : Fin D) :
    (R.pinned O (stateReadX P words o) k ≫ edgeReadX P words R o =
        edgeReadX P words R o ≫ R.pinned O (stateReadX P words o) k) ∧
      (R.pinned O (stateReadX P words o) k ≫ d.adjoint (edgeReadX P words R o) =
        d.adjoint (edgeReadX P words R o) ≫ R.pinned O (stateReadX P words o) k) := by
  have hpin : ∀ t, statePinA P words R O t = R.pinned O (stateReadA P words) t := fun t =>
    (GeneratedReading.pinned_eq_pin d R O _ t).symm
  have hexch : ∀ g h, ((cg • statePinA P words R O g) ⊗ₘ (cg • statePinA P words R O h)) ≫ crossAR P words R =
      crossAR P words R ≫ ((cg • statePinA P words R O h) ⊗ₘ (cg • statePinA P words R O g)) := by
    intro g h
    simp only [smul_tensorHom_smul, Linear.smul_comp, Linear.comp_smul, hpin, pin_crossAR P words R O hpass g h]
  have hTP : TotalPres (fun t => cg • statePinA P words R O t) add (edgePairR P words R o) := by
    cases o
    · rw [edgePairR_false]
      exact pairRightMul_totalPres (mulReadA P words R) (crossAR P words R) HG.total HG.orth hgm hexch hcomm hassoc he
        _ (cup_grade d (mulReadA P words R) (unitReadA P words R) (unitReadA_mul P words R)
          (mulReadA_unit P words R) HG.total HG.orth HG.adj hgm he hcancel)
    · rw [edgePairR_true]
      exact pairLeftMul_totalPres (mulReadA P words R) (d.adjoint (crossAR P words R)) HG.total HG.orth hgm
        (exch_adjoint d (crossAR P words R) HG.adj hexch) hcomm hassoc he _
        (hostState_grade d (mulReadA P words R) (crossAR P words R) (unitReadA P words R)
          (unitReadA_mul P words R) (mulReadA_unit P words R) HG.total HG.orth HG.adj hgm hexch hcomm he hcancel)
  have hTP' := totalPres_adjoint d HG.adj hTP
  have hcomm_pin : ∀ Lm : R.w αA ⊗ R.w αA ⟶ R.w αA ⊗ R.w αA,
      TotalPres (fun t => cg • statePinA P words R O t) add Lm →
      totalProj (fun t => R.pinned O (stateReadA P words) t) add k ≫ Lm =
        Lm ≫ totalProj (fun t => R.pinned O (stateReadA P words) t) add k := by
    intro Lm hL
    have h := totalProj_comm _ add HG.total hL k
    by_cases hcg : cg = 0
    · have h1 : 𝟙 (R.w αA) = 0 := by
        rw [← HG.total]
        simp [hcg]
      have h2 : ∀ f : R.w αA ⊗ R.w αA ⟶ R.w αA ⊗ R.w αA, f = 0 := fun f => by
        rw [← Category.id_comp f, ← id_tensorHom_id, h1]
        simp
      rw [h2 (totalProj _ add k ≫ Lm), h2 (Lm ≫ totalProj _ add k)]
    · have hT : totalProj (fun t => cg • statePinA P words R O t) add k =
          (cg * cg) • totalProj (fun t => R.pinned O (stateReadA P words) t) add k := by
        unfold totalProj
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun gh _ => ?_
        simp only [smul_tensorHom_smul, hpin]
      rw [hT, Linear.smul_comp, Linear.comp_smul] at h
      exact smul_right_injective _ (mul_ne_zero hcg hcg) h
  have hroute : R.pinned O (stateReadX P words o) k = c • (pairOpenR P words R o ≫
      totalProj (fun t => R.pinned O (stateReadA P words) t) add k ≫ pairCloseR P words R o) :=
    stateReadX_pinned_routed P words R O o hpass hc hadd k
  rw [hroute]
  constructor
  · rw [Linear.smul_comp, Linear.comp_smul]
    congr 1
    simp only [Category.assoc]
    rw [pairCloseR_edgeReadX, ← Category.assoc (edgeReadX P words R o), edgeReadX_pairOpenR]
    simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc]
    rw [reassoc_of% (hcomm_pin _ hTP)]
  · rw [Linear.smul_comp, Linear.comp_smul]
    congr 1
    simp only [Category.assoc]
    rw [pairCloseR_adjoint_edgeReadX, ← Category.assoc (d.adjoint (edgeReadX P words R o)),
      adjoint_edgeReadX_pairOpenR]
    simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc]
    rw [reassoc_of% (hcomm_pin _ hTP')]

end Reading

end SymPlGH.Evaluation.Ordinary.Palette
