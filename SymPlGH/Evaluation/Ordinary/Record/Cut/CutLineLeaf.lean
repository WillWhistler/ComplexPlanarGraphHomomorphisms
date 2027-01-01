module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineScalars
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsCup
public import SymPlGH.Evaluation.Ordinary.Palette.LineDual

/-!
# The odd leaf of a field line

See Section 17.

The odd leaf of the line `(r, o)` is the adjoint of the endpoint of the dual line `(-r, !o)` on the odd letter (the unit
of the strand beside the line, then the odd weight), closed by the cup of the line and its dual (`leaf_route`, checked
in host coordinates: the weights of the dual line are the conjugate weights, `wt_neg`). The endpoint carries the right
action through the split to the left action of the neutral image (`endRead_splitActX`: the odd weight is a right module
map and carries left multiplications to left actions of the neutral image, and the unit is moved by both). Taking
adjoints, the leaf sees the right action of a matrix unit as the left action of its neutral image at the dual line
(`leaf_units`). The transport of closed scalars across a line from right to left is a ring homomorphism preserving the
adjoint (`lineTheta_comp`, `lineTheta_add`, `lineTheta_id`, `lineTheta_adjoint`), so its value at a label is an
evaluation of the closed scalars (`evLLine`).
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

/-- **The odd leaf of a line** as a generator from its right-nested word. -/
def leafGenS (r : Fin L.period) (o : Bool) (hk : RoleParity (CompiledRole.oddLeaf r o : CompiledRole L.period W)) :
    (statePalette P words).Gen
      (.tensor (.letter (some (CompiledLetter.line r o))) (.tensor (.letter (some (CompiledLetter.odd o))) .empty))
      .empty :=
  statePaletteGen P words (PalGen.role (.oddLeaf r o) hk)

/-- **The odd leaf of a line** as a diagram from the line and the odd letter. -/
def leafDiagS (r : Fin L.period) (o : Bool) (hk : RoleParity (CompiledRole.oddLeaf r o : CompiledRole L.period W)) :
    Diagram (statePalette P words).Gen
      (.tensor (.letter (some (CompiledLetter.line r o))) (.letter (some (CompiledLetter.odd o)))) .empty :=
  .comp (.tensor (.id _) (.adjoint (.unitR _))) (.gen (leafGenS P words r o hk))

/-- The leaf of a line in host coordinates: the costate of the line beside the weight on the classes. -/
def leafHost {n : ℕ} {γ : Type} (w : Fin n → ℂ) (t : Matrix γ (Fin 1) ℂ) : Matrix Unit (γ × Fin n) ℂ :=
  Matrix.of fun _ q => star (t q.1 0) * w q.2

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.lineLetterPass in
/-- The state expansion of the odd leaf diagram of a line. -/
theorem stateExp_leafDiagS (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddLeaf r o : CompiledRole L.period W)) :
    stateExp P words ((statePalette P words).read' (leafDiagS P words r o hk)) =
      leafHost (wt (L := L) r) (lineCol P (r, o)) *
        ((1 : Matrix (Index (fun _ : Unit => L.order) (palLineWord P (r, o)))
          (Index (fun _ : Unit => L.order) (palLineWord P (r, o))) ℂ) ⊗ₖ oddChartOf P o)ᴴ := by
  have hX : (leafGenS P words r o hk).1 * stateRange P words (.tensor (.letter (some (CompiledLetter.line r o)))
      (.tensor (.letter (some (CompiledLetter.odd o))) .empty)) = (leafGenS P words r o hk).1 :=
    gen_mul_stateRange P words (PalGen.role (.oddLeaf r o) hk)
  simp only [leafDiagS, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_unitR, stateExp_read'_gen, stateRange_empty, Matrix.one_mul, hX]
  rw [show (leafGenS P words r o hk).1 = expandGen P words (PalGen.role (.oddLeaf r o) hk) from rfl,
    expandGen_eq, read_oddLeaf P words r o hk]
  rw [show chartE P words (roleWord (CompiledRole.oddLeaf r o : CompiledRole L.period W).input) =
      (Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ) ⊗ₖ (oddChartOf P o ⊗ₖ (1 : Matrix Unit Unit ℂ)) by
    cases o <;> rfl]
  rw [stateRange_line, stateRange_odd]
  change (1 : Matrix Unit Unit ℂ) * ((1 : Matrix Unit Unit ℂ) *
      (classLeaf (wt (L := L) r)).submatrix id (fun p : Fin 1 × (Fin L.order × Unit) => ((), p.2.1)) *
      ((Matrix.of fun _ _ => 1 : Matrix Unit (Fin 1) ℂ) ⊗ₖ (oddChartOf P o ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ) *
      (palLineState P (r, o) ⊗ₖ ((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ
        (1 : Matrix Unit Unit ℂ)))ᴴ *
      ((lineCol P (r, o) * (lineCol P (r, o))ᴴ) ⊗ₖ (ofEquiv (Equiv.prodUnique (Fin L.order × Fin L.order) Unit) *
        ((1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ) = _
  ext u ⟨y, ⟨xa, xb⟩⟩
  simp [leafHost, lineCol, palLineState, classLeaf, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.conjTranspose_apply, mul_ite, ite_mul]
  simp only [apply_ite (starRingEnd ℂ), map_zero, ite_and, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have h := congrFun (congrFun (lineCol_iso P r o) 0) 0
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, lineCol, RCLike.star_def] at h
  have e : ∀ z, (∑ x, wt (L := L) r x * (starRingEnd ℂ) (oddChartOf P o (xa, xb) x)) *
      (starRingEnd ℂ) ((linePass P (r, o)).state z) * ((linePass P (r, o)).state z *
        (starRingEnd ℂ) ((linePass P (r, o)).state y)) =
      ((starRingEnd ℂ) ((linePass P (r, o)).state z) * (linePass P (r, o)).state z) *
        ((starRingEnd ℂ) ((linePass P (r, o)).state y) *
          ∑ x, wt (L := L) r x * (starRingEnd ℂ) (oddChartOf P o (xa, xb) x)) := fun z => by ring
  refine (Finset.sum_congr rfl fun z _ => e z).trans ?_
  refine (Finset.sum_mul _ _ _).symm.trans ?_
  erw [h]
  rw [one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **The endpoint of a line on the odd letter**: the unit of the strand beside the line, then the odd weight. -/
def endDiagS (r : Fin L.period) (o : Bool) (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W)) :
    Diagram (statePalette P words).Gen (.letter (some (CompiledLetter.line r (!o))))
      (.letter (some (CompiledLetter.odd o))) :=
  .comp (.adjoint (.unitR _)) (.comp (.tensor (.id _) (.gen (unitAGen P words))) (oddFieldDiagS P words r o hk))

/-- The state expansion of the line cup generator. -/
theorem stateExp_lineCupGen (r : Fin L.period) (d : Bool) :
    stateExp P words ((statePalette P words).read' (.gen (lineCupGen P words r d))) =
      (lineCol P (r, d) ⊗ₖ lineCol P (-r, !d)) * (Matrix.of fun _ _ => 1 : Matrix (Fin 1 × Fin 1) Unit ℂ) := by
  show stateChartS P words _ * (statePalette P words).read (lineCupGen P words r d) *
    (stateChartS P words .empty)ᴴ = _
  rw [lineCupGen_read]
  ext ⟨a, b⟩ j
  simp only [stateChartS, stateChartL, stateIota]
  erw [Matrix.conjTranspose_one, Matrix.mul_one]
  rfl

/-- A parity of an odd leaf gives the parity of the odd weight of the dual line. -/
theorem oddLeaf_parity_neg (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddLeaf r o : CompiledRole L.period W)) :
    RoleParity (CompiledRole.oddField (-r) o : CompiledRole L.period W) := by
  have h : Odd ((r : ℕ) + L.period) :=
    (show Odd (r : ℕ) from hk).add_even (SymPlGH.Evaluation.Parity.lift_period_even L)
  have h' : Odd (((-r : Fin L.period) : ℕ) + L.period) := by
    rw [← Nat.not_even_iff_odd, even_neg_iff, Nat.not_even_iff_odd]
    exact h
  exact (Nat.odd_add.mp h').mpr (SymPlGH.Evaluation.Parity.lift_period_even L)

/-- A one-column matrix applied to the constant vector `1` is its column. -/
theorem col_mulVec_one {γ : Type} [Fintype γ] (t : Matrix γ (Fin 1) ℂ) :
    t *ᵥ (fun _ => (1 : ℂ)) = fun y => t y 0 := by
  ext y
  simp [Matrix.mulVec, dotProduct]

/-- For an isometric column `t`, applying the range projection after `t` changes nothing: `t *ᵥ (tᴴ
    *ᵥ (t *ᵥ v)) = t *ᵥ v`. -/
theorem proj_col {γ : Type} [Fintype γ] (t : Matrix γ (Fin 1) ℂ) (ht : tᴴ * t = 1) (v : Fin 1 → ℂ) :
    t *ᵥ (tᴴ *ᵥ (t *ᵥ v)) = t *ᵥ v := by
  rw [iso_mulVec t ht]

/-- The adjoint leaf host map applied to a vector. -/
theorem leafHost_adj_mulVec {n : ℕ} {γ : Type} [Fintype γ] (w : Fin n → ℂ) (t : Matrix γ (Fin 1) ℂ) :
    (leafHost w t)ᴴ *ᵥ (fun _ => (1 : ℂ)) = vkron (fun y => t y 0) (fun C => star (w C)) := by
  ext ⟨y, C⟩
  simp [Matrix.mulVec, dotProduct, leafHost, vkron, Matrix.conjTranspose_apply]

/-- **The leaf is the adjoint endpoint of the dual line closed by the cup**, in host coordinates. -/
theorem leaf_route_host {n : ℕ} {γ γ' : Type} [Fintype γ] [DecidableEq γ] [Fintype γ'] [DecidableEq γ']
    (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (w w' : Fin n → ℂ) (hw : ∀ C, w' C = star (w C))
    (t : Matrix γ (Fin 1) ℂ) (ht : tᴴ * t = 1) (t' : Matrix γ' (Fin 1) ℂ) (ht' : t'ᴴ * t' = 1) :
    leafHost w t * ((1 : Matrix γ γ ℂ) ⊗ₖ J)ᴴ =
      ((t ⊗ₖ t') * (Matrix.of fun _ _ => 1 : Matrix (Fin 1 × Fin 1) Unit ℂ))ᴴ *
        ((t * tᴴ) ⊗ₖ (J * fieldHost w' t' * ((t' * t'ᴴ) ⊗ₖ
          ((1 : Matrix (Fin n) (Fin n) ℂ) * unitMatrix (n := n) * (1 : Matrix Unit Unit ℂ))) *
          (ofEquiv (Equiv.prodUnique γ' Unit) * ((t' * t'ᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ)ᴴ) := by
  rw [← Matrix.conjTranspose_conjTranspose (leafHost w t * _),
    ← Matrix.conjTranspose_conjTranspose (((t ⊗ₖ t') * _)ᴴ * _)]
  congr 1
  refine Matrix.ext_of_mulVec_single fun u => ?_
  have hTh : (t * tᴴ)ᴴ = t * tᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hTh' : (t' * t'ᴴ)ᴴ = t' * t'ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h1 : (Pi.single u (1 : ℂ) : Unit → ℂ) = fun _ => 1 := by
    funext v
    simp
  have h11 : (Matrix.of fun _ _ => 1 : Matrix (Fin 1 × Fin 1) Unit ℂ) *ᵥ (fun _ => (1 : ℂ)) =
      vkron (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) := by
    ext ⟨a, b⟩
    simp [Matrix.mulVec, dotProduct, vkron]
  have hpu : (ofEquiv (Equiv.prodUnique γ' Unit))ᴴ *ᵥ (t' *ᵥ fun _ => (1 : ℂ)) =
      vkron (t' *ᵥ fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) := by
    rw [ofEquiv_adj_mulVec']
    ext ⟨y, v⟩
    simp [vkron]
  have hone : (1 : Matrix Unit Unit ℂ)ᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    rw [Matrix.conjTranspose_one, Matrix.one_mulVec]
  rw [h1]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, hTh, hTh']
  simp only [← Matrix.mulVec_mulVec, leafHost_adj_mulVec, kron_mulVec_vkron, h11, hpu, Matrix.one_mulVec,
    proj_col t ht, fieldHost_mulVec, iso_mulVec t' ht']
  rw [col_mulVec_one]
  congr 1
  funext C
  simp [hw, unitMatrix, Matrix.mulVec, dotProduct]

/-- **The weights of the dual line are the conjugate weights.** -/
theorem wt_neg (r : Fin L.period) (C : Fin L.order) : wt (L := L) (-r) C = star (wt (L := L) r C) := by
  have hm : ∀ m : Fin L.period, SymPlGH.Evaluation.Parity.liftMoment L C (m.val + L.period) =
      SymPlGH.Evaluation.Parity.liftMoment L C m.val := fun m => by
    rw [← SymPlGH.Evaluation.Parity.liftMoment_mod L (SymPlGH.Evaluation.Parity.lift_rowPhase_pow_period L) C
      (m.val + L.period), Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]
  simp only [wt]
  rw [← hm, liftMoment_neg, hm]

attribute [local irreducible] SymPlGH.Evaluation.Ordinary.TypedRecord.lineLetterPass in
/-- **The odd leaf of a line is the adjoint endpoint of the dual line closed by the cup of the line** (Section 17). -/
theorem leaf_route (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddLeaf r o : CompiledRole L.period W)) :
    (statePalette P words).read' (leafDiagS P words r o hk) =
      (statePalette P words).read' (.comp (.tensor (.id _)
        (.adjoint (endDiagS P words (-r) o (oddLeaf_parity_neg r o hk))))
        (.adjoint (.gen (lineCupGen P words r o)))) := by
  apply stateExp_injective
  rw [stateExp_leafDiagS, stateExp_read'_comp, stateExp_read'_adjoint P words (Diagram.gen _), stateExp_lineCupGen]
  simp only [endDiagS, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_unitR, stateExp_read'_gen, stateExp_oddFieldDiagS, unitAGen_val,
    stateRange_line, stateRange_empty, stateRange_even]
  exact leaf_route_host _ _ _ (wt_neg r) _ (lineCol_iso P r o) _ (lineCol_iso P (-r) (!o))

section Reading

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The endpoint of a line on the odd letter at a reading**: the unit of the strand beside the line, then the odd
weight. -/
def endRead (r : Fin L.period) (o : Bool) (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W)) :
    R.w (.letter (some (CompiledLetter.line r (!o)))) ⟶ R.w (.letter (some (CompiledLetter.odd o))) :=
  (ρ_ _).inv ≫ (_ ◁ unitReadA P words R) ≫ oddFieldRead R r o hk

/-- **The odd leaf of a line at a reading.** -/
def leafReadX (r : Fin L.period) (o : Bool) (hk : RoleParity (CompiledRole.oddLeaf r o : CompiledRole L.period W)) :
    R.w (.letter (some (CompiledLetter.line r o))) ⊗ R.w (.letter (some (CompiledLetter.odd o))) ⟶ 𝟙_ Q :=
  (R.e _ _).inv ≫ rd R (leafDiagS P words r o hk) ≫ R.e₀.hom

/-- The reading of the end diagram of an odd field is its end reading. -/
theorem rd_endDiagS (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W)) :
    rd R (endDiagS P words r o hk) = endRead R r o hk := by
  simp only [endDiagS, rd, GeneratedReading.diag, d.adjoint_comp, R.e_unitary, d.adjoint_whiskerLeft,
    d.adjoint_rightUnitor, Category.assoc, id_tensorHom, R.e₀_unitary, Iso.inv_hom_id_assoc]
  simp only [endRead, unitReadA, stateUnitA_eq, oddFieldRead, rd, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]

/-- **The odd leaf at a reading is the adjoint endpoint of the dual line closed by the cup of the line.** -/
theorem leafReadX_eq (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddLeaf r o : CompiledRole L.period W)) :
    leafReadX R r o hk = (_ ◁ d.adjoint (endRead R (-r) o (oddLeaf_parity_neg r o hk))) ≫
      d.adjoint (lineCupRead R r o) := by
  have h0 : d.adjoint R.e₀.inv = R.e₀.hom := by rw [← R.e₀_unitary, d.adjoint_adjoint]
  show (R.e _ _).inv ≫ R.diag (fun g => stateGenH P words g) (leafDiagS P words r o hk) ≫ R.e₀.hom = _
  rw [diag_eq_of_read' P words R (leaf_route P words r o hk)]
  simp only [GeneratedReading.diag, d.adjoint_comp, R.e_unitary, h0, Category.assoc, Iso.inv_hom_id_assoc,
    id_tensorHom]
  rw [show R.diag (fun g => stateGenH P words g) (endDiagS P words (-r) o (oddLeaf_parity_neg r o hk)) =
    endRead R (-r) o (oddLeaf_parity_neg r o hk) from rd_endDiagS R _ _ _]

/-- **The endpoint carries the right action to the left action of the neutral image** (Lemma 17.19:
`z a = alpha(a) z`). -/
theorem endRead_splitActX (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddField r o : CompiledRole L.period W)) (o' : Bool)
    (c : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even))) :
    endRead R r o hk ≫ splitActX P words R o c = endRead R r o hk ≫ leftActX P words R o (lineAlpha R r (!o) o' c) := by
  have h1 : endRead R r o hk ≫ splitActX P words R o c = (ρ_ _).inv ≫ (_ ◁ c) ≫ oddFieldRead R r o hk := by
    unfold endRead
    rw [Category.assoc, Category.assoc, ← oddField_splitActX_read, ← MonoidalCategory.whiskerLeft_comp_assoc,
      unitReadA_rmulA]
  have h2 : endRead R r o hk ≫ leftActX P words R o (lineAlpha R r (!o) o' c) =
      (ρ_ _).inv ≫ (_ ◁ c) ≫ oddFieldRead R r o hk := by
    unfold endRead
    rw [Category.assoc, Category.assoc, ← oddField_lmulA_read, ← MonoidalCategory.whiskerLeft_comp_assoc,
      unitReadA_lmulA]
  rw [h1, h2]

/-- **A closed scalar on the right of a line acts as its transport on the left.** -/
theorem lineTheta_ract (r : Fin L.period) (dd : Bool) (κ : 𝟙_ Q ⟶ 𝟙_ Q) :
    ract κ (R.w (.letter (some (CompiledLetter.line r dd)))) =
      lact (lineTheta R r dd κ) (R.w (.letter (some (CompiledLetter.line r dd)))) := by
  have h := congrArg (· ≫ (λ_ _).hom) (lineTheta_spec R r dd κ)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  exact h

/-- **The action of a closed scalar from the left of a line determines the scalar.** -/
theorem lineLact_inj (r : Fin L.period) (dd : Bool) {κ κ' : 𝟙_ Q ⟶ 𝟙_ Q}
    (h : lact κ (R.w (.letter (some (CompiledLetter.line r dd)))) =
      lact κ' (R.w (.letter (some (CompiledLetter.line r dd))))) : κ = κ' := by
  have e : ∀ κ'' : 𝟙_ Q ⟶ 𝟙_ Q, linePoint (lineCupRead R r dd) (d.adjoint (lineCupRead R r dd))
      (lact κ'' (R.w (.letter (some (CompiledLetter.line r dd)))) ≫ (λ_ _).inv) = κ'' := fun κ'' => by
    simp only [lact, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact linePoint_whisker _ _ (lineCupRead_adj R r dd) κ''
  rw [← e κ, h, e κ']

/-- The left line scalar map is multiplicative. -/
theorem lineTheta_comp (r : Fin L.period) (dd : Bool) (κ κ' : 𝟙_ Q ⟶ 𝟙_ Q) :
    lineTheta R r dd (κ ≫ κ') = lineTheta R r dd κ ≫ lineTheta R r dd κ' := by
  apply lineLact_inj R r dd
  rw [← lineTheta_ract, lact_comp, ← lineTheta_ract, ← lineTheta_ract, ract_comp]

/-- The left line scalar map is additive. -/
theorem lineTheta_add (r : Fin L.period) (dd : Bool) (κ κ' : 𝟙_ Q ⟶ 𝟙_ Q) :
    lineTheta R r dd (κ + κ') = lineTheta R r dd κ + lineTheta R r dd κ' := by
  apply lineLact_inj R r dd
  rw [← lineTheta_ract, lact_add, ← lineTheta_ract, ← lineTheta_ract, ract_add]

/-- The left line scalar map preserves the identity. -/
theorem lineTheta_id (r : Fin L.period) (dd : Bool) : lineTheta R r dd (𝟙 _) = 𝟙 _ := by
  apply lineLact_inj R r dd
  rw [← lineTheta_ract, ract_id, lact_id]

/-- The left line scalar map preserves zero. -/
theorem lineTheta_zero (r : Fin L.period) (dd : Bool) : lineTheta R r dd 0 = 0 := by
  have h := lineTheta_add R r dd 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- The left line scalar map commutes with adjoints. -/
theorem lineTheta_adjoint (r : Fin L.period) (dd : Bool) (κ : 𝟙_ Q ⟶ 𝟙_ Q) :
    lineTheta R r dd (d.adjoint κ) = d.adjoint (lineTheta R r dd κ) := by
  apply lineLact_inj R r dd
  have hl : ∀ (κ'' : 𝟙_ Q ⟶ 𝟙_ Q) (X : Q), lact (d.adjoint κ'') X = d.adjoint (lact κ'' X) := fun κ'' X => by
    simp only [lact, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_leftUnitor, adjoint_leftUnitor_inv',
      Category.assoc]
  have hr : ∀ (κ'' : 𝟙_ Q ⟶ 𝟙_ Q) (X : Q), ract (d.adjoint κ'') X = d.adjoint (ract κ'' X) := fun κ'' X => by
    simp only [ract, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_rightUnitor, adjoint_rightUnitor_inv',
      Category.assoc]
  rw [← lineTheta_ract, hr, lineTheta_ract, hl]

/-- The transport across a line from right to left as an additive map. -/
def lineThetaAdd (r : Fin L.period) (dd : Bool) : (𝟙_ Q ⟶ 𝟙_ Q) →+ (𝟙_ Q ⟶ 𝟙_ Q) where
  toFun := lineTheta R r dd
  map_zero' := lineTheta_zero R r dd
  map_add' := lineTheta_add R r dd

section Eval

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (Pl : PointedLabels d Lab)

/-- **The value at a label of the transport of a closed scalar across a line to its left**: an evaluation of the
closed scalars. -/
def evLLine (r : Fin L.period) (dd : Bool) (a : Lab) : (𝟙_ Q ⟶ 𝟙_ Q) →+ ℂ :=
  (evLAdd d Pl a).comp (lineThetaAdd R r dd)

/-- The left scalar evaluation at a line is multiplicative. -/
theorem evLLine_comp (r : Fin L.period) (dd : Bool) (a : Lab) (κ κ' : 𝟙_ Q ⟶ 𝟙_ Q) :
    evLLine R Pl r dd a (κ ≫ κ') = evLLine R Pl r dd a κ * evLLine R Pl r dd a κ' :=
  (congrArg (evL d Pl a) (lineTheta_comp R r dd κ κ')).trans (evL_comp d Pl a _ _)

/-- The left scalar evaluation at a line sends the identity to `1`. -/
theorem evLLine_id (r : Fin L.period) (dd : Bool) (a : Lab) : evLLine R Pl r dd a (𝟙 _) = 1 :=
  (congrArg (evL d Pl a) (lineTheta_id R r dd)).trans (evL_id d Pl a)

/-- The left scalar evaluation at a line sends adjoints to conjugates. -/
theorem evLLine_adjoint (r : Fin L.period) (dd : Bool) (a : Lab) (κ : 𝟙_ Q ⟶ 𝟙_ Q) :
    evLLine R Pl r dd a (d.adjoint κ) = star (evLLine R Pl r dd a κ) :=
  (congrArg (evL d Pl a) (lineTheta_adjoint R r dd κ)).trans (evL_adjoint d Pl a _)

end Eval

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}

variable {R} in
/-- **The odd leaf sees the right action of a matrix unit as the left action of its neutral image at the dual line**
(Section 17). -/
theorem leaf_units (hf : StateMatrixUnits P words R f) (r : Fin L.period) (o : Bool)
    (hk : RoleParity (CompiledRole.oddLeaf r o : CompiledRole L.period W)) (o' : Bool) (i : Blk) (p q : Fin B) :
    (_ ◁ splitActX P words R o (f i p q)) ≫ leafReadX R r o hk =
      (_ ◁ leftActX P words R o (lineAlpha R (-r) (!o) o' (f i p q))) ≫ leafReadX R r o hk := by
  have h := congrArg d.adjoint (endRead_splitActX R (-r) o (oddLeaf_parity_neg r o hk) o' (f i q p))
  simp only [d.adjoint_comp, splitActX_adjoint, leftActX_adjoint, hf.starR, ← lineAlpha_star, hf.star] at h
  rw [leafReadX_eq]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, h]

end Reading

end SymPlGH.Evaluation.Ordinary.Palette
