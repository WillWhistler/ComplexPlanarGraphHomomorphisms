module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreVectorUnits
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeData

/-!
# Matrix units of the blocks as multiplications by vectors of a fibre

See Lemma 17.16.

At every label `b` let vectors `x_{ipq}(b)` of the fibre of `A` at `(b, b)` be matrix units for the product of the
fibre (`VecUnits`): they multiply as matrix units, both stars through the cup reverse them, and the diagonal ones sum to
the unit. On a letter `X` with a left and a right action of `A` satisfying the laws of `RegularFibre.vecL_mul`,
`vecR_mul`, `vecL_vecR_comm`, the unit laws and the adjoint laws (`ActLaws`), the left units `x_{ipq}(a)` and the
right units `x_{ipq}(c)` at `(a, c)` are matrix units resolving the projection by which the unit acts
(`vecUnits_matrixUnitActsP`), and when the vectors are homogeneous of the degrees `π_p + π_q` the units are
homogeneous of these degrees (`vecUnits_grading`). No sign enters: odd units are matrix units of the same kind as even
ones, and their parity is only their degree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon (MatrixUnitActs MatrixUnitActsP)
open scoped Matrix BigOperators

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {R : RegularFibre F J₀}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

/-- **Vectors of the fibre of `A` that are matrix units of the blocks** at every label, for a product `m`, a cup `κ`
and a unit `e`: they multiply as matrix units, both stars through the cup reverse them, and the diagonal ones sum to
the unit. -/
structure VecUnits {A : Word L} (m : R.Fam (.tensor A A) A) (κ : ∀ a : J₀, R.Idx (.tensor A A) a a → ℂ)
    (e : ∀ b : J₀, R.Idx A b b → ℂ) (x : Blk → Fin B → Fin B → ∀ b : J₀, R.Idx A b b → ℂ) : Prop where
  mul : ∀ b i p q i' p' q', R.vecProd m (x i p q b) (x i' p' q' b) = if i = i' ∧ q = p' then x i p q' b else 0
  starL : ∀ b i p q, R.starL κ (x i p q b) = x i q p b
  starR : ∀ b i p q, R.starR κ (x i p q b) = x i q p b
  sum : ∀ b, ∑ i, ∑ p, x i p p b = e b

/-- **The laws of a left and a right action of `A` on a letter `X`** used by the matrix units: the actions are
associative over the product and with each other, the unit acts by the projection `Pr` on both sides, and the adjoints
of the actions are the actions on the legs of the cup. -/
structure ActLaws {A X : Word L} (m : R.Fam (.tensor A A) A) (κ : ∀ a : J₀, R.Idx (.tensor A A) a a → ℂ)
    (e : ∀ b : J₀, R.Idx A b b → ℂ) (actL : R.Fam (.tensor A X) X) (actR : R.Fam (.tensor X A) X)
    (Pr : R.Fam X X) : Type where
  mL₁ : R.Fam (.tensor (.tensor A A) X) (.tensor A X)
  mR₁ : R.Fam (.tensor X (.tensor A A)) (.tensor X A)
  actL₁ : R.Fam (.tensor A (.tensor A X)) (.tensor A X)
  actR₁ : R.Fam (.tensor (.tensor X A) A) (.tensor X A)
  actRL₁ : R.Fam (.tensor A (.tensor X A)) (.tensor A X)
  actLR₁ : R.Fam (.tensor (.tensor A X) A) (.tensor X A)
  eL₁ : R.Fam (.tensor .empty X) (.tensor A X)
  eR₁ : R.Fam (.tensor X .empty) (.tensor X A)
  κL₁ : R.Fam (.tensor .empty X) (.tensor (.tensor A A) X)
  κR₁ : R.Fam (.tensor X .empty) (.tensor X (.tensor A A))
  hmL : R.NatL m mL₁
  hmR : R.NatR m mR₁
  hactL : R.NatR actL actL₁
  hactR : R.NatL actR actR₁
  hactRL : R.NatR actR actRL₁
  hactLR : R.NatL actL actLR₁
  heL : R.NatPt e eL₁
  heR : R.NatPtR e eR₁
  hκL : R.NatPt κ κL₁
  hκR : R.NatPtR κ κR₁
  assocL : ∀ a c, actL a c * actL₁ a c * R.map (assocRead F A A X) a c = actL a c * mL₁ a c
  assocR : ∀ a c, actR a c * actR₁ a c = actR a c * mR₁ a c * R.map (assocRead F X A A) a c
  assocLR : ∀ a c, actL a c * actRL₁ a c * R.map (assocRead F A X A) a c = actR a c * actLR₁ a c
  unitL : ∀ b c, actL b c * eL₁ b c = Pr b c * R.map (unitLRead F X) b c
  unitR : ∀ a b, actR a b * eR₁ a b = Pr a b * R.map (unitRRead F X) a b
  dagL : ∀ a c, (actL a c)ᴴ = actL₁ a c * R.map (assocRead F A A X) a c * κL₁ a c * R.map (unitLInvW F X) a c
  dagR : ∀ a c, (actR a c)ᴴ = actR₁ a c * R.map (assocInvW F X A A) a c * κR₁ a c * R.map (unitRInvW F X) a c

variable {A : Word L} {m : R.Fam (.tensor A A) A} {κ : ∀ a : J₀, R.Idx (.tensor A A) a a → ℂ}
  {e : ∀ b : J₀, R.Idx A b b → ℂ} {x : Blk → Fin B → Fin B → ∀ b : J₀, R.Idx A b b → ℂ}

/-- Left multiplication by vector units multiplies like matrix units. -/
theorem vecL_vecUnits_mul (hx : VecUnits m κ e x) {X : Word L} {actL : R.Fam (.tensor A X) X}
    {mL₁ : R.Fam (.tensor (.tensor A A) X) (.tensor A X)} {actL₁ : R.Fam (.tensor A (.tensor A X)) (.tensor A X)}
    (hm : R.NatL m mL₁) (hact : R.NatR actL actL₁)
    (hassoc : ∀ a c, actL a c * actL₁ a c * R.map (assocRead F A A X) a c = actL a c * mL₁ a c)
    (l m' : J₀) (i : Blk) (p q : Fin B) (i' : Blk) (p' q' : Fin B) :
    R.vecL actL (x i p q l) m' * R.vecL actL (x i' p' q' l) m' =
      if i = i' ∧ q = p' then R.vecL actL (x i p q' l) m' else 0 := by
  rw [vecL_mul hm hact hassoc, hx.mul]
  split_ifs
  · rfl
  · exact R.vecL_zero actL m'

/-- Right multiplication by vector units multiplies like matrix units. -/
theorem vecR_vecUnits_mul (hx : VecUnits m κ e x) {X : Word L} {actR : R.Fam (.tensor X A) X}
    {mR₁ : R.Fam (.tensor X (.tensor A A)) (.tensor X A)} {actR₁ : R.Fam (.tensor (.tensor X A) A) (.tensor X A)}
    (hm : R.NatR m mR₁) (hact : R.NatL actR actR₁)
    (hassoc : ∀ a c, actR a c * actR₁ a c = actR a c * mR₁ a c * R.map (assocRead F X A A) a c)
    (l m' : J₀) (i : Blk) (p q : Fin B) (i' : Blk) (p' q' : Fin B) :
    R.vecR actR (x i p q m') l * R.vecR actR (x i' p' q' m') l =
      if i = i' ∧ q' = p then R.vecR actR (x i p' q m') l else 0 := by
  rw [vecR_mul hm hact hassoc, hx.mul]
  by_cases h : i = i' ∧ q' = p
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · have h' : ¬(i' = i ∧ q' = p) := fun h' => h ⟨h'.1.symm, h'.2⟩
    simp only [h', h, ↓reduceIte]
    exact R.vecR_zero actR l

/-- **The left and right multiplications by matrix-unit vectors are matrix units resolving the projection** by which
the unit acts: at `(l, m)` the left units are the multiplications by `x_{ipq}(l)`, the right ones by `x_{ipq}(m)`. -/
theorem vecUnits_matrixUnitActsP (hx : VecUnits m κ e x) {y : L} {actL : R.Fam (.tensor A (.letter y)) (.letter y)}
    {actR : R.Fam (.tensor (.letter y) A) (.letter y)} {Pr : R.Fam (.letter y) (.letter y)}
    (H : ActLaws m κ e actL actR Pr)
    (ML MR : ∀ y : L, Blk → Fin B → Fin B → ∀ l m : J₀,
      Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    (hML : ∀ i p q l m', ML y i p q l m' = R.vecL actL (x i p q l) m')
    (hMR : ∀ i p q l m', MR y i p q l m' = R.vecR actR (x i p q m') l) :
    MatrixUnitActsP ML MR y Pr where
  mulL l m' i p q i' p' q' := by
    rw [hML, hML, hML]
    exact vecL_vecUnits_mul hx H.hmL H.hactL H.assocL l m' i p q i' p' q'
  mulR l m' i p q i' p' q' := by
    rw [hMR, hMR, hMR]
    exact vecR_vecUnits_mul hx H.hmR H.hactR H.assocR l m' i p q i' p' q'
  adjL l m' i p q := by
    rw [hML, hML, vecL_conjTranspose H.hactL H.hκL H.dagL, hx.starL]
  adjR l m' i p q := by
    rw [hMR, hMR, vecR_conjTranspose H.hactR H.hκR H.dagR, hx.starR]
  sumL l m' := by
    simp only [hML]
    rw [show (∑ i, ∑ p, R.vecL actL (x i p p l) m') = R.vecL actL (∑ i, ∑ p, x i p p l) m' by
      rw [R.vecL_sum]; exact Finset.sum_congr rfl fun i _ => (R.vecL_sum _ _ _ _).symm, hx.sum]
    exact vecL_unit H.heL Pr H.unitL l m'
  sumR l m' := by
    simp only [hMR]
    rw [show (∑ i, ∑ p, R.vecR actR (x i p p m') l) = R.vecR actR (∑ i, ∑ p, x i p p m') l by
      rw [R.vecR_sum]; exact Finset.sum_congr rfl fun i _ => (R.vecR_sum _ _ _ _).symm, hx.sum]
    exact vecR_unit H.heR Pr H.unitR l m'
  commLR l m' i p q i' p' q' := by
    rw [hML, hMR]
    exact vecL_vecR_comm H.hactRL H.hactLR H.assocLR (x i p q l) (x i' p' q' m')

/-- **Matrix-unit vectors acting by the identity give matrix units resolving the identity.** -/
theorem vecUnits_matrixUnitActs (hx : VecUnits m κ e x) {y : L} {actL : R.Fam (.tensor A (.letter y)) (.letter y)}
    {actR : R.Fam (.tensor (.letter y) A) (.letter y)}
    (H : ActLaws m κ e actL actR (fun _ _ => 1))
    (ML MR : ∀ y : L, Blk → Fin B → Fin B → ∀ l m : J₀,
      Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
    (hML : ∀ i p q l m', ML y i p q l m' = R.vecL actL (x i p q l) m')
    (hMR : ∀ i p q l m', MR y i p q l m' = R.vecR actR (x i p q m') l) :
    MatrixUnitActs ML MR y :=
  have h := vecUnits_matrixUnitActsP hx H ML MR hML hMR
  ⟨h.mulL, h.mulR, h.adjL, h.adjR, h.sumL, h.sumR, h.commLR⟩

/-- **Matrix-unit vectors of the degrees `π_p + π_q` give units of these degrees**, for even actions. -/
theorem vecUnits_grading (par : ∀ W a b, R.Idx W a b → ZMod 2)
    (hparJ : ∀ (X Y : Word L) (a c b : J₀) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
      gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
        gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
          (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))
    (upar : Fin B → ZMod 2) (hxpar : ∀ i p q b, gradingOp (par A b b) *ᵥ x i p q b = sgn (upar p + upar q) • x i p q b)
    {X : Word L} {actL : R.Fam (.tensor A X) X} {actR : R.Fam (.tensor X A) X}
    (hactL : ∀ a c, actL a c * gradingOp (par (.tensor A X) a c) = gradingOp (par X a c) * actL a c)
    (hactR : ∀ a c, actR a c * gradingOp (par (.tensor X A) a c) = gradingOp (par X a c) * actR a c)
    (i : Blk) (p q : Fin B) (l m' : J₀) :
    gradingOp (par X l m') * R.vecL actL (x i p q l) m' * gradingOp (par X l m') =
        sgn (upar p + upar q) • R.vecL actL (x i p q l) m' ∧
      gradingOp (par X l m') * R.vecR actR (x i p q m') l * gradingOp (par X l m') =
        sgn (upar p + upar q) • R.vecR actR (x i p q m') l :=
  ⟨R.vecL_grading par hparJ actL hactL _ _ (hxpar i p q l) m',
    R.vecR_grading par hparJ actR hactR _ _ (hxpar i p q m') l⟩

end RegularFibre

end SymPlGH.Evaluation.Ordinary
