module

public import SymPlGH.Paper.Section14RecordPlusEntryBridge

/-!
# Partial sums read at the unit (Lemma 14.37, Section 14.10)

The partial sum of a marked expression read at the unit (`liftU`) composes by the matrix product and tensors by the
second branch carried past the left word at its two lifts. Two marked expressions **match at the unit** (`UEq`) when
these readings agree at every right lift; this is a congruence for composites and tensor products whose own labels
are not marked (`UEq.comp`, `UEq.tensor`). A marked expression **has the unit form** (`UnitForm`) when its partial
sum is the left extension of its reading at the unit: an unmarked expression, a marked reader, a tensor product and a
composite whose second arm has it (`unitForm_nil`, `unitForm_read`, `unitForm_tensor`, `unitForm_comp`). For
expressions of the unit form a match at the unit is a match (`liftEq_of_uEq`).

At the unit an unmarked expression is the conjugate of its value (`liftU_nil`); a map beside an identity on its right
is the map at the lift of the left end of that word, beside the identity (`liftU_tensor_id_right`); a map beside an
identity on its left is carried past the word of the identity (`liftU_tensor_id_left`); and a tensor product is its
right arm beside the identity on the input of the left arm followed by its left arm beside the identity on the
output of the right arm (`uEq_tensor_interchange`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped BigOperators Kronecker

section Halves

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
  [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

omit [Fintype V] [DecidableEq V] in
/-- **The tensor rule at two lifts read through the inverse cabled passage** of the forward passage is the contraction
over the reference of the two halves, the left one through the backward passage. -/
theorem tensorConjAt_mul_cable_cinv (A : RegAlgebra Λ 𝕜) (PF PB : RefPassage Λ Y 𝕜) (PY' : RefPassage Λ Y' 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜)
    (i : Λ) (v : V) (v' : V') (y : Y) (y' : Y') (j : Λ) :
    (tensorConjAt A PF PB Z X * (PF.cable PY').cinv) (i, (v, v')) ((y, y'), j) =
      ∑ s, (atUnit A Z * PB.cinv) (i, v) (y, s) * (atUnit A X * PY'.cinv) (s, v') (y', j) := by
  have e1 : (PF.cable PY').cinv = passFirstInv PF Y' *
      ((1 : Matrix Y Y 𝕜) ⊗ₖ PY'.cinv).submatrix id (Equiv.prodAssoc Y Y' Λ) := by
    show _ * _ = _ * _
    congr 1
  rw [e1, tensorConjAt_eq, Matrix.mul_assoc _ (passFirst PF Y'), ← Matrix.mul_assoc (passFirst PF Y'),
    passFirst_mul_inv, Matrix.one_mul]
  generalize atUnit A Z * PB.cinv = H
  generalize atUnit A X = G
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, onFirst, onSecond, Matrix.of_apply,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, id, Equiv.prodAssoc_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact (sum_rot3 _).trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring)

end Halves

section UnitCalc

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **The partial sum read at the unit.** -/
abbrev liftU (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ps : List ℕ) (y : List (Fin d)) :
    Matrix (Λ × WordIdx dim v) (Λ × WordIdx dim u) 𝕜 :=
  atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ e ps y)

/-- **Two marked expressions match at the unit**: their partial sums read at the unit agree at every right lift. -/
def UEq {u v : List (Fin n)} (e : Expr S u v) (ps : List ℕ) (y : List (Fin d)) (e' : Expr S u v) (ps' : List ℕ)
    (y' : List (Fin d)) : Prop :=
  ∀ ρ : H, liftU A dim σ P mat Pi readers Θ code hr ρ e ps y = liftU A dim σ P mat Pi readers Θ code hr ρ e' ps' y'

/-- **A marked expression has the unit form**: its partial sum is the left extension of its reading at the unit, at
every right lift. -/
def UnitForm {u v : List (Fin n)} (e : Expr S u v) (ps : List ℕ) (y : List (Fin d)) : Prop :=
  ∀ ρ : H, leftExtend A (liftU A dim σ P mat Pi readers Θ code hr ρ e ps y) =
    liftSum A dim σ P mat Pi readers Θ code hr ρ e ps y

/-- **An unmarked expression is plain**: its value is plain between the passages of its two words at their left
lifts, at every right lift. -/
def PlainAt {u v : List (Fin n)} (f : Expr S u v) : Prop :=
  ∀ ρ : H, Plain (wordPassageAt σ P u (leftLift σ u ρ)) (wordPassageAt σ P v (leftLift σ v ρ)) (Expr.value dim mat f)

variable {A dim σ P mat Pi readers Θ code hr}

theorem UEq.refl {u v : List (Fin n)} (e : Expr S u v) (ps : List ℕ) (y : List (Fin d)) :
    UEq A dim σ P mat Pi readers Θ code hr e ps y e ps y := fun _ => rfl

theorem UEq.symm {u v : List (Fin n)} {e e' : Expr S u v} {ps ps' : List ℕ} {y y' : List (Fin d)}
    (h : UEq A dim σ P mat Pi readers Θ code hr e ps y e' ps' y') :
    UEq A dim σ P mat Pi readers Θ code hr e' ps' y' e ps y := fun ρ => (h ρ).symm

theorem UEq.trans {u v : List (Fin n)} {e e' e'' : Expr S u v} {ps ps' ps'' : List ℕ}
    {y y' y'' : List (Fin d)} (h : UEq A dim σ P mat Pi readers Θ code hr e ps y e' ps' y')
    (h' : UEq A dim σ P mat Pi readers Θ code hr e' ps' y' e'' ps'' y'') :
    UEq A dim σ P mat Pi readers Θ code hr e ps y e'' ps'' y'' := fun ρ => (h ρ).trans (h' ρ)

/-- A match is a match at the unit. -/
theorem LiftEq.uEq {u v : List (Fin n)} {e e' : Expr S u v} {ps ps' : List ℕ} {y y' : List (Fin d)}
    (h : LiftEq A dim σ P mat Pi readers Θ code hr e ps y e' ps' y') :
    UEq A dim σ P mat Pi readers Θ code hr e ps y e' ps' y' := fun ρ => by
  simp only [liftU, h ρ]

/-- **For expressions of the unit form a match at the unit is a match.** -/
theorem liftEq_of_uEq {u v : List (Fin n)} {e e' : Expr S u v} {ps ps' : List ℕ} {y y' : List (Fin d)}
    (he : UnitForm A dim σ P mat Pi readers Θ code hr e ps y)
    (he' : UnitForm A dim σ P mat Pi readers Θ code hr e' ps' y')
    (h : UEq A dim σ P mat Pi readers Θ code hr e ps y e' ps' y') :
    LiftEq A dim σ P mat Pi readers Θ code hr e ps y e' ps' y' := fun ρ => by
  rw [← he ρ, ← he' ρ, h ρ]

/-- **Matches at the unit compose** at a composite whose own label is not marked. -/
theorem UEq.comp (complete : ∀ t, ∑ g, Pi t g = 1) {u v w : List (Fin n)} {f f' : Expr S u v}
    {g g' : Expr S v w} {pf pg pf' pg' : List ℕ} {yf yg yf' yg' : List (Fin d)}
    (bf : ∀ p ∈ pf, p < Expr.arity f) (bf' : ∀ p ∈ pf', p < Expr.arity f')
    (lf : yf.length = pf.length) (lf' : yf'.length = pf'.length)
    (hf : UEq A dim σ P mat Pi readers Θ code hr f pf yf f' pf' yf')
    (hg : UEq A dim σ P mat Pi readers Θ code hr g pg yg g' pg' yg') :
    UEq A dim σ P mat Pi readers Θ code hr (Expr.comp f g) (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f)))
      (yf ++ yg) (Expr.comp f' g') (pf'.map (· + 1) ++ pg'.map (· + (1 + Expr.arity f'))) (yf' ++ yg') := by
  intro ρ
  simp only [liftU]
  rw [atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ f g _ bf,
    atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ f' g' _ bf']
  rw [← lf, ← lf', List.take_left, List.drop_left, List.take_left, List.drop_left]
  exact congrArg₂ (· * ·) (hg ρ) (hf ρ)

/-- **Matches at the unit tensor** at a tensor product whose own label is not marked. -/
theorem UEq.tensor (complete : ∀ t, ∑ g, Pi t g = 1) {u v u' v' : List (Fin n)} {f f' : Expr S u v}
    {g g' : Expr S u' v'} {pf pg pf' pg' : List ℕ} {yf yg yf' yg' : List (Fin d)}
    (bf : ∀ p ∈ pf, p < Expr.arity f) (bf' : ∀ p ∈ pf', p < Expr.arity f')
    (lf : yf.length = pf.length) (lf' : yf'.length = pf'.length)
    (hf : UEq A dim σ P mat Pi readers Θ code hr f pf yf f' pf' yf')
    (hg : UEq A dim σ P mat Pi readers Θ code hr g pg yg g' pg' yg') :
    UEq A dim σ P mat Pi readers Θ code hr (Expr.tensor f g) (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f)))
      (yf ++ yg) (Expr.tensor f' g') (pf'.map (· + 1) ++ pg'.map (· + (1 + Expr.arity f'))) (yf' ++ yg') := by
  intro ρ
  simp only [liftU]
  rw [atUnit_liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ f g _ bf,
    atUnit_liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ f' g' _ bf']
  rw [← lf, ← lf', List.take_left, List.drop_left, List.take_left, List.drop_left]
  rw [tensorConjAt_congr_atUnit A _ _ (hf _) (hg ρ)]

/-! ## The unit form -/

/-- **An unmarked expression has the unit form.** -/
theorem unitForm_nil (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    {u v : List (Fin n)} (e : Expr S u v) : UnitForm A dim σ P mat Pi readers Θ code hr e [] [] := fun ρ =>
  leftExtend_atUnit_of_eq A (by
    rw [liftSum_nil A dim σ P mat Pi readers Θ code hr complete readers_complete, completion_eq_leftExtend])

/-- **A reader whose slot alone is marked has the unit form.** -/
theorem unitForm_read (complete : ∀ t, ∑ g, Pi t g = 1) (a : Fin n) (t : Fin d) :
    UnitForm A dim σ P mat Pi readers Θ code hr (Expr.read (S := S) a) [1] [t] := fun ρ => by
  refine leftExtend_atUnit_of_eq A (X := if h : t.val < readers a then Θ (leftLift σ [a] ρ) a ⟨t.val, h⟩ else 0) ?_
  rw [liftSum_read A dim σ P mat Pi readers Θ code hr complete]
  split_ifs
  · rfl
  · ext p q
    simp [leftExtend]

theorem unitForm_of_exists {u v : List (Fin n)} {e : Expr S u v} {ps : List ℕ} {y : List (Fin d)}
    (h : ∀ ρ : H, ∃ X, liftSum A dim σ P mat Pi readers Θ code hr ρ e ps y = leftExtend A X) :
    UnitForm A dim σ P mat Pi readers Θ code hr e ps y := fun ρ => by
  obtain ⟨X, hX⟩ := h ρ
  exact leftExtend_atUnit_of_eq A hX

theorem leftExtend_submatrix {Y V Y' V' : Type} (X : Matrix (Λ × V) (Λ × Y) 𝕜) (ev : V' ≃ V) (ey : Y' ≃ Y) :
    (leftExtend A X).submatrix (Equiv.prodCongr (Equiv.refl Λ) ev) (Equiv.prodCongr (Equiv.refl (Λ × Λ)) ey) =
      leftExtend A (X.submatrix (Equiv.prodCongr (Equiv.refl Λ) ev) (Equiv.prodCongr (Equiv.refl Λ) ey)) := by
  ext p q
  simp [leftExtend]

/-- **A tensor product whose own label is not marked has the unit form.** -/
theorem unitForm_tensor (complete : ∀ t, ∑ g, Pi t g = 1) {u v u' v' : List (Fin n)} (f : Expr S u v)
    (g : Expr S u' v') {pf pg : List ℕ} (y : List (Fin d)) (bf : ∀ p ∈ pf, p < Expr.arity f) :
    UnitForm A dim σ P mat Pi readers Θ code hr (Expr.tensor f g)
      (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))) y := unitForm_of_exists fun ρ => by
  exact ⟨_, by
    rw [liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ f g y bf, tensorNodeAt, leftExtend_submatrix]⟩

/-- **A composite whose own label is not marked has the unit form when its second arm has it.** -/
theorem unitForm_comp (complete : ∀ t, ∑ g, Pi t g = 1) {u v w : List (Fin n)} (f : Expr S u v)
    (g : Expr S v w) {pf pg : List ℕ} {yf yg : List (Fin d)} (bf : ∀ p ∈ pf, p < Expr.arity f)
    (lf : yf.length = pf.length) (hg : UnitForm A dim σ P mat Pi readers Θ code hr g pg yg) :
    UnitForm A dim σ P mat Pi readers Θ code hr (Expr.comp f g)
      (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))) (yf ++ yg) := unitForm_of_exists fun ρ => by
  exact ⟨_, by
    rw [liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ f g _ bf, ← lf, List.take_left,
      List.drop_left, ← hg ρ, compNode_leftExtend]⟩

/-! ## Readings at the unit -/

/-- **An unmarked expression read at the unit is the conjugate of its value** between the passages of its two words
at their left lifts. -/
theorem liftU_nil (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H)
    {u v : List (Fin n)} (e : Expr S u v) :
    liftU A dim σ P mat Pi readers Θ code hr ρ e [] [] =
      SymPlGH.Evaluation.Odd.Record.conjugate (wordPassageAt σ P u (leftLift σ u ρ))
        (wordPassageAt σ P v (leftLift σ v ρ)) (Expr.value dim mat e) := by
  simp only [liftU]
  rw [liftSum_nil A dim σ P mat Pi readers Θ code hr complete readers_complete, completion_eq_leftExtend,
    atUnit_leftExtend]

theorem conjugate_one_self {Y : Type} [Fintype Y] [DecidableEq Y] (PY : RefPassage Λ Y 𝕜) :
    SymPlGH.Evaluation.Odd.Record.conjugate PY PY (1 : Matrix Y Y 𝕜) = 1 := by
  unfold SymPlGH.Evaluation.Odd.Record.conjugate
  rw [one_kronecker_one, Matrix.mul_one, PY.cinv_c]

/-- An identity read at the unit is the identity. -/
theorem liftU_id (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H)
    (w : List (Fin n)) : liftU A dim σ P mat Pi readers Θ code hr ρ (Expr.id (S := S) w) [] [] = 1 := by
  rw [liftU_nil complete readers_complete]
  exact conjugate_one_self _

/-- **A map beside an identity on its right**, read at the unit, is the map at the lift of the left end of the word
of the identity, beside the identity. -/
theorem liftU_tensor_id_right (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (ρ : H) {u v : List (Fin n)} (f : Expr S u v) (w : List (Fin n)) {pf : List ℕ} (y : List (Fin d))
    (bf : ∀ p ∈ pf, p < Expr.arity f) (ly : y.length = pf.length)
    (p : Λ × WordIdx dim (v ++ w)) (q : Λ × WordIdx dim (u ++ w)) :
    liftU A dim σ P mat Pi readers Θ code hr ρ (Expr.tensor f (Expr.id w))
        (pf.map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity f))) y p q =
      liftU A dim σ P mat Pi readers Θ code hr (leftLift σ w ρ) f pf y (p.1, (appendEquiv dim v w p.2).1)
          (q.1, (appendEquiv dim u w q.2).1) *
        (1 : Matrix (WordIdx dim w) (WordIdx dim w) 𝕜) (appendEquiv dim v w p.2).2 (appendEquiv dim u w q.2).2 := by
  simp only [liftU]
  rw [atUnit_liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ f (Expr.id w) y bf]
  have hd : y.drop pf.length = [] := by rw [← ly, List.drop_length]
  have ht : y.take pf.length = y := by rw [← ly, List.take_length]
  rw [hd, ht]
  have hX : atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ (Expr.id (S := S) w) [] []) =
      (1 : Matrix Λ Λ 𝕜) ⊗ₖ (1 : Matrix (WordIdx dim w) (WordIdx dim w) 𝕜) := by
    rw [one_kronecker_one]
    exact liftU_id complete readers_complete ρ w
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl]
  rw [tensorConjAt_right_plain A _ _ _ hX]
  rw [leftLift_append, Matrix.mul_assoc, RefPassage.cinv_c, Matrix.mul_one]
  rfl

/-- **A map beside an identity on its left**, read at the unit, is carried past the word of the identity: forward by
its passage at the lift of the input, back by its passage at the lift of the output. -/
theorem liftU_tensor_id_left (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (ρ : H) (w : List (Fin n)) {u' v' : List (Fin n)} (g : Expr S u' v') (pg : List ℕ) (y : List (Fin d))
    (p : Λ × WordIdx dim (w ++ v')) (q : Λ × WordIdx dim (w ++ u')) :
    liftU A dim σ P mat Pi readers Θ code hr ρ (Expr.tensor (Expr.id (S := S) w) g)
        (([] : List ℕ).map (· + 1) ++ pg.map (· + (1 + Expr.arity (Expr.id (S := S) w)))) y p q =
      ∑ y₁, ∑ s, ∑ s₂, (wordPassageAt σ P w (leftLift σ w (leftLift σ v' ρ))).cinv
          (p.1, (appendEquiv dim w v' p.2).1) (y₁, s₂) *
        liftU A dim σ P mat Pi readers Θ code hr ρ g pg y (s₂, (appendEquiv dim w v' p.2).2)
          (s, (appendEquiv dim w u' q.2).2) *
        (wordPassageAt σ P w (leftLift σ (w ++ u') ρ)).c (y₁, s) (q.1, (appendEquiv dim w u' q.2).1) := by
  simp only [liftU]
  rw [atUnit_liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ (Expr.id w) g y (by simp)]
  simp only [List.length_nil, List.take_zero, List.drop_zero]
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, tensorConjAt,
    Matrix.of_apply]
  have h1 := liftU_id (S := S) (A := A) (σ := σ) (P := P) (mat := mat) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr)
    complete readers_complete (leftLift σ v' ρ) w
  simp only [liftU] at h1
  rw [h1, Matrix.one_mul]
  rfl

/-- **A tensor product read at the unit** is its right arm beside the identity on the input of its left arm, followed
by its left arm beside the identity on the output of its right arm. -/
theorem uEq_tensor_interchange (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') {pf pg : List ℕ} {yf yg : List (Fin d)}
    (bf : ∀ p ∈ pf, p < Expr.arity f) (bg : ∀ p ∈ pg, p < Expr.arity g)
    (lf : yf.length = pf.length) (lg : yg.length = pg.length) :
    UEq A dim σ P mat Pi readers Θ code hr (Expr.tensor f g) (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f)))
      (yf ++ yg) (Expr.comp (Expr.tensor (Expr.id u) g) (Expr.tensor f (Expr.id v')))
      ((([] : List ℕ).map (· + 1) ++ pg.map (· + (1 + Expr.arity (Expr.id (S := S) u)))).map (· + 1) ++
        (pf.map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity f))).map
          (· + (1 + Expr.arity (Expr.tensor (Expr.id (S := S) u) g))))
      (yg ++ yf) := by
  intro ρ
  ext p q
  have bA : ∀ x ∈ (([] : List ℕ).map (· + 1) ++ pg.map (· + (1 + Expr.arity (Expr.id (S := S) u)))),
      x < Expr.arity (Expr.tensor (Expr.id (S := S) u) g) := by
    intro x hx
    simp only [List.map_nil, List.nil_append, List.mem_map] at hx
    obtain ⟨x', hx', rfl⟩ := hx
    have := bg x' hx'
    simp only [Expr.arity]
    omega
  have lA : (([] : List ℕ).map (· + 1) ++ pg.map (· + (1 + Expr.arity (Expr.id (S := S) u)))).length =
      yg.length := by simp [lg]
  have e1 : (yg ++ yf).take (([] : List ℕ).map (· + 1) ++
      pg.map (· + (1 + Expr.arity (Expr.id (S := S) u)))).length = yg := by rw [lA, List.take_left]
  have e2 : (yg ++ yf).drop (([] : List ℕ).map (· + 1) ++
      pg.map (· + (1 + Expr.arity (Expr.id (S := S) u)))).length = yf := by rw [lA, List.drop_left]
  have bB : ∀ x ∈ pf.map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity f)),
      x < Expr.arity (Expr.tensor f (Expr.id (S := S) v')) := by
    intro x hx
    simp only [List.map_nil, List.append_nil, List.mem_map] at hx
    obtain ⟨x', hx', rfl⟩ := hx
    have := bf x' hx'
    simp only [Expr.arity]
    omega
  simp only [liftU]
  rw [atUnit_liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ f g _ bf, ← lf, List.take_left,
    List.drop_left]
  rw [atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ _ _ _ bA, e1, e2, Matrix.mul_apply]
  have hB := fun b => liftU_tensor_id_right (A := A) (σ := σ) (P := P) (mat := mat) (Pi := Pi) (Θ := Θ)
    (code := code) (hr := hr) complete readers_complete ρ f v' yf bf lf p b
  have hA := fun b => liftU_tensor_id_left (A := A) (σ := σ) (P := P) (mat := mat) (Pi := Pi) (Θ := Θ)
    (code := code) (hr := hr) complete readers_complete ρ u g pg yg b q
  simp only [liftU] at hA hB
  simp only [hA, hB]
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, tensorConjAt, Matrix.of_apply,
    Matrix.mul_apply, Fintype.sum_prod_type]
  generalize atUnit A (liftSum A dim σ P mat Pi readers Θ code hr (leftLift σ v' ρ) f pf yf) = Zf
  generalize atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ g pg yg) = Ug
  generalize wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ)) = PB
  generalize wordPassageAt σ P u (leftLift σ (u ++ u') ρ) = PF
  have hs : ∀ (F : WordIdx dim (u ++ v') → 𝕜), ∑ x, F x =
      ∑ a, ∑ b, F ((appendEquiv dim u v').symm (a, b)) := by
    intro F
    rw [← Equiv.sum_comp (appendEquiv dim u v').symm, Fintype.sum_prod_type]
  simp only [hs, Equiv.apply_symm_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Prod.map_fst, Prod.map_snd, id_eq, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => enter [2, a]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, a, 2, b]; rw [Finset.sum_comm]
  conv_rhs => enter [2, a]; rw [Finset.sum_comm]
  conv_rhs => enter [2, a, 2, b, 2, c]; rw [Finset.sum_comm]
  conv_rhs => enter [2, a, 2, b]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring


/-- **A plain expression read at the unit is `I ⊗ d`.** -/
theorem liftU_of_plain (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H)
    {u v : List (Fin n)} {f : Expr S u v} (hf : PlainAt dim σ P mat f) :
    liftU A dim σ P mat Pi readers Θ code hr ρ f [] [] = (1 : Matrix Λ Λ 𝕜) ⊗ₖ Expr.value dim mat f := by
  rw [liftU_nil complete readers_complete, conjugate_of_plain (hf ρ)]

/-- **A plain map on the left of a tensor product** may be applied first, beside the identity on the input of the
right arm, the right arm then following beside the identity on the output of the plain map. -/
theorem uEq_tensor_plain_left (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    {u v u' v' : List (Fin n)} {f : Expr S u v} (hf : PlainAt dim σ P mat f) (g : Expr S u' v') (pg : List ℕ)
    (yg : List (Fin d)) :
    UEq A dim σ P mat Pi readers Θ code hr (Expr.tensor f g) (([] : List ℕ).map (· + 1) ++ pg.map (· + (1 + Expr.arity f)))
      yg (Expr.comp (Expr.tensor f (Expr.id u')) (Expr.tensor (Expr.id v) g))
      ((([] : List ℕ).map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity f))).map (· + 1) ++
        (([] : List ℕ).map (· + 1) ++ pg.map (· + (1 + Expr.arity (Expr.id (S := S) v)))).map
          (· + (1 + Expr.arity (Expr.tensor f (Expr.id (S := S) u')))))
      yg := by
  intro ρ
  simp only [liftU]
  rw [atUnit_liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ f g yg (by simp)]
  rw [atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ _ _ yg (by simp)]
  have t0 : yg.take (([] : List ℕ).map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity f))).length = [] := by
    simp
  have d0 : yg.drop (([] : List ℕ).map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity f))).length = yg := by
    simp
  rw [t0, d0]
  rw [atUnit_liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ (Expr.id v) g (pf := []) yg (by simp),
    atUnit_liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ f (Expr.id u') (pf := []) (pg := []) []
      (by simp)]
  simp only [List.length_nil, List.take_zero, List.drop_zero, List.take_nil, List.drop_nil]
  have hZ := liftU_of_plain (A := A) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr) complete readers_complete
    (leftLift σ v' ρ) hf
  have hZ' := liftU_of_plain (A := A) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr) complete readers_complete
    (leftLift σ u' ρ) hf
  have hZ₁ := liftU_id (S := S) (A := A) (σ := σ) (P := P) (mat := mat) (Pi := Pi) (Θ := Θ) (code := code)
    (hr := hr) complete readers_complete (leftLift σ v' ρ) v
  have hI := liftU_id (S := S) (A := A) (σ := σ) (P := P) (mat := mat) (Pi := Pi) (Θ := Θ) (code := code)
    (hr := hr) complete readers_complete ρ u'
  simp only [liftU] at hZ hZ' hZ₁ hI
  have hF : Plain (wordPassageAt σ P u (leftLift σ (u ++ u') ρ)) (wordPassageAt σ P v (leftLift σ (v ++ u') ρ))
      (Expr.value dim mat f) := by
    rw [leftLift_append, leftLift_append]; exact hf _
  rw [tensorConjAt_left_plain A hF (hf (leftLift σ v' ρ)) hZ hZ₁]
  have hA : tensorConjAt A (wordPassageAt σ P u (leftLift σ (u ++ u') ρ))
      (wordPassageAt σ P u (leftLift σ u (leftLift σ u' ρ)))
      (liftSum A dim σ P mat Pi readers Θ code hr (leftLift σ u' ρ) f [] [])
      (liftSum A dim σ P mat Pi readers Θ code hr ρ (Expr.id u') [] []) =
      (1 : Matrix Λ Λ 𝕜) ⊗ₖ (Expr.value dim mat f ⊗ₖ (1 : Matrix (WordIdx dim u') (WordIdx dim u') 𝕜)) := by
    ext p q
    rw [tensorConjAt_right_plain A _ _ _ (d' := (1 : Matrix (WordIdx dim u') (WordIdx dim u') 𝕜))
      (by rw [hI, one_kronecker_one])]
    rw [leftLift_append, Matrix.mul_assoc, RefPassage.cinv_c, Matrix.mul_one, hZ']
    simp only [kroneckerMap_apply]
    ring
  rw [hA, Matrix.submatrix_mul_equiv]

/-- **A map beside a plain map on its right** whose two words have the same permutation, read at the unit, is the map
at the lift of the left end of the output of the plain map, beside the value of the plain map. -/
theorem liftU_tensor_plain_right (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) {g : Expr S u' v'} (hg : PlainAt dim σ P mat g)
    (hperm : wordPerm σ u' = wordPerm σ v') {pf : List ℕ} (y : List (Fin d))
    (bf : ∀ p ∈ pf, p < Expr.arity f) (ly : y.length = pf.length)
    (p : Λ × WordIdx dim (v ++ v')) (q : Λ × WordIdx dim (u ++ u')) :
    liftU A dim σ P mat Pi readers Θ code hr ρ (Expr.tensor f g)
        (pf.map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity f))) y p q =
      liftU A dim σ P mat Pi readers Θ code hr (leftLift σ v' ρ) f pf y (p.1, (appendEquiv dim v v' p.2).1)
          (q.1, (appendEquiv dim u u' q.2).1) *
        Expr.value dim mat g (appendEquiv dim v v' p.2).2 (appendEquiv dim u u' q.2).2 := by
  simp only [liftU]
  rw [atUnit_liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ f g y bf]
  have hd : y.drop pf.length = [] := by rw [← ly, List.drop_length]
  have ht : y.take pf.length = y := by rw [← ly, List.take_length]
  rw [hd, ht]
  have hX := liftU_of_plain (A := A) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr) complete readers_complete ρ hg
  simp only [liftU] at hX
  have hl : leftLift σ u' ρ = leftLift σ v' ρ := by simp [leftLift, hperm]
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl]
  rw [tensorConjAt_right_plain A _ _ _ hX]
  rw [leftLift_append, hl, Matrix.mul_assoc, RefPassage.cinv_c, Matrix.mul_one]
  rfl

/-! ## Halves -/

variable (A dim σ P mat Pi readers Θ code hr) in
/-- **The half of a marked expression** at a right lift: its partial sum read at the unit, followed by the inverse
passage of its input word at its left lift. -/
abbrev halfU (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ps : List ℕ) (y : List (Fin d)) :
    Matrix (Λ × WordIdx dim v) (WordIdx dim u × Λ) 𝕜 :=
  liftU A dim σ P mat Pi readers Θ code hr ρ e ps y * (wordPassageAt σ P u (leftLift σ u ρ)).cinv

/-- **The half of a tensor product is the contraction over the reference of the halves**, the left arm at the lift
of the left end of the output of the right arm. -/
theorem halfU_tensor (complete : ∀ t, ∑ g, Pi t g = 1) (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v)
    (g : Expr S u' v') {pf pg : List ℕ} (y : List (Fin d)) (bf : ∀ p ∈ pf, p < Expr.arity f)
    (i : Λ) (w : WordIdx dim (v ++ v')) (x : WordIdx dim (u ++ u')) (j : Λ) :
    halfU A dim σ P mat Pi readers Θ code hr ρ (Expr.tensor f g) (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f)))
        y (i, w) (x, j) =
      ∑ s, halfU A dim σ P mat Pi readers Θ code hr (leftLift σ v' ρ) f pf (y.take pf.length)
          (i, (appendEquiv dim v v' w).1) ((appendEquiv dim u u' x).1, s) *
        halfU A dim σ P mat Pi readers Θ code hr ρ g pg (y.drop pf.length) (s, (appendEquiv dim v v' w).2)
          ((appendEquiv dim u u' x).2, j) := by
  simp only [halfU, liftU]
  rw [atUnit_liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ f g y bf,
    wordPassageAt_append_cinv σ P u u' (leftLift σ (u ++ u') ρ) (leftLift σ u' ρ)
      (wordPerm_mul_leftLift_append σ u u' ρ).symm,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_apply]
  rw [leftLift_append σ u u' ρ]
  exact tensorConjAt_mul_cable_cinv A _ _ _ _ _ i _ _ _ _ j

/-- The half of a composite is the second arm read at the unit after the half of the first. -/
theorem halfU_comp (complete : ∀ t, ∑ g, Pi t g = 1) (ρ : H) {u v w : List (Fin n)} (f : Expr S u v)
    (g : Expr S v w) {pf pg : List ℕ} (y : List (Fin d)) (bf : ∀ p ∈ pf, p < Expr.arity f) :
    halfU A dim σ P mat Pi readers Θ code hr ρ (Expr.comp f g) (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))) y =
      liftU A dim σ P mat Pi readers Θ code hr ρ g pg (y.drop pf.length) *
        halfU A dim σ P mat Pi readers Θ code hr ρ f pf (y.take pf.length) := by
  simp only [halfU, liftU]
  rw [atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ f g y bf, Matrix.mul_assoc]

/-- **The half of an unmarked expression** is the inverse passage of its output word after its value. -/
theorem halfU_nil (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H)
    {u v : List (Fin n)} (e : Expr S u v) :
    halfU A dim σ P mat Pi readers Θ code hr ρ e [] [] =
      (wordPassageAt σ P v (leftLift σ v ρ)).cinv * (Expr.value dim mat e ⊗ₖ (1 : Matrix Λ Λ 𝕜)) := by
  simp only [halfU]
  rw [liftU_nil complete readers_complete, SymPlGH.Evaluation.Odd.Record.conjugate, Matrix.mul_assoc,
    RefPassage.c_cinv, Matrix.mul_one]

/-- The reading at the unit is the half followed by the passage of the input word. -/
theorem liftU_eq_halfU_mul (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ps : List ℕ) (y : List (Fin d)) :
    liftU A dim σ P mat Pi readers Θ code hr ρ e ps y =
      halfU A dim σ P mat Pi readers Θ code hr ρ e ps y * (wordPassageAt σ P u (leftLift σ u ρ)).c := by
  simp only [halfU]
  rw [Matrix.mul_assoc, RefPassage.cinv_c, Matrix.mul_one]

/-- Marked expressions with the same halves match at the unit. -/
theorem uEq_of_halfU {u v : List (Fin n)} {e e' : Expr S u v} {ps ps' : List ℕ} {y y' : List (Fin d)}
    (h : ∀ ρ, halfU A dim σ P mat Pi readers Θ code hr ρ e ps y = halfU A dim σ P mat Pi readers Θ code hr ρ e' ps' y') :
    UEq A dim σ P mat Pi readers Θ code hr e ps y e' ps' y' := fun ρ => by
  rw [liftU_eq_halfU_mul, liftU_eq_halfU_mul, h ρ]

/-- The half of an identity is the inverse passage of its word. -/
theorem halfU_id (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H)
    (w : List (Fin n)) :
    halfU A dim σ P mat Pi readers Θ code hr ρ (Expr.id (S := S) w) [] [] = (wordPassageAt σ P w (leftLift σ w ρ)).cinv := by
  rw [halfU_nil complete readers_complete]
  simp [Expr.value]

/-- **The half of a map between two identities** (`1_X ⊗ (F ⊗ 1_W)`) is the chain of the inverse passage of `X`, the
half of the map at the lift of the left end of `W`, and the inverse passage of `W`. -/
theorem halfU_whisker (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H)
    (X W : List (Fin n)) {a b : List (Fin n)} (F : Expr S a b) {pF : List ℕ} (y : List (Fin d))
    (bF : ∀ p ∈ pF, p < Expr.arity F) (ly : y.length = pF.length)
    (i : Λ) (x : WordIdx dim (X ++ (b ++ W))) (z : WordIdx dim (X ++ (a ++ W))) (j : Λ) :
    halfU A dim σ P mat Pi readers Θ code hr ρ (Expr.tensor (Expr.id X) (Expr.tensor F (Expr.id W)))
        (([] : List ℕ).map (· + 1) ++ (pF.map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity F))).map
          (· + (1 + Expr.arity (Expr.id (S := S) X)))) y (i, x) (z, j) =
      ∑ s, ∑ t, (wordPassageAt σ P X (leftLift σ X (leftLift σ (b ++ W) ρ))).cinv (i, (appendEquiv dim X (b ++ W) x).1)
          ((appendEquiv dim X (a ++ W) z).1, s) *
        (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ W ρ) F pF y
            (s, (appendEquiv dim b W (appendEquiv dim X (b ++ W) x).2).1)
            ((appendEquiv dim a W (appendEquiv dim X (a ++ W) z).2).1, t) *
          (wordPassageAt σ P W (leftLift σ W ρ)).cinv (t, (appendEquiv dim b W (appendEquiv dim X (b ++ W) x).2).2)
            ((appendEquiv dim a W (appendEquiv dim X (a ++ W) z).2).2, j)) := by
  rw [halfU_tensor complete ρ (Expr.id X) _ y (by simp)]
  simp only [List.length_nil, List.take_zero, List.drop_zero, halfU_id complete readers_complete]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [halfU_tensor complete ρ F (Expr.id W) y bF]
  have hd : y.drop pF.length = [] := by rw [← ly, List.drop_length]
  have ht : y.take pF.length = y := by rw [← ly, List.take_length]
  rw [hd, ht, halfU_id complete readers_complete, Finset.mul_sum]

/-- **A plain map on the right of a tensor product** whose two words have the same permutation may be applied after the
left arm, the left arm then standing beside the identity on the input of the plain map. -/
theorem uEq_tensor_plain_right (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    {u v u' v' : List (Fin n)} (f : Expr S u v) {g : Expr S u' v'} (hg : PlainAt dim σ P mat g)
    (hperm : wordPerm σ u' = wordPerm σ v') {pf : List ℕ} (yf : List (Fin d)) (bf : ∀ p ∈ pf, p < Expr.arity f)
    (lf : yf.length = pf.length) :
    UEq A dim σ P mat Pi readers Θ code hr (Expr.tensor f g) (pf.map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity f)))
      yf (Expr.comp (Expr.tensor f (Expr.id u')) (Expr.tensor (Expr.id v) g))
      ((pf.map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity f))).map (· + 1) ++
        (([] : List ℕ).map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity (Expr.id (S := S) v)))).map
          (· + (1 + Expr.arity (Expr.tensor f (Expr.id (S := S) u')))))
      (yf ++ []) := by
  intro ρ
  ext p q
  have bA : ∀ x ∈ pf.map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity f)),
      x < Expr.arity (Expr.tensor f (Expr.id (S := S) u')) := by
    intro x hx
    simp only [List.map_nil, List.append_nil, List.mem_map] at hx
    obtain ⟨x', hx', rfl⟩ := hx
    have := bf x' hx'
    simp only [Expr.arity]
    omega
  have lA : (pf.map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity f))).length = yf.length := by simp [lf]
  have e1 : (yf ++ []).take (pf.map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity f))).length = yf := by
    rw [lA, List.take_left]
  have e2 : (yf ++ []).drop (pf.map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity f))).length = [] := by
    rw [lA, List.drop_left]
  rw [liftU_tensor_plain_right complete readers_complete ρ f hg hperm yf bf lf]
  simp only [liftU]
  rw [atUnit_liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ _ _ _ bA, e1, e2, Matrix.mul_apply]
  have hB := fun b => liftU_tensor_plain_right (A := A) (Pi := Pi) (Θ := Θ) (code := code) (hr := hr)
    complete readers_complete ρ (Expr.id (S := S) v) hg hperm (pf := []) [] (by simp) rfl p b
  have hA := fun b => liftU_tensor_id_right (A := A) (σ := σ) (P := P) (mat := mat) (Pi := Pi) (Θ := Θ)
    (code := code) (hr := hr) complete readers_complete ρ f u' yf bf lf b q
  simp only [liftU] at hA hB
  simp only [hA, hB, liftU_id complete readers_complete]
  have hl : leftLift σ u' ρ = leftLift σ v' ρ := by simp [leftLift, hperm]
  rw [hl]
  generalize atUnit A (liftSum A dim σ P mat Pi readers Θ code hr (leftLift σ v' ρ) f pf yf) = Zf
  have hs : ∀ (F : WordIdx dim (v ++ u') → 𝕜), ∑ x, F x =
      ∑ a, ∑ b, F ((appendEquiv dim v u').symm (a, b)) := by
    intro F
    rw [← Equiv.sum_comp (appendEquiv dim v u').symm, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, hs, Equiv.apply_symm_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one,
    mul_zero, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Prod.mk.injEq, ite_and]
  rw [Finset.sum_eq_single p.1 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [if_true]
  rw [Finset.sum_eq_single ((appendEquiv dim v v') p.2).1 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [if_true]
  ring

/-- **The half of a left-nested triple tensor product** is the contraction of the three halves, each arm at the lift
of the left end of the outputs of the arms on its right. -/
theorem halfU_tensor3_left (complete : ∀ t, ∑ g, Pi t g = 1) (ρ : H) {u v u' v' u'' v'' : List (Fin n)}
    (f : Expr S u v) (g : Expr S u' v') (k : Expr S u'' v'') {pf pg pk : List ℕ} {yf yg yk : List (Fin d)}
    (bf : ∀ p ∈ pf, p < Expr.arity f) (bg : ∀ p ∈ pg, p < Expr.arity g)
    (lf : yf.length = pf.length) (lg : yg.length = pg.length)
    (i : Λ) (w : WordIdx dim ((v ++ v') ++ v'')) (x : WordIdx dim ((u ++ u') ++ u'')) (j : Λ) :
    halfU A dim σ P mat Pi readers Θ code hr ρ (Expr.tensor (Expr.tensor f g) k)
        ((pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))).map (· + 1) ++
          pk.map (· + (1 + Expr.arity (Expr.tensor f g)))) (yf ++ yg ++ yk) (i, w) (x, j) =
      ∑ s, ∑ t, halfU A dim σ P mat Pi readers Θ code hr (leftLift σ v' (leftLift σ v'' ρ)) f pf yf
          (i, (appendEquiv dim v v' (appendEquiv dim (v ++ v') v'' w).1).1)
          ((appendEquiv dim u u' (appendEquiv dim (u ++ u') u'' x).1).1, s) *
        (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ v'' ρ) g pg yg
            (s, (appendEquiv dim v v' (appendEquiv dim (v ++ v') v'' w).1).2)
            ((appendEquiv dim u u' (appendEquiv dim (u ++ u') u'' x).1).2, t) *
          halfU A dim σ P mat Pi readers Θ code hr ρ k pk yk (t, (appendEquiv dim (v ++ v') v'' w).2)
            ((appendEquiv dim (u ++ u') u'' x).2, j)) := by
  have bfg : ∀ p ∈ pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f)), p < Expr.arity (Expr.tensor f g) := by
    intro p hp
    simp only [List.mem_append, List.mem_map] at hp
    simp only [Expr.arity]
    rcases hp with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩
    · have := bf p' hp'; omega
    · have := bg p' hp'; omega
  have lfg : (yf ++ yg).length = (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))).length := by simp [lf, lg]
  rw [halfU_tensor complete ρ (Expr.tensor f g) k _ bfg, ← lfg, List.take_left, List.drop_left]
  simp only [halfU_tensor complete _ f g _ bf]
  rw [← lf, List.take_left, List.drop_left]
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- **The half of a right-nested triple tensor product** is the contraction of the three halves, each arm at the lift
of the left end of the outputs of the arms on its right. -/
theorem halfU_tensor3_right (complete : ∀ t, ∑ g, Pi t g = 1) (ρ : H) {u v u' v' u'' v'' : List (Fin n)}
    (f : Expr S u v) (g : Expr S u' v') (k : Expr S u'' v'') {pf pg pk : List ℕ} {yf yg yk : List (Fin d)}
    (bf : ∀ p ∈ pf, p < Expr.arity f) (bg : ∀ p ∈ pg, p < Expr.arity g)
    (lf : yf.length = pf.length) (lg : yg.length = pg.length)
    (i : Λ) (w : WordIdx dim (v ++ (v' ++ v''))) (x : WordIdx dim (u ++ (u' ++ u''))) (j : Λ) :
    halfU A dim σ P mat Pi readers Θ code hr ρ (Expr.tensor f (Expr.tensor g k))
        (pf.map (· + 1) ++ (pg.map (· + 1) ++ pk.map (· + (1 + Expr.arity g))).map (· + (1 + Expr.arity f)))
        (yf ++ (yg ++ yk)) (i, w) (x, j) =
      ∑ s, ∑ t, halfU A dim σ P mat Pi readers Θ code hr (leftLift σ (v' ++ v'') ρ) f pf yf
          (i, (appendEquiv dim v (v' ++ v'') w).1) ((appendEquiv dim u (u' ++ u'') x).1, s) *
        (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ v'' ρ) g pg yg
            (s, (appendEquiv dim v' v'' (appendEquiv dim v (v' ++ v'') w).2).1)
            ((appendEquiv dim u' u'' (appendEquiv dim u (u' ++ u'') x).2).1, t) *
          halfU A dim σ P mat Pi readers Θ code hr ρ k pk yk
            (t, (appendEquiv dim v' v'' (appendEquiv dim v (v' ++ v'') w).2).2)
            ((appendEquiv dim u' u'' (appendEquiv dim u (u' ++ u'') x).2).2, j)) := by
  rw [halfU_tensor complete ρ f (Expr.tensor g k) _ bf, ← lf, List.take_left, List.drop_left]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [halfU_tensor complete ρ g k _ bg, ← lg, List.take_left, List.drop_left, Finset.mul_sum]

/-- **An unmarked map on the input acts on the half by its value**, beside the reference. -/
theorem halfU_comp_nil_left (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H)
    {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (pg : List ℕ) (y : List (Fin d)) :
    halfU A dim σ P mat Pi readers Θ code hr ρ (Expr.comp f g) (([] : List ℕ).map (· + 1) ++ pg.map (· + (1 + Expr.arity f)))
        y =
      halfU A dim σ P mat Pi readers Θ code hr ρ g pg y * (Expr.value dim mat f ⊗ₖ (1 : Matrix Λ Λ 𝕜)) := by
  rw [halfU_comp complete ρ f g y (by simp)]
  simp only [List.length_nil, List.take_zero, List.drop_zero]
  rw [halfU_nil complete readers_complete, ← Matrix.mul_assoc]

/-- **A plain map on the output acts on the half by its value**, beside the reference. -/
theorem halfU_comp_plain_right (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) {g : Expr S v w} (hg : PlainAt dim σ P mat g) {pf : List ℕ}
    (y : List (Fin d)) (bf : ∀ p ∈ pf, p < Expr.arity f) (ly : y.length = pf.length) :
    halfU A dim σ P mat Pi readers Θ code hr ρ (Expr.comp f g) (pf.map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity f)))
        y =
      ((1 : Matrix Λ Λ 𝕜) ⊗ₖ Expr.value dim mat g) * halfU A dim σ P mat Pi readers Θ code hr ρ f pf y := by
  rw [halfU_comp complete ρ f g y bf]
  have hd : y.drop pf.length = [] := by rw [← ly, List.drop_length]
  have ht : y.take pf.length = y := by rw [← ly, List.take_length]
  rw [hd, ht, liftU_of_plain complete readers_complete ρ hg]

/-- **The half of a map between two identities followed by a plain map** (`(1_X ⊗ (F ⊗ 1_W)) ; J`): the value of the
plain map on the output, after the chain of the inverse passage of `X`, the half of the map and the inverse passage of
`W`. -/
theorem halfU_wrap (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H)
    (X W : List (Fin n)) {a b c : List (Fin n)} (F : Expr S a b) {J : Expr S (X ++ (b ++ W)) c}
    (hJ : PlainAt dim σ P mat J) {pF : List ℕ} (y : List (Fin d))
    (bF : ∀ p ∈ pF, p < Expr.arity F) (ly : y.length = pF.length)
    (i : Λ) (o : WordIdx dim c) (z : WordIdx dim (X ++ (a ++ W))) (j : Λ) :
    halfU A dim σ P mat Pi readers Θ code hr ρ
        (Expr.comp (Expr.tensor (Expr.id X) (Expr.tensor F (Expr.id W))) J)
        ((([] : List ℕ).map (· + 1) ++ (pF.map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity F))).map
          (· + (1 + Expr.arity (Expr.id (S := S) X)))).map (· + 1) ++
          ([] : List ℕ).map (· + (1 + Expr.arity (Expr.tensor (Expr.id (S := S) X) (Expr.tensor F (Expr.id W))))))
        y (i, o) (z, j) =
      ∑ x : WordIdx dim (X ++ (b ++ W)), Expr.value dim mat J o x *
        ∑ s, ∑ t, (wordPassageAt σ P X (leftLift σ X (leftLift σ (b ++ W) ρ))).cinv
            (i, (appendEquiv dim X (b ++ W) x).1) ((appendEquiv dim X (a ++ W) z).1, s) *
          (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ W ρ) F pF y
              (s, (appendEquiv dim b W (appendEquiv dim X (b ++ W) x).2).1)
              ((appendEquiv dim a W (appendEquiv dim X (a ++ W) z).2).1, t) *
            (wordPassageAt σ P W (leftLift σ W ρ)).cinv (t, (appendEquiv dim b W (appendEquiv dim X (b ++ W) x).2).2)
              ((appendEquiv dim a W (appendEquiv dim X (a ++ W) z).2).2, j)) := by
  have bT : ∀ p ∈ ([] : List ℕ).map (· + 1) ++ (pF.map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity F))).map
      (· + (1 + Expr.arity (Expr.id (S := S) X))), p < Expr.arity (Expr.tensor (Expr.id (S := S) X)
        (Expr.tensor F (Expr.id W))) := by
    intro p hp
    simp only [List.map_nil, List.nil_append, List.append_nil, List.map_map, List.mem_map, Function.comp] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    have := bF p' hp'
    simp only [Expr.arity]
    omega
  have lT : y.length = (([] : List ℕ).map (· + 1) ++ (pF.map (· + 1) ++ ([] : List ℕ).map
      (· + (1 + Expr.arity F))).map (· + (1 + Expr.arity (Expr.id (S := S) X)))).length := by simp [ly]
  rw [halfU_comp_plain_right complete readers_complete ρ _ hJ y bT lT]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [if_true]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [halfU_whisker complete readers_complete ρ X W F y bF ly]

end UnitCalc

end SymPlGH.Paper.Section14Record
