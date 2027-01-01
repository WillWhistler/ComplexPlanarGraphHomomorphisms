module

public import SymPlGH.Paper.Classification.B3FromFormGrid
public import SymPlGH.Structure.Lift.OrdinaryLift

/-!
# The grid of the ordinary lift read off a normal form

Lemma 20.6 in ordinary mode. Let `F` be a normal form of a block with positive
rational magnitudes on which the ordinary lift is built. The level of the
colour `(s, a, k)` is `ρ_k² C` with `C` independent of the colour, so the base
of every colour in the lift is `ρ_k / ρ_*`, whatever the choices of the lift;
the lift is the display `λ ρ_*² ∏_j κ_j^{[s_j ≠ s'_j]} H(a, a') θ θ'` on the
copies. Its grid presentation has core the Hadamard factor of `F`, axes the
couplings of `F`, words the bit vectors and gauges the phases of `F`, and its
moment law holds with the vectors `b(d)` of the sign law of `F`.

* `FormGrid.ordinaryGrid`: the grid presentation of the lift;
  `FormGrid.ordinaryGrid_isOrdinary`, `FormGrid.ordinaryGrid_reduced`.
* `SymPlGH.Paper.exists_grid_of_normalForm`: the lift has an ordinary grid
  presentation; `SymPlGH.Paper.exists_reduced_grid_of_normalForm`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FormGrid

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
  SymPlGH.Assembly SymPlGH.Structure.OrdinaryLift
open scoped BigOperators

/-- The fixed embedding of the algebraic numbers. -/
abbrev ιQ : Qbar →+* ℂ := SymPlGH.Bridge.qbarComplexEmbedding

variable {q : ℕ} (I : Input q) (F : NormalForm I.P.denotation.table)
  (hmag : ∀ k, ∃ r : ℚ, 0 < r ∧ F.magnitude k = r)

/-- The rational magnitudes of the form. -/
def ordMag (k : Fin F.twins) : ℚ := Classical.choose (hmag k)

theorem ordMag_pos (k : Fin F.twins) : 0 < ordMag I F hmag k :=
  (Classical.choose_spec (hmag k)).1

theorem ι_magnitude (k : Fin F.twins) :
    ιQ (F.magnitude k) = ((ordMag I F hmag k : ℝ) : ℂ) := by
  rw [(Classical.choose_spec (hmag k)).2, map_ratCast]
  push_cast
  rfl

/-- The complex table of the block in the form. -/
theorem A_form (s : Fin F.bits → Fin 2) (a : Fin F.order) (k : Fin F.twins)
    (s' : Fin F.bits → Fin 2) (a' : Fin F.order) (k' : Fin F.twins) :
    I.A (F.colour.symm (s, a, k)) (F.colour.symm (s', a', k')) =
      ιQ F.scale * gridFactor (fun j => ιQ (F.coupling j)) s s' * ιQ (F.hadamard a a') *
        ((ordMag I F hmag k : ℝ) : ℂ) * ((ordMag I F hmag k' : ℝ) : ℂ) *
        ιQ (F.phase s a k) * ιQ (F.phase s' a' k') := by
  change ιQ (I.P.denotation.table _ _) = _
  rw [F.entry]
  simp only [map_mul, map_gridFactor, ι_magnitude I F hmag]

/-- The constant of the levels. -/
def levelConst : ℝ :=
  Complex.normSq (ιQ F.scale) * (∏ j, (1 + Complex.normSq (ιQ (F.coupling j)))) * F.order *
    ∑ k', (ordMag I F hmag k' : ℝ) ^ 2

theorem L_form (x : Fin q) :
    (I.L x : ℝ) = (ordMag I F hmag (F.colour x).2.2 : ℝ) ^ 2 * levelConst I F hmag := by
  rw [← I.rowLevel_eq]
  exact rowLevel_eq_of_form I.A F.colour F.colour (ιQ F.scale) (fun j => ιQ (F.coupling j))
    (fun a b => ιQ (F.hadamard a b))
    (fun a b => norm_eq_one_of_finOrder (map_isOfFinOrder ιQ (F.hadamard_isRootHadamard.1 a b)))
    (fun k => (ordMag I F hmag k : ℝ)) (fun k => (ordMag I F hmag k : ℝ))
    (fun s a k => ιQ (F.phase s a k)) (fun s a k => ιQ (F.phase s a k))
    (fun s a k => norm_eq_one_of_finOrder (map_isOfFinOrder ιQ (F.phase_root s a k)))
    (fun s a k => norm_eq_one_of_finOrder (map_isOfFinOrder ιQ (F.phase_root s a k)))
    (A_form I F hmag) x

include hmag in
theorem L_eq_of_twin {x x' : Fin q} (h : (F.colour x).2.2 = (F.colour x').2.2) :
    I.L x = I.L x' := by
  have e := (L_form I F hmag x).trans ((congrArg (fun k => (ordMag I F hmag k : ℝ) ^ 2 *
    levelConst I F hmag) h).trans (L_form I F hmag x').symm)
  exact_mod_cast e

theorem base_sq (x : Fin q) : I.base x ^ 2 = I.L x / I.L I.ostar := by
  unfold Input.base
  rw [div_pow, I.β_sq, I.β_sq, I.atLevel_L, I.o_eq_of_class (I.atLevel_class x)]
  have h1 := (I.L_pos (I.o I.ostar)).ne'
  have h2 := (I.L_pos I.ostar).ne'
  field_simp

theorem base_form (x : Fin q) :
    (I.base x : ℝ) = (ordMag I F hmag (F.colour x).2.2 : ℝ) /
      (ordMag I F hmag (F.colour I.ostar).2.2 : ℝ) :=
  base_eq_of_level I.base I.L I.ostar I.base_pos I.L_pos (base_sq I)
    (fun x => (ordMag I F hmag (F.colour x).2.2 : ℝ))
    (fun x => by exact_mod_cast ordMag_pos I F hmag _) (levelConst I F hmag) (L_form I F hmag) x

/-- The factor of the display at a pair of colours. -/
def display (x y : Fin q) : ℂ :=
  ιQ (gridFactor F.coupling (F.colour x).1 (F.colour y).1 *
    F.hadamard (F.colour x).2.1 (F.colour y).2.1 *
    F.phase (F.colour x).1 (F.colour x).2.1 (F.colour x).2.2 *
    F.phase (F.colour y).1 (F.colour y).2.1 (F.colour y).2.2)

theorem A_display (x y : Fin q) :
    I.A x y = ιQ F.scale * display I F x y * ((ordMag I F hmag (F.colour x).2.2 : ℝ) : ℂ) *
      ((ordMag I F hmag (F.colour y).2.2 : ℝ) : ℂ) := by
  have h := A_form I F hmag (F.colour x).1 (F.colour x).2.1 (F.colour x).2.2
    (F.colour y).1 (F.colour y).2.1 (F.colour y).2.2
  simp only [Prod.mk.eta, Equiv.symm_apply_apply] at h
  rw [h]
  unfold display
  simp only [map_mul, map_gridFactor]
  ring

/-- The scalar of the display: `λ ρ_*²`. -/
def liftScale : ℂ :=
  ιQ F.scale * ((ordMag I F hmag (F.colour I.ostar).2.2 : ℝ) : ℂ) *
    ((ordMag I F hmag (F.colour I.ostar).2.2 : ℝ) : ℂ)

theorem liftScale_ne_zero : liftScale I F hmag ≠ 0 := by
  have h1 : ιQ F.scale ≠ 0 := (map_ne_zero ιQ).mpr F.scale_ne_zero
  have h2 : ((ordMag I F hmag (F.colour I.ostar).2.2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ordMag_pos I F hmag _).ne'
  unfold liftScale
  exact mul_ne_zero (mul_ne_zero h1 h2) h2

/-- **Lemma 20.6, ordinary mode: the lift is the display without magnitudes.** -/
theorem lift_display (i j : Fin I.N) :
    (EdgeProblem.ordinary I.lift).entry i j =
      liftScale I F hmag * ιQ (gridFactor F.coupling (F.colour (I.E i)).1 (F.colour (I.E j)).1 *
        F.hadamard (F.colour (I.E i)).2.1 (F.colour (I.E j)).2.1 *
        F.phase (F.colour (I.E i)).1 (F.colour (I.E i)).2.1 (F.colour (I.E i)).2.2 *
        F.phase (F.colour (I.E j)).1 (F.colour (I.E j)).2.1 (F.colour (I.E j)).2.2) := by
  rw [I.lift_entry]
  have pos : ∀ x, (0 : ℝ) < (ordMag I F hmag (F.colour x).2.2 : ℝ) := fun x => by
    exact_mod_cast ordMag_pos I F hmag _
  exact copyTable_eq I.A I.E I.E I.base I.base (ιQ F.scale) (display I F)
    (fun x => (ordMag I F hmag (F.colour x).2.2 : ℝ)) (fun x => (ordMag I F hmag (F.colour x).2.2 : ℝ))
    _ _ pos pos (pos _) (pos _) (A_display I F hmag) (base_form I F hmag) (base_form I F hmag) i j

/-! ### Copies -/

theorem card_E (x : Fin q) :
    (Finset.univ.filter fun i => I.E i = x).card = I.ν (I.levIdx x) := by
  classical
  have h := I.card_copies (fun x' => x' = x)
  rw [Fintype.sum_eq_single x (fun x' hx' => by simp [hx'])] at h
  split_ifs at h with hx
  swap
  · exact absurd rfl hx
  convert h using 2
  ext i
  simp

/-- The number of copies of a colour of twin number `k`. -/
def ordMult (k : Fin F.twins) : ℕ := I.ν (I.levIdx (F.colour.symm (0, ⟨0, F.order_pos⟩, k)))

theorem levIdx_eq_of_L {x x' : Fin q} (h : I.L x = I.L x') : I.levIdx x = I.levIdx x' :=
  I.value_injective (by rw [I.value_levIdx, I.value_levIdx, h])

include hmag in
theorem card_E_mult (x : Fin q) :
    (Finset.univ.filter fun i => I.E i = x).card = ordMult I F (F.colour x).2.2 := by
  rw [card_E]
  unfold ordMult
  rw [levIdx_eq_of_L I (L_eq_of_twin I F hmag (x' := F.colour.symm (0, ⟨0, F.order_pos⟩,
    (F.colour x).2.2)) (by simp))]

include hmag in
theorem ordMult_eq (k k' : Fin F.twins) (h : F.magnitude k = F.magnitude k') :
    ordMult I F k = ordMult I F k' := by
  have hm : ordMag I F hmag k = ordMag I F hmag k' := by
    have := (Classical.choose_spec (hmag k)).2.symm.trans
      (h.trans (Classical.choose_spec (hmag k')).2)
    exact_mod_cast this
  unfold ordMult
  refine congrArg I.ν (levIdx_eq_of_L I ?_)
  have e1 := L_form I F hmag (F.colour.symm (0, ⟨0, F.order_pos⟩, k))
  have e2 := L_form I F hmag (F.colour.symm (0, ⟨0, F.order_pos⟩, k'))
  simp only [Equiv.apply_symm_apply] at e1 e2
  rw [hm] at e1
  exact_mod_cast e1.trans e2.symm

include hmag in
theorem ordMoment :
    MomentLaw (fun i => (F.colour (I.E i)).2.1) (fun i => bitWord (F.colour (I.E i)).1)
      (fun i => ιQ (F.phase (F.colour (I.E i)).1 (F.colour (I.E i)).2.1 (F.colour (I.E i)).2.2)) :=
  momentLaw_of_signLaw ιQ F.colour I.E F.phase F.magnitude F.signLaw (ordMult I F)
    (ordMult_eq I F hmag) (card_E_mult I F hmag)

/-! ### The grid presentation -/

/-- **The grid presentation of the ordinary lift read off the normal form.** -/
def ordinaryGrid : GridPresentation (EdgeProblem.ordinary I.lift).entry :=
  grid ιQ (EdgeProblem.ordinary I.lift).entry F.colour F.colour F.twins_pos F.twins_pos I.E I.E
    I.E_surjective I.E_surjective F.phase F.phase F.phase_root F.phase_root F.hadamard
    F.hadamard_isRootHadamard F.coupling F.coupling_ne_zero F.coupling_pow_four_ne_one
    (liftScale I F hmag) (liftScale_ne_zero I F hmag) (lift_display I F hmag)
    (ordMoment I F hmag) (ordMoment I F hmag)

theorem ordinaryGrid_isOrdinary : (ordinaryGrid I F hmag).IsOrdinary :=
  grid_isOrdinary ιQ _ F.colour F.twins_pos I.E I.E_surjective F.phase F.phase_root F.hadamard
    F.hadamard_isRootHadamard F.hadamard_symm F.coupling F.coupling_ne_zero
    F.coupling_pow_four_ne_one _ (liftScale_ne_zero I F hmag) (lift_display I F hmag)
    (ordMoment I F hmag)

theorem ordinaryGrid_reduced : (ordinaryGrid I F hmag).Reduced :=
  grid_reduced ιQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end SymPlGH.Paper.FormGrid

namespace SymPlGH.Paper

open SymPlGH.Structure SymPlGH.Assembly

/-- **Lemma 20.6, ordinary mode.** The lift built on a block with a normal form
with positive rational magnitudes has an ordinary grid presentation. -/
theorem exists_grid_of_normalForm {q : ℕ} (I : OrdinaryLift.Input q)
    (F : NormalForm I.P.denotation.table) (hmag : ∀ k, ∃ r : ℚ, 0 < r ∧ F.magnitude k = r) :
    ∃ G : GridPresentation (EdgeProblem.ordinary I.lift).entry, G.IsOrdinary :=
  ⟨FormGrid.ordinaryGrid I F hmag, FormGrid.ordinaryGrid_isOrdinary I F hmag⟩

/-- The same, with a reduced ordinary grid presentation. -/
theorem exists_reduced_grid_of_normalForm {q : ℕ} (I : OrdinaryLift.Input q)
    (F : NormalForm I.P.denotation.table) (hmag : ∀ k, ∃ r : ℚ, 0 < r ∧ F.magnitude k = r) :
    ∃ G : GridPresentation (EdgeProblem.ordinary I.lift).entry, G.IsOrdinary ∧ G.Reduced :=
  ⟨FormGrid.ordinaryGrid I F hmag, FormGrid.ordinaryGrid_isOrdinary I F hmag,
    FormGrid.ordinaryGrid_reduced I F hmag⟩

end SymPlGH.Paper

end
