module

public import SymPlGH.Paper.NormalForm.HardnessOrdinary

@[expose] public section

attribute [local simp] Function.swap

/-!
# A passing two-shore run gives a bipartite normal form

Theorem 4.1 in sorted mode. Let `A` be a zero-free rectangular table
and `R` a run of the structural reduction on it whose purification passes the
class tests and whose lift has a reduced presentation `G`. The rows of `A`,
read through the presentation of the lift, form one side of a normal form
(`ShoreRun`), and the columns form the other: they are the rows of the
transposed table, with the transposed presentation of the transposed lift.
The two sides share the core labels and the axes of `G`. Applying the map `J`
back from the purification to the entry formula of `G` gives

  `A(x, y) = J(λ) · ρ_x θ_x · ρ'_y θ'_y · H(a_x, b_y) · ∏_j J(κ_j)^{[s_j(x) ≠ u_j(y)]}`,

a bipartite normal form over `ℂ` (`sortedComplexForm`).

The construction uses of the run only a purification `B` satisfying the profile laws and a
lift of it by admissible multiplicities (`CopyLift`): `sortedRowRunWith`, `sortedColRunWith`
and `sortedComplexFormWith` are the constructions for every admissible pair of copy maps, and
`sortedRowRun`, `sortedColRun`, `sortedComplexForm` their instances for the lift of a run.
-/

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Formula SymPlGH.Paper.Choices
open scoped BigOperators

variable {l r : ℕ}

/-- The transposed presentation of a lift, as a presentation of the lift of the
transposed table. -/
def transposedLiftPresentation {m n : ℕ} {B : Fin l → Fin r → ℂ} {E : Fin m → Fin l}
    {E' : Fin n → Fin r} {w : Fin l → ℂ} {w' : Fin r → ℂ}
    (G : GridPresentation (copyTable B E E' w w')) :
    GridPresentation (copyTable (transposeTable B) E' E w' w) :=
  { G.transpose with
    entry := fun y x => by
      have h := G.transpose.entry y x
      have e : copyTable (transposeTable B) E' E w' w y x =
        transposeTable (copyTable B E E' w w') y x := by
        simp only [copyTable, transposeTable]
        ring
      rw [e]
      exact h }

section SortedWith

variable {A B : Fin l → Fin r → ℂ} (hA : ∀ x y, A x y ≠ 0) (hP : IsPurification A B)
  (pass : ProfileLaws B) (L : CopyLift B) (hl : 0 < l) (hr : 0 < r) (G : GridPresentation L.table)

/-- The reference column. -/
def refColumn (hr : 0 < r) : Fin r := ⟨0, hr⟩

/-- The presentation of a lift by admissible multiplicities with both endpoint factors
normalized. -/
def sortedNormPresentationWith :
    GridPresentation (copyTable B L.E L.E' (normFactor L.t (refColour hl))
      (normFactor L.t' (refColumn hr))) :=
  G.rescale ((((L.t (refColour hl) * L.t' (refColumn hr) : ℝ) : ℂ))⁻¹)
    (inv_ne_zero (by exact_mod_cast (mul_pos (L.t_pos _) (L.t'_pos _)).ne')) (by
      intro i j
      have h := copyTable_normFactor B L.E L.E' L.t L.t' L.t_pos
        L.t'_pos (refColour hl) (refColumn hr) i j
      have hc : (((L.t (refColour hl) * L.t' (refColumn hr) : ℝ) : ℂ)) ≠ 0 := by
        exact_mod_cast (mul_pos (L.t_pos _) (L.t'_pos _)).ne'
      change _ = _ * copyTable B L.E L.E' (fun x => (L.t x : ℂ))
        (fun y => (L.t' y : ℂ)) i j
      rw [h, ← mul_assoc, inv_mul_cancel₀ hc, one_mul])

/-- **The rows of a lift by admissible multiplicities of a purification**: one side of a
normal form for every admissible copy map. -/
def sortedRowRunWith : ShoreRun B A where
  T := hP.backTransport hA
  m := L.m
  n := L.n
  E := L.E
  E' := L.E'
  onto := L.onto
  onto' := L.onto'
  w := normFactor L.t (refColour hl)
  w' := normFactor L.t' (refColumn hr)
  G := sortedNormPresentationWith L hl hr G
  hl := hl
  hr := hr
  live := hP.1
  t := fun x => L.t x / L.t (refColour hl)
  t_pos := fun x => div_pos (L.t_pos x) (L.t_pos _)
  w_eq := fun _ => rfl
  w'_ne_zero := normFactor_ne_zero L.t'_pos _
  w_purified := isPurified_normFactor (hP.backTransport hA).positive
    (hP.backTransport hA).purified hP.1 hr pass.1 L.t_pos
    L.t_norm (refColour hl)
  w_level := fun x x' h => (level_eq_of_t_eq' L.t L.t_pos L.t_norm
    hP.1 hr
    x x').mp ((normFactor_eq_iff' L.t_pos _ x x').mp h)
  level_w := fun x x' h => (normFactor_eq_iff' L.t_pos _ x x').mpr
    ((level_eq_of_t_eq' L.t L.t_pos L.t_norm hP.1 hr x x').mpr h)
  law := pass.1
  M := L.M
  mult := L.mult
  admissible := L.admissible

include hP in
theorem live_transposeWith : ∀ y x, transposeTable B y x ≠ 0 := fun y x => hP.1 x y

/-- **The columns of a lift by admissible multiplicities of a purification**, as the rows of
the transposed table. -/
def sortedColRunWith : ShoreRun (transposeTable B) (transposeTable A) where
  T := (hP.backTransport hA).transpose
  m := L.n
  n := L.m
  E := L.E'
  E' := L.E
  onto := L.onto'
  onto' := L.onto
  w := normFactor L.t' (refColumn hr)
  w' := normFactor L.t (refColour hl)
  G := transposedLiftPresentation (sortedNormPresentationWith L hl hr G)
  hl := hr
  hr := hl
  live := live_transposeWith hP
  t := fun y => L.t' y / L.t' (refColumn hr)
  t_pos := fun y => div_pos (L.t'_pos y) (L.t'_pos _)
  w_eq := fun _ => rfl
  w'_ne_zero := normFactor_ne_zero L.t_pos _
  w_purified := isPurified_normFactor (hP.backTransport hA).transpose.positive
    (hP.backTransport hA).transpose.purified (live_transposeWith hP) hl pass.2
    L.t'_pos L.t'_norm (refColumn hr)
  w_level := fun y y' h => (level_eq_of_t_eq' L.t' L.t'_pos L.t'_norm
    (live_transposeWith hP)
    hl y y').mp ((normFactor_eq_iff' L.t'_pos _ y y').mp h)
  level_w := fun y y' h => (normFactor_eq_iff' L.t'_pos _ y y').mpr
    ((level_eq_of_t_eq' L.t' L.t'_pos L.t'_norm (live_transposeWith hP) hl y y').mpr h)
  law := pass.2
  M := L.M'
  mult := L.mult'
  admissible := L.admissible'

theorem sortedRowRunWith_norm (x x' : Fin l) :
    (sortedRowRunWith hA hP pass L hl hr G).t x ^ 2 * rowLevel B x =
      (sortedRowRunWith hA hP pass L hl hr G).t x' ^ 2 * rowLevel B x' :=
  norm_div_ref L.t_norm (refColour hl) x x'

theorem sortedColRunWith_norm (y y' : Fin r) :
    (sortedColRunWith hA hP pass L hl hr G).t y ^ 2 * rowLevel (transposeTable B) y =
      (sortedColRunWith hA hP pass L hl hr G).t y' ^ 2 * rowLevel (transposeTable B) y' :=
  norm_div_ref L.t'_norm (refColumn hr) y y'

/-- **The original entries in presentation form, sorted mode** (Theorem 4.1), for a lift by
admissible multiplicities. -/
theorem sorted_entryWith (x : Fin l) (y : Fin r) :
    A x y = transport (sortedRowRunWith hA hP pass L hl hr G).T.π (sortedRowRunWith hA hP pass L hl hr G).T.γ
        (sortedRowRunWith hA hP pass L hl hr G).G.scale *
      ((sortedRowRunWith hA hP pass L hl hr G).μ x * (sortedRowRunWith hA hP pass L hl hr G).θ x) *
      ((sortedColRunWith hA hP pass L hl hr G).μ y * (sortedColRunWith hA hP pass L hl hr G).θ y) *
      (sortedRowRunWith hA hP pass L hl hr G).G.core
        ((sortedRowRunWith hA hP pass L hl hr G).G.leftCore ((sortedRowRunWith hA hP pass L hl hr G).ι x))
        ((sortedRowRunWith hA hP pass L hl hr G).G.rightCore ((sortedColRunWith hA hP pass L hl hr G).ι y)) *
      wordFactor (fun ν => transport (sortedRowRunWith hA hP pass L hl hr G).T.π
          (sortedRowRunWith hA hP pass L hl hr G).T.γ ((sortedRowRunWith hA hP pass L hl hr G).G.axis ν))
        ((sortedRowRunWith hA hP pass L hl hr G).G.leftWord ((sortedRowRunWith hA hP pass L hl hr G).ι x))
        ((sortedRowRunWith hA hP pass L hl hr G).G.rightWord ((sortedColRunWith hA hP pass L hl hr G).ι y)) :=
  (sortedRowRunWith hA hP pass L hl hr G).entry_gen (fun y =>
    (sortedColRunWith hA hP pass L hl hr G).w_purified y) x y

variable (red : G.Reduced)

/-- **The bipartite normal form over `ℂ` of a reduced presentation of a lift by admissible
multiplicities** (Lemma 25.6(i)), for every admissible copy map. -/
def sortedComplexFormWith
    (SL : ShoreForm (sortedRowRunWith hA hP pass L hl hr G).word (sortedRowRunWith hA hP pass L hl hr G).index
      (sortedRowRunWith hA hP pass L hl hr G).μ (sortedRowRunWith hA hP pass L hl hr G).θ)
    (SR : ShoreForm (sortedColRunWith hA hP pass L hl hr G).word (sortedColRunWith hA hP pass L hl hr G).index
      (sortedColRunWith hA hP pass L hl hr G).μ (sortedColRunWith hA hP pass L hl hr G).θ) :
    BipartiteNormalForm A where
  bits := (sortedRowRunWith hA hP pass L hl hr G).e
  order := (sortedRowRunWith hA hP pass L hl hr G).mC
  rowTwins := SL.twins
  colTwins := SR.twins
  order_pos := Fintype.card_pos_iff.mpr
    ⟨(sortedRowRunWith hA hP pass L hl hr G).G.leftCore
      ((sortedRowRunWith hA hP pass L hl hr G).ι (refColour hl))⟩
  rowTwins_pos := SL.twins_pos
  colTwins_pos := SR.twins_pos
  rowColour := SL.colour
  colColour := SR.colour
  scale := transport (sortedRowRunWith hA hP pass L hl hr G).T.π (sortedRowRunWith hA hP pass L hl hr G).T.γ
    (sortedRowRunWith hA hP pass L hl hr G).G.scale
  scale_ne_zero := transport_ne_zero (sortedRowRunWith hA hP pass L hl hr G).T.injective
    (sortedRowRunWith hA hP pass L hl hr G).T.positive
    (isPurified_scale B _ _ _ _ (sortedRowRunWith hA hP pass L hl hr G).G
      (sortedRowRunWith hA hP pass L hl hr G).T.positive
      (Fin.pos ((sortedRowRunWith hA hP pass L hl hr G).ι (refColour hl)))
      (isPurified_copyTable B _ _ _ _ (sortedRowRunWith hA hP pass L hl hr G).T.purified
        (sortedRowRunWith hA hP pass L hl hr G).w_purified (sortedColRunWith hA hP pass L hl hr G).w_purified))
  coupling j := transport (sortedRowRunWith hA hP pass L hl hr G).T.π (sortedRowRunWith hA hP pass L hl hr G).T.γ
    ((sortedRowRunWith hA hP pass L hl hr G).G.axis ((sortedRowRunWith hA hP pass L hl hr G).eA.symm j))
  coupling_ne_zero j := transport_ne_zero (sortedRowRunWith hA hP pass L hl hr G).T.injective
    (sortedRowRunWith hA hP pass L hl hr G).T.positive
    (isPurified_axis B _ _ _ _ (sortedRowRunWith hA hP pass L hl hr G).G
      (sortedRowRunWith hA hP pass L hl hr G).T.positive
      (Fin.pos ((sortedRowRunWith hA hP pass L hl hr G).ι (refColour hl)))
      (isPurified_copyTable B _ _ _ _ (sortedRowRunWith hA hP pass L hl hr G).T.purified
        (sortedRowRunWith hA hP pass L hl hr G).w_purified (sortedColRunWith hA hP pass L hl hr G).w_purified) _)
  coupling_pow_four_ne_one j := (sortedRowRunWith hA hP pass L hl hr G).coupling_pow_four
    (fun y => (sortedColRunWith hA hP pass L hl hr G).w_purified y) red _
  hadamard a b := (sortedRowRunWith hA hP pass L hl hr G).G.core
    ((sortedRowRunWith hA hP pass L hl hr G).eC.symm a) ((sortedRowRunWith hA hP pass L hl hr G).eC.symm b)
  hadamard_isRootHadamard := isRootHadamard_core _ _
  rowMagnitude := SL.magnitude
  colMagnitude := SR.magnitude
  rowMagnitude_reduced := SL.magnitude_reduced
  colMagnitude_reduced := SR.magnitude_reduced
  rowPhase := SL.phase
  colPhase := SR.phase
  rowPhase_root := SL.phase_root
  colPhase_root := SR.phase_root
  entry := by
    have key : ∀ x y, A x y = transport (sortedRowRunWith hA hP pass L hl hr G).T.π
        (sortedRowRunWith hA hP pass L hl hr G).T.γ (sortedRowRunWith hA hP pass L hl hr G).G.scale *
        gridFactor (fun j => transport (sortedRowRunWith hA hP pass L hl hr G).T.π
          (sortedRowRunWith hA hP pass L hl hr G).T.γ ((sortedRowRunWith hA hP pass L hl hr G).G.axis
            ((sortedRowRunWith hA hP pass L hl hr G).eA.symm j))) (SL.colour x).1 (SR.colour y).1 *
        (sortedRowRunWith hA hP pass L hl hr G).G.core
          ((sortedRowRunWith hA hP pass L hl hr G).eC.symm (SL.colour x).2.1)
          ((sortedRowRunWith hA hP pass L hl hr G).eC.symm (SR.colour y).2.1) *
        SL.magnitude (SL.colour x).2.2 * SR.magnitude (SR.colour y).2.2 *
        SL.phase (SL.colour x).1 (SL.colour x).2.1 (SL.colour x).2.2 *
        SR.phase (SR.colour y).1 (SR.colour y).2.1 (SR.colour y).2.2 := by
      intro x y
      rw [SL.magnitude_colour, SR.magnitude_colour, SL.phase_colour, SR.phase_colour,
        SL.colour_word, SR.colour_word, SL.colour_index, SR.colour_index,
        (sortedRowRunWith hA hP pass L hl hr G).entry_gen
          (fun y => (sortedColRunWith hA hP pass L hl hr G).w_purified y) x y]
      have hg := gridFactor_wordBits (sortedRowRunWith hA hP pass L hl hr G).eA
        (fun ν => transport (sortedRowRunWith hA hP pass L hl hr G).T.π
          (sortedRowRunWith hA hP pass L hl hr G).T.γ
          ((sortedRowRunWith hA hP pass L hl hr G).G.axis ν))
        ((sortedRowRunWith hA hP pass L hl hr G).G.leftWord ((sortedRowRunWith hA hP pass L hl hr G).ι x))
        ((sortedRowRunWith hA hP pass L hl hr G).G.rightWord
          (Function.surjInv (sortedRowRunWith hA hP pass L hl hr G).onto' y))
      have hw1 : (sortedRowRunWith hA hP pass L hl hr G).word x = fun j =>
          boolBit ((sortedRowRunWith hA hP pass L hl hr G).G.leftWord
            ((sortedRowRunWith hA hP pass L hl hr G).ι x)
            ((sortedRowRunWith hA hP pass L hl hr G).eA.symm j)) := rfl
      have hw2 : (sortedColRunWith hA hP pass L hl hr G).word y = fun j =>
          boolBit ((sortedRowRunWith hA hP pass L hl hr G).G.rightWord
            (Function.surjInv (sortedRowRunWith hA hP pass L hl hr G).onto' y)
            ((sortedRowRunWith hA hP pass L hl hr G).eA.symm j)) := rfl
      have hi1 : (sortedRowRunWith hA hP pass L hl hr G).eC.symm
        ((sortedRowRunWith hA hP pass L hl hr G).index x) =
          (sortedRowRunWith hA hP pass L hl hr G).G.leftCore ((sortedRowRunWith hA hP pass L hl hr G).ι x) :=
        Equiv.symm_apply_apply _ _
      have hi2 : (sortedRowRunWith hA hP pass L hl hr G).eC.symm
        ((sortedColRunWith hA hP pass L hl hr G).index y) =
          (sortedRowRunWith hA hP pass L hl hr G).G.rightCore
            (Function.surjInv (sortedRowRunWith hA hP pass L hl hr G).onto' y) :=
        Equiv.symm_apply_apply _ _
      have hμ2 : (sortedColRunWith hA hP pass L hl hr G).μ y =
          (transport (sortedRowRunWith hA hP pass L hl hr G).T.π (sortedRowRunWith hA hP pass L hl hr G).T.γ
            ((sortedRowRunWith hA hP pass L hl hr G).w' y))⁻¹ := rfl
      have hθ2 : (sortedColRunWith hA hP pass L hl hr G).θ y =
          (sortedRowRunWith hA hP pass L hl hr G).G.rightPhase
            (Function.surjInv (sortedRowRunWith hA hP pass L hl hr G).onto' y) := rfl
      rw [hw1, hw2, hg, hi1, hi2, hμ2, hθ2]
      ring
    intro s a k s' a' k'
    have := key (SL.colour.symm (s, a, k)) (SR.colour.symm (s', a', k'))
    simp only [Equiv.apply_symm_apply] at this
    exact this
  rowProfileLaw := SL.profileLaw
  rowSignLaw := SL.signLaw
  colProfileLaw := SR.profileLaw
  colSignLaw := SR.signLaw

end SortedWith

section Sorted

variable {A : Fin l → Fin r → ℂ} (hA : ∀ x y, A x y ≠ 0) (R : Run A) (pass : ProfileLaws R.B)
  (hl : 0 < l) (hr : 0 < r) (G : GridPresentation R.lift.table)

/-- The presentation of the lift with both endpoint factors normalized. -/
def sortedNormPresentation :
    GridPresentation (copyTable R.B R.lift.E R.lift.E' (normFactor R.lift.t (refColour hl))
      (normFactor R.lift.t' (refColumn hr))) :=
  sortedNormPresentationWith R.lift.toCopyLift hl hr G

/-- The rows of a passing two-shore run. -/
def sortedRowRun : ShoreRun R.B A :=
  sortedRowRunWith hA R.purification pass R.lift.toCopyLift hl hr G

theorem live_transpose : ∀ y x, transposeTable R.B y x ≠ 0 := live_transposeWith R.purification

/-- The columns of a passing two-shore run, as the rows of the transposed table. -/
def sortedColRun : ShoreRun (transposeTable R.B) (transposeTable A) :=
  sortedColRunWith hA R.purification pass R.lift.toCopyLift hl hr G

/-- **The original entries in presentation form, sorted mode** (Theorem 4.1). -/
theorem sorted_entry (x : Fin l) (y : Fin r) :
    A x y = transport (sortedRowRun hA R pass hl hr G).T.π (sortedRowRun hA R pass hl hr G).T.γ
        (sortedRowRun hA R pass hl hr G).G.scale *
      ((sortedRowRun hA R pass hl hr G).μ x * (sortedRowRun hA R pass hl hr G).θ x) *
      ((sortedColRun hA R pass hl hr G).μ y * (sortedColRun hA R pass hl hr G).θ y) *
      (sortedRowRun hA R pass hl hr G).G.core
        ((sortedRowRun hA R pass hl hr G).G.leftCore ((sortedRowRun hA R pass hl hr G).ι x))
        ((sortedRowRun hA R pass hl hr G).G.rightCore ((sortedColRun hA R pass hl hr G).ι y)) *
      wordFactor (fun ν => transport (sortedRowRun hA R pass hl hr G).T.π
          (sortedRowRun hA R pass hl hr G).T.γ ((sortedRowRun hA R pass hl hr G).G.axis ν))
        ((sortedRowRun hA R pass hl hr G).G.leftWord ((sortedRowRun hA R pass hl hr G).ι x))
        ((sortedRowRun hA R pass hl hr G).G.rightWord ((sortedColRun hA R pass hl hr G).ι y)) :=
  sorted_entryWith hA R.purification pass R.lift.toCopyLift hl hr G x y

variable (red : G.Reduced)

/-- **The bipartite normal form over `ℂ` of a passing two-shore run.** -/
def sortedComplexForm
    (SL : ShoreForm (sortedRowRun hA R pass hl hr G).word (sortedRowRun hA R pass hl hr G).index
      (sortedRowRun hA R pass hl hr G).μ (sortedRowRun hA R pass hl hr G).θ)
    (SR : ShoreForm (sortedColRun hA R pass hl hr G).word (sortedColRun hA R pass hl hr G).index
      (sortedColRun hA R pass hl hr G).μ (sortedColRun hA R pass hl hr G).θ) :
    BipartiteNormalForm A :=
  sortedComplexFormWith hA R.purification pass R.lift.toCopyLift hl hr G red SL SR

end Sorted

end SymPlGH.Paper
