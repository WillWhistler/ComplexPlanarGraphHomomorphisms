module

public import SymPlGH.Decision.Loops.Cut.SumParts
public import SymPlGH.Decision.Loops.Cut.GradingLetter
public import SymPlGH.Decision.Bounded.Dims
public import SymPlGH.Decision.Loops.Cut.GradedRules

/-!
# The grading letters of a sum of corners (Section 44)

Section 44 (for each grading letter `s` a bimodule, a conjugate `s̄`, and two cups are taken, with positive
scalars and both snakes checked; the graded test is used over the resulting sum of corners; loop letters).

* `LetterStrand.toPair`: a grading letter with both cups as a conjugate pair, the Gram of its second cup `λ`;
* `unitPairScaled`: the unit with its cups scaled so that the Gram of the second cup is `λ`;
* `GLetS.ofPair`: **a grading letter of the graded checks** from a conjugate pair whose second cup has Gram `λ` and
  presentations of its wraps of the unit and of the letters, with all memberships from bounded expressions of all
  maps (`GenAll`);
* `card_ge_of_orthDecomp`: the realized sizes of the summands of an orthogonal sum add up to at most its size;
* `isometry_whiskerLeft_part`, `rowIso_whiskerLeft_part`: a flattened range of one corner, followed by a range with
  parts, is carried isometrically to the flattened product with the part of that corner, so has the columns of a row
  of that product;
* `rprodL`, `lprodL`, `SumParts.strandV`, `SumParts.strandVb`: the parts of the strand of a string of grading letters
  and of its conjugate, from the parts of the letters, are the products of the parts of the letters at every corner
  (`SumParts.strandV_P`, `SumParts.strandVb_P`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Tensor.Symmetry SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Bounded

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-! ### Grading letters as conjugate pairs -/

section Pairs

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dK : MonoidalDagger K}

/-- **A grading letter with both cups as a conjugate pair**: the second cup `c_s` and the cup `d_s`. -/
def LetterStrand.toPair (ls : LetterStrand dK) : ConjugatePair dK ls.g.s where
  dual := ls.g.sb
  s := ls.cupR
  r := ls.g.cup
  zig := by
    calc ls.g.sb ◁ ls.cupR ≫ (α_ _ _ _).inv ≫ dK.adjoint ls.g.cup ▷ ls.g.sb
        = (ρ_ ls.g.sb).hom ≫ ((ρ_ ls.g.sb).inv ≫ ls.g.sb ◁ ls.cupR ≫ (α_ _ _ _).inv ≫
          dK.adjoint ls.g.cup ▷ ls.g.sb ≫ (λ_ ls.g.sb).hom) ≫ (λ_ ls.g.sb).inv := by simp
      _ = (ρ_ ls.g.sb).hom ≫ (λ_ ls.g.sb).inv := by rw [ls.snake2, Category.id_comp]
  zag := by
    calc ls.cupR ▷ ls.g.s ≫ (α_ _ _ _).hom ≫ ls.g.s ◁ dK.adjoint ls.g.cup
        = (λ_ ls.g.s).hom ≫ ((λ_ ls.g.s).inv ≫ ls.cupR ▷ ls.g.s ≫ (α_ _ _ _).hom ≫
          ls.g.s ◁ dK.adjoint ls.g.cup ≫ (ρ_ ls.g.s).hom) ≫ (ρ_ ls.g.s).inv := by simp
      _ = (λ_ ls.g.s).hom ≫ (ρ_ ls.g.s).inv := by rw [ls.snake, Category.id_comp]

/-- The pairing map of a letter strand followed by its adjoint is `λ` times the identity. -/
theorem LetterStrand.toPair_r_gram (ls : LetterStrand dK) :
    ls.toPair.r ≫ dK.adjoint ls.toPair.r = (ls.g.lam : ℂ) • 𝟙 _ :=
  ls.g.cup_iso

variable (dK) in
/-- **The unit with its cups scaled** so that the Gram of the second cup is `λ`. -/
def unitPairScaled (lam : ℝ) (hlam : 0 < lam) : ConjugatePair dK (𝟙_ K) :=
  (LetterStrand.unit dK).toPair.scale ((Real.sqrt lam : ℂ)⁻¹)
    (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hlam).ne'))

/-- The pairing map of the scaled unit pair followed by its adjoint is `λ` times the identity. -/
theorem unitPairScaled_r_gram (lam : ℝ) (hlam : 0 < lam) :
    (unitPairScaled dK lam hlam).r ≫ dK.adjoint (unitPairScaled dK lam hlam).r = (lam : ℂ) • 𝟙 _ := by
  have hs : star ((Real.sqrt lam : ℂ)⁻¹) = (Real.sqrt lam : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hg := (LetterStrand.unit dK).toPair_r_gram
  change ((star ((Real.sqrt lam : ℂ)⁻¹))⁻¹ • (LetterStrand.unit dK).toPair.r) ≫
      dK.adjoint ((star ((Real.sqrt lam : ℂ)⁻¹))⁻¹ • (LetterStrand.unit dK).toPair.r) = _
  rw [map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, hg, smul_smul, hs, inv_inv, starRingEnd_apply,
    Complex.star_def, Complex.conj_ofReal]
  have hl : ((Real.sqrt lam : ℂ) * (Real.sqrt lam : ℂ)) * ((1 : ℝ) : ℂ) = (lam : ℂ) := by
    rw [Complex.ofReal_one, mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt hlam.le]
  change ((Real.sqrt lam : ℂ) * (Real.sqrt lam : ℂ)) • (((1 : ℝ) : ℂ) • 𝟙 (𝟙_ K)) = _
  rw [smul_smul, hl]

end Pairs

/-! ### Grading letters from conjugate pairs -/

section Letters

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- The grading of a conjugate pair whose second cup has Gram `λ`. -/
@[reducible] def pairGrading {X : C} (P : ConjugatePair d X) {lam : ℝ} (hlam : 0 < lam)
    (hgram : P.r ≫ d.adjoint P.r = (lam : ℂ) • 𝟙 _) : Grading d where
  s := X
  sb := P.dual
  cup := P.r
  lam := lam
  lam_pos := hlam
  cup_iso := hgram

/-- **A grading letter of the graded checks from a conjugate pair** whose second cup has Gram `λ`, and presentations
of the wraps of the unit and of the letters with words of at most `w` leaves, when every map between words of at most
`d₀` leaves has a bounded expression, `d₀ ≥ 3 w`, `d₀ ≥ 1 + w`, and the generators have at most `mg` leaves in total
with `d₀ ≥ w mg` (as `GLetS.ofStrand`). -/
def GLetS.ofPair {X : C} (P : ConjugatePair d X) {lam : ℝ} (hlam : 0 < lam)
    (hgram : P.r ≫ d.adjoint P.r = (lam : ℂ) • 𝟙 _) (W : WrapData (genWordCat d G) (pairGrading P hlam hgram))
    {w E₀ d₀ mg : ℕ} (hU : ∀ i, wleaves (W.unit.P i) ≤ w) (hL : ∀ l i, wleaves ((W.letter l).P i) ≤ w)
    (hall : GenAll d R D G E₀ d₀) (hw : 3 * w ≤ d₀) (hw1 : 1 + w ≤ d₀) (hgw : w * mg ≤ d₀)
    (hG : ∀ X Y, ∀ f ∈ G X Y, wleaves X + wleaves Y ≤ mg) : GLetS (d := d) G where
  g := pairGrading P hlam hgram
  W := W
  hW := checks_of_genAll W hU hL hall hw
  hG X Y f hf := mem_of_genAll hall (wp_leaves W (checks_of_genAll W hU hL hall hw) hU hL X)
    (wp_leaves W (checks_of_genAll W hU hL hall hw) hU hL Y)
    (by rw [← Nat.mul_add]; exact (Nat.mul_le_mul_left w (hG X Y f hf)).trans hgw) _
  cupR := P.s
  snake := pair_snake_s P
  cupR_mem := mem_of_genAll hall (a := 1) (fun _ => le_rfl)
    (wp_leaves W (checks_of_genAll W hU hL hall hw) hU hL .empty) (by simp only [wleaves]; omega) _
  snake2 := pair_snake_r P

end Letters

/-! ### Sizes of orthogonal sums -/

section Sizes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **The realized sizes of the summands of an orthogonal sum add up to at most its size.** -/
theorem card_ge_of_orthDecomp {X : C} {n : ℕ} {A : Fin n → C} (O : OrthDecomp d X n A) :
    ∑ j, Fintype.card (G.obj (A j)).bim.ι ≤ Fintype.card (G.obj X).bim.ι := by
  classical
  let P : Matrix (G.obj X).bim.ι (Σ j, (G.obj (A j)).bim.ι) ℂ :=
    Matrix.of fun x y => mat (G.map (O.ι y.1)) x y.2
  let Q : Matrix (Σ j, (G.obj (A j)).bim.ι) (G.obj X).bim.ι ℂ :=
    Matrix.of fun y x => mat (G.map (d.adjoint (O.ι y.1))) y.2 x
  have hQP : Q * P = 1 := by
    ext ⟨j, a⟩ ⟨j', a'⟩
    have e : (Q * P) ⟨j, a⟩ ⟨j', a'⟩ = mat (G.map (O.ι j' ≫ d.adjoint (O.ι j))) a a' := by
      rw [G.map_comp, mat_comp, Matrix.mul_apply, Matrix.mul_apply]
      rfl
    rw [e]
    by_cases hj : j' = j
    · subst hj
      rw [O.iso, G.map_id, mat_id, Matrix.one_apply, Matrix.one_apply]
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
    · rw [O.orth j' j hj, map_zero, mat_zero, Matrix.zero_apply, Matrix.one_apply_ne]
      intro hjj
      exact hj (congrArg Sigma.fst hjj).symm
  have := SymPlGH.Decision.Compile.Bal.card_le_of_mul_eq_one Q P hQP
  rwa [Fintype.card_sigma] at this

end Sizes

/-! ### A flattened range followed by a range with parts -/

section FlatLeft

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (e : 𝟙_ C ⟶ 𝟙_ C)

variable {N : ℕ} {o : Fin N → (𝟙_ C ⟶ 𝟙_ C)} [∀ c, Fact (UnitProj d (o c))]
  {h : ∀ c (X : TargetRanges d), Absorbs d (o c) X → SymRange d e X}

/-- **A flattened range of one corner followed by a range with parts** embeds isometrically in the flattened product
with the part of that corner. -/
theorem isometry_whiskerLeft_part {j : Fin N} (Z : TargetRanges (Corner.dagger (d := d) (o := o j)))
    {V : TargetRanges (symDagger d e)} (S : SumParts e h V) :
    (𝟙 (flatSAt e h j Z) ⊗ₘ S.π j) ≫
      (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint
        (𝟙 (flatSAt e h j Z) ⊗ₘ S.π j : flatSAt e h j Z ⊗ V ⟶ flatSAt e h j Z ⊗ flatSAt e h j (S.P j)) =
      𝟙 _ := by
  rw [Graded.adjoint_tensorHom (DaggerKaroubi.monoidalDagger (symDagger d e)), tensorHom_comp_tensorHom,
    (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint_id, Category.id_comp, S.hπ j, id_tensorHom,
    whiskerLeft_lact, uract_flatAt_eq e h (Fact.out : UnitProj d (o j)).idem Z, id_whiskerRight]

variable {κ Λ : Type} {Rs : κ → TargetRanges (symDagger d e)} {Ds : Λ → TargetRanges (symDagger d e)}
  {Rc : ∀ c, κ → TargetRanges (Corner.dagger (d := d) (o := o c))}
  {Dc : ∀ c, Λ → TargetRanges (Corner.dagger (d := d) (o := o c))}
  (OR : ∀ x, OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d e)) (Rs x) N (fun c => flatSAt e h c (Rc c x)))
  (OD : ∀ b, OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d e)) (Ds b) N (fun c => flatSAt e h c (Dc c b)))

include OR OD in
/-- **The columns of a flattened range of one corner followed by a range with parts**, from a row of the product of
the range with the part of that corner. -/
theorem rowIso_whiskerLeft_part {j : Fin N} (Z : TargetRanges (Corner.dagger (d := d) (o := o j)))
    {V : TargetRanges (symDagger d e)} (S : SumParts e h V) {ls : List (List (Λ ⊕ κ))}
    (hB : RowIso (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o j))) (Z ⊗ S.P j)
      (fun l => real (gl (Rc j) (Dc j)) (listW l)) ls) :
    RowIso (DaggerKaroubi.monoidalDagger (symDagger d e)) (flatSAt e h j Z ⊗ V) (fun l => real (gl Rs Ds) (listW l))
      ls :=
  rowIso_of_part OR OD (B := Z ⊗ S.P j) hB (𝟙 (flatSAt e h j Z) ⊗ₘ S.π j) (isometry_whiskerLeft_part e Z S)

end FlatLeft

/-! ### Products along strings -/

section Products

variable {K : Type*} [Category K] [MonoidalCategory K] {ι' : Type*}

/-- **The right-nested product along a string**, ending with the unit. -/
def rprodL (A : ι' → K) : List ι' → K
  | [] => 𝟙_ K
  | x :: w => A x ⊗ rprodL A w

/-- **The reversed product along a string**, starting with the unit. -/
def lprodL (A : ι' → K) : List ι' → K
  | [] => 𝟙_ K
  | x :: w => lprodL A w ⊗ A x

end Products

section StrandParts

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {e : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d e)]
  {N : ℕ} {o : Fin N → (𝟙_ C ⟶ 𝟙_ C)} [∀ c, Fact (UnitProj d (o c))]
  {h : ∀ c (X : TargetRanges d), Absorbs d (o c) X → SymRange d e X}
  (horth : ∀ c c', c ≠ c' → o c ≫ o c' = 0) (he : e = ∑ c, o c)
  {κ Λ : Type} {R : κ → TargetRanges (symDagger d e)} {D : Λ → TargetRanges (symDagger d e)}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)} {Φ : Factors}
  (ltr : GLetter Φ.n → GLetS (d := DaggerKaroubi.monoidalDagger (symDagger d e)) G)

/-- **The parts of the strand of a string** from the parts of its letters. -/
def SumParts.strandV (SA : ∀ x, SumParts e h (ltr x).g.s) :
    ∀ u : List (GLetter Φ.n), SumParts e h (strS ltr u).V
  | [] => SumParts.unit e h
  | x :: w => (SA x).tensor horth he (SumParts.strandV SA w)

/-- **The parts of the conjugate strand of a string** from the parts of the conjugates of its letters. -/
def SumParts.strandVb (SA : ∀ x, SumParts e h (ltr x).g.sb) :
    ∀ u : List (GLetter Φ.n), SumParts e h (strS ltr u).Vb
  | [] => SumParts.unit e h
  | x :: w => (SumParts.strandVb SA w).tensor horth he (SA x)

/-- The parts of the strand of a word are the right products of the parts of its letters. -/
theorem SumParts.strandV_P (SA : ∀ x, SumParts e h (ltr x).g.s) (c : Fin N) :
    ∀ u, (SumParts.strandV horth he ltr SA u).P c = rprodL (fun x => (SA x).P c) u
  | [] => rfl
  | x :: w => by
    change (SA x).P c ⊗ (SumParts.strandV horth he ltr SA w).P c = (SA x).P c ⊗ rprodL (fun x => (SA x).P c) w
    rw [SumParts.strandV_P SA c w]

/-- The parts of the conjugate strand of a word are the left products of the parts of its letters. -/
theorem SumParts.strandVb_P (SA : ∀ x, SumParts e h (ltr x).g.sb) (c : Fin N) :
    ∀ u, (SumParts.strandVb horth he ltr SA u).P c = lprodL (fun x => (SA x).P c) u
  | [] => rfl
  | x :: w => by
    change (SumParts.strandVb horth he ltr SA w).P c ⊗ (SA x).P c = lprodL (fun x => (SA x).P c) w ⊗ (SA x).P c
    rw [SumParts.strandVb_P SA c w]

end StrandParts

end SymPlGH.Decision.Loops.Cut
