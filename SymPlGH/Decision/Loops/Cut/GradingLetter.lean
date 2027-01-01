module

public import SymPlGH.Decision.Loops.Cut.LoopGrading
public import SymPlGH.Decision.Spaces.Graded.GenNSharpAll
public import SymPlGH.Decision.Spaces.Graded.GStrand
public import SymPlGH.Decision.Spaces.Pair.Remainders

/-!
# The grading letters of the graded word test from strands and bounded presentations (Section 44)

Section 44 (for each grading letter `s` a bimodule, a conjugate `s̄`, and two cups are taken, with positive
scalars and both snakes checked; presentations of the conjugations of the unit and of the generating letters are
given. Membership of `c_s` and of `ρ_A = q_{A,1}`, `ℓ_A = q_{1,A}` is checked on this list, and of `F_s` on
the finite generating arrows of `T`), with Theorem 44.4 (for every fixed test at the identity part the maps in
question are in `𝒞` ... Since `T` is full, the required maps belong to `T`): when every map between words of at
most `d₀` leaves in total has a bounded generating expression (`GenAll`), every membership of Section 44 between
presented objects whose words have at most `w` leaves is a bounded membership (`memN_of_genAll`, `projN_of_genAll`).

* `LetterStrand.toRanges`: a grading letter with both cups, read in the self-adjoint ranges by the ranges of
  identities;
* `wp_leaves`: the presented wrap of a word of `n` leaves has words of at most `w n` leaves when the wraps of the unit
  and of the letters have words of at most `w` leaves;
* `checks_of_genAll`, `GLetS.ofStrand`: **a grading letter of the graded checks** (`GLetS`) from a strand and
  presentations of its wraps of the unit and of the letters, with all memberships from `GenAll`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### Strands in the self-adjoint ranges -/

section Ranges

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dK : MonoidalDagger K}

/-- **A grading letter with both cups, in the self-adjoint ranges** (the ranges of identities). -/
def LetterStrand.toRanges (ls : LetterStrand dK) : LetterStrand (DaggerKaroubi.monoidalDagger dK) where
  g :=
    { s := incl dK ls.g.s
      sb := incl dK ls.g.sb
      cup := fullMap (A := 𝟙_ _) rfl (incl_tensor_p ls.g.sb ls.g.s) ls.g.cup
      lam := ls.g.lam
      lam_pos := ls.g.lam_pos
      cup_iso := by
        apply DaggerKaroubi.underlying_injective
        change ls.g.cup ≫ dK.adjoint ls.g.cup = (ls.g.lam : ℂ) • 𝟙 (𝟙_ K)
        exact ls.g.cup_iso }
  cupR := fullMap (A := 𝟙_ _) rfl (incl_tensor_p ls.g.s ls.g.sb) ls.cupR
  snake := by
    apply DaggerKaroubi.underlying_injective
    change (𝟙 ls.g.s ≫ (λ_ ls.g.s).inv) ≫ (ls.cupR ⊗ₘ 𝟙 ls.g.s) ≫
        (((𝟙 ls.g.s ⊗ₘ 𝟙 ls.g.sb) ⊗ₘ 𝟙 ls.g.s) ≫ (α_ ls.g.s ls.g.sb ls.g.s).hom) ≫
        (𝟙 ls.g.s ⊗ₘ dK.adjoint ls.g.cup) ≫ ((𝟙 ls.g.s ⊗ₘ 𝟙 (𝟙_ K)) ≫ (ρ_ ls.g.s).hom) = 𝟙 ls.g.s
    simpa only [Category.id_comp, id_tensorHom_id, tensorHom_id, id_tensorHom, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id] using ls.snake
  snake2 := by
    apply DaggerKaroubi.underlying_injective
    change (𝟙 ls.g.sb ≫ (ρ_ ls.g.sb).inv) ≫ (𝟙 ls.g.sb ⊗ₘ ls.cupR) ≫
        ((𝟙 ls.g.sb ⊗ₘ (𝟙 ls.g.s ⊗ₘ 𝟙 ls.g.sb)) ≫ (α_ ls.g.sb ls.g.s ls.g.sb).inv) ≫
        (dK.adjoint ls.g.cup ⊗ₘ 𝟙 ls.g.sb) ≫ ((𝟙 (𝟙_ K) ⊗ₘ 𝟙 ls.g.sb) ≫ (λ_ ls.g.sb).hom) = 𝟙 ls.g.sb
    simpa only [Category.id_comp, id_tensorHom_id, tensorHom_id, id_tensorHom, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id] using ls.snake2
  mu := ls.mu
  mu_pos := ls.mu_pos
  cupR_iso := by
    apply DaggerKaroubi.underlying_injective
    change ls.cupR ≫ dK.adjoint ls.cupR = (ls.mu : ℂ) • 𝟙 (𝟙_ K)
    exact ls.cupR_iso

end Ranges

/-! ### Memberships from bounded expressions of all maps -/

section Assembly

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- **A bounded membership between presented objects with short words** (Theorem 44.4: since `T` is full, the required
maps belong to `T`): every block is a map between two words of at most `d₀` leaves in total. -/
theorem memN_of_genAll {E₀ d₀ a b : ℕ} (hall : GenAll d R D G E₀ d₀) {A B : PObj (genWordCat d G)}
    (hA : ∀ i, wleaves (A.P i) ≤ a) (hB : ∀ k, wleaves (B.P k) ≤ b) (hab : a + b ≤ d₀) (f : A.X ⟶ B.X) :
    MemN d R D G E₀ f :=
  fun i k => hall _ _ ((Nat.add_le_add (hA i) (hB k)).trans hab) _

/-- When all maps up to the bound are generated, every map between presented objects with small
    enough leaf counts is generated. -/
theorem mem_of_genAll {E₀ d₀ a b : ℕ} (hall : GenAll d R D G E₀ d₀) {A B : PObj (genWordCat d G)}
    (hA : ∀ i, wleaves (A.P i) ≤ a) (hB : ∀ k, wleaves (B.P k) ≤ b) (hab : a + b ≤ d₀) (f : A.X ⟶ B.X) :
    PObj.Mem A B f :=
  (memN_of_genAll hall hA hB hab f).mem

/-- **A bounded range projection** of a presented object with short words. -/
theorem projN_of_genAll {E₀ d₀ a : ℕ} (hall : GenAll d R D G E₀ d₀) {A : PObj (genWordCat d G)}
    (hA : ∀ i, wleaves (A.P i) ≤ a) (h : a + a ≤ d₀) : ProjN d R D G E₀ A :=
  fun i k => hall _ _ ((Nat.add_le_add (hA i) (hA k)).trans h) _

/-- The words of the tensor product of two presented objects. -/
theorem tensor_leaves {A B : PObj (genWordCat d G)} {a b : ℕ} (hA : ∀ i, wleaves (A.P i) ≤ a)
    (hB : ∀ k, wleaves (B.P k) ≤ b) : ∀ p, wleaves ((A.tensor B).P p) ≤ a + b :=
  fun p => Nat.add_le_add (hA p.1) (hB p.2)

/-- **The words of the presented wrap of a word** have at most `w (leaves)` leaves. -/
theorem wp_leaves {g : Grading d} (W : WrapData (genWordCat d G) g) (hW : W.Checks) {w : ℕ}
    (hU : ∀ i, wleaves (W.unit.P i) ≤ w) (hL : ∀ l i, wleaves ((W.letter l).P i) ≤ w) :
    ∀ (X : Word (Λ ⊕ κ)) (i : (W.wp hW X).1.ι), wleaves ((W.wp hW X).1.P i) ≤ w * wleaves X
  | .empty, i => by
    simp only [wleaves, Nat.mul_one]
    exact hU i
  | .letter l, i => by
    simp only [wleaves, Nat.mul_one]
    exact hL l i
  | .tensor X Y, i => by
    have h1 := wp_leaves W hW hU hL X i.1
    have h2 := wp_leaves W hW hU hL Y i.2
    change wleaves (Word.tensor ((W.wp hW X).1.P i.1) ((W.wp hW Y).1.P i.2)) ≤ _
    simp only [wleaves]
    rw [Nat.mul_add]
    exact Nat.add_le_add h1 h2

/-- **The checks on the outside actions** (Section 44) from bounded expressions. -/
theorem checks_of_genAll {g : Grading d} (W : WrapData (genWordCat d G) g) {w E₀ d₀ : ℕ}
    (hU : ∀ i, wleaves (W.unit.P i) ≤ w) (hL : ∀ l i, wleaves ((W.letter l).P i) ≤ w)
    (hall : GenAll d R D G E₀ d₀) (hw : 3 * w ≤ d₀) : W.Checks where
  rhoU := mem_of_genAll hall (tensor_leaves hU hU) hU (by omega) _
  ellU := mem_of_genAll hall (tensor_leaves hU hU) hU (by omega) _
  rhoL l := mem_of_genAll hall (tensor_leaves (hL l) hU) (hL l) (by omega) _
  ellL l := mem_of_genAll hall (tensor_leaves hU (hL l)) (hL l) (by omega) _

/-- **A grading letter of the graded checks** (Section 44) from a strand and presentations of the wraps of the
unit and of the letters with words of at most `w` leaves, when every map between words of at most `d₀` leaves has a
bounded expression, `d₀ ≥ 3 w`, `d₀ ≥ 1 + w`, and the generators have at most `mg` leaves in total with
`d₀ ≥ w mg`. -/
def GLetS.ofStrand (ls : LetterStrand d) (W : WrapData (genWordCat d G) ls.g) {w E₀ d₀ mg : ℕ}
    (hU : ∀ i, wleaves (W.unit.P i) ≤ w) (hL : ∀ l i, wleaves ((W.letter l).P i) ≤ w)
    (hall : GenAll d R D G E₀ d₀) (hw : 3 * w ≤ d₀) (hw1 : 1 + w ≤ d₀) (hgw : w * mg ≤ d₀)
    (hG : ∀ X Y, ∀ f ∈ G X Y, wleaves X + wleaves Y ≤ mg) : GLetS (d := d) G where
  g := ls.g
  W := W
  hW := checks_of_genAll W hU hL hall hw
  hG X Y f hf := mem_of_genAll hall (wp_leaves W (checks_of_genAll W hU hL hall hw) hU hL X)
    (wp_leaves W (checks_of_genAll W hU hL hall hw) hU hL Y)
    (by rw [← Nat.mul_add]; exact (Nat.mul_le_mul_left w (hG X Y f hf)).trans hgw) _
  cupR := ls.cupR
  snake := ls.snake
  cupR_mem := mem_of_genAll hall (a := 1) (fun _ => le_rfl)
    (wp_leaves W (checks_of_genAll W hU hL hall hw) hU hL .empty) (by simp only [wleaves]; omega) _
  snake2 := ls.snake2

end Assembly

end SymPlGH.Decision.Loops.Cut
