module

public import SymPlGH.Paper.Section44GradingPartRowsPrinted

/-!
# The terms of a presentation of a wire of size zero ((VB2), Section 41.4)

Rule (VB2) bounds the number of terms of a presentation of a wire `X` by `(dim X)²`. A table whose presentations
are lists with at least one entry stores the presentation of a wire of dimension zero as one zero map to the empty
word with weight one (`Pres.pad`); that entry is no term of the presentation. This file proves it:

* `balObj_id_eq_zero`: an object of the balanced word category of dimension zero has `𝟙 X = 0`;
* `pobj_j_eq_zero`: then every presenting map of a presentation of `X` is zero;
* `pobjEmpty`: and `X` has the presentation with no terms;
* `wrap_terms_zero`, `rule_terms_zero`, `ans_terms_zero`: at the grading part of a graded table, every presented
  wrap, object `B_r` and object `A_Z` whose listed size (`wrapSize`, `presSize`) is zero has dimension zero, all its
  presenting maps are zero, and it has a presentation with no terms. So the terms of a listed presentation number
  `if size = 0 then 0 else count` (`vb2Slots`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Paper.PrintedRows

universe u v

/-! ### Objects of dimension zero -/

section Zero

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {Λ : Type} {A : Λ → BimCat F}

/-- **An object of the balanced word category of dimension zero is a zero object**: `𝟙 X = 0`. -/
theorem balObj_id_eq_zero (X : BalObj A) (h : Fintype.card X.bo.bim.ι = 0) : (𝟙 X : X ⟶ X) = 0 := by
  have : IsEmpty X.bo.bim.ι := Fintype.card_eq_zero_iff.mp h
  change (𝟙 X.bo) = (0 : X.bo ⟶ X.bo)
  apply BimCat.mat_injective
  ext i j
  exact isEmptyElim i

end Zero

section Presented

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {τ : Type} {L : τ → C}
  {T : WordCat L d}

/-- **The presenting maps of a zero object are zero.** -/
theorem pobj_j_eq_zero (P : PObj T) (h : 𝟙 P.X = 0) (i : P.ι) : P.j i = 0 :=
  calc P.j i = 𝟙 P.X ≫ P.j i := (Category.id_comp _).symm
    _ = 0 := by rw [h, Limits.zero_comp]

/-- **The presentation with no terms** of a zero object. -/
def pobjEmpty (P : PObj T) (h : 𝟙 P.X = 0) : PObj T where
  X := P.X
  ι := Empty
  P := fun i => i.elim
  j := fun i => i.elim
  w := fun i => i.elim
  w_pos := fun i => i.elim
  iso := by rw [h]; exact Fintype.sum_empty _
  proj := fun i => i.elim

theorem pobjEmpty_X (P : PObj T) (h : 𝟙 P.X = 0) : (pobjEmpty P h).X = P.X := rfl

instance pobjEmpty_isEmpty (P : PObj T) (h : 𝟙 P.X = 0) : IsEmpty (pobjEmpty P h).ι :=
  inferInstanceAs (IsEmpty Empty)

/-- **A presented object of dimension zero has no terms**: all its presenting maps are zero, and it has the
presentation with no terms. -/
theorem pobj_terms_zero {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {Λ : Type}
    {A : Λ → BimCat F} {L' : τ → BalObj A} {d' : MonoidalDagger (BalObj A)} {T' : WordCat L' d'} (P : PObj T')
    (h : Fintype.card P.X.bo.bim.ι = 0) :
    𝟙 P.X = 0 ∧ (∀ i, P.j i = 0) ∧ ∃ P' : PObj T', P'.X = P.X ∧ IsEmpty P'.ι := by
  have hid := balObj_id_eq_zero P.X h
  exact ⟨hid, pobj_j_eq_zero P hid, pobjEmpty P hid, rfl, inferInstance⟩

end Presented

/-! ### The presentations of the grading part -/

section Tab

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (k N₀ : ℕ) (ms : List MemC) (s : Shape)

/-- **(VB2) A listed wrap of size zero presents a zero object with no terms**: its listed summands are the
presenting maps of a wrap whose maps are all zero, and that wrap has the presentation with no terms. -/
theorem wrap_terms_zero (hk : F.k ≤ s.kdim) (hlen : s.dims.length = (bimDims G R D z).length)
    (hdim : ∀ i < (bimDims G R D z).length, (bimDims G R D z).getD i 0 ≤ s.dim i) :
    ∀ wr ∈ (T.gpartOf hz k N₀ ms).wraps, wrapSize s (T.gpartOf hz k N₀ ms) wr = 0 →
      ∃ (a : GLetter T.gc.Φ.n) (c : ℕ), c ≤ (bimDims G R D z).length ∧
        wr.2.2.length = Fintype.card (T.wrapObj a c).ι ∧ 𝟙 (T.wrapObj a c).X = 0 ∧
        (∀ i, (T.wrapObj a c).j i = 0) ∧
        ∃ P' : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))),
          P'.X = (T.wrapObj a c).X ∧ IsEmpty P'.ι := by
  intro wr hwr h0
  obtain ⟨a, c, hc, h1, h2⟩ := T.card_le_wrapSize hz k N₀ ms s hk hlen hdim wr hwr
  rw [h0] at h2
  exact ⟨a, c, hc, h1, pobj_terms_zero _ (Nat.eq_zero_of_le_zero h2)⟩

/-- **(VB2) A listed relation object of size zero presents a zero object with no terms.** -/
theorem rule_terms_zero (hk : F.k ≤ s.kdim) (hlen : s.dims.length = (bimDims G R D z).length)
    (hdim : ∀ i < (bimDims G R D z).length, (bimDims G R D z).getD i 0 ≤ s.dim i) :
    ∀ r ∈ (T.gpartOf hz k N₀ ms).rules, presSize s (T.gpartOf hz k N₀ ms) r.2.1 = 0 →
      ∃ (x : Rule T.gc.Φ.n) (h : x.Legal T.gc.Φ), r.2.1.2.length = Fintype.card (T.gc.Rs.B x h).ι ∧
        𝟙 (T.gc.Rs.B x h).X = 0 ∧ (∀ i, (T.gc.Rs.B x h).j i = 0) ∧
        ∃ P' : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))),
          P'.X = (T.gc.Rs.B x h).X ∧ IsEmpty P'.ι := by
  intro r hr h0
  obtain ⟨x, hx, -, h1, h2⟩ := T.rule_terms_gpartOf hz k N₀ ms r hr
  have h3 := T.card_bo_le_presSize hz k N₀ ms s hk hlen hdim _ _ h2
  rw [h0] at h3
  exact ⟨x, hx, h1, pobj_terms_zero _ (Nat.eq_zero_of_le_zero h3)⟩

/-- **(VB2) A listed carried wire of size zero presents a zero object with no terms.** -/
theorem ans_terms_zero (hk : F.k ≤ s.kdim) (hlen : s.dims.length = (bimDims G R D z).length)
    (hdim : ∀ i < (bimDims G R D z).length, (bimDims G R D z).getD i 0 ≤ s.dim i) :
    ∀ a ∈ (T.gpartOf hz k N₀ ms).ans, presSize s (T.gpartOf hz k N₀ ms) a.2.2.1 = 0 →
      ∃ y : T.inp.ι, a.2.2.1.2.length = Fintype.card (T.inp.A y).ι ∧
        𝟙 (T.inp.A y).X = 0 ∧ (∀ i, (T.inp.A y).j i = 0) ∧
        ∃ P' : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))),
          P'.X = (T.inp.A y).X ∧ IsEmpty P'.ι := by
  intro a ha h0
  obtain ⟨y, h1, h2⟩ := T.ans_terms_gpartOf hz k N₀ ms a ha
  have h3 := T.card_bo_le_presSize hz k N₀ ms s hk hlen hdim _ _ h2
  rw [h0] at h3
  exact ⟨y, h1, pobj_terms_zero _ (Nat.eq_zero_of_le_zero h3)⟩

end GradTab

end Tab

end SymPlGH.Decision.Compile.Bal.OddCol
