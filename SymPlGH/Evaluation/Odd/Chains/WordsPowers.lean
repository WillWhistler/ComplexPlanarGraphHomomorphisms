module

public import SymPlGH.Evaluation.Odd.Chains.ReadWords
public import SymPlGH.Evaluation.Odd.Chains.ChainData
public import SymPlGH.Evaluation.Frames.Projections

@[expose] public section

attribute [local simp] Function.swap

/-!
# The powers rule in the words read in the bimodules (Section 14)

Sections 15 and 13: for the words read in the bimodules over a reference, with an actual class of whole finite type,

* `ReadWords.wordMat`: the matrix of a map of words, a linear injection (`wordMat_injective`), multiplicative
  (`wordMat_comp`, `wordMat_iter`), carrying the adjoint to the conjugate transpose;
* `ReadWords.eq_zero_of_comp_adjoint`: the Gram is faithful, `f f^* = 0` only for `f = 0`;
* `ReadWords.finite_power_rays`: the positive powers of an actual endomorphism lie on finitely many rays;
* `ReadWords.commute_of_common_fixed`: two orthogonal projections with a common nonzero fixed map, whose
  compression `p q p` is actual, commute (the point lemma of Section 13).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Frames
  SymPlGH.Decision.Spaces
open scoped ComplexOrder

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type} {read : L → BimCat F}

/-- **The matrix of a map of words**: the matrix of its map of bimodules. -/
def wordMat {X Y : Words read} :
    (X ⟶ Y) →ₗ[ℂ] Matrix (Words.real read Y).bim.ι (Words.real read X).bim.ι ℂ where
  toFun f := BimCat.mat f.hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A word map is determined by its matrix. -/
theorem wordMat_injective {X Y : Words read} : Function.Injective (wordMat (X := X) (Y := Y)) :=
  fun _ _ h => InducedCategory.hom_ext (BimCat.mat_injective h)

/-- The matrix of a composite of word maps is the product of the matrices. -/
theorem wordMat_comp {X Y Z : Words read} (f : X ⟶ Y) (g : Y ⟶ Z) : wordMat (f ≫ g) = wordMat g * wordMat f :=
  rfl

/-- The matrix of the identity word map is the identity. -/
theorem wordMat_id (X : Words read) : wordMat (𝟙 X) = 1 := rfl

/-- The matrix of the adjoint word map is the conjugate transpose. -/
theorem wordMat_adjoint {X Y : Words read} (f : X ⟶ Y) :
    wordMat ((dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint f) = (wordMat f)ᴴ := rfl

/-- **The Gram is faithful** in the words read in the bimodules. -/
theorem eq_zero_of_comp_adjoint {X Y : Words read} (f : X ⟶ Y)
    (h : f ≫ (dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint f = 0) : f = 0 := by
  apply wordMat_injective
  have h' := congrArg wordMat h
  rw [wordMat_comp, wordMat_adjoint, map_zero] at h'
  rw [map_zero]
  exact Matrix.conjTranspose_mul_self_eq_zero.mp h'

/-- The `n`-fold composite of an endomorphism. -/
def iter {X : Words read} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => f ≫ iter f n

/-- The word matrix of an iterate is the power. -/
theorem wordMat_iter {X : Words read} (f : X ⟶ X) : ∀ n, wordMat (iter f n) = wordMat f ^ n
  | 0 => rfl
  | n + 1 => by
    change wordMat (f ≫ iter f n) = _
    rw [wordMat_comp, wordMat_iter f n, pow_succ]

variable {act : ActualClass (dagger read (BimCat.bimMonoidalDagger (F := F)))}

/-- Positive iterates of actual maps are actual. -/
theorem iter_actual {X : Words read} {f : X ⟶ X} (hf : f ∈ act.actual) : ∀ n, iter f (n + 1) ∈ act.actual
  | 0 => act.comp_mem hf (act.id_mem X)
  | n + 1 => act.comp_mem hf (iter_actual hf n)

/-- **The powers rule input**: at whole finite type the positive powers of an actual endomorphism lie on finitely
many rays. -/
theorem finite_power_rays (finite : Chains.ActualFiniteRays act) {X : Words read} {f : X ⟶ X}
    (hf : f ∈ act.actual) : FinitePowerRays (wordMat f) := by
  let S : Set (Submodule ℂ (X ⟶ X)) := {Lf | ∃ g ∈ act.actual, g ≠ 0 ∧ Lf = ℂ ∙ g}
  have hS : (insert ⊥ S).Finite := (finite X X).insert ⊥
  apply ((hS.image (fun Lf => Lf.map (wordMat (X := X) (Y := X)))).subset)
  rintro _ ⟨j, rfl⟩
  refine ⟨ℂ ∙ iter f (j + 1), ?_, ?_⟩
  · by_cases h0 : iter f (j + 1) = 0
    · left
      rw [h0, Submodule.span_singleton_eq_bot.mpr rfl]
    · exact Or.inr ⟨_, iter_actual hf j, h0, rfl⟩
  · change (ℂ ∙ iter f (j + 1)).map wordMat = projectiveRay ℂ (wordMat f ^ (j + 1))
    rw [Submodule.map_span, Set.image_singleton, wordMat_iter]
    rfl

/-- **The point lemma** (Section 13): two orthogonal projections with a common nonzero fixed map, whose compression
`p q p` is actual, commute. -/
theorem commute_of_common_fixed (finite : Chains.ActualFiniteRays act) {X Y : Words read} {p q : X ⟶ X}
    (hp : p ≫ p = p) (hps : (dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint p = p)
    (hq : q ≫ q = q) (hqs : (dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint q = q)
    {w : Y ⟶ X} (hw : w ≠ 0) (hwp : w ≫ p = w) (hwq : w ≫ q = w) (hact : p ≫ q ≫ p ∈ act.actual) :
    p ≫ q = q ≫ p := by
  have proj : ∀ {r : X ⟶ X}, r ≫ r = r → (dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint r = r →
      IsOrthProjection (wordMat r) := fun {r} hr hrs => by
    refine ⟨?_, ?_⟩
    · rw [← wordMat_comp, hr]
    · rw [← wordMat_adjoint, hrs]
  have hW : wordMat w ≠ 0 := fun h => hw (wordMat_injective (h.trans (map_zero _).symm))
  obtain ⟨i, j, hij⟩ : ∃ i j, wordMat w i j ≠ 0 := by
    by_contra hcon
    exact hW (Matrix.ext fun a b => by
      by_contra hne
      exact hcon ⟨a, b, hne⟩)
  have fix : ∀ {r : X ⟶ X}, w ≫ r = w → wordMat r *ᵥ (fun k => wordMat w k j) = fun k => wordMat w k j := by
    intro r hr
    funext k
    have e := congrFun (congrFun (congrArg wordMat hr) k) j
    rw [wordMat_comp, Matrix.mul_apply] at e
    simpa [Matrix.mulVec, dotProduct] using e
  have hv : (fun k => wordMat w k j) ≠ 0 := fun h => hij (congrFun h i)
  have fin : FinitePowerRays (wordMat p * wordMat q * wordMat p) := by
    have h := finite_power_rays finite hact
    rwa [wordMat_comp, wordMat_comp] at h
  have c := SymPlGH.Evaluation.Frames.commute_of_common_fixed (proj hp hps) (proj hq hqs) fin hv (fix hwp)
    (fix hwq)
  apply wordMat_injective
  rw [wordMat_comp, wordMat_comp, c]

end SymPlGH.Evaluation.Odd.Chains.ReadWords
