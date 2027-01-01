module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TableFibreAlg
public import SymPlGH.Evaluation.Ordinary.Record.Strands.WordGauge

/-!
# Normalized generators and standard cups on every word

See Lemmas 17.19 and 17.29: the native cup is standard on every simple arrow copy, and on tensor words by composing
the pairings. Generated maps that are algebraic up to
nonzero scalars, rescaled to algebraic matrices, span the same generated spaces (`FiniteGens.ofRays`). Standard cups of
the letters give standard cups of every word (`StdCups.ofLetters`): the adjoint of the left unitor on the empty word
(`emptyCup_standard`), the letter cups on the letters, and on a tensor word the nested cup of the cups of its factors
(`CupStandard.cupNest`), whose matrix is a multiple of an algebraic matrix when the cups of the factors are
(`cupNest_val`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Odd.Record.AlgebraicReading
open scoped Matrix Kronecker

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]

/-! ## Normalized generators -/

/-- **Rescaling the generators by nonzero scalars keeps the generated spaces.** -/
theorem homSpan_le_of_rescale (G : Word L → Word L → Type) (gen gen' : ∀ {X Y : Word L}, G X Y → F.homSpan X Y)
    (κ : ∀ {X Y : Word L}, G X Y → ℂ) (hκ : ∀ {X Y : Word L} (g : G X Y), κ g ≠ 0)
    (h : ∀ {X Y : Word L} (g : G X Y), (gen' g).1 = κ g • (gen g).1) (X Y : Word L) :
    (Alphabet.mk F.dim G fun g => (gen g).1).homSpan X Y ≤ (Alphabet.mk F.dim G fun g => (gen' g).1).homSpan X Y := by
  refine (Alphabet.mk F.dim G fun g => (gen g).1).homSpan_le
    (fun X Y => (Alphabet.mk F.dim G fun g => (gen' g).1).homSpan X Y) (fun g => ?_)
    (fun X => Alphabet.one_mem _ X) (fun X Y Z => Alphabet.read_mem _ (.assoc X Y Z))
    (fun X => Alphabet.read_mem _ (.unitL X)) (fun X => Alphabet.read_mem _ (.unitR X))
    (fun hg hh => Alphabet.comp_mem _ hg hh) (fun hg hh => Alphabet.tensor_mem _ hg hh)
    (fun hg => Alphabet.adjoint_mem _ hg) X Y
  have e : (gen g).1 = (κ g)⁻¹ • (gen' g).1 := by rw [h, inv_smul_smul₀ (hκ g)]
  change (gen g).1 ∈ _
  rw [e]
  exact Submodule.smul_mem _ _ ((Alphabet.mk F.dim G fun g => (gen' g).1).gen_mem g)

/-- **Finitely many generated maps algebraic up to nonzero scalars**, rescaled to algebraic matrices. -/
def FiniteGens.ofRays (G : Word L → Word L → Type) (fin : Finite (Σ X Y, G X Y))
    (gen : ∀ {X Y : Word L}, G X Y → F.homSpan X Y)
    (ray : ∀ {X Y : Word L} (g : G X Y), ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (κ * (gen g).1 i j))
    (span : ∀ X Y : Word L, F.homSpan X Y ≤ (Alphabet.mk F.dim G fun g => (gen g).1).homSpan X Y) : FiniteGens F where
  G := G
  fin := fin
  gen g := Classical.choose (ray g) • gen g
  alg g i j := (Classical.choose_spec (ray g)).2 i j
  span X Y := (span X Y).trans (homSpan_le_of_rescale G gen (fun g => Classical.choose (ray g) • gen g)
    (fun g => Classical.choose (ray g)) (fun g => (Classical.choose_spec (ray g)).1) (fun _ => rfl) X Y)

/-! ## Standard cups on every word -/

/-- **The cup of the empty word**: the adjoint of its left unitor. -/
abbrev emptyCup : F.homSpan .empty (.tensor .empty .empty) := spanAdj (spanUnitL .empty)

/-- **The cup of the empty word is standard**: its only component is the identity of the unit point. -/
theorem emptyCup_standard (R : RegularFibre F Lab) : CupStandard R (emptyCup (F := F)) := by
  intro l m
  by_cases hlm : l = m
  · subst hlm
    have hc : cupComp R emptyCup l l = 1 := by
      ext u v
      rw [unitPt_eq l u, unitPt_eq l v, cupComp_apply, cupVec, map_unitLInv_mulVec R .empty l l,
        Matrix.mulVec_mulVec, (R.j_unitary _ _ l l).1, Matrix.one_mulVec, relTensorVec_apply_same]
      simp
    rw [hc, conjTranspose_one, Matrix.one_mul]
    exact ⟨rfl, rfl⟩
  · have : IsEmpty (R.Idx .empty l m) := ⟨fun u => hlm (RegularFibre.eq_of_unitIdx u)⟩
    have : IsEmpty (R.Idx .empty m l) := ⟨fun u => hlm (RegularFibre.eq_of_unitIdx u).symm⟩
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- **The matrix of a nested cup** of two cups. -/
theorem cupNest_val {X Y X' Y' : Word L} (ω₁ : F.homSpan .empty (.tensor X Y))
    (ω₂ : F.homSpan .empty (.tensor X' Y')) :
    (cupNest ω₁ ω₂).1 = ((ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim X') (Index F.dim (.tensor Y' Y))))ᴴ *
        ((1 : Mat F.dim X X) ⊗ₖ ofEquiv (Equiv.prodAssoc (Index F.dim X') (Index F.dim Y') (Index F.dim Y)))) *
      (((1 : Mat F.dim X X) ⊗ₖ ((ω₂.1 ⊗ₖ (1 : Mat F.dim Y Y)) * (ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit))ᴴ)) *
        ω₁.1) :=
  rfl

/-- **A nested cup of multiples of algebraic matrices is a multiple of an algebraic matrix.** -/
theorem cupNest_ray {X Y X' Y' : Word L} (ω₁ : F.homSpan .empty (.tensor X Y))
    (ω₂ : F.homSpan .empty (.tensor X' Y'))
    (h₁ : ∃ (s : ℂ) (A : Mat F.dim .empty (.tensor X Y)), (∀ i j, IsAlgebraic ℚ (A i j)) ∧ ω₁.1 = s • A)
    (h₂ : ∃ (s : ℂ) (A : Mat F.dim .empty (.tensor X' Y')), (∀ i j, IsAlgebraic ℚ (A i j)) ∧ ω₂.1 = s • A) :
    ∃ (s : ℂ) (A : Mat F.dim .empty (.tensor (.tensor X X') (.tensor Y' Y))), (∀ i j, IsAlgebraic ℚ (A i j)) ∧
      (cupNest ω₁ ω₂).1 = s • A := by
  obtain ⟨s₁, A₁, hA₁, e₁⟩ := h₁
  obtain ⟨s₂, A₂, hA₂, e₂⟩ := h₂
  refine ⟨s₁ * s₂, ((ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim X') (Index F.dim (.tensor Y' Y))))ᴴ *
        ((1 : Mat F.dim X X) ⊗ₖ ofEquiv (Equiv.prodAssoc (Index F.dim X') (Index F.dim Y') (Index F.dim Y)))) *
      (((1 : Mat F.dim X X) ⊗ₖ ((A₂ ⊗ₖ (1 : Mat F.dim Y Y)) * (ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit))ᴴ)) *
        A₁), ?_, ?_⟩
  · exact isAlgebraic_of_algPolyMat
      (((algPolyMat_const _ (ofEquiv_algebraic _)).conjTranspose.mul
        (algPolyMat_one.kron (algPolyMat_const _ (ofEquiv_algebraic _)))).mul
      ((algPolyMat_one.kron (((algPolyMat_const _ hA₂).kron algPolyMat_one).mul
        (algPolyMat_const _ (ofEquiv_algebraic _)).conjTranspose)).mul (algPolyMat_const _ hA₁)))
  · rw [cupNest_val, e₁, e₂]
    simp only [smul_kronecker, kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- The dual word of a word, from the dual words of its letters, in reverse order. -/
def dualWord (dualL : L → Word L) : Word L → Word L
  | .empty => .empty
  | .letter y => dualL y
  | .tensor X Y => .tensor (dualWord dualL Y) (dualWord dualL X)

/-- **The cup of a word** from the cups of its letters: the empty cup, the letter cups and the nested cups. -/
def wordCup (dualL : L → Word L) (cupL : ∀ y, F.homSpan .empty (.tensor (.letter y) (dualL y))) :
    ∀ X : Word L, F.homSpan .empty (.tensor X (dualWord dualL X))
  | .empty => emptyCup
  | .letter y => cupL y
  | .tensor X Y => cupNest (wordCup dualL cupL X) (wordCup dualL cupL Y)

/-- The word cups built from standard letter cups are standard. -/
theorem wordCup_standard (R : RegularFibre F Lab) (dualL : L → Word L)
    (cupL : ∀ y, F.homSpan .empty (.tensor (.letter y) (dualL y))) (hstd : ∀ y, CupStandard R (cupL y)) :
    ∀ X : Word L, CupStandard R (wordCup dualL cupL X)
  | .empty => emptyCup_standard R
  | .letter y => hstd y
  | .tensor X Y => (wordCup_standard R dualL cupL hstd X).cupNest (wordCup_standard R dualL cupL hstd Y)

/-- The word cups built from letter cups with algebraic rays have algebraic rays. -/
theorem wordCup_ray (dualL : L → Word L) (cupL : ∀ y, F.homSpan .empty (.tensor (.letter y) (dualL y)))
    (hray : ∀ y, ∃ (s : ℂ) (A : Mat F.dim .empty (.tensor (.letter y) (dualL y))), (∀ i j, IsAlgebraic ℚ (A i j)) ∧
      (cupL y).1 = s • A) :
    ∀ X : Word L, ∃ (s : ℂ) (A : Mat F.dim .empty (.tensor X (dualWord dualL X))), (∀ i j, IsAlgebraic ℚ (A i j)) ∧
      (wordCup dualL cupL X).1 = s • A
  | .empty => ⟨1, (emptyCup (F := F)).1, fun i j => by
      change IsAlgebraic ℚ ((ofEquiv (Equiv.uniqueProd (Index F.dim (.empty : Word L)) Unit))ᴴ i j)
      rw [ofEquiv_adj]
      exact ofEquiv_algebraic _ i j, (one_smul ℂ _).symm⟩
  | .letter y => hray y
  | .tensor X Y => cupNest_ray _ _ (wordCup_ray dualL cupL hray X) (wordCup_ray dualL cupL hray Y)

/-- **Standard cups on every word from standard cups of the letters that are multiples of algebraic matrices.** -/
def StdCups.ofLetters (R : RegularFibre F Lab) (dualL : L → Word L)
    (cupL : ∀ y, F.homSpan .empty (.tensor (.letter y) (dualL y))) (hstd : ∀ y, CupStandard R (cupL y))
    (hray : ∀ y, ∃ (s : ℂ) (A : Mat F.dim .empty (.tensor (.letter y) (dualL y))), (∀ i j, IsAlgebraic ℚ (A i j)) ∧
      (cupL y).1 = s • A) : StdCups R where
  dual := dualWord dualL
  cup := wordCup dualL cupL
  std := wordCup_standard R dualL cupL hstd
  ray := wordCup_ray dualL cupL hray

end SymPlGH.Evaluation.Ordinary
