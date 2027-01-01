module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomLetterLaws
public import SymPlGH.Evaluation.Odd.Record.VerificationClosed
public import SymPlGH.Decision.Spaces.Pair.Letter
public import SymPlGH.Decision.Spaces.Pair.ListRealization
public import SymPlGH.Decision.Spaces.Pair.UnitParity
public import SymPlGH.Evaluation.Symmetric.FrobeniusTrace
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail

/-!
# The neutral category at an atom satisfies the hypotheses of Theorem 13.32 on its ranges

Lemma 15.17 (the symmetric verification category, its dualities, sums and ranges; the
endomorphisms of the unit at an atom are scalars), Lemma 15.16 (the faithful symmetric
`*`-functor `ω` into super Hilbert spaces), Theorem 13.32 and Lemma 43.6 (central letters, their
conjugates and the ranges of central words).

Each letter `[a]` of the neutral category at an atom is self-dual through its algebra: the cup `Δ η = μ^* η` and the
cap `ε μ = η^* μ` (`AtomWord.coev`, `AtomWord.ev`) satisfy the snake equations of a Frobenius cup
(`frobeniusCup_zig`, `frobeniusCup_zag`, from the unit laws and the Frobenius law of the letter algebra). The words of
pieces realize the lists of letters (`AtomWord.listRealization`), so every map is central (`AtomWord.isCentral_all`).

A neutral map of the empty word at the atom is a scalar multiple of the identity (`AtomDatum.neutral_nil_eq_smul`):
it is the cut of the identity by a central element `x` (a closed bimodule map is a central multiplication); its
neutrality says that `x` acts equally on both sides of every whole type, so `x` is a scalar of the whole lifts, and
a scalar is a multiple of the atom on it when the field splits the scalar algebra (`WholeLifts.Split`). With the
unit nonzero at the atom these are the data of the central letters (`AtomWord.pairSetup`), and the units of the letters
are central and vanish only on zero letters, so the ranges carry the unitary super fibre of Theorem 13.32
(`AtomWord.exists_unitarySuperFibre`, from `Pair.PairSetup.exists_unitarySuperFibre_of_units`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace AtomDatum

variable {D : AtomDatum laws}

/-- The cut by a scalar multiple of `z` is the scalar multiple of the cut by `z`. -/
alias ocut_smul_left' := SymPlGH.Evaluation.Odd.Record.RecordDatum.ocut_smul_left

/-- A closed bimodule map is the cut of the identity by its central element. -/
theorem closed_eq_ocut' {f : R.OMap [] []} (hf : R.OBimod laws f) {x : R.Reg → L.K} (hxc : R.IsCentral x)
    (hx : toReg (atUnit (R.regAlgebra laws) f) = R.leftMul x) : f = ocut R x (oid laws []) :=
  SymPlGH.Evaluation.Odd.Record.RecordDatum.closed_eq_ocut laws hf hxc hx

/-- **A central element whose cut of the identity is neutral is a scalar** (neutrality of a map of the empty word is
the equality of the left and the right actions on every whole type). -/
theorem scalar_of_neutral {x : R.Reg → L.K} (hxc : R.IsCentral x)
    (hn : D.W.NeutralMap (U := []) (U' := []) (ocut R x (oid laws []))) : D.W.Scalar x := by
  refine ⟨hxc, fun t => ?_⟩
  have hp := D.hW.obimod_proj t
  have h := hn.2.2 t
  have e1 : HEq (otensor laws (D.W.proj t) (ocut R x (oid laws []))) (rcut laws x (D.W.proj t)) :=
    (heq_ocast _ _ _).symm
  have e2 : otensor laws (ocut R x (oid laws [])) (D.W.proj t) = ocut R x (D.W.proj t) := by
    rw [otensor_ocut_left laws hxc, oid_nil_otensor laws _ hp.1]
  have hL : HEq (ocomp laws (D.W.crossT t []) (otensor laws (D.W.proj t) (ocut R x (oid laws []))))
      (rcut laws x (D.W.proj t)) := by
    refine (heq_ocomp (List.append_nil _) (List.append_nil _) (by simp [wword]) (D.W.heq_crossT_nil t) e1).trans ?_
    rw [ocomp_rcut hxc _ _ hp.1 hp, D.hW.proj_idem]
  have hR : HEq (ocomp laws (otensor laws (ocut R x (oid laws [])) (D.W.proj t)) (D.W.crossT t []))
      (ocut R x (D.W.proj t)) := by
    refine (heq_ocomp (List.append_nil _) (by simp) (by simp) (heq_of_eq e2)
      (D.W.heq_crossT_nil t)).trans ?_
    rw [← ocut_ocomp, D.hW.proj_idem]
  exact (eq_of_heq ((hL.symm.trans (heq_of_eq h)).trans hR)).symm

/-- **A neutral map of the empty word at the atom is a scalar multiple of the identity** (Lemma 15.17: the
endomorphisms of the unit at an atom are scalars), when the field splits the scalar algebra. -/
theorem neutral_nil_eq_smul (hsplit : D.W.Split) {g : R.OMap (D.wd []) (D.wd [])} (hg : D.At g) :
    ∃ c : L.K, g = c • D.idm [] := by
  have hb : R.OBimod laws (g : R.OMap [] []) := hg.1.1
  obtain ⟨x, hxc, hx⟩ := toReg_mem_centralMul laws (g : R.OMap [] []) hb
  have hgx : (g : R.OMap [] []) = ocut R x (oid laws []) := closed_eq_ocut' hb hxc hx
  subst hgx
  have hS : D.W.Scalar x := scalar_of_neutral hxc hg.1
  obtain ⟨c, hc⟩ := hsplit x hS D.e
  have hc' : R.prod D.ev x = c • D.ev := hc
  refine ⟨c, ?_⟩
  have hcut : ocut R D.ev (ocut R x (oid laws ([] : List (Fin R.letters)))) = ocut R x (oid laws []) := hg.2
  calc ocut R x (oid laws ([] : List (Fin R.letters)))
      = ocut R D.ev (ocut R x (oid laws ([] : List (Fin R.letters)))) := hcut.symm
    _ = ocut R (R.prod D.ev x) (oid laws ([] : List (Fin R.letters))) := ocut_ocut laws _ _ _
    _ = ocut R (c • D.ev) (oid laws ([] : List (Fin R.letters))) := by rw [hc']
    _ = c • ocut R D.ev (oid laws ([] : List (Fin R.letters))) := ocut_smul_left' _ _ _

end AtomDatum

namespace AtomWord

open AtomDatum

variable {D : AtomDatum laws}

/-! ### The dualities of the letters -/

/-- The cup of a letter: `Δ η = μ^* η`. -/
def coev (a : Fin D.p) : 𝟙_ (AtomWord laws D) ⟶ letter a ⊗ letter a := frobeniusCup monoidalDagger (mul a) (unit a)

/-- The cap of a letter: `ε μ = η^* μ`. -/
def ev (a : Fin D.p) : letter a ⊗ letter a ⟶ 𝟙_ (AtomWord laws D) := monoidalDagger.adjoint (coev a)

/-- **The first snake equation of a letter** (for Lemma 15.16): `(ε μ ⊗ 1)(1 ⊗ μ^* η) = 1`. -/
theorem letter_zig (a : Fin D.p) :
    letter a ◁ coev a ≫ (α_ _ _ _).inv ≫ ev a ▷ letter a = (ρ_ (letter (D := D) a)).hom ≫ (λ_ _).inv :=
  frobeniusCup_zig _ _ _ (letter_unitL a) (letter_unitR a) (letter_frob a)

/-- **The second snake equation of a letter**: `(1 ⊗ ε μ)(μ^* η ⊗ 1) = 1`. -/
theorem letter_zag (a : Fin D.p) :
    coev a ▷ letter a ≫ (α_ _ _ _).hom ≫ letter a ◁ ev a = (λ_ (letter (D := D) a)).hom ≫ (ρ_ _).inv :=
  frobeniusCup_zag _ _ _ (letter_unitL a) (letter_unitR a) (letter_frob a)

/-! ### The words of pieces realize the lists of letters -/

/-- The realization of the tree of a list of letters is the atom word of the list. -/
theorem real_treeOf : ∀ l : List (Fin D.p),
    real (fun a : Fin D.p => letter (D := D) a) (treeOf l) = (⟨l⟩ : AtomWord laws D)
  | [] => rfl
  | a :: l => by
    change letter a ⊗ real (fun a : Fin D.p => letter (D := D) a) (treeOf l) = _
    rw [real_treeOf l]
    rfl

variable (D) in
/-- **The words of pieces realize the lists of letters**: the tensor product is the concatenation, and the associator
and the unitors are identifications of equal words. -/
abbrev listRealization : ListRealization (fun a : Fin D.p => letter (D := D) a) where
  obj l := ⟨l⟩
  real_treeOf := real_treeOf
  obj_append _ _ := rfl
  assoc X Y W := ⟨_, associator_hom' X Y W⟩
  leftUnitor X := ⟨_, leftUnitor_hom' X⟩
  exhaustive Y := ⟨Y.word, rfl⟩

/-- The right unitor of atom words is an identification of objects. -/
theorem rightUnitor_eqToHom (X : AtomWord laws D) : ∃ h : X ⊗ 𝟙_ (AtomWord laws D) = X, (ρ_ X).hom = eqToHom h :=
  ⟨_, rightUnitor_hom' X⟩

/-- **Every map of the neutral category is central**: it commutes with the cabled half-braidings at every word. -/
theorem isCentral_all {U W : Word (Fin D.p)}
    (f : real (fun a : Fin D.p => letter (D := D) a) U ⟶ real (fun a => letter a) W) :
    IsCentral (centralLetters (D := D)) f :=
  (listRealization D).isCentral_all (centralLetters (D := D)) f

/-- The letters are self-dual through their algebra structure. -/
def centralDuals : CentralDuals (centralLetters (D := D)) where
  conj a := a
  coev := coev
  ev := ev
  coev_central a := isCentral_all (U := .empty) (W := .tensor (.letter a) (.letter a)) (coev a)
  ev_central a := isCentral_all (U := .tensor (.letter a) (.letter a)) (W := .empty) (ev a)
  zig := letter_zig
  zag := letter_zag

/-! ### The unit -/

/-- **The unit is nonzero** at the atom. -/
theorem unit_ne_zero : 𝟙 (𝟙_ (AtomWord laws D)) ≠ 0 := by
  intro h
  have h1 : R.unitValC laws (ocut R D.ev (oid laws [])) = 0 :=
    congrArg (fun f : 𝟙_ (AtomWord laws D) ⟶ 𝟙_ (AtomWord laws D) => Chains.BimCat.mat (hom f)) h
  have h2 : R.unitValC laws (oid laws ([] : List (Fin R.letters))) = 1 := by
    rw [unitValC, oid_eq_leftExtend, atUnit_leftExtend, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [unitValC_ocut, h2, Matrix.mul_one] at h1
  have h3 : R.leftMul D.ev = 0 := by
    ext i j
    have := congrFun (congrFun h1 (i, ())) (j, ())
    simp only [leftMulC, Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.one_apply_eq, mul_one,
      Matrix.zero_apply] at this
    exact (map_eq_zero_iff _ L.complexEmbedding.injective).1 this
  exact D.e_ne (by rw [← leftMul_mulVec_unit laws D.ev, h3, Matrix.zero_mulVec])

/-- **The endomorphisms of the unit are scalars** (for Lemma 15.16), when the field splits the scalar algebra. -/
theorem unit_scalar (hsplit : D.W.Split) (f : 𝟙_ (AtomWord laws D) ⟶ 𝟙_ (AtomWord laws D)) :
    ∃ c : ℂ, f = c • 𝟙 _ := by
  obtain ⟨f, hf⟩ := f
  suffices h : ∃ c : ℂ, f = c • D.rd (D.idm []) (D.at_idm []) by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, Subtype.ext hc⟩
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    obtain ⟨c, hc⟩ := neutral_nil_eq_smul hsplit hg
    refine ⟨L.complexEmbedding c, ?_⟩
    rw [rd_congr hc hg (at_smul c (D.at_idm [])), rd_smul]
  | zero => exact ⟨0, by rw [zero_smul]⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨c1, hc1⟩ := h1
    obtain ⟨c2, hc2⟩ := h2
    exact ⟨c1 + c2, by rw [hc1, hc2, add_smul]⟩
  | smul c x _ h1 =>
    obtain ⟨c1, hc1⟩ := h1
    exact ⟨c * c1, by rw [hc1, smul_smul]⟩

/-- **The data of the central letters of the neutral category at an atom** (for Lemma 15.16). -/
def pairSetup (hsplit : D.W.Split) : PairSetup (monoidalDagger (D := D)) (fun a : Fin D.p => letter (D := D) a) where
  Z := centralLetters
  Q := centralDuals
  rows := rowState
  fin := finiteDimensional
  ne := unit_ne_zero
  hcu f _ := unit_scalar hsplit f

/-! ### The unitary super fibre -/

/-- **The ranges of the neutral category at an atom**: self-adjoint idempotents of words of letters. -/
abbrev Ranges (D : AtomDatum laws) := CentralRanges (centralLetters (D := D))

/-- The dagger of the ranges. -/
abbrev rangesDagger (D : AtomDatum laws) : SymPlGH.MonoidalDagger (Ranges D) :=
  DaggerKaroubi.monoidalDagger (centralDagger _)

/-- A letter whose unit vanishes is a zero object (the snake equation). -/
theorem letter_zero_of_unit (b : Fin D.p) (h : unit (D := D) b = 0) : 𝟙 (letter (D := D) b) = 0 := by
  have hc : coev (D := D) b = 0 := by
    rw [coev, frobeniusCup, h, Limits.zero_comp]
  have z := letter_zag (D := D) b
  rw [hc, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at z
  have := congrArg (fun k => (λ_ (letter (D := D) b)).inv ≫ k ≫ (ρ_ (letter (D := D) b)).hom) z
  simpa using this.symm

/-- **The unitary super fibre of the neutral category at an atom** (for Lemma 15.16): a
faithful unitary symmetric functor of the ranges into super Hilbert spaces with ordinary positive bends. -/
theorem exists_unitarySuperFibre (hsplit : D.W.Split) : Nonempty (UnitarySuperFibre (Ranges D) (rangesDagger D)) :=
  (pairSetup hsplit).exists_unitarySuperFibre_of_units (fun b => unit b)
    (fun b => isCentral_all (U := .empty) (W := .letter b) (unit b)) letter_zero_of_unit

end AtomWord

end SymPlGH.Evaluation.Odd.Record
