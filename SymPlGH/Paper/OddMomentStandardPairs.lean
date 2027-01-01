module

public import SymPlGH.Paper.OddMomentStandardRange
public import SymPlGH.Paper.OddMomentEnvelopeSquares
public import SymPlGH.Paper.OddMomentStandardRoot

/-!
# Standard duals in the formal setting of Section 43

In the formal setting of Lemma 43.6 (`Fam F`, the ranges of the projections on the direct sums of strings) every
object has a spherical conjugate pair, once every wire `P` dual to itself has one (`RootStatement`). Then the
spherical pairs are a choice of standard pairs (`standardPairs_of_root`).

* The strings of the wires `P` have the nested pairs (`sph_string`).
* Every letter is carried isometrically into a string of the wires `P` (`GeneratedBy`), so it is a range there and
  has the restricted pair; every word is a product of letters (`sph_word`).
* A direct sum of words is the orthogonal sum of its words (`blockDecomp`), and every object of `Fam F` is a range
  in the orthogonal sum of the words of its direct sum (`sph_fam`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Sharp
open OrderedCoordinateMatrix SymPlGH.Decision.Spaces.Word
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {L : Type} {F : Alphabet L}

variable (F) in
/-- **Spherical pairs from conjugate pairs** in the formal setting: every object with a conjugate pair has a
spherical one. -/
def RootStatement : Prop :=
  ∀ (X : Fam F) (P : ConjugatePair (famDagger F) X), ∃ Q : ConjugatePair (famDagger F) X, Sph.Spherical Q

instance famFin : ∀ A B : Fam F, FiniteDimensional ℂ (A ⟶ B) := fun A B => fam_finiteDimensional F A B

/-- The projections of `Fam F` have ranges, with isometric inclusions. -/
theorem fam_ranges : ∀ (Z : Fam F) (q : Z ⟶ Z), q ≫ q = q → (famDagger F).adjoint q = q →
    ∃ (W : Fam F) (κ : W ⟶ Z), κ ≫ (famDagger F).adjoint κ = 𝟙 W ∧ (famDagger F).adjoint κ ≫ κ = q :=
  fun Z q hq hqs => ⟨rangeOfProj _ q hq hqs, rangeOfProjι _ q hq hqs, rangeOfProjι_iso _ q hq hqs,
    rangeOfProjι_proj _ q hq hqs⟩

/-- An object of `Fam F` that has a spherical pair. -/
def HasSph (X : Fam F) : Prop := ∃ P : ConjugatePair (famDagger F) X, Sph.Spherical P

theorem hasSph_of_isometry {X Y : Fam F} (hX : HasSph X) (ι : Y ⟶ X)
    (hι : ι ≫ (famDagger F).adjoint ι = 𝟙 Y) : HasSph Y := by
  obtain ⟨P, hP⟩ := hX
  exact Sph.exists_spherical_of_isometry (famRows F _) fam_ranges P hP ι hι

theorem hasSph_tensor {X Y : Obj F} (hX : HasSph (famObj X)) (hY : HasSph (famObj Y)) :
    HasSph (famObj (X ⊗ Y)) := by
  obtain ⟨P, hP⟩ := hX
  obtain ⟨Q, hQ⟩ := hY
  exact hasSph_of_isometry ⟨P.tensorPair Q, Sph.spherical_tensor hP hQ⟩ (famμ X Y) (famμ_unitary X Y).1

theorem hasSph_unit (hroot : RootStatement F) : HasSph (famObj (𝟙_ (Obj F))) :=
  letI := famPairing (𝟙_ (Obj F)) (𝟙_ (Obj F))
  hroot _ (ConjugatePair.ofExactPairing (famObj (𝟙_ (Obj F))))

/-- **The strings of the wires `P` have spherical pairs.** -/
theorem sph_string {Γ : Type} (Pc : Γ → Obj F) (hroot : RootStatement F) (hP : ∀ p, HasSph (famObj (Pc p))) :
    ∀ w : List Γ, HasSph (famObj (strObj Pc w))
  | [] => hasSph_unit hroot
  | p :: w => hasSph_tensor (hP p) (sph_string Pc hroot hP w)

/-! ### Letters -/

theorem singleMap_adjoint {X Y : Obj F} (f : X ⟶ Y) :
    (Env.monoidalDagger F).adjoint (Env.singleMap f) = Env.singleMap ((Obj.monoidalDagger F).adjoint f) :=
  Env.read_injective (by ext a b; rfl)

theorem singleMap_comp {X Y Z : Obj F} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Env.singleMap f ≫ Env.singleMap g = Env.singleMap (f ≫ g) :=
  ((Env.singleFunctor F).map_comp f g).symm

theorem singleMap_id (X : Obj F) : Env.singleMap (𝟙 X) = 𝟙 (Env.single X) :=
  (Env.singleFunctor F).map_id X

/-- A map of the family as a map of the ranges of its strings. -/
def famMap {X Y : Obj F} (f : X ⟶ Y) : famObj X ⟶ famObj Y := fullMap rfl rfl (Env.singleMap f)

theorem famMap_isometry {X Y : Obj F} {f : X ⟶ Y} (hf : IsIsometry (Obj.monoidalDagger F) f) :
    famMap f ≫ (famDagger F).adjoint (famMap f) = 𝟙 _ :=
  fullMap_isometry rfl rfl (by
    change Env.singleMap f ≫ (Env.monoidalDagger F).adjoint (Env.singleMap f) = 𝟙 (Env.single X)
    rw [singleMap_adjoint, singleMap_comp]
    unfold IsIsometry at hf
    rw [hf, singleMap_id])

/-- **Every word has a spherical pair.** -/
theorem sph_word {Γ : Type} (Pc : Γ → Obj F) (hroot : RootStatement F) (hP : ∀ p, HasSph (famObj (Pc p)))
    (hgen : GeneratedBy F Pc) : ∀ w : Word L, HasSph (famObj (⟨w⟩ : Obj F))
  | .empty => hasSph_unit hroot
  | .letter l => by
    obtain ⟨w, j, hj⟩ := hgen l
    exact hasSph_of_isometry (sph_string Pc hroot hP w) (famMap j) (famMap_isometry hj)
  | .tensor A B => hasSph_tensor (X := ⟨A⟩) (Y := ⟨B⟩) (sph_word Pc hroot hP hgen A) (sph_word Pc hroot hP hgen B)

/-! ### Direct sums of words -/

namespace Blk

variable (E : Env F)

/-- The matrix of the inclusion of a word into a direct sum of words. -/
def bInM (i : E.ι) : Matrix E.Idx (Env.single (⟨E.w i⟩ : Obj F)).Idx ℂ :=
  fun x y => if x = ⟨i, y.2⟩ then 1 else 0

theorem bInM_mem (i : E.ι) : bInM E i ∈ Env.homE F (Env.single ⟨E.w i⟩) E := by
  intro i' u
  by_cases h : i' = i
  · subst h
    have : Env.blk (bInM E i') i' u = (1 : Mat F.dim (E.w i') (E.w i')) := by
      ext a b
      simp only [Env.blk, bInM, Matrix.one_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    rw [this]; exact F.one_mem _
  · have : Env.blk (bInM E i) i' u = 0 := by
      ext a b
      simp only [Env.blk, bInM]
      rw [if_neg (fun h' => h (congrArg Sigma.fst h'))]; rfl
    rw [this]; exact (F.homSpan _ _).zero_mem

/-- The inclusion of a word into a direct sum of words. -/
def bIn (i : E.ι) : Env.single ⟨E.w i⟩ ⟶ E := Env.ofMem _ (bInM_mem E i)

theorem bInM_adj_mul (i k : E.ι) (y : (Env.single (⟨E.w k⟩ : Obj F)).Idx)
    (y' : (Env.single (⟨E.w i⟩ : Obj F)).Idx) :
    ((bInM E k)ᴴ * bInM E i) y y' = if (⟨k, y.2⟩ : E.Idx) = ⟨i, y'.2⟩ then 1 else 0 := by
  rw [Matrix.mul_apply]
  have : ∀ x, (bInM E k)ᴴ y x * bInM E i x y' =
      if x = ⟨k, y.2⟩ then (if (⟨k, y.2⟩ : E.Idx) = ⟨i, y'.2⟩ then 1 else 0) else 0 := by
    intro x
    simp only [Matrix.conjTranspose_apply, bInM]
    by_cases h : x = ⟨k, y.2⟩
    · subst h; simp
    · simp [h]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem bIn_iso (i : E.ι) : bIn E i ≫ (Env.monoidalDagger F).adjoint (bIn E i) = 𝟙 _ := by
  apply Env.read_injective
  change (bInM E i)ᴴ * bInM E i = 1
  ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩
  rw [bInM_adj_mul, Matrix.one_apply]
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]

theorem bIn_orth (i k : E.ι) (h : i ≠ k) : bIn E i ≫ (Env.monoidalDagger F).adjoint (bIn E k) = 0 := by
  apply Env.read_injective
  change (bInM E k)ᴴ * bInM E i = 0
  ext y y'
  rw [bInM_adj_mul, if_neg (fun h' => h (congrArg Sigma.fst h').symm)]; rfl

theorem bIn_total : ∑ i, (Env.monoidalDagger F).adjoint (bIn E i) ≫ bIn E i = 𝟙 E := by
  apply Env.read_injective
  rw [Env.read_sum]
  change ∑ i, bInM E i * (bInM E i)ᴴ = 1
  ext x x'
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bInM]
  have hs : ∀ (c : Prop) [Decidable c], star (if c then (1 : ℂ) else 0) = if c then 1 else 0 := by
    intro c _; split_ifs <;> simp
  simp only [hs]
  have key : ∀ i : E.ι, (∑ y : (Env.single (⟨E.w i⟩ : Obj F)).Idx,
      (if x = ⟨i, y.2⟩ then (1 : ℂ) else 0) * (if x' = ⟨i, y.2⟩ then 1 else 0)) =
      ∑ a : Index F.dim (E.w i), (fun z : E.Idx => (if x = z then (1 : ℂ) else 0) * (if x' = z then 1 else 0))
        ⟨i, a⟩ := by
    intro i
    rw [Fintype.sum_sigma]
    simp
  rw [Finset.sum_congr rfl (fun i _ => key i)]
  rw [← Fintype.sum_sigma (fun z : E.Idx => (if x = z then (1 : ℂ) else 0) * (if x' = z then 1 else 0))]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true, Matrix.one_apply]

/-- **A direct sum of words is the orthogonal sum of its words.** -/
def blockDecomp : OrthDecomp (Env.monoidalDagger F) E (Fintype.card E.ι)
    (fun j => Env.single ⟨E.w ((Fintype.equivFin E.ι).symm j)⟩) where
  ι j := bIn E _
  iso j := bIn_iso E _
  orth j k h := bIn_orth E _ _ (fun h' => h ((Fintype.equivFin E.ι).symm.injective h'))
  total := by
    rw [Equiv.sum_comp (Fintype.equivFin E.ι).symm
      (fun i => (Env.monoidalDagger F).adjoint (bIn E i) ≫ bIn E i)]
    exact bIn_total E

end Blk

/-! ### The objects of the formal setting -/

/-- The underlying direct sum of an object of `Fam F` as the orthogonal sum of the ranges of its words. -/
abbrev wordSum (X : Fam F) : Fam F := SymPlGH.Decision.Spaces.Pair.sumObj (Blk.blockDecomp X.obj.X)
  (B := fun j => famObj ⟨X.obj.X.w ((Fintype.equivFin X.obj.X.ι).symm j)⟩)

theorem blockProj_eq (X : Fam F) :
    blockProj (Blk.blockDecomp X.obj.X) (B := fun j => famObj ⟨X.obj.X.w ((Fintype.equivFin X.obj.X.ι).symm j)⟩) =
      𝟙 _ := by
  change ∑ j, (Env.monoidalDagger F).adjoint ((Blk.blockDecomp X.obj.X).ι j) ≫ 𝟙 _ ≫
    (Blk.blockDecomp X.obj.X).ι j = 𝟙 _
  simp only [Category.id_comp]
  exact (Blk.blockDecomp X.obj.X).total

/-- An object of `Fam F` is a range in the orthogonal sum of the words of its direct sum. -/
def toWordSum (X : Fam F) : X ⟶ wordSum X :=
  ObjectProperty.homMk (⟨X.obj.p, by
    change X.obj.p ≫ X.obj.p ≫ blockProj (Blk.blockDecomp X.obj.X)
      (B := fun j => famObj ⟨X.obj.X.w ((Fintype.equivFin X.obj.X.ι).symm j)⟩) = X.obj.p
    rw [blockProj_eq, Category.comp_id, X.obj.idem]⟩ : X.obj ⟶ (wordSum X).obj)

theorem toWordSum_isometry (X : Fam F) :
    toWordSum X ≫ (famDagger F).adjoint (toWordSum X) = 𝟙 X := by
  apply DaggerKaroubi.underlying_injective
  change X.obj.p ≫ (Env.monoidalDagger F).adjoint X.obj.p = X.obj.p
  rw [show (Env.monoidalDagger F).adjoint X.obj.p = X.obj.p from X.property, X.obj.idem]

/-- **Every object of the formal setting has a spherical pair.** -/
theorem sph_fam {Γ : Type} (Pc : Γ → Obj F) (hroot : RootStatement F) (hP : ∀ p, HasSph (famObj (Pc p)))
    (hgen : GeneratedBy F Pc) (X : Fam F) : HasSph X := by
  let B : Fin (Fintype.card X.obj.X.ι) → Fam F :=
    fun j => famObj ⟨X.obj.X.w ((Fintype.equivFin X.obj.X.ι).symm j)⟩
  let O : OrthDecomp (famDagger F) (wordSum X) (Fintype.card X.obj.X.ι) B :=
    rangeDecomp (B := B) (Blk.blockDecomp X.obj.X)
  have hS : HasSph (wordSum X) :=
    Sph.exists_spherical_of_decomp (A := B) (fam_hasOrthSums F) O
      (fun j => sph_word Pc hroot hP hgen (X.obj.X.w ((Fintype.equivFin X.obj.X.ι).symm j)))
  exact hasSph_of_isometry hS (toWordSum X) (toWordSum_isometry X)

/-- The spherical pairs are standard pairs in the formal setting, given spherical pairs from conjugate pairs. -/
theorem standardPairs_of_root (hroot : RootStatement F) : StandardPairsStatement F := by
  intro Γ _ Pc selfDual hgen
  have hP : ∀ p, HasSph (famObj (Pc p)) := fun p =>
    letI := selfDual p
    letI := famPairing (Pc p) (Pc p)
    hroot _ (ConjugatePair.ofExactPairing (famObj (Pc p)))
  exact ⟨sphericalPairs (famDagger F) (famRows F _) (sph_fam Pc hroot hP hgen)⟩

variable (F) in
/-- **Standard duals in the formal setting of Section 43**: the family generated, as to its wires, by wires `P`
each dual to itself has a choice of standard conjugate pairs, the spherical ones. -/
theorem standardPairs : StandardPairsStatement F :=
  standardPairs_of_root (exists_spherical F)

/-- **Lemma 43.6, squares reduce**, with the standard duals supplied: let the family of maps between strings
generated by the alphabet `F`, with its direct sums and closed under the ranges of its projections (`Fam F`), be
generated, as to its wires, by wires `P` (`Pc`, `hgen`), each dual to itself by cups of the family (`selfDual`),
any two of which can be reordered by a unitary map. For each `P` let there be a wire `Z_P` that every wire passes
by unitary maps with which all maps of the family commute, two of the wires `Z` passing each other twice
trivially (`Z`), and an isometry `P P → Z_P P` (`hPD`). Then the conclusions of Lemma 43.6 hold. -/
theorem squares_reduce_standard {Γ : Type} [Fintype Γ] [LinearOrder Γ]
    (Pc : Γ → Obj F) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p)) (hgen : GeneratedBy F Pc)
    {Λ : Type} {Zl : Λ → Fam F} (Z : CentralLetters Zl (famDagger F)) (lt : Γ → Λ)
    (hPD : PairData (famDagger F) (fun p => famObj (Pc p)) (fun p => Zl (lt p))) :
    ∃ S : StandardPairs (famDagger F),
      SquaresReduce (famSetup (centralWithDuals Z S) (withDualsDuals Z S)) (fun p => Sum.inl (lt p))
        (fam_hasOrthSums F) (fun p => famObj (Pc p)) :=
  squares_reduce_printed (standardPairs F) Pc selfDual hgen Z lt hPD

end SymPlGH.Paper.OddMoment
