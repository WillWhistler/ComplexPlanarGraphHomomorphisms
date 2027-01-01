module

public import SymPlGH.Evaluation.Odd.Fine.PaddedInl
public import SymPlGH.Evaluation.Odd.Detectors.CoreWords
public import SymPlGH.Evaluation.Odd.Detectors.ProjLetters
public import SymPlGH.Evaluation.Odd.Fine.PaddedFamRule
public import SymPlGH.Evaluation.Odd.Chains.ChainCoreUnit

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chains on the words with the projection letters and on the words of the shores (Lemma 15.16)

Lemma 15.16 (a supported actual map is the restriction of an actual map to the ranges of actual
orthogonal projections at its two ends: the same chains on the words with the letters of the actual orthogonal
projections) and the padding of Lemma 15.16. The chains of shores on one wire, moved to the words with
the projection letters (`ChainData.ext`), have the same words up to the unitaries `realIso` of their letters:

* `RefFrobenius.autMat_refl`, `BimCat.TwistIso.unit_toHom`, `realTwist`, `passageInl_twist`: the identity of the
  reference has the identity matrix; the identification of a word with its image as a unitary twisted by the identity;
  a passage and its image are intertwined by it;
* `extLetterTwist`, `extWordTwist`, `extWordTwist_toHom_cons`: the identifications of the letters and of the words of
  the chains;
* `ext_baseWord`, `ext_liftJ`, `extPlain`, `extPlain_actual`: **a supported actual map of the words with the
  projection letters of the chains is, through the identifications, a supported actual map of the words of the
  chains** (with `conj_liftJ`: maps read through isometries related by unitaries);
* `ext_ordinaryPassage_reduces`, `ext_padMap`: **the ordinary passages of the padding of a shore on the words with
  the projection letters reduce to those of the padding on the words of the shores** along the identifications of the
  padded words, and the padded maps are intertwined by them (`wordPadding_ordinaryPassage_iso`,
  `wordPadding_padMap_iso`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure ReadWords SymPlGH.Decision.Spaces

section Refl

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

/-- The identity of the reference has the identity matrix in the orthonormal basis. -/
theorem RefFrobenius.autMat_refl (F : RefFrobenius K) : F.autMat (StarAlgEquiv.refl ℂ K) = 1 := by
  ext i j
  rw [RefFrobenius.autMat_apply, Matrix.one_apply]
  exact F.orthonormal i j

/-- The twisted unitary of the unit at the identity of the reference is the identity. -/
theorem BimCat.TwistIso.unit_toHom (F : RefFrobenius K) :
    (BimCat.TwistIso.unit F (StarAlgEquiv.refl ℂ K)).toHom = 𝟙 _ :=
  BimHom.ext (RefFrobenius.autMat_refl F)

variable {F : RefFrobenius K} {L Ξ : Type}

/-- **The identification of a word with its image among the words with more letters**, a unitary twisted by the
identity of the reference. -/
def realTwist (B : L → BimCat F) (B' : Ξ → BimCat F) (w : Word L) :
    BimCat.TwistIso (StarAlgEquiv.refl ℂ K) (SymPlGH.Decision.Spaces.Words.real (Sum.elim B B') (inlWord w))
      (SymPlGH.Decision.Spaces.Words.real B w) :=
  BimCat.TwistIso.ofUnitary (realIso B B' w).hom
    (by
      have e : BimCat.adj (realIso B B' w).hom = (realIso B B' w).inv :=
        realIso_unitary (d := BimCat.bimMonoidalDagger (F := F)) B B' w
      rw [e]
      exact (realIso B B' w).hom_inv_id)
    (by
      have e : BimCat.adj (realIso B B' w).hom = (realIso B B' w).inv :=
        realIso_unitary (d := BimCat.bimMonoidalDagger (F := F)) B B' w
      rw [e]
      exact (realIso B B' w).inv_hom_id)

/-- **A passage and its image among the words with more letters are intertwined** by the identifications of the
words. -/
theorem passageInl_twist {B : L → BimCat F} {B' : Ξ → BimCat F} {X w : Word L}
    (p : Passage (dagger B (BimCat.bimMonoidalDagger (F := F))) X w) :
    ((realTwist B B' w).tensor (realTwist B B' X)).U * BimCat.mat (passageInl (B' := B') p).map.hom =
      BimCat.mat p.map.hom * ((realTwist B B' X).tensor (realTwist B B' w)).U := by
  have e : (passageInl (B' := B') p).map.hom ≫ ((realIso B B' w).hom ⊗ₘ (realIso B B' X).hom) =
      ((realIso B B' X).hom ⊗ₘ (realIso B B' w).hom) ≫ p.map.hom := by
    change (((realIso B B' X).hom ⊗ₘ (realIso B B' w).hom) ≫ p.map.hom ≫
        ((realIso B B' w).inv ⊗ₘ (realIso B B' X).inv)) ≫ ((realIso B B' w).hom ⊗ₘ (realIso B B' X).hom) = _
    rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id,
      id_tensorHom_id]
    erw [Category.comp_id]
  exact congrArg BimCat.mat e

end Refl

section ExtChain

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {L₀ : Type} {read₀ : L₀ → BimCat F} (act₀ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := F))))
  {act'' : ActualClass (BimCat.bimMonoidalDagger (F := F))} {σ : Type} (Sh : Shores act'' σ)
  (rl : ∀ a, RangeLetterData act₀ (Sh.read a)) (h₀ : ActualFiniteRays act₀)
  (Co : ChainCore (dagger Sh.read (BimCat.bimMonoidalDagger (F := F))) (Sh.rangeAct act₀ rl))

/-- The identifications of the letters `W`, `Wᵛ` of the chains with their images. -/
def extLetterTwist : ∀ c : Bool, BimCat.TwistIso (StarAlgEquiv.refl ℂ K)
    (SymPlGH.Decision.Spaces.Words.real (extRead act₀ Sh.read) ((Co.unitPositions.ext rl h₀).letter c))
    (SymPlGH.Decision.Spaces.Words.real Sh.read (Co.letter c))
  | false => realTwist Sh.read (projRead (act₀ := act₀)) Co.W
  | true => realTwist Sh.read (projRead (act₀ := act₀)) Co.Wd

/-- **The identification of the words of the chains with their images** among the words with the projection letters:
the balanced product of the identifications of the letters. -/
abbrev extWordTwist (T : List Bool) :=
  BimCat.wordTwistCore (Co.unitPositions.ext rl h₀) Co (extLetterTwist act₀ Sh rl h₀ Co) T

/-- The map of the extended word twist of `c :: T` is the tensor of the letter twist of `c` with
    the word twist of `T`. -/
theorem extWordTwist_toHom_cons (c : Bool) (T : List Bool) :
    (extWordTwist act₀ Sh rl h₀ Co (c :: T)).toHom =
      (extLetterTwist act₀ Sh rl h₀ Co c).toHom ⊗ₘ (extWordTwist act₀ Sh rl h₀ Co T).toHom :=
  BimHom.ext rfl

/-- The base words of the words with the projection letters of the chains are those of the words of the chains. -/
theorem ext_baseWord : ∀ T : List Bool,
    baseWord (Sum.elim (fun a => (rl a).base) ProjLetter.base) ((Co.unitPositions.ext rl h₀).wordObj T) =
      baseWord (fun a => (rl a).base) (Co.wordObj T)
  | [] => rfl
  | false :: T => by
      change Word.tensor (baseWord (Sum.elim (fun a => (rl a).base) ProjLetter.base) (inlWord Co.W))
          (baseWord (Sum.elim (fun a => (rl a).base) ProjLetter.base) ((Co.unitPositions.ext rl h₀).wordObj T)) =
        Word.tensor (baseWord (fun a => (rl a).base) Co.W) (baseWord (fun a => (rl a).base) (Co.wordObj T))
      rw [baseWord_inl, ext_baseWord T]
  | true :: T => by
      change Word.tensor (baseWord (Sum.elim (fun a => (rl a).base) ProjLetter.base) (inlWord Co.Wd))
          (baseWord (Sum.elim (fun a => (rl a).base) ProjLetter.base) ((Co.unitPositions.ext rl h₀).wordObj T)) =
        Word.tensor (baseWord (fun a => (rl a).base) Co.Wd) (baseWord (fun a => (rl a).base) (Co.wordObj T))
      rw [baseWord_inl, ext_baseWord T]

/-- **The isometries of the words with the projection letters of the chains into their base words** are those of
the words of the chains, through the identifications of the words. -/
theorem ext_liftJ : ∀ T : List Bool,
    liftJ (extRead act₀ Sh.read) (Sum.elim (fun a => (rl a).base) ProjLetter.base)
        (jSum (fun a => (rl a).j) projJ) ((Co.unitPositions.ext rl h₀).wordObj T) ≫
      eqToHom (congrArg (SymPlGH.Decision.Spaces.Words.real read₀) (ext_baseWord act₀ Sh rl h₀ Co T)) =
    (extWordTwist act₀ Sh rl h₀ Co T).toHom ≫ liftJ Sh.read (fun a => (rl a).base) (fun a => (rl a).j) (Co.wordObj T)
  | [] => by
      change 𝟙 _ ≫ eqToHom _ = (BimCat.TwistIso.unit F (StarAlgEquiv.refl ℂ K)).toHom ≫ 𝟙 _
      rw [BimCat.TwistIso.unit_toHom]
      simp
  | false :: T => by
      have hL := liftJ_inl (B' := projRead (act₀ := act₀)) (fun a => (rl a).j) projJ Co.W
      have hT := ext_liftJ T
      rw [extWordTwist_toHom_cons]
      change (liftJ (extRead act₀ Sh.read) (Sum.elim (fun a => (rl a).base) ProjLetter.base)
            (jSum (fun a => (rl a).j) projJ) (inlWord Co.W) ⊗ₘ
          liftJ (extRead act₀ Sh.read) (Sum.elim (fun a => (rl a).base) ProjLetter.base)
            (jSum (fun a => (rl a).j) projJ) ((Co.unitPositions.ext rl h₀).wordObj T)) ≫
          eqToHom (congrArg₂ (· ⊗ ·)
            (congrArg (SymPlGH.Decision.Spaces.Words.real read₀) (baseWord_inl Co.W))
            (congrArg (SymPlGH.Decision.Spaces.Words.real read₀) (ext_baseWord act₀ Sh rl h₀ Co T))) =
        ((realIso Sh.read (projRead (act₀ := act₀)) Co.W).hom ⊗ₘ (extWordTwist act₀ Sh rl h₀ Co T).toHom) ≫
          (liftJ Sh.read (fun a => (rl a).base) (fun a => (rl a).j) Co.W ⊗ₘ
            liftJ Sh.read (fun a => (rl a).base) (fun a => (rl a).j) (Co.wordObj T))
      rw [← eqToHom_tensorHom' (congrArg (SymPlGH.Decision.Spaces.Words.real read₀) (baseWord_inl Co.W))
        (congrArg (SymPlGH.Decision.Spaces.Words.real read₀) (ext_baseWord act₀ Sh rl h₀ Co T)),
        tensorHom_comp_tensorHom, hL, hT, tensorHom_comp_tensorHom]
  | true :: T => by
      have hL := liftJ_inl (B' := projRead (act₀ := act₀)) (fun a => (rl a).j) projJ Co.Wd
      have hT := ext_liftJ T
      rw [extWordTwist_toHom_cons]
      change (liftJ (extRead act₀ Sh.read) (Sum.elim (fun a => (rl a).base) ProjLetter.base)
            (jSum (fun a => (rl a).j) projJ) (inlWord Co.Wd) ⊗ₘ
          liftJ (extRead act₀ Sh.read) (Sum.elim (fun a => (rl a).base) ProjLetter.base)
            (jSum (fun a => (rl a).j) projJ) ((Co.unitPositions.ext rl h₀).wordObj T)) ≫
          eqToHom (congrArg₂ (· ⊗ ·)
            (congrArg (SymPlGH.Decision.Spaces.Words.real read₀) (baseWord_inl Co.Wd))
            (congrArg (SymPlGH.Decision.Spaces.Words.real read₀) (ext_baseWord act₀ Sh rl h₀ Co T))) =
        ((realIso Sh.read (projRead (act₀ := act₀)) Co.Wd).hom ⊗ₘ (extWordTwist act₀ Sh rl h₀ Co T).toHom) ≫
          (liftJ Sh.read (fun a => (rl a).base) (fun a => (rl a).j) Co.Wd ⊗ₘ
            liftJ Sh.read (fun a => (rl a).base) (fun a => (rl a).j) (Co.wordObj T))
      rw [← eqToHom_tensorHom' (congrArg (SymPlGH.Decision.Spaces.Words.real read₀) (baseWord_inl Co.Wd))
        (congrArg (SymPlGH.Decision.Spaces.Words.real read₀) (ext_baseWord act₀ Sh rl h₀ Co T)),
        tensorHom_comp_tensorHom, hL, hT, tensorHom_comp_tensorHom]

/-- **A map of the words with the projection letters of the chains as a map of the words of the chains**, through
the identifications of the words. -/
def extPlain {T T' : List Bool}
    (f : (Co.unitPositions.ext rl h₀).wordObj T ⟶ (Co.unitPositions.ext rl h₀).wordObj T') :
    @Quiver.Hom (Words Sh.read) _ (Co.wordObj T) (Co.wordObj T') :=
  InducedCategory.homMk (BimCat.adj (extWordTwist act₀ Sh rl h₀ Co T).toHom ≫ f.hom ≫
    (extWordTwist act₀ Sh rl h₀ Co T').toHom)

/-- The identifications intertwine a map and its image. -/
theorem extPlain_comm {T T' : List Bool}
    (f : (Co.unitPositions.ext rl h₀).wordObj T ⟶ (Co.unitPositions.ext rl h₀).wordObj T') :
    (extWordTwist act₀ Sh rl h₀ Co T).toHom ≫ (extPlain act₀ Sh rl h₀ Co f).hom =
      f.hom ≫ (extWordTwist act₀ Sh rl h₀ Co T').toHom := by
  change (extWordTwist act₀ Sh rl h₀ Co T).toHom ≫ BimCat.adj (extWordTwist act₀ Sh rl h₀ Co T).toHom ≫ f.hom ≫
    (extWordTwist act₀ Sh rl h₀ Co T').toHom = _
  rw [← Category.assoc, BimCat.TwistIso.toHom_iso, Category.id_comp]

/-- A map read through isometries into the readings of words equal to other words, conjugated by unitaries relating
the isometries, is read through the isometries of the other words. -/
theorem conj_liftJ {A A' B B' : BimCat F} {x x' y y' : Words read₀} (u : A ⟶ B) (u' : A' ⟶ B')
    (hu : BimCat.adj u ≫ u = 𝟙 B) (hu' : BimCat.adj u' ≫ u' = 𝟙 B')
    (l₁ : A ⟶ SymPlGH.Decision.Spaces.Words.real read₀ x) (l₁' : A' ⟶ SymPlGH.Decision.Spaces.Words.real read₀ x')
    (l₂ : B ⟶ SymPlGH.Decision.Spaces.Words.real read₀ y) (l₂' : B' ⟶ SymPlGH.Decision.Spaces.Words.real read₀ y')
    (e : x = y) (e' : x' = y')
    (h : l₁ ≫ eqToHom (congrArg (SymPlGH.Decision.Spaces.Words.real read₀) e) = u ≫ l₂)
    (h' : l₁' ≫ eqToHom (congrArg (SymPlGH.Decision.Spaces.Words.real read₀) e') = u' ≫ l₂') (g : x ⟶ x') :
    BimCat.adj u ≫ (l₁ ≫ g.hom ≫ BimCat.adj l₁') ≫ u' =
      l₂ ≫ (eqToHom e.symm ≫ g ≫ eqToHom e').hom ≫ BimCat.adj l₂' := by
  subst e e'
  simp only [eqToHom_refl, Category.comp_id] at h h'
  subst h h'
  have ha : BimCat.adj (u' ≫ l₂') = BimCat.adj l₂' ≫ BimCat.adj u' := BimCat.bimMonoidalDagger.adjoint_comp _ _
  rw [ha]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
  rw [← Category.assoc (BimCat.adj u), hu, Category.id_comp, hu', Category.comp_id]

/-- **A supported actual map of the words with the projection letters of the chains is a supported actual map of the
words of the chains** through the identifications. -/
theorem extPlain_actual {T T' : List Bool}
    {f : (Co.unitPositions.ext rl h₀).wordObj T ⟶ (Co.unitPositions.ext rl h₀).wordObj T'}
    (hf : f ∈ (extAct Sh.read (fun a => (rl a).base) (fun a => (rl a).j) (fun a => (rl a).iso)
      (fun a => (rl a).proj)).actual) :
    extPlain act₀ Sh rl h₀ Co f ∈ (Sh.rangeAct act₀ rl).actual := by
  obtain ⟨g, hg, ef⟩ := hf
  refine ⟨eqToHom (ext_baseWord act₀ Sh rl h₀ Co T).symm ≫ g ≫ eqToHom (ext_baseWord act₀ Sh rl h₀ Co T'),
    eqToHom_conj_mem act₀ (ext_baseWord act₀ Sh rl h₀ Co T).symm (ext_baseWord act₀ Sh rl h₀ Co T').symm g hg,
    ?_⟩
  show BimCat.adj (extWordTwist act₀ Sh rl h₀ Co T).toHom ≫ f.hom ≫ (extWordTwist act₀ Sh rl h₀ Co T').toHom = _
  rw [ef]
  exact conj_liftJ _ _ (BimCat.TwistIso.toHom_coiso _) (BimCat.TwistIso.toHom_coiso _) _ _ _ _
    (ext_baseWord act₀ Sh rl h₀ Co T) (ext_baseWord act₀ Sh rl h₀ Co T') (ext_liftJ act₀ Sh rl h₀ Co T)
    (ext_liftJ act₀ Sh rl h₀ Co T') g

end ExtChain

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains ReadWords Detectors SymPlGH.Decision.Spaces

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {Fc : CodeFamily σ'} {n : ℕ} {sort : Fin (n + 2) → σ'}
  {k : ℕ} (R : Fc.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L₀ : Type} {read₀ : L₀ → BimCat (cornerRefFrobenius hV)}
  (act₀ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))))
  {act' : ActualClass (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))} {τ : Type} (Sh : Shores act' τ)
  (rl : ∀ a, RangeLetterData act₀ (Sh.read a)) (h₀ : ActualFiniteRays act₀)
  (Co : ChainCore (dagger Sh.read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))) (Sh.rangeAct act₀ rl))
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : Fc.Carrier Y) (pP : CPass R V P) (s : τ)
  (ι : (Sh.sh s).S.X.DF.obj ⟶ FO R hV hp P pP) (iso : ι ≫ BimCat.adj ι = 𝟙 _)
  (range : BimCat.adj ι ≫ ι = unitLeft (Sh.sh s).S.G.p (FO R hV hp P pP))
  (pF : UnitCommutes (Sh.sh s).S.G.p (FO R hV hp P pP)) (hsd : (Sh.sh s).S.A.SnakeDual)

/-- The identification of the padded words of the chains with those of their images. -/
abbrev extPadJ (T : List Bool) :
    (Sh.extPadding R hV hp act₀ P pP s ι iso range pF hsd).toPaddingData.padObj
        ((Co.unitPositions.ext rl h₀).wordObj T) ⟶
      (Sh.chainPadding R hV hp P pP s ι iso range pF hsd).toPaddingData.padObj (Co.wordObj T) :=
  Coord.ofMat (BimCat.mat ((Sh.read (.M s) ◁ (extWordTwist act₀ Sh rl h₀ Co T).toHom) ▷ Sh.read (.Md s)))

/-- **The ordinary passages of the padding of a shore on the words with the projection letters of the chains
reduce to those of the padding on the words of the chains** (Lemma 15.16), along the
identifications of the padded words, for passages of the probe letter through the letters of the chains intertwined by
the identifications of the letters. -/
theorem ext_ordinaryPassage_reduces
    (p₁ : ∀ c, Passage (dagger (extRead act₀ Sh.read) BimCat.bimMonoidalDagger) (.letter (Sum.inl (.P s)))
      ((Co.unitPositions.ext rl h₀).letter c))
    (p₂ : ∀ c, Passage (dagger Sh.read BimCat.bimMonoidalDagger) (.letter (.P s)) (Co.letter c))
    (hpass : BimCat.LetterPassTwist (Co.unitPositions.ext rl h₀) Co (extLetterTwist act₀ Sh rl h₀ Co) p₁ p₂
      (realTwist Sh.read (projRead (act₀ := act₀)) (.letter (.P s))))
    (T : List Bool) :
    CarrierReduces
      ((Sh.extPadding R hV hp act₀ P pP s ι iso range pF hsd).toPaddingData.ordinaryPassage
        ((Co.unitPositions.ext rl h₀).cablePassage p₁ T)).map
      ((Sh.chainPadding R hV hp P pP s ι iso range pF hsd).toPaddingData.ordinaryPassage
        (Co.cablePassage p₂ T)).map
      (Coord.dagger.adjoint (extPadJ R hV hp act₀ Sh rl h₀ Co P pP s ι iso range pF hsd T)) := by
  have e : BimCat.mat (((Co.unitPositions.ext rl h₀).cablePassage p₁ T).map.hom ≫
      ((extWordTwist act₀ Sh rl h₀ Co T).toHom ▷ Sh.read (.P s))) =
      BimCat.mat ((Sh.read (.P s) ◁ (extWordTwist act₀ Sh rl h₀ Co T).toHom) ≫
        (Co.cablePassage p₂ T).map.hom) :=
    BimCat.cablePassage_twist_core (Co.unitPositions.ext rl h₀) Co (extLetterTwist act₀ Sh rl h₀ Co) p₁ p₂
      (realTwist Sh.read (projRead (act₀ := act₀)) (.letter (.P s))) hpass T
  exact wordPadding_ordinaryPassage_iso R hV hp P pP ι (read := Sh.read) (B' := projRead (act₀ := act₀))
    (m := .M s) (h := .Md s) (x := .P s) (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary (evMate (Sh.sh s).S.X.chiL)
    (evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF (Sh.sh s).S.M_supp
    (unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.extEA act₀ s).whiskerLeft_injective (Sh.extEA_evNorm act₀ s) e)
    (fun e => (Sh.extEA act₀ s).whiskerRight_md_injective (Sh.extEA_evNorm act₀ s) e)
    (fun e => (Sh.liftEA s).whiskerLeft_injective (Sh.liftEA_evNorm s) e)
    (fun e => (Sh.liftEA s).whiskerRight_md_injective (Sh.liftEA_evNorm s) e)
    (extWordTwist act₀ Sh rl h₀ Co T).toHom (BimCat.TwistIso.toHom_iso _) (BimCat.TwistIso.toHom_coiso _)
    ((Co.unitPositions.ext rl h₀).cablePassage p₁ T) (Co.cablePassage p₂ T) (BimCat.mat_injective e).symm

/-- **The padded maps of a map of the words with the projection letters of the chains and of its image are
intertwined by the identifications of the padded words.** -/
theorem ext_padMap {T T' : List Bool}
    (f : (Co.unitPositions.ext rl h₀).wordObj T ⟶ (Co.unitPositions.ext rl h₀).wordObj T') :
    extPadJ R hV hp act₀ Sh rl h₀ Co P pP s ι iso range pF hsd T ≫
        (Sh.chainPadding R hV hp P pP s ι iso range pF hsd).toPaddingData.padMap (extPlain act₀ Sh rl h₀ Co f) =
      (Sh.extPadding R hV hp act₀ P pP s ι iso range pF hsd).toPaddingData.padMap f ≫
        extPadJ R hV hp act₀ Sh rl h₀ Co P pP s ι iso range pF hsd T' :=
  wordPadding_padMap_iso R hV hp P pP ι (read := Sh.read) (B' := projRead (act₀ := act₀))
    (m := .M s) (h := .Md s) (x := .P s) (Sh.sh s).S.X.chiL (Sh.sh s).S.X.chiL_unitary (evMate (Sh.sh s).S.X.chiL)
    (evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) iso range pF (Sh.sh s).S.M_supp
    (unitRight_Md hsd (Sh.sh s).S.M_supp)
    (fun e => (Sh.extEA act₀ s).whiskerLeft_injective (Sh.extEA_evNorm act₀ s) e)
    (fun e => (Sh.extEA act₀ s).whiskerRight_md_injective (Sh.extEA_evNorm act₀ s) e)
    (fun e => (Sh.liftEA s).whiskerLeft_injective (Sh.liftEA_evNorm s) e)
    (fun e => (Sh.liftEA s).whiskerRight_md_injective (Sh.liftEA_evNorm s) e)
    (extWordTwist act₀ Sh rl h₀ Co T).toHom (extWordTwist act₀ Sh rl h₀ Co T').toHom f (extPlain act₀ Sh rl h₀ Co f)
    (extPlain_comm act₀ Sh rl h₀ Co f)

/-- The identification of the padded words is a coisometry onto the padded words of the chains. -/
theorem extPadJ_iso (T : List Bool) :
    extPadJ R hV hp act₀ Sh rl h₀ Co P pP s ι iso range pF hsd T ≫
      Coord.dagger.adjoint (extPadJ R hV hp act₀ Sh rl h₀ Co P pP s ι iso range pF hsd T) = 𝟙 _ :=
  Coord.hom_ext (mat_unitary_of (whisker_unitary (Sh.read (.M s)) (Sh.read (.Md s))
    (BimCat.TwistIso.toHom_iso (extWordTwist act₀ Sh rl h₀ Co T))
    (BimCat.TwistIso.toHom_coiso (extWordTwist act₀ Sh rl h₀ Co T)))).1

end SymPlGH.Evaluation.Odd.Fine
