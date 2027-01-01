module

public import SymPlGH.Decision.Compile.Bal.OddCol.NatCarrier

/-!
# Natural maps between carrier words are realized maps (Section 44)

Theorem 44.4 (the unit, its adjoint, the free presentations and the decoding are native on the
ambient legs; the transported original maps): the converse of the carrier coherence
(`natB_carrier`). The carrier words of the natural category have identity projections at both of their range levels
(`NatProj`), so a map natural for the detectors between their underlying objects is a map of ranges (`natLift`); its
realization through the identifications of the carrier words is the realization of the natural map, and every map of
the balanced word category between carrier words that is the realization of a natural map is a realized map
(`natB_of_natural`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Decision.Branch SymPlGH.Decision.Run

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### Ranges with identity projections -/

section Proj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {Od : OddDetectorData d}

/-- **A range of the natural category with identity projections** at both of its range levels. -/
def NatProj (P : natRanges Od) : Prop := P.obj.p = 𝟙 _ ∧ P.obj.X.obj.obj.p = 𝟙 _

/-- The tensor unit has a natural projection. -/
theorem natProj_unit : NatProj (𝟙_ (natRanges Od)) := ⟨rfl, rfl⟩

/-- The natural unit of every object has a natural projection. -/
theorem natProj_natUnit (X : NaturalCat Od.Xs) : NatProj (natUnit Od (incl (naturalDagger Od.Xs) X)) := ⟨rfl, rfl⟩

/-- Ranges with natural projections are closed under tensor products. -/
theorem natProj_tensor {P Q : natRanges Od} (hP : NatProj P) (hQ : NatProj Q) : NatProj (P ⊗ Q) := by
  refine ⟨?_, ?_⟩
  · change P.obj.p ⊗ₘ Q.obj.p = _
    rw [hP.1, hQ.1, id_tensorHom_id]
    rfl
  · change P.obj.X.obj.obj.p ⊗ₘ Q.obj.X.obj.obj.p = _
    rw [hP.2, hQ.2, id_tensorHom_id]
    rfl

/-- **A map natural for the detectors between the underlying objects of ranges with identity projections** as a map of
ranges. -/
def natLift {P Q : natRanges Od} (hP : NatProj P) (hQ : NatProj Q) (g : natUnd P ⟶ natUnd Q)
    (hg : ∀ y, (Od.Xs y).Natural g) : P ⟶ Q :=
  fullMap hP.1 hQ.1 (ObjectProperty.homMk (fullMap hP.2 hQ.2 ⟨g, hg⟩))

end Proj

/-! ### The carrier words -/

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {Od : OddDetectorData d} {G₀ : BimFunctor d F} {x : OddInts} {c : SheetCode} {w : PrimCert}
  (I : OddColumnInputs x c w Od G₀)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e)) (Ob : List (natRanges Od))

/-- **The carrier words have identity projections** at both of their range levels. -/
theorem natProj_word : ∀ T : List Bool,
    NatProj (real (natLetter Od G₀ e R D z (natCarrier I) Ob) (carWordN (G₀ := G₀) e R D z T))
  | [] => natProj_unit
  | [b] => by
    show NatProj (natLetter Od G₀ e R D z (natCarrier I) Ob (carCode (G₀ := G₀) e R D z b))
    rw [natLetter_carCode]
    exact natProj_natUnit _
  | b :: b' :: T => by
    have h : NatProj (natLetter Od G₀ e R D z (natCarrier I) Ob (carCode (G₀ := G₀) e R D z b)) := by
      rw [natLetter_carCode]
      exact natProj_natUnit _
    exact natProj_tensor h (natProj_word (b' :: T))

end Words

/-! ### Conjugates of realized maps -/

section Conj

variable {K' : Type u} [Category.{v} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  [MonoidalPreadditive K'] [MonoidalLinear ℂ K'] {dK : MonoidalDagger K'}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Gk : BimFunctor dK F) (Λ : ℕ → K') {A : ℕ → BimCat F} (vs : ∀ n, Gk.obj (Λ n) ≅ A n)
  (hv : UnitaryIsos (A₀ := fun n => Gk.obj (Λ n)) vs)

/-- A realized map is the conjugate of its conjugate by the identifications of the words. -/
theorem natΦ_map_conj {X Y : Word ℕ} (f : real Λ X ⟶ real Λ Y) :
    (natΦ Gk Λ vs hv).map f = eqToHom (real_cLet X) ≫
      (eqToHom (real_cLet X).symm ≫ (natΦ Gk Λ vs hv).map f ≫ eqToHom (real_cLet Y)) ≫
        eqToHom (real_cLet Y).symm := by
  simp

end Conj

/-! ### Realized maps between carrier words -/

section Maps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {Od : OddDetectorData d} {G₀ : BimFunctor d F} {x : OddInts} {c : SheetCode} {w : PrimCert}
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))

/-- **The realization of a map of ranges between carrier words** (Theorem 44.4, the computation of
`natB_carrier`): a map
of the balanced word category carried from a map of ranges between carrier words is the realization of the underlying
map of the ambient, conjugated by the identifications of the images of the words. -/
theorem natB_carrier_hom (I : OddColumnInputs x c w Od G₀) {z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e)}
    (hz : 𝟙 z = 0) (Ob : List (natRanges Od))
    (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) Ob).length) {T T₀ : List Bool}
    (φ : (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).bw T ⟶
      (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).bw T₀)
    (f : real (natLetter Od G₀ e R D z (natCarrier I) Ob)
        ((ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).bw T).word ⟶
      real (natLetter Od G₀ e R D z (natCarrier I) Ob)
        ((ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).bw T₀).word)
    (hf : (natΦ (natReal Od G₀) (natLetter Od G₀ e R D z (natCarrier I) Ob)
        (natLetterIso Od G₀ e R D z (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) Ob (natCarrierIso I))
        (natLetterIso_unitary Od G₀ e R D z (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) Ob (natCarrierIso I)
          (natCarrierIso_unitary I))).map f = eqToHom (real_cLet _) ≫ φ ≫ eqToHom (real_cLet _).symm) :
    BalObj.hom φ = ((ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).tau T).inv ≫
        ((I.ψ _).inv ≫ G₀.map ((carE I e R D z Ob T).hom ≫ f.hom.f.hom.hom.f.hom ≫ (carE I e R D z Ob T₀).inv) ≫
          (I.ψ _).hom) ≫
      ((ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).tau T₀).hom :=
  conj_of_wordCoh ((congrArg BalObj.hom hf).trans (balObj_hom_conj _ _ φ)) _ _ _ _
    (natΦ_map_word (natReal Od G₀) _ _ _ f) (carWordIso I e R D z Ob T) (carWordIso I e R D z Ob T₀)
    (isoWord_map (natReal Od G₀) _ (carWordN (G₀ := G₀) e R D z T) (carWordN (G₀ := G₀) e R D z T₀) _ _ f _
      (natReal_map_rng G₀ (carrierRng_word I e R D z Ob T) (carrierRng_word I e R D z Ob T₀) f))
    (bimMapIso G₀ (carE I e R D z Ob T)) (bimMapIso G₀ (carE I e R D z Ob T₀)) (I.ψ (I.D.wordObj T))
    (I.ψ (I.D.wordObj T₀)) _ _ (congrArg BalObj.bo (real_cLet _)) (congrArg BalObj.bo (real_cLet _))
    (car_coh I e R D z hz Ob hO2 T _) (car_coh I e R D z hz Ob hO2 T₀ _)
    ((G₀.map_comp _ _).trans (congrArg (G₀.map (carE I e R D z Ob T).hom ≫ ·) (G₀.map_comp _ _)))

/-- **The realization of a natural map between the images of carrier words is a realized map** (Theorem 44.4; the
converse of `natB_carrier`). -/
theorem natB_of_natural (I : OddColumnInputs x c w Od G₀) {z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e)}
    (hz : 𝟙 z = 0) (Ob : List (natRanges Od))
    (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) Ob).length) {T T₀ : List Bool}
    (f₀ : I.E.obj (I.D.wordObj T) ⟶ I.E.obj (I.D.wordObj T₀)) (hf₀ : ∀ y, (Od.Xs y).Natural f₀)
    (φ : (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).bw T ⟶
      (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).bw T₀)
    (hφ : BalObj.hom φ =
      ((ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).tau T).inv ≫
        ((I.ψ _).inv ≫ G₀.map f₀ ≫ (I.ψ _).hom) ≫
          ((ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).tau T₀).hom) :
    NatB (natReal Od G₀) (natLetter Od G₀ e R D z (natCarrier I) Ob)
      (natLetterIso Od G₀ e R D z (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) Ob (natCarrierIso I))
      (natLetterIso_unitary Od G₀ e R D z (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) Ob (natCarrierIso I)
        (natCarrierIso_unitary I)) φ := by
  have hg : ∀ y, (Od.Xs y).Natural ((carE I e R D z Ob T).inv ≫ f₀ ≫ (carE I e R D z Ob T₀).hom) := fun y =>
    DetectorPassage.natural_comp (carE_natural I e R D z Ob y T).2
      (DetectorPassage.natural_comp (hf₀ y) (carE_natural I e R D z Ob y T₀).1)
  refine ⟨natLift (natProj_word I e R D z Ob T) (natProj_word I e R D z Ob T₀) _ hg, ?_⟩
  have hconj := natΦ_map_conj (natReal Od G₀) (natLetter Od G₀ e R D z (natCarrier I) Ob)
    (natLetterIso Od G₀ e R D z (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) Ob (natCarrierIso I))
    (natLetterIso_unitary Od G₀ e R D z (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) Ob (natCarrierIso I)
      (natCarrierIso_unitary I))
    (natLift (natProj_word I e R D z Ob T) (natProj_word I e R D z Ob T₀) _ hg)
  have key := natB_carrier_hom e R D I hz Ob hO2 _ _ hconj
  have hfc : (carE I e R D z Ob T).hom ≫ ((carE I e R D z Ob T).inv ≫ f₀ ≫ (carE I e R D z Ob T₀).hom) ≫
      (carE I e R D z Ob T₀).inv = f₀ := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  have hφ' := key.trans ((congrArg (fun f => ((ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw
    hO2 rfl rfl).tau T).inv ≫ ((I.ψ _).inv ≫ G₀.map f ≫ (I.ψ _).hom) ≫ ((ofOuter (G := tcSymReal Od G₀ e) (R := R)
      (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).tau T₀).hom) hfc).trans hφ.symm)
  have hφ'' : eqToHom (real_cLet (A := extA (tcSymReal Od G₀ e) R D z
      (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) Ob))
        ((ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).bw T).word).symm ≫
      (natΦ (natReal Od G₀) (natLetter Od G₀ e R D z (natCarrier I) Ob)
        (natLetterIso Od G₀ e R D z (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) Ob (natCarrierIso I))
        (natLetterIso_unitary Od G₀ e R D z (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) Ob (natCarrierIso I)
          (natCarrierIso_unitary I))).map
        (natLift (natProj_word I e R D z Ob T) (natProj_word I e R D z Ob T₀) _ hg) ≫
      eqToHom (real_cLet (A := extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) Ob))
        ((ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).bw T₀).word) = φ := hφ'
  exact hconj.trans (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) hφ'')

end Maps

end SymPlGH.Decision.Compile.Bal.OddCol
