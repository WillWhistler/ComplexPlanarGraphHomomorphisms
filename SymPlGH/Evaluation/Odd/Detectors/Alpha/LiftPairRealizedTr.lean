module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairRealized
public import SymPlGH.Evaluation.Odd.Chains.HomTransportTrans

/-!
# The realized passages of two lifts at chosen probes and lifts, and realizations by coherences

See Section 15. `liftPair_realPass` rewritten at named probe sides `ka`, `kb` and lifts
`Xa`, `Xb` equal to those of the family (`liftPair_realPass_tr`), along the equality of the realization words
(`liftPair_rword_eq`); and the realization of a map of a word realized by a coherence is the map carried along the
coherence (`Realized.realize_homTr`, `Realized.realize_tensor_homTr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

section Lifts

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage)

/-- The realization word of the word of two lifts, at named probe sides and lifts equal to those of the family. -/
theorem liftPair_rword_eq {a b : Ξ} {ka kb : Pk} {Xa : TotalZeroLift (S ka)} {Xb : TotalZeroLift (S kb)}
    (ha : side a = ka) (hb : side b = kb) (hXa : HEq (X a) Xa) (hXb : HEq (X b) Xb) :
    (liftAlphabet real ru X hru fix).rword ((liftFamily real ru X hru fix hut law).pairW a b) =
      pw (real ka).word Xa.n ++ pw (real kb).word Xb.n := by
  subst ha hb
  cases hXa
  cases hXb
  rfl

/-- **`liftPair_realPass` at named probe sides and lifts**: the passage of the realized word of two lifts through
a word agrees, along the equality of the realization words, with the cable of the passages of the powers of the
named probes, cut by the named projections. -/
theorem liftPair_realPass_tr (a b : Ξ) (T : List Bool) {ka kb : Pk} {Xa : TotalZeroLift (S ka)}
    {Xb : TotalZeroLift (S kb)} (ha : side a = ka) (hb : side b = kb) (hXa : HEq (X a) Xa) (hXb : HEq (X b) Xb) :
    HomTr (congrArg (fun l => D.wordObj l ⊗ D.wordObj T) (liftPair_rword_eq real ru X hru fix hut law ha hb hXa hXb))
      (congrArg (fun l => D.wordObj T ⊗ D.wordObj l) (liftPair_rword_eq real ru X hru fix hut law ha hb hXa hXb))
      ((liftFamily real ru X hru fix hut law).pairRealPass a b T)
      ((((D.appendIso _ _).hom ≫ ((d.adjoint (powIncl real ka Xa.n) ≫ Xa.proj) ⊗ₘ
          (d.adjoint (powIncl real kb Xb.n) ≫ Xb.proj))) ▷ D.wordObj T) ≫
        (D.cablePassage (fun c => ((S ka).powerPassage c Xa.n).tensorLeft ((S kb).powerPassage c Xb.n)) T).map ≫
        (D.wordObj T ◁ (((Xa.proj ≫ powIncl real ka Xa.n) ⊗ₘ (Xb.proj ≫ powIncl real kb Xb.n)) ≫
          (D.appendIso _ _).inv))) := by
  subst ha hb
  cases hXa
  cases hXb
  rw [liftPair_realPass real ru X hru fix hut law a b T]
  exact HomTr.refl _

end Lifts

namespace Realized

variable {D : ChainData d act} {L : Type} (A : Realized D L)

/-- **The realization of a map of a word realized by a coherence is the map carried along the coherence.** -/
theorem realize_homTr {U : FreeMonoidalCategory L} (ρ : aread A.obj U = D.wordObj (A.rword U))
    (hr : A.rincl U = eqToHom ρ) (ha : d.adjoint (A.rincl U) = eqToHom ρ.symm) (g : aread A.obj U ⟶ aread A.obj U) :
    HomTr ρ ρ g (A.realize g) := by
  unfold realize
  rw [ha, hr]
  exact HomTr.conj ρ ρ g

/-- The adjoint of a coherence is the inverse coherence. -/
theorem adjoint_of_eqToHom {X Y : C} {f : X ⟶ Y} (h : X = Y) (hf : f = eqToHom h) : d.adjoint f = eqToHom h.symm := by
  subst h hf
  exact d.adjoint_id _

/-- **The realization of a crossing of two words realized by coherences**, read through the comparisons of the
realization words, is the crossing carried along the coherences. -/
theorem realize_tensor_homTr {U V : FreeMonoidalCategory L} (ρ : aread A.obj U = D.wordObj (A.rword U))
    (hr : A.rincl U = eqToHom ρ) (σ : aread A.obj V = D.wordObj (A.rword V)) (hs : A.rincl V = eqToHom σ)
    (l : aread A.obj U ⊗ aread A.obj V ⟶ aread A.obj V ⊗ aread A.obj U) :
    HomTr (congrArg₂ (· ⊗ ·) ρ σ) (congrArg₂ (· ⊗ ·) σ ρ) l
      ((D.appendIso (A.rword U) (A.rword V)).inv ≫
        A.realize (U := FreeMonoidalCategory.tensor U V) (V := FreeMonoidalCategory.tensor V U) l ≫
        (D.appendIso (A.rword V) (A.rword U)).hom) := by
  show HomTr _ _ l ((D.appendIso (A.rword U) (A.rword V)).inv ≫
    (d.adjoint ((A.rincl U ⊗ₘ A.rincl V) ≫ (D.appendIso _ _).inv) ≫ l ≫
      ((A.rincl V ⊗ₘ A.rincl U) ≫ (D.appendIso _ _).inv)) ≫ (D.appendIso (A.rword V) (A.rword U)).hom)
  rw [adjoint_comp', D.appendIso_adjoint_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom',
    adjoint_of_eqToHom ρ hr, adjoint_of_eqToHom σ hs, hr, hs]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact HomTr.conj₂ ρ σ l

end Realized

end SymPlGH.Evaluation.Odd.Detectors.Alpha
