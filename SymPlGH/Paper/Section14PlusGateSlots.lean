module
public import SymPlGH.Paper.Section14PlusGateOne
public import SymPlGH.Paper.Section14WrapCrossLayerReads
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S S' : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ}


/-- Unit-labelled pieces with the same slot assignments agree, even for repeated letters. -/
theorem labOne_eq_of_layerReads {G : Type} [One G] {f : ℕ → ℕ} {u v : List (Fin n)}
    {e : Expr S u v} {ν ν' : Expr.Labels G readers e} (h : LabOne e ν) (h' : LabOne e ν')
    (hr : LayerReads f e ν) (hr' : LayerReads f e ν') : ν = ν' := by
  apply labOne_eq_of_readSlots e _ _ h h'
  intro s hs
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hs
  have hk : (readSlots e)[i]? = some s := by rw [List.getElem?_eq_getElem hi, he]
  exact (hr i s hk).trans (hr' i s hk).symm

theorem castGateLab_gate {P Qw Q' U w : List (Fin n)} (hQ : Qw = Q') (h : U = Qw)
    (G : Expr S P Qw) (W : Expr S U w)
    (μ : Expr.Labels R.Perms readers (Expr.comp G (SymPlGH.Record.Direct.castSource h W))) :
    bandCastOutLabInv readers hQ G (castGateLab hQ h G W μ).2.1 = μ.2.1 := by
  subst hQ
  rfl

theorem castCompLab_gate {u u' v w : List (Fin n)} (h : u = u') (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms readers (SymPlGH.Record.Direct.castSource h (Expr.comp f g))) :
    castSourceLabInv h f (castCompLab h f g ℓ).2.1 = (castSourceLabInv h _ ℓ).2.1 := by
  subst h
  rfl

theorem labOne_bandCastOutInv {u v v' : List (Fin n)} (h : v = v') (f : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers (bandCastOut h f)) (hl : LabOne _ ℓ) :
    LabOne _ (bandCastOutLabInv readers h f ℓ) := by
  subst h
  exact hl

/-- Regrouping the wrap leaves both labelled layers unchanged, including all their reader slots. -/
theorem wrapYLab_parts (T : LiftedLetters R n H) (act : H → R.Perms → R.Perms)
    (ρ : H) {ι : Type} {fa fb : ι → Fin n}
    {wP wP' Cw u w : List (Fin n)} (x : ι) (X : List ι) (eP : Expr S wP wP')
    (cupE : Expr S [] Cw) (chiE : Expr S (wP' ++ bandLeftW fa (x :: X)) (bandLeftW fa (x :: X) ++ u))
    (Y : Expr S u w) (h₁ : (wP' ++ bandLeftW fa (x :: X)) ++ bandRightW fb (x :: X) = wP' ++ Cw)
    (hQ : (bandLeftW fa (x :: X) ++ u) ++ bandRightW fb (x :: X) =
      [fa x] ++ ((bandLeftW fa X ++ (u ++ bandRightW fb X)) ++ [fb x]))
    (μ : Expr.Labels R.Perms readers
      (wrapYE eP cupE (idsE (bandLeftW fa (x :: X))) (idsE (bandRightW fb (x :: X))) chiE Y h₁)) :
    let ν := bandCastOutLabInv readers hQ _ (wrapYLab T act ρ x X eP cupE chiE Y h₁ hQ μ).2.1
    ν.2.1 = μ.2.1 ∧ castSourceLabInv h₁ _ ν.2.2 = (castSourceLabInv h₁ _ μ.2.2).2.1 := by
  dsimp only
  unfold wrapYLab
  rw [castGateLab_gate]
  exact ⟨rfl, castCompLab_gate _ _ _ _⟩

/-- In particular the composite of cups and crossings is a unit-labelled expression before reading
the target along the word equality. -/
theorem labOne_wrapYGate (T : LiftedLetters R n H) {act : H → R.Perms → R.Perms}
    (hone : ∀ l, act l 1 = 1) (ρ : H) {ι : Type} {fa fb : ι → Fin n}
    {wP wP' Cw u w : List (Fin n)} (x : ι) (X : List ι) (eP : Expr S wP wP')
    (cupE : Expr S [] Cw) (chiE : Expr S (wP' ++ bandLeftW fa (x :: X)) (bandLeftW fa (x :: X) ++ u))
    (Y : Expr S u w) (h₁ : (wP' ++ bandLeftW fa (x :: X)) ++ bandRightW fb (x :: X) = wP' ++ Cw)
    (hQ : (bandLeftW fa (x :: X) ++ u) ++ bandRightW fb (x :: X) =
      [fa x] ++ ((bandLeftW fa X ++ (u ++ bandRightW fb X)) ++ [fb x]))
    (μ : Expr.Labels R.Perms readers
      (wrapYE eP cupE (idsE (bandLeftW fa (x :: X))) (idsE (bandRightW fb (x :: X))) chiE Y h₁))
    (h : WrapGateOne μ) :
    LabOne (wrapYGate eP cupE (idsE (bandRightW fb (x :: X))) chiE h₁)
      (bandCastOutLabInv readers hQ _ (wrapYLab T act ρ x X eP cupE chiE Y h₁ hQ μ).2.1) :=
  labOne_bandCastOutInv hQ _ _ (labOne_wrapYLab T hone ρ x X eP cupE chiE Y h₁ hQ μ h)

end SymPlGH.Paper.Section14Record
