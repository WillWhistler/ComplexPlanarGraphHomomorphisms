module
public import SymPlGH.Paper.Section14PlusGateMapped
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


variable (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k)

private theorem mapped_gate_layers {u v w t r W : List (Fin n)} (g : Expr S u v)
    (χ : Expr S w t) (ir : Expr S r r) (ir' : Expr S' r r)
    (hi : Expr.mapSig f hin hout ir = ir') (h₁ : w ++ r = v) (hQ : t ++ r = W)
    (ν : Expr.Labels R.Perms readers (bandCastOut hQ (Expr.comp g (castSource h₁ (Expr.tensor χ ir)))))
    (ν' : Expr.Labels R.Perms readers (bandCastOut hQ (Expr.comp (Expr.mapSig f hin hout g)
      (castSource h₁ (Expr.tensor (Expr.mapSig f hin hout χ) ir')))))
    (he : HEq (Expr.labelsMap R.Perms readers f hin hout _ ν) ν') :
    let η := bandCastOutLabInv readers hQ _ ν
    let η' := bandCastOutLabInv readers hQ _ ν'
    Expr.labelsMap R.Perms readers f hin hout g η.2.1 = η'.2.1 ∧
      Expr.labelsMap R.Perms readers f hin hout χ (castSourceLabInv h₁ _ η.2.2).2.1 =
        (castSourceLabInv h₁ _ η'.2.2).2.1 := by
  subst hi h₁ hQ
  have he' := eq_of_heq he
  subst ν'
  exact ⟨rfl,rfl⟩

/-- Extracting labels before a signature change, as in the premises of `PlusGatePieces`,
keeps the actual cup and crossing labels on every slot. -/
theorem wrapYLab_mapped_parts (T : LiftedLetters R n H) (act : H → R.Perms → R.Perms)
    (ρ : H) {ι : Type} {fa fb : ι → Fin n}
    {wP wP' Cw u w : List (Fin n)} (x : ι) (X : List ι) (eP : Expr S wP wP')
    (cupE : Expr S [] Cw) (chiE : Expr S (wP' ++ bandLeftW fa (x :: X)) (bandLeftW fa (x :: X) ++ u))
    (Y : Expr S' u w) (h₁ : (wP' ++ bandLeftW fa (x :: X)) ++ bandRightW fb (x :: X) = wP' ++ Cw)
    (hQ : (bandLeftW fa (x :: X) ++ u) ++ bandRightW fb (x :: X) =
      [fa x] ++ ((bandLeftW fa X ++ (u ++ bandRightW fb X)) ++ [fb x]))
    (μ : Expr.Labels R.Perms readers
      (wrapYE (Expr.mapSig f hin hout eP) (Expr.mapSig f hin hout cupE) (idsE (bandLeftW fa (x :: X)))
        (idsE (bandRightW fb (x :: X))) (Expr.mapSig f hin hout chiE) Y h₁))
    (μP : Expr.Labels R.Perms readers
      (bandCastOut hQ (wrapYGate eP cupE (idsE (bandRightW fb (x :: X))) chiE h₁)))
    (hμ : HEq (Expr.labelsMap R.Perms readers f hin hout _ μP)
      (wrapYLab T act ρ x X _ _ _ Y h₁ hQ μ).2.1) :
    let ν := bandCastOutLabInv readers hQ _ μP
    Expr.labelsMap R.Perms readers f hin hout cupE ν.2.1.2.2 = μ.2.1.2.2 ∧
      Expr.labelsMap R.Perms readers f hin hout chiE (castSourceLabInv h₁ _ ν.2.2).2.1 =
        (castSourceLabInv h₁ _ μ.2.2).2.1.2.1 := by
  obtain ⟨hfirst,hsecond⟩ := mapped_gate_layers f hin hout (Expr.tensor eP cupE) chiE
    (idsE _) (idsE _) (mapSig_idsE f hin hout _) h₁ hQ μP (wrapYLab T act ρ x X _ _ _ Y h₁ hQ μ).2.1 hμ
  obtain ⟨hfirst',hsecond'⟩ := wrapYLab_parts T act ρ x X _ _ _ Y h₁ hQ μ
  exact ⟨congrArg (fun z => z.2.2) (hfirst.trans hfirst'), hsecond.trans (congrArg (fun z => z.2.1) hsecond')⟩

theorem wrapYLab_mapped_reads (T : LiftedLetters R n H) (act : H → R.Perms → R.Perms)
    (ρ : H) {ι : Type} {fa fb : ι → Fin n}
    {wP wP' Cw u w : List (Fin n)} (x : ι) (X : List ι) (eP : Expr S wP wP')
    (cupE : Expr S [] Cw) (chiE : Expr S (wP' ++ bandLeftW fa (x :: X)) (bandLeftW fa (x :: X) ++ u))
    (Y : Expr S' u w) (h₁ : (wP' ++ bandLeftW fa (x :: X)) ++ bandRightW fb (x :: X) = wP' ++ Cw)
    (hQ : (bandLeftW fa (x :: X) ++ u) ++ bandRightW fb (x :: X) =
      [fa x] ++ ((bandLeftW fa X ++ (u ++ bandRightW fb X)) ++ [fb x]))
    (μ : Expr.Labels R.Perms readers
      (wrapYE (Expr.mapSig f hin hout eP) (Expr.mapSig f hin hout cupE) (idsE (bandLeftW fa (x :: X)))
        (idsE (bandRightW fb (x :: X))) (Expr.mapSig f hin hout chiE) Y h₁))
    (μP : Expr.Labels R.Perms readers
      (bandCastOut hQ (wrapYGate eP cupE (idsE (bandRightW fb (x :: X))) chiE h₁)))
    (hμ : HEq (Expr.labelsMap R.Perms readers f hin hout _ μP)
      (wrapYLab T act ρ x X _ _ _ Y h₁ hQ μ).2.1)
    (hone : ∀ l, act l 1 = 1) (h : WrapGateOne μ)
    {fc fx : ℕ → ℕ} (hc : LayerReads fc _ μ.2.1.2.2)
    (hx : LayerReads fx _ (castSourceLabInv h₁ _ μ.2.2).2.1.2.1) :
    let ν := bandCastOutLabInv readers hQ _ μP
    LabOne _ μP ∧ LayerReads fc cupE ν.2.1.2.2 ∧ LayerReads fx chiE (castSourceLabInv h₁ _ ν.2.2).2.1 := by
  obtain ⟨hC,hX⟩ := wrapYLab_mapped_parts f hin hout T act ρ x X eP cupE chiE Y h₁ hQ μ μP hμ
  refine ⟨labOne_of_labelsMap f hin hout _ _ ?_, (layerReads_labelsMap f hin hout _ _).mp ?_,
    (layerReads_labelsMap f hin hout _ _).mp ?_⟩
  · have he := (mapSig_bandCastOut f hin hout hQ
      (wrapYGate eP cupE (idsE (bandRightW fb (x :: X))) chiE h₁)).trans
        (congrArg (bandCastOut hQ) (mapSig_wrapYGate f hin hout eP cupE chiE h₁))
    exact labOne_of_heq he.symm hμ.symm (labOne_wrapYLab T hone ρ x X _ _ _ Y h₁ hQ μ h)
  · rw [hC]
    exact hc
  · rw [hX]
    exact hx

end SymPlGH.Paper.Section14Record
