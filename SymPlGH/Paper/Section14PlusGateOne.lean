module
public import SymPlGH.Paper.Section14PlusWrapRawStages
public import SymPlGH.Paper.Section14WrapCrossBandLabels
public import SymPlGH.Paper.Section14PlusWrapCrossGateWord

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


/-- The first two layers of a wrap have only unit labels, with the reader slots unrestricted. -/
def WrapGateOne {wP wP' Lw Rd Cw up vd : List (Fin n)} {eP : Expr S wP wP'} {cupE : Expr S [] Cw}
    {IL : Expr S Lw Lw} {IR : Expr S Rd Rd} {chiE : Expr S (wP' ++ Lw) (Lw ++ up)} {ed : Expr S up vd}
    {h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw}
    (μ : Expr.Labels R.Perms readers (wrapYE eP cupE IL IR chiE ed h₁)) : Prop :=
  LabOne (Expr.tensor eP cupE) μ.2.1 ∧ LabOne (Expr.tensor chiE IR) (castSourceLabInv h₁ _ μ.2.2).2.1

theorem labOne_dropLab {G : Type} [One G] :
    ∀ (Q : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e),
      LabOne e ℓ → LabOne (dropReads Q e) (dropLab Q e ℓ)
  | _, _, _, .coupon _, _, h => h
  | _, _, _, .id _, _, h => h
  | Q, _, _, .read a, ℓ, h => by
    change LabOne (readOrId (S := S) (Q 1) a) (readOrIdLab (Q 1) a ℓ)
    generalize Q 1 = b
    cases b <;> exact h
  | _, _, _, .comp f g, _, h => ⟨h.1, labOne_dropLab _ f _ h.2.1, labOne_dropLab _ g _ h.2.2⟩
  | _, _, _, .tensor f g, _, h => ⟨h.1, labOne_dropLab _ f _ h.2.1, labOne_dropLab _ g _ h.2.2⟩

theorem labOne_idsLabCast (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) (w : List (Fin n))
    (ℓ : Expr.Labels R.Perms readers (idsE (S := S) w)) (h : LabOne _ ℓ) :
    LabOne _ (idsLabCast S' w ℓ) :=
  labOne_of_heq (mapSig_idsE f hin hout w) ((labelsMap_idsE_heq f hin hout w ℓ).trans (cast_heq _ ℓ).symm)
    (labOne_labelsMap f hin hout _ ℓ h)

theorem WrapGateOne.map {wP wP' Lw Rd Cw up vd : List (Fin n)} {eP : Expr S wP wP'}
    {eP₂ : Expr S' wP wP'} {cupE : Expr S [] Cw} {cupE₂ : Expr S' [] Cw} {IL : Expr S Lw Lw}
    {IL₂ : Expr S' Lw Lw} {IR : Expr S Rd Rd} {IR₂ : Expr S' Rd Rd} {chiE : Expr S (wP' ++ Lw) (Lw ++ up)}
    {chiE₂ : Expr S' (wP' ++ Lw) (Lw ++ up)} {ed : Expr S up vd} {ed₂ : Expr S' up vd}
    {h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw}
    (fP : Expr.Labels R.Perms readers eP → Expr.Labels R.Perms readers eP₂)
    (fC : Expr.Labels R.Perms readers cupE → Expr.Labels R.Perms readers cupE₂)
    (fX : Expr.Labels R.Perms readers chiE → Expr.Labels R.Perms readers chiE₂)
    (fR : Expr.Labels R.Perms readers IR → Expr.Labels R.Perms readers IR₂)
    (fL : Expr.Labels R.Perms readers IL → Expr.Labels R.Perms readers IL₂)
    (fD : Expr.Labels R.Perms readers ed → Expr.Labels R.Perms readers ed₂)
    {μ : Expr.Labels R.Perms readers (wrapYE eP cupE IL IR chiE ed h₁)} (h : WrapGateOne μ)
    (hP : ∀ ℓ, LabOne eP ℓ → LabOne eP₂ (fP ℓ)) (hC : ∀ ℓ, LabOne cupE ℓ → LabOne cupE₂ (fC ℓ))
    (hX : ∀ ℓ, LabOne chiE ℓ → LabOne chiE₂ (fX ℓ)) (hR : ∀ ℓ, LabOne IR ℓ → LabOne IR₂ (fR ℓ)) :
    WrapGateOne (wrapYEMap fP fC fX fR fL fD μ) := by
  constructor
  · exact ⟨h.1.1, hP _ h.1.2.1, hC _ h.1.2.2⟩
  · unfold wrapYEMap
    erw [castSourceLabInv_castSourceLab]
    exact ⟨h.2.1, hX _ h.2.2.1, hR _ h.2.2.2⟩

theorem labOne_castGateLab {P Qw Q' U w : List (Fin n)} (hQ : Qw = Q') (h : U = Qw) (G : Expr S P Qw)
    (W : Expr S U w) (μ : Expr.Labels R.Perms readers (Expr.comp G (SymPlGH.Record.Direct.castSource h W)))
    (hg : LabOne G μ.2.1) : LabOne _ (castGateLab hQ h G W μ).2.1 := by
  subst hQ
  exact hg

theorem labOne_castCompLab {u u' v w : List (Fin n)} (h : u = u') (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms readers (SymPlGH.Record.Direct.castSource h (Expr.comp f g)))
    (hf : LabOne f (castSourceLabInv h _ ℓ).2.1) : LabOne _ (castCompLab h f g ℓ).2.1 := by
  subst h
  exact hf

theorem labOne_assocGateLabels (T : LiftedLetters R n H) {act : H → R.Perms → R.Perms}
    (hone : ∀ l, act l 1 = 1) (ρ : H) {P Q Mw w : List (Fin n)} (G₁ : Expr S P Q)
    (G₂ : Expr S Q Mw) (W : Expr S Mw w) (μ : Expr.Labels R.Perms readers (Expr.comp G₁ (Expr.comp G₂ W)))
    (h₁ : LabOne G₁ μ.2.1) (h₂ : LabOne G₂ μ.2.2.2.1) :
    LabOne (Expr.comp G₁ G₂) (assocGateLabels T readers act ρ G₁ G₂ W μ) := by
  refine ⟨?_, h₁, h₂⟩
  change Expr.top G₂ μ.2.2.2.1 * act _ (Expr.top G₁ μ.2.1) = 1
  rw [h₁.top, h₂.top, hone, one_mul]

theorem labOne_wrapYLab (T : LiftedLetters R n H) {act : H → R.Perms → R.Perms}
    (hone : ∀ l, act l 1 = 1) (ρ : H) {ι : Type} {fa fb : ι → Fin n}
    {wP wP' Cw u w : List (Fin n)} (x : ι) (X : List ι) (eP : Expr S wP wP')
    (cupE : Expr S [] Cw) (chiE : Expr S (wP' ++ bandLeftW fa (x :: X)) (bandLeftW fa (x :: X) ++ u))
    (Y : Expr S u w) (h₁ : (wP' ++ bandLeftW fa (x :: X)) ++ bandRightW fb (x :: X) = wP' ++ Cw)
    (hQ : (bandLeftW fa (x :: X) ++ u) ++ bandRightW fb (x :: X) =
      [fa x] ++ ((bandLeftW fa X ++ (u ++ bandRightW fb X)) ++ [fb x]))
    (μ : Expr.Labels R.Perms readers
      (wrapYE eP cupE (idsE (bandLeftW fa (x :: X))) (idsE (bandRightW fb (x :: X))) chiE Y h₁))
    (h : WrapGateOne μ) :
    LabOne _ (wrapYLab T act ρ x X eP cupE chiE Y h₁ hQ μ).2.1 := by
  unfold wrapYLab
  apply labOne_castGateLab
  unfold assocLabels
  refine labOne_assocGateLabels T hone ρ (Expr.tensor eP cupE)
    (castSource h₁ (Expr.tensor chiE (idsE (bandRightW fb (x :: X)))))
    (castSource (List.append_assoc (bandLeftW fa (x :: X)) u (bandRightW fb (x :: X))).symm (bandIdsE fa fb (x :: X) Y))
    (μ.1, μ.2.1, castCompLab h₁ _ _ μ.2.2) h.1 ?_
  exact labOne_castCompLab h₁ _ _ μ.2.2 h.2


theorem wrapGate_untwisted (T : LiftedLetters R n H) {wP wP' Cw Lw Rd up : List (Fin n)}
    (eP : Expr S wP wP') (cupE : Expr S [] Cw) (chiE : Expr S (wP' ++ Lw) (Lw ++ up))
    (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw) (hp : Expr.Untwisted T.σ eP)
    (hc : Expr.Untwisted T.σ cupE) (hx : Expr.Untwisted T.σ chiE) :
    Expr.Untwisted T.σ (wrapYGate eP cupE (idsE Rd) chiE h₁) :=
  untwisted_wrapYGate (T := T) h₁ hp hc (untwisted_idOnly _ _ (idOnly_idsE _)) hx

theorem wrapGate_untwisted_map (T : LiftedLetters R n H)
    (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k)
    {wP wP' Cw Lw Rd up : List (Fin n)}
    (eP : Expr S wP wP') (cupE : Expr S [] Cw) (chiE : Expr S (wP' ++ Lw) (Lw ++ up))
    (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw) (hp : Expr.Untwisted T.σ eP)
    (hc : Expr.Untwisted T.σ cupE) (hx : Expr.Untwisted T.σ chiE)
    (Qp Qc Qx : ℕ → Bool) :
    Expr.Untwisted T.σ (wrapYGate (Expr.mapSig f hin hout (dropReads Qp eP))
      (Expr.mapSig f hin hout (dropReads Qc cupE)) (idsE Rd) (Expr.mapSig f hin hout (dropReads Qx chiE)) h₁) :=
  wrapGate_untwisted T _ _ _ h₁
    ((untwisted_mapSig _ _ _ _ _).mpr (untwisted_dropReads _ _ _ hp))
    ((untwisted_mapSig _ _ _ _ _).mpr (untwisted_dropReads _ _ _ hc))
    ((untwisted_mapSig _ _ _ _ _).mpr (untwisted_dropReads _ _ _ hx))

theorem wrapGate_perm (T : LiftedLetters R n H) {wP wP' Cw Lw Rd up : List (Fin n)}
    (eP : Expr S wP wP') (cupE : Expr S [] Cw) (chiE : Expr S (wP' ++ Lw) (Lw ++ up))
    (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw) (hp : Expr.Untwisted T.σ eP)
    (hc : Expr.Untwisted T.σ cupE) (hx : Expr.Untwisted T.σ chiE) :
    wordPerm T.σ (wP ++ []) = wordPerm T.σ ((Lw ++ up) ++ Rd) :=
  wordPerm_eq_of_untwisted _ (wrapGate_untwisted T eP cupE chiE h₁ hp hc hx)

end SymPlGH.Paper.Section14Record
