module

public import SymPlGH.Paper.Section14PlusWrapRawFill
public import SymPlGH.Paper.Section14PlusWrapLetterRaw
public import SymPlGH.Paper.Section14PlusDiscWrapIdentityBand

/-!
# The labels of the gates of the letters of a band have all lists `1` (Lemma 14.51, proof of Lemma 14.36)

When the labels of the cups beside the empty identity and of the identities of a band have all lists `1`
(`BandStageOne`), so do those of the rest of the band (`bandStageOne_next`), and the labels of the gate of every letter
have all lists `1` (`bandStageData_labOne`), when the twists fix the unit. Such labels of a gate are determined by the
values at its readers (`labOne_eq_of_readSlots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section14Record (LabOne LabOne.top)

section Stages

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}

theorem labOne_tensorLab (hone : ∀ l, act l 1 = 1) (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v)
    (g : Expr S u' v') {ℓf : Expr.Labels R.Perms readers f} {ℓg : Expr.Labels R.Perms readers g}
    (hf : LabOne f ℓf) (hg : LabOne g ℓg) : LabOne (Expr.tensor f g) (tensorLab T act ρ f g ℓf ℓg) := by
  refine ⟨?_, hf, hg⟩
  change Expr.top f ℓf * act _ (Expr.top g ℓg) = 1
  rw [hf.top, hg.top, hone, one_mul]

theorem labOne_compLab (hone : ∀ l, act l 1 = 1) (ρ : H) {u v w : List (Fin n)} (f : Expr S u v)
    (g : Expr S v w) {ℓf : Expr.Labels R.Perms readers f} {ℓg : Expr.Labels R.Perms readers g}
    (hf : LabOne f ℓf) (hg : LabOne g ℓg) : LabOne (Expr.comp f g) (compLab T act ρ f g ℓf ℓg) := by
  refine ⟨?_, hf, hg⟩
  change Expr.top g ℓg * act _ (Expr.top f ℓf) = 1
  rw [hf.top, hg.top, hone, one_mul]

theorem labOne_onesL : ∀ {u v : List (Fin n)} (e : Expr S u v) (h : SymPlGH.Record.Direct.ForcedBy (fun _ => True) e),
    LabOne e (onesL (G := R.Perms) readers e h)
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read _, h => absurd h id
  | _, _, .comp f g, h => ⟨rfl, labOne_onesL f h.1, labOne_onesL g h.2⟩
  | _, _, .tensor f g, h => ⟨rfl, labOne_onesL f h.1, labOne_onesL g h.2⟩

variable {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S [] [fa x, fb x])

/-- **The labels of the cups beside the empty identity and of the identities `Bin` of a band have all lists `1`.** -/
def BandStageOne (Xs : List ι) {w : List (Fin n)} (Y : Expr S [] w)
    (μ : Expr.Labels R.Perms readers (bandX rc Xs Y)) : Prop :=
  LabOne _ μ.2.1 ∧ LabOne _ (castSourceLabInv (bandW_eq fa fb Xs) _ μ.2.2).2.1

variable (T act) in
/-- **The rest of a band keeps the lists `1`** of the cups and the identities. -/
theorem bandStageOne_next (hone : ∀ l, act l 1 = 1) (ρ : H) (x x' : ι) (X : List ι) {w : List (Fin n)}
    (Y : Expr S [] w) (μ : Expr.Labels R.Perms readers (bandX rc (x :: x' :: X) Y))
    (h : BandStageOne rc (x :: x' :: X) Y μ) :
    BandStageOne rc (x' :: X) Y (bandNext (laws := laws) (mat := mat) (A := A) T act rc ρ x x' X Y μ) := by
  have hc : LabOne (bandCupE rc (x' :: X)) μ.2.1.2.2.2.2.2.2.2.1 := h.1.2.2.2.2.2.2.2.1
  refine ⟨labOne_tensorLab hone _ _ _ rfl hc, ?_⟩
  unfold bandNext bandFull bandFLab
  erw [castSourceLabInv_castSourceLab]
  exact labOne_onesL _ (SymPlGH.Paper.StepsDiscs.forcedTrue_of _ (natOne_tensor (laws := laws) (T := T) (mat := mat) (A := A) (natOne_idsE _) (natOne_idsE _)).1)

variable (T act) in
/-- **The labels of the gates of the letters of a band have all lists `1`**, when those of its cups and identities do
and the twists fix the unit. -/
theorem bandStageData_labOne (hone : ∀ l, act l 1 = 1) {w : List (Fin n)} (Y : Expr S [] w) :
    ∀ (Xs : List ι) (ρ : H) (tRr : TSel readers) (μ : Expr.Labels R.Perms readers (bandX rc Xs Y)),
      BandStageOne rc Xs Y μ →
      ∀ p ∈ bandStageData (laws := laws) (mat := mat) (A := A) T act readers rc Y Xs ρ tRr μ, LabOne _ p.2.1
  | [], _, _, _, _, p, hp => by simp [bandStageData] at hp
  | [x], ρ, [], μ, _, p, hp => by simp [bandStageData] at hp
  | [x], ρ, _ :: _, μ, h, p, hp => by
      simp only [bandStageData, List.mem_singleton] at hp
      subst hp
      exact labOne_compLab hone ρ _ _ h.1 h.2
  | _ :: _ :: _, ρ, [], μ, _, p, hp => by simp [bandStageData] at hp
  | x :: x' :: X, ρ, t :: tRr, μ, h, p, hp => by
      simp only [bandStageData, List.mem_cons] at hp
      rcases hp with hp | hp
      · subst hp
        exact labOne_compLab hone ρ _ _ (labOne_tensorLab hone ρ _ _ rfl h.1.2.2.2.1)
          (labOne_tensorLab hone ρ _ _ rfl rfl)
      · exact bandStageData_labOne hone Y (x' :: X) _ tRr _ (bandStageOne_next T act rc hone ρ x x' X Y μ h) p hp

end Stages

/-! ## Transport of the lists `1` -/

section Transport

variable {n : ℕ} {S S' : CouponSignature n} {G : Type} [One G] {readers : Fin n → ℕ}

theorem labOne_cast {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : Expr S' a b)
    (ℓ : Expr.Labels G readers e) (h : LabOne e ℓ) :
    LabOne (hb ▸ ha ▸ e : Expr S' u v) (cast (Expr.labels_cast G readers ha hb e).symm ℓ) := by
  subst ha hb
  exact h

theorem labOne_labelsMap (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e),
      LabOne e ℓ → LabOne (Expr.mapSig f hin hout e) (Expr.labelsMap G readers f hin hout e ℓ)
  | _, _, .coupon k, g, h => labOne_cast (hin k) (hout k) (Expr.coupon (f k)) g h
  | _, _, .id _, _, h => h
  | _, _, .read _, _, h => h
  | _, _, .comp f' g', _, h => ⟨h.1, labOne_labelsMap f hin hout f' _ h.2.1, labOne_labelsMap f hin hout g' _ h.2.2⟩
  | _, _, .tensor f' g', _, h => ⟨h.1, labOne_labelsMap f hin hout f' _ h.2.1, labOne_labelsMap f hin hout g' _ h.2.2⟩

theorem labOne_of_heq {u v : List (Fin n)} {e e' : Expr S u v} (he : e = e') {ℓ : Expr.Labels G readers e}
    {ℓ' : Expr.Labels G readers e'} (hl : HEq ℓ ℓ') (h : LabOne e ℓ) : LabOne e' ℓ' := by
  subst he
  cases hl
  exact h

theorem labEq_comp_fst_heq {L' : ExactFieldPresentation} {R' : RecordDatum L'} {readers' : Fin n → ℕ}
    {u v v' w : List (Fin n)} {f : Expr S u v} {g : Expr S v w} {f' : Expr S u v'} {g' : Expr S v' w}
    (h : Expr.comp f g = Expr.comp f' g') (ℓ : Expr.Labels R'.Perms readers' (Expr.comp f g)) :
    HEq (labEq h ℓ).2.1 ℓ.2.1 := by
  cases h
  rfl

theorem labEq_comp_snd_heq {L' : ExactFieldPresentation} {R' : RecordDatum L'} {readers' : Fin n → ℕ}
    {u v v' w : List (Fin n)} {f : Expr S u v} {g : Expr S v w} {f' : Expr S u v'} {g' : Expr S v' w}
    (h : Expr.comp f g = Expr.comp f' g') (ℓ : Expr.Labels R'.Perms readers' (Expr.comp f g)) :
    HEq (labEq h ℓ).2.2 ℓ.2.2 := by
  cases h
  rfl

omit [One G] in
theorem heq_comp_fst {u v v' w : List (Fin n)} {f : Expr S u v} {g : Expr S v w} {f' : Expr S u v'}
    {g' : Expr S v' w} (h : Expr.comp f g = Expr.comp f' g') {x : Expr.Labels G readers (Expr.comp f g)}
    {y : Expr.Labels G readers (Expr.comp f' g')} (hxy : HEq x y) : HEq x.2.1 y.2.1 := by
  cases h
  cases hxy
  rfl

theorem labelsMap_castSource_heq (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) {L' : ExactFieldPresentation} {R' : RecordDatum L'}
    {readers' : Fin n → ℕ} {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R'.Perms readers' (SymPlGH.Record.Direct.castSource h e)) :
    HEq (Expr.labelsMap R'.Perms readers' f hin hout _ ℓ)
      (Expr.labelsMap R'.Perms readers' f hin hout e (castSourceLabInv h e ℓ)) := by
  subst h
  rfl

theorem castSourceLabInv_heq {L' : ExactFieldPresentation} {R' : RecordDatum L'} {readers' : Fin n → ℕ}
    {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R'.Perms readers' (SymPlGH.Record.Direct.castSource h e)) :
    HEq (castSourceLabInv h e ℓ) ℓ := by
  subst h
  rfl

variable {L' : ExactFieldPresentation} {R' : RecordDatum L'} {readers' : Fin n → ℕ} {ι : Type} {fa fb : ι → Fin n}

/-- **The lists `1` of the cups and the identities of a band are kept by a map of coupon types.** -/
theorem bandStageOne_labelsMap (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) (rc : ∀ x, Expr S [] [fa x, fb x]) (Xs : List ι)
    {w : List (Fin n)} (Y : Expr S [] w) (ν : Expr.Labels R'.Perms readers' (bandX rc Xs Y))
    (h : BandStageOne rc Xs Y ν) :
    BandStageOne (fun x => Expr.mapSig f hin hout (rc x)) Xs (Expr.mapSig f hin hout Y)
      (labEq (mapSig_bandX f hin hout rc Xs Y) (Expr.labelsMap R'.Perms readers' f hin hout (bandX rc Xs Y) ν)) := by
  refine ⟨?_, ?_⟩
  · refine labOne_of_heq ?_ (labEq_comp_fst_heq (mapSig_bandX f hin hout rc Xs Y) _).symm
      (labOne_labelsMap f hin hout _ _ h.1)
    show Expr.tensor (Expr.id []) (Expr.mapSig f hin hout (bandCupE rc Xs)) = _
    rw [mapSig_bandCupE]
  · have h2 := labEq_comp_snd_heq (mapSig_bandX f hin hout rc Xs Y)
      (Expr.labelsMap R'.Perms readers' f hin hout (bandX rc Xs Y) ν)
    have h3 := (castSourceLabInv_heq (bandW_eq fa fb Xs) _ _).trans (h2.trans
      (labelsMap_castSource_heq f hin hout (bandW_eq fa fb Xs) _ ν.2.2))
    have heq : Expr.comp (Expr.tensor (idsE (S := S') (bandLeftW fa Xs)) (idsE (bandRightW fb Xs)))
        (Expr.tensor (idsE (bandLeftW fa Xs)) (Expr.tensor (Expr.mapSig f hin hout Y) (idsE (bandRightW fb Xs))
          : Expr S' ([] ++ bandRightW fb Xs) (w ++ bandRightW fb Xs))) =
        Expr.mapSig f hin hout (Expr.comp (Expr.tensor (idsE (bandLeftW fa Xs)) (idsE (bandRightW fb Xs)))
          (Expr.tensor (idsE (bandLeftW fa Xs)) (Expr.tensor Y (idsE (bandRightW fb Xs))
            : Expr S ([] ++ bandRightW fb Xs) (w ++ bandRightW fb Xs)))) := by
      simp only [Expr.mapSig, mapSig_idsE]
    refine labOne_of_heq ?_ (heq_comp_fst heq h3).symm (labOne_labelsMap f hin hout _ _ h.2)
    simp only [Expr.mapSig, mapSig_idsE]

end Transport

end SymPlGH.Paper.StepsDiscs
