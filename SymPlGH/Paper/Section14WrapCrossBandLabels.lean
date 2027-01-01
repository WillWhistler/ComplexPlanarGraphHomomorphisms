module

public import SymPlGH.Paper.Section14WrapCrossBandRegroup
public import SymPlGH.Paper.Section14PlusWrapBandDrop
public import SymPlGH.Paper.Section14PlusWrapKeyVal
public import SymPlGH.Paper.Section14PlusColourRule3
public import SymPlGH.Paper.Section14PlusDiscBandExpand

/-!
# The labels of the wrapped disc of a crossing wrap by a string (Lemma 14.51)

The wrapped disc stands in the expansion `wrapYE` of a crossing wrap by a string at the position `wrapSteps`, with the
labels `wrapYInner` read off those of the expansion (`wrapYInnerAt`); these are the labels that (14.wrap) along the
string reads at the wrapped disc (`wrapYLab_inner`). With the identities of the string and its dual as the identities
of the expansion, the readers of the expansion replaced at some coordinates (`dropReads_wrapYE`) and the expansion read
along a map of coupon types (`mapSig_wrapYE`) are the expansion of the parts so changed; their labels are the labels
mapped part by part (`wrapYEMap`, `dropLab_wrapYE_heq_of`, `labelsMap_wrapYE_heq_of`), and the labels of the wrapped
disc are those mapped at the wrapped disc (`wrapYInner_wrapYEMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)

section Labels

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ}

/-- **The labels of the wrapped disc** read off the labels of the expansion of a crossing wrap by a string. -/
def wrapYInner {wP wP' Lw Rd Cw up vd : List (Fin n)} {eP : Expr S wP wP'} {cupE : Expr S [] Cw}
    {IL : Expr S Lw Lw} {IR : Expr S Rd Rd} {chiE : Expr S (wP' ++ Lw) (Lw ++ up)} {ed : Expr S up vd}
    {h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw} (μ : Expr.Labels R.Perms readers (wrapYE eP cupE IL IR chiE ed h₁)) :
    Expr.Labels R.Perms readers ed :=
  (castSourceLabInv (List.append_assoc Lw up Rd).symm _ (castSourceLabInv h₁ _ μ.2.2).2.2).2.2.2.1

/-- The labels of a cast composite read with the cast on the first arm, at the second arm. -/
theorem castCompLab_snd {u u' v w : List (Fin n)} (h : u = u') (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms readers (SymPlGH.Record.Direct.castSource h (Expr.comp f g))) :
    (castCompLab h f g ℓ).2.2 = (castSourceLabInv h (Expr.comp f g) ℓ).2.2 := by
  subst h
  rfl

/-- The labels of a gate followed by a map read along an equality of the middle words, at the map. -/
theorem castGateLab_inv {P Qw Q' U w : List (Fin n)} (hQ : Qw = Q') (h : U = Qw) (G : Expr S P Qw)
    (W : Expr S U w) (μ : Expr.Labels R.Perms readers (Expr.comp G (SymPlGH.Record.Direct.castSource h W))) :
    castSourceLabInv (h.trans hQ) W (castGateLab hQ h G W μ).2.2 = castSourceLabInv h W μ.2.2 := by
  subst hQ
  rfl

/-- **The labels of the expansion of a crossing wrap by a string, mapped part by part**: the labels of the identity of
the port, of the cups, of the crossings, of the identities of the dual string (both copies), of the identities of the
string and of the wrapped disc mapped by `fP`, `fC`, `fX`, `fR`, `fL`, `fD`, the others kept. -/
def wrapYEMap {S₂ : CouponSignature n} {wP wP' Lw Rd Cw up vd : List (Fin n)} {eP : Expr S wP wP'}
    {eP₂ : Expr S₂ wP wP'} {cupE : Expr S [] Cw} {cupE₂ : Expr S₂ [] Cw} {IL : Expr S Lw Lw} {IL₂ : Expr S₂ Lw Lw}
    {IR : Expr S Rd Rd} {IR₂ : Expr S₂ Rd Rd} {chiE : Expr S (wP' ++ Lw) (Lw ++ up)}
    {chiE₂ : Expr S₂ (wP' ++ Lw) (Lw ++ up)} {ed : Expr S up vd} {ed₂ : Expr S₂ up vd}
    {h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw}
    (fP : Expr.Labels R.Perms readers eP → Expr.Labels R.Perms readers eP₂)
    (fC : Expr.Labels R.Perms readers cupE → Expr.Labels R.Perms readers cupE₂)
    (fX : Expr.Labels R.Perms readers chiE → Expr.Labels R.Perms readers chiE₂)
    (fR : Expr.Labels R.Perms readers IR → Expr.Labels R.Perms readers IR₂)
    (fL : Expr.Labels R.Perms readers IL → Expr.Labels R.Perms readers IL₂)
    (fD : Expr.Labels R.Perms readers ed → Expr.Labels R.Perms readers ed₂)
    (μ : Expr.Labels R.Perms readers (wrapYE eP cupE IL IR chiE ed h₁)) :
    Expr.Labels R.Perms readers (wrapYE eP₂ cupE₂ IL₂ IR₂ chiE₂ ed₂ h₁) :=
  (μ.1, (μ.2.1.1, fP μ.2.1.2.1, fC μ.2.1.2.2), castSourceLab h₁ _
    ((castSourceLabInv h₁ _ μ.2.2).1,
      ((castSourceLabInv h₁ _ μ.2.2).2.1.1, fX (castSourceLabInv h₁ _ μ.2.2).2.1.2.1,
        fR (castSourceLabInv h₁ _ μ.2.2).2.1.2.2),
      castSourceLab (List.append_assoc Lw up Rd).symm _
        ((castSourceLabInv (List.append_assoc Lw up Rd).symm _ (castSourceLabInv h₁ _ μ.2.2).2.2).1,
          fL (castSourceLabInv (List.append_assoc Lw up Rd).symm _ (castSourceLabInv h₁ _ μ.2.2).2.2).2.1,
          ((castSourceLabInv (List.append_assoc Lw up Rd).symm _ (castSourceLabInv h₁ _ μ.2.2).2.2).2.2.1,
            fD (castSourceLabInv (List.append_assoc Lw up Rd).symm _ (castSourceLabInv h₁ _ μ.2.2).2.2).2.2.2.1,
            fR (castSourceLabInv (List.append_assoc Lw up Rd).symm _ (castSourceLabInv h₁ _ μ.2.2).2.2).2.2.2.2))))

/-- **The labels of the wrapped disc after the labels are mapped part by part** are those mapped at the wrapped
disc. -/
theorem wrapYInner_wrapYEMap {S₂ : CouponSignature n} {wP wP' Lw Rd Cw up vd : List (Fin n)}
    {eP : Expr S wP wP'} {eP₂ : Expr S₂ wP wP'} {cupE : Expr S [] Cw} {cupE₂ : Expr S₂ [] Cw} {IL : Expr S Lw Lw}
    {IL₂ : Expr S₂ Lw Lw} {IR : Expr S Rd Rd} {IR₂ : Expr S₂ Rd Rd} {chiE : Expr S (wP' ++ Lw) (Lw ++ up)}
    {chiE₂ : Expr S₂ (wP' ++ Lw) (Lw ++ up)} {ed : Expr S up vd} {ed₂ : Expr S₂ up vd}
    {h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw}
    (fP : Expr.Labels R.Perms readers eP → Expr.Labels R.Perms readers eP₂)
    (fC : Expr.Labels R.Perms readers cupE → Expr.Labels R.Perms readers cupE₂)
    (fX : Expr.Labels R.Perms readers chiE → Expr.Labels R.Perms readers chiE₂)
    (fR : Expr.Labels R.Perms readers IR → Expr.Labels R.Perms readers IR₂)
    (fL : Expr.Labels R.Perms readers IL → Expr.Labels R.Perms readers IL₂)
    (fD : Expr.Labels R.Perms readers ed → Expr.Labels R.Perms readers ed₂)
    (μ : Expr.Labels R.Perms readers (wrapYE eP cupE IL IR chiE ed h₁)) :
    wrapYInner (wrapYEMap fP fC fX fR fL fD μ) = fD (wrapYInner μ) := by
  unfold wrapYInner wrapYEMap
  simp only [castSourceLabInv_castSourceLab]

variable {S' : CouponSignature n}

/-- **The readers of the expansion of a crossing wrap by a string replaced at `Q`**, the identities of the string and
its dual being plain identities: the readers of each part replaced at the coordinates shifted by the offset of the
part. -/
theorem dropReads_wrapYE (Q : ℕ → Bool) {wP wP' Lw Rd Cw up vd : List (Fin n)} (eP : Expr S wP wP')
    (cupE : Expr S [] Cw) (chiE : Expr S (wP' ++ Lw) (Lw ++ up)) (ed : Expr S up vd)
    (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw) :
    dropReads Q (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁) =
      wrapYE (dropReads (fun i => Q (i + 2)) eP) (dropReads (fun i => Q (i + (2 + Expr.arity eP))) cupE)
        (idsE Lw) (idsE Rd) (dropReads (fun i => Q (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE)
        (dropReads (fun i => Q (i + (6 + Expr.arity eP + Expr.arity cupE + Expr.arity chiE +
          Expr.arity (idsE (S := S) Rd) + Expr.arity (idsE (S := S) Lw)))) ed) h₁ := by
  have hB : ∀ (P : ℕ → Bool) (v : List (Fin n)), dropReads P (idsE (S := S) v) = idsE v := fun P v =>
    dropReads_eq_self_of_readSlots _ _ (by rw [readSlots_idsE]; intro p hp; cases hp)
  unfold wrapYE
  rw [dropReads_comp, dropReads_tensor, dropReads_castSource, dropReads_comp, dropReads_tensor, dropReads_castSource,
    dropReads_tensor, dropReads_tensor, hB, hB, hB]
  simp only [Expr.arity]
  congr 3 <;> (try congr 1) <;> (try congr 1) <;> (try congr 1) <;>
    first
    | (funext i; congr 1; omega)
    | (congr 1; funext i; congr 1; omega)

set_option maxHeartbeats 4000000 in
/-- **The labels of the expansion of a crossing wrap by a string read down at `Q`, part by part**: `wrapYEMap` of the
labels of the parts read down at the coordinates shifted by their offsets, whenever the maps of the parts are these;
the labels of the identities are kept. -/
theorem dropLab_wrapYE_heq_of (Q : ℕ → Bool) {wP wP' Lw Rd Cw up vd : List (Fin n)} (eP : Expr S wP wP')
    (cupE : Expr S [] Cw) (chiE : Expr S (wP' ++ Lw) (Lw ++ up)) (ed : Expr S up vd)
    (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw) {eP₂ : Expr S wP wP'} {cupE₂ : Expr S [] Cw}
    {chiE₂ : Expr S (wP' ++ Lw) (Lw ++ up)} {ed₂ : Expr S up vd}
    (fP : Expr.Labels R.Perms readers eP → Expr.Labels R.Perms readers eP₂)
    (fC : Expr.Labels R.Perms readers cupE → Expr.Labels R.Perms readers cupE₂)
    (fX : Expr.Labels R.Perms readers chiE → Expr.Labels R.Perms readers chiE₂)
    (fD : Expr.Labels R.Perms readers ed → Expr.Labels R.Perms readers ed₂)
    (hP : ∀ ℓ, HEq (dropLab (fun i => Q (i + 2)) eP ℓ) (fP ℓ))
    (hC : ∀ ℓ, HEq (dropLab (fun i => Q (i + (2 + Expr.arity eP))) cupE ℓ) (fC ℓ))
    (hX : ∀ ℓ, HEq (dropLab (fun i => Q (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE ℓ) (fX ℓ))
    (hD : ∀ ℓ, HEq (dropLab (fun i => Q (i + (6 + Expr.arity eP + Expr.arity cupE + Expr.arity chiE +
      Expr.arity (idsE (S := S) Rd) + Expr.arity (idsE (S := S) Lw)))) ed ℓ) (fD ℓ))
    (μ : Expr.Labels R.Perms readers (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)) :
    HEq (dropLab Q (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁) μ)
      (wrapYEMap (IL₂ := idsE Lw) (IR₂ := idsE Rd) fP fC fX id id fD μ) := by
  have hf : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) {Q₁ Q₂ : ℕ → Bool}
      {β : Type} {f : Expr.Labels R.Perms readers e → β},
      (∀ ℓ, HEq (dropLab Q₂ e ℓ) (f ℓ)) → (∀ i, Q₁ i = Q₂ i) → HEq (dropLab Q₁ e ℓ) (f ℓ) :=
    by intro u v e ℓ Q₁ Q₂ β f hfe hQ; exact (heq_dropLab_fun e ℓ (funext hQ)).trans (hfe ℓ)
  have hI : ∀ (P : ℕ → Bool) (v : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (idsE (S := S) v)),
      HEq (dropLab P (idsE (S := S) v) ℓ) (id ℓ) := fun P v ℓ =>
    dropLab_heq_of_readSlots_false _ _ ℓ (by rw [readSlots_idsE]; intro p hp; cases hp)
  refine heq_triple_mk μ.1 (heq_triple_mk μ.2.1.1 (hf _ _ hP ?_) (hf _ _ hC ?_)) ?_
  rotate_left 2
  · refine (dropLab_castSource_heq _ _ _ μ.2.2).trans (HEq.trans ?_ (castSourceLab_heq _ _ _).symm)
    refine heq_triple_mk _ (heq_triple_mk _ (hf _ _ hX ?_) (hI _ _ _)) ?_
    · intro i
      simp only [Expr.arity]
      congr 1
      omega
    refine (dropLab_castSource_heq _ _ _ _).trans (HEq.trans ?_ (castSourceLab_heq _ _ _).symm)
    refine heq_triple_mk _ (hI _ _ _) (heq_triple_mk _ (hf _ _ hD ?_) (hI _ _ _))
    intro i
    simp only [Expr.arity]
    congr 1
    omega
  · intro i
    rfl
  · intro i
    show Q _ = Q _
    congr 1
    omega

variable (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k)

/-- **The expansion of a crossing wrap by a string read along a map of coupon types**, the identities of the string
and its dual being plain identities: the expansion of the parts read along the map. -/
theorem mapSig_wrapYE {wP wP' Lw Rd Cw up vd : List (Fin n)} (eP : Expr S wP wP') (cupE : Expr S [] Cw)
    (chiE : Expr S (wP' ++ Lw) (Lw ++ up)) (ed : Expr S up vd) (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw) :
    Expr.mapSig f hin hout (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁) =
      wrapYE (Expr.mapSig f hin hout eP) (Expr.mapSig f hin hout cupE) (idsE Lw) (idsE Rd)
        (Expr.mapSig f hin hout chiE) (Expr.mapSig f hin hout ed) h₁ := by
  unfold wrapYE
  simp only [Expr.mapSig, mapSig_castSource', mapSig_idsE]

/-- The labels of an expression with its source cast, read along a map of coupon types, are those of the
expression read along the map. -/
theorem wrapY_labelsMap_castSource_heq {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers (SymPlGH.Record.Direct.castSource h e)) :
    HEq (Expr.labelsMap R.Perms readers f hin hout _ ℓ)
      (Expr.labelsMap R.Perms readers f hin hout e (castSourceLabInv h e ℓ)) := by
  subst h
  rfl

/-- The labels of the identities of a word read along a map of coupon types are the labels. -/
theorem labelsMap_idsE_heq : ∀ (w : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (idsE (S := S) w)),
    HEq (Expr.labelsMap R.Perms readers f hin hout _ ℓ) (id ℓ)
  | [], _ => HEq.rfl
  | [_], _ => HEq.rfl
  | _ :: a' :: w, ℓ => heq_triple_mk ℓ.1 HEq.rfl (labelsMap_idsE_heq (a' :: w) ℓ.2.2)

/-- The labels of the identities of a word do not depend on the coupon types. -/
theorem labels_idsE_eq : ∀ w : List (Fin n),
    Expr.Labels R.Perms readers (idsE (S := S) w) = Expr.Labels R.Perms readers (idsE (S := S') w)
  | [] => rfl
  | [_] => rfl
  | a :: a' :: w => by
      show (R.Perms × Expr.Labels R.Perms readers (Expr.id (S := S) [a]) ×
          Expr.Labels R.Perms readers (idsE (S := S) (a' :: w))) =
        (R.Perms × Expr.Labels R.Perms readers (Expr.id (S := S') [a]) ×
          Expr.Labels R.Perms readers (idsE (S := S') (a' :: w)))
      rw [labels_idsE_eq (a' :: w)]

variable (S') in
/-- The labels of the identities of a word read for other coupon types. -/
def idsLabCast (w : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (idsE (S := S) w)) :
    Expr.Labels R.Perms readers (idsE (S := S') w) :=
  cast (labels_idsE_eq w) ℓ

set_option maxHeartbeats 4000000 in
/-- **The labels of the expansion of a crossing wrap by a string read along a map of coupon types, part by part**:
`wrapYEMap` of the labels of the parts read along the map; the labels of the identities are kept. -/
theorem labelsMap_wrapYE_heq {wP wP' Lw Rd Cw up vd : List (Fin n)} (eP : Expr S wP wP') (cupE : Expr S [] Cw)
    (chiE : Expr S (wP' ++ Lw) (Lw ++ up)) (ed : Expr S up vd) (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw)
    (μ : Expr.Labels R.Perms readers (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)) :
    HEq (Expr.labelsMap R.Perms readers f hin hout _ μ)
      (wrapYEMap (IL₂ := idsE Lw) (IR₂ := idsE Rd) (Expr.labelsMap R.Perms readers f hin hout eP)
        (Expr.labelsMap R.Perms readers f hin hout cupE) (Expr.labelsMap R.Perms readers f hin hout chiE)
        (idsLabCast S' Rd) (idsLabCast S' Lw) (Expr.labelsMap R.Perms readers f hin hout ed) μ) := by
  have hI : ∀ (w : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (idsE (S := S) w)),
      HEq (Expr.labelsMap R.Perms readers f hin hout _ ℓ) (idsLabCast S' w ℓ) := fun w ℓ =>
    (labelsMap_idsE_heq f hin hout w ℓ).trans (cast_heq _ ℓ).symm
  refine heq_triple_mk μ.1 HEq.rfl ?_
  refine (wrapY_labelsMap_castSource_heq f hin hout _ _ μ.2.2).trans (HEq.trans ?_ (castSourceLab_heq _ _ _).symm)
  refine heq_triple_mk _ (heq_triple_mk _ HEq.rfl (hI _ _)) ?_
  refine (wrapY_labelsMap_castSource_heq f hin hout _ _ _).trans (HEq.trans ?_ (castSourceLab_heq _ _ _).symm)
  exact heq_triple_mk _ (hI _ _) (heq_triple_mk _ HEq.rfl (hI _ _))

/-- **A disc inside an expression with its source cast** stands in the expression at the labels read back. -/
theorem discAt_castSrc {H : Type} [Group H] {σ : Fin n → H} {Z : Type} {u' v' : List (Fin n)}
    {e' : Expr S u' v'} {lab' : Z → Expr.Labels R.Perms readers e'} {r r' : H} {u u₁ v : List (Fin n)}
    (h : u = u₁) (e : Expr S u v) (lab : Z → Expr.Labels R.Perms readers (SymPlGH.Record.Direct.castSource h e))
    {p : List Step} {W : List (Fin n)} {o : ℕ}
    (hd : DiscAt σ e' lab' r e (fun z => castSourceLabInv h e (lab z)) p W o r') :
    DiscAt σ e' lab' r (SymPlGH.Record.Direct.castSource h e) lab p W o r' := by
  subst h
  exact hd

/-- **The wrapped disc of a crossing wrap by a string** stands in its expansion at the position `wrapSteps`, past the
dual string, at the coordinate past the gate and the identities of the string, with the labels `wrapYInner`. -/
theorem wrapYInnerAt {H : Type} [Group H] (σ : Fin n → H) {Z : Type} {wP wP' Lw Rd Cw up vd : List (Fin n)}
    (eP : Expr S wP wP') (cupE : Expr S [] Cw) (IL : Expr S Lw Lw) (IR : Expr S Rd Rd)
    (chiE : Expr S (wP' ++ Lw) (Lw ++ up)) (ed : Expr S up vd) (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw)
    (lab : Z → Expr.Labels R.Perms readers (wrapYE eP cupE IL IR chiE ed h₁)) (ρ : H) :
    DiscAt σ ed (fun z => wrapYInner (lab z)) ρ (wrapYE eP cupE IL IR chiE ed h₁) lab wrapSteps ([] ++ Rd)
      (0 + 1 + (1 + Expr.arity IL) + (1 + Expr.arity (Expr.tensor chiE IR)) + (1 + Expr.arity (Expr.tensor eP cupE)))
      (leftLift σ Rd ρ) :=
  DiscAt.compR (discAt_castSrc _ _ _ (DiscAt.compR (discAt_castSrc _ _ _
    (DiscAt.tensR (DiscAt.tensL (DiscAt.here _))))))

end Labels

section Regrouped

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {ι : Type} {fa fb : ι → Fin n}

/-- **The labels of the wrapped disc read by (14.wrap) along the string are those read off the expansion.** -/
theorem wrapYLab_inner (ρ : H) {wP wP' Cw u w : List (Fin n)} (x : ι) (X : List ι) (eP : Expr S wP wP')
    (cupE : Expr S [] Cw) (chiE : Expr S (wP' ++ bandLeftW fa (x :: X)) (bandLeftW fa (x :: X) ++ u))
    (Y : Expr S u w) (h₁ : (wP' ++ bandLeftW fa (x :: X)) ++ bandRightW fb (x :: X) = wP' ++ Cw)
    (hQ : (bandLeftW fa (x :: X) ++ u) ++ bandRightW fb (x :: X) =
      [fa x] ++ ((bandLeftW fa X ++ (u ++ bandRightW fb X)) ++ [fb x]))
    (μ : Expr.Labels R.Perms readers
      (wrapYE eP cupE (idsE (bandLeftW fa (x :: X))) (idsE (bandRightW fb (x :: X))) chiE Y h₁)) :
    (castSourceLabInv ((List.append_assoc (bandLeftW fa (x :: X)) u (bandRightW fb (x :: X))).symm.trans hQ)
        (bandIdsE fa fb (x :: X) Y)
        (wrapYLab T act ρ x X eP cupE chiE Y h₁ hQ μ).2.2).2.2.2.1 =
      wrapYInner μ := by
  unfold wrapYLab
  rw [castGateLab_inv]
  show (castSourceLabInv _ _ (castCompLab h₁ _ _ μ.2.2).2.2).2.2.2.1 = _
  rw [castCompLab_snd]
  rfl

end Regrouped

section RuleAtPositions

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {ι : Type} {fa fb : ι → Fin n}

variable (T act laws mat A readers hreaders) in
/-- **The gate of the expansion of a crossing wrap by a string covers the rows it must** (the premise of (14.wrap)
along the string, Lemma 14.51): at the right lift `ρ` and the numbers `i`, `j` of the two ends of the outer letter, the
summed readers of the selected words reading the outer letter at its number moved back by the list of the wrapped disc,
a selected word satisfying `Q`, and the dual letter at its number, factor through the value of the gate at the
regrouped labels. -/
def WrapYGateRange (ρ : H) {wP wP' Cw u w : List (Fin n)} (x : ι) (X : List ι) (eP : Expr S wP wP')
    (cupE : Expr S [] Cw) (chiE : Expr S (wP' ++ bandLeftW fa (x :: X)) (bandLeftW fa (x :: X) ++ u))
    (Y : Expr S u w) (h₁ : (wP' ++ bandLeftW fa (x :: X)) ++ bandRightW fb (x :: X) = wP' ++ Cw)
    (hQ : (bandLeftW fa (x :: X) ++ u) ++ bandRightW fb (x :: X) =
      [fa x] ++ ((bandLeftW fa X ++ (u ++ bandRightW fb X)) ++ [fb x]))
    (μ : Expr.Labels R.Perms readers
      (wrapYE eP cupE (idsE (bandLeftW fa (x :: X))) (idsE (bandRightW fb (x :: X))) chiE Y h₁))
    (i : Fin (readers (fa x))) (j : Fin (readers (fb x))) (Q : SelWord R → Prop) : Prop :=
  ∃ Z, R.selOn laws _ (WrapSelQ T readers hreaders ρ (bandLeftW fa X ++ (u ++ bandRightW fb X))
        (bandLeftW fa X ++ (w ++ bandRightW fb X)) (fa x) (fb x) i j (Expr.top Y (wrapYInner μ)) Q) *
      (T.typedVal laws mat A readers hreaders (leftLift T.σ (wP ++ []) ρ * 1) ρ
        (bandCastOut hQ (wrapYGate eP cupE (idsE (bandRightW fb (x :: X))) chiE h₁))
        (wrapYLab T act ρ x X eP cupE chiE Y h₁ hQ μ).2.1 1 1 * Z) =
    R.selOn laws _ (WrapSelQ T readers hreaders ρ (bandLeftW fa X ++ (u ++ bandRightW fb X))
        (bandLeftW fa X ++ (w ++ bandRightW fb X)) (fa x) (fb x) i j (Expr.top Y (wrapYInner μ)) Q)

set_option maxHeartbeats 3200000 in
/-- **(14.wrap) at the expansion of a crossing wrap by a string, at given positions of the inner letters** (Lemma
14.51): the form of `stationRow_wrapYE_ne_zero_iff` with the labels of the wrapped disc read off the expansion
(`wrapYInner`) and the restriction `Q` of the gate given by the numbers of the inner letters (`CrossMidQ`): when the
optional positions `oL` of the inner left letters give, where given, their numbers moved back by the list of the
wrapped disc and `oR` those of the inner right letters their numbers, the support fact holds by
`rowsOn_stationRow_bandIds`. -/
theorem stationRow_wrapYE_ne_zero_iff_pos (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin (R.readerCount b)) c, ∃ c', 0 < M.mult b i c c') (ρ : H)
    {wP wP' Cw u w : List (Fin n)} (x : ι) (X : List ι) (eP : Expr S wP wP') (cupE : Expr S [] Cw)
    (chiE : Expr S (wP' ++ bandLeftW fa (x :: X)) (bandLeftW fa (x :: X) ++ u)) (Y : Expr S u w)
    (h₁ : (wP' ++ bandLeftW fa (x :: X)) ++ bandRightW fb (x :: X) = wP' ++ Cw)
    (hQ : (bandLeftW fa (x :: X) ++ u) ++ bandRightW fb (x :: X) =
      [fa x] ++ ((bandLeftW fa X ++ (u ++ bandRightW fb X)) ++ [fb x]))
    (μ : Expr.Labels R.Perms readers
      (wrapYE eP cupE (idsE (bandLeftW fa (x :: X))) (idsE (bandRightW fb (x :: X))) chiE Y h₁))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (wrapYE eP cupE (idsE (bandLeftW fa (x :: X))) (idsE (bandRightW fb (x :: X))) chiE Y h₁) μ)
    (i : Fin (readers (fa x))) (j : Fin (readers (fb x))) (tL tRr : TSel readers) (htL : tL.letters = bandLeftW fa X)
    (htR : tRr.letters = X.map fb) (tX : TSel readers) (htX : tX.letters = w) (c : Fin M.blocks)
    (hl : ∀ y ∈ T.selWord readers hreaders (bandFront (⟨fa x, i⟩ :: tL) tX (⟨fb x, j⟩ :: tRr))
      (leftLift T.σ (bandLeftW fa (x :: X) ++ (w ++ bandRightW fb (x :: X))) ρ), M.isLine y.1)
    (hch : BandChain T readers hreaders (⟨fb x, j⟩ :: tRr) ρ c)
    (mid Lt Ut : List (Fin R.letters)) (hmid : mid.length = X.length + (u.length + X.length))
    (hLt : Lt.length = X.length) (hUt : Ut.length = u.length) (oL oR : ℕ → Option ℕ)
    (hoL : ∀ k < X.length, oL k = none ∨
      oL k = some ((bandLeftMoved T readers hreaders fa fb (Expr.top Y (wrapYInner μ)) w X tL tRr
        (leftLift T.σ [fb x] ρ)).pos k))
    (hoR : ∀ k < X.length, oR k = none ∨ oR k = some (TSel.pos tRr.reverse k))
    (hgate : WrapYGateRange laws T mat A act readers hreaders ρ x X eP cupE chiE Y h₁ hQ μ i j
      (CrossMidQ mid (R.appendPosO Lt oL (R.appendPosO Ut (fun _ => none) oR))))
    (hw : (bandFront (⟨fa x, i⟩ :: tL) tX (⟨fb x, j⟩ :: tRr)).letters =
      bandLeftW fa (x :: X) ++ (w ++ bandRightW fb (x :: X))) :
    stationRow ML T mat A readers hreaders ρ
        (wrapYE eP cupE (idsE (bandLeftW fa (x :: X))) (idsE (bandRightW fb (x :: X))) chiE Y h₁) μ
        (bandFront (⟨fa x, i⟩ :: tL) tX (⟨fb x, j⟩ :: tRr)) hw c ≠ 0 ↔
      stationRow ML T mat A readers hreaders (bandInLift T readers (⟨fb x, j⟩ :: tRr) ρ) Y
        (wrapYInner μ) tX htX (bandInStation T readers hreaders (⟨fb x, j⟩ :: tRr) ρ c) ≠ 0 := by
  have hinner := wrapYLab_inner (T := T) (act := act) ρ x X eP cupE chiE Y h₁ hQ μ
  have e1 := stationRow_castComp (ML := ML) (hreaders := hreaders) (act := act) (mat := mat) (A := A) ρ
    (Expr.tensor eP cupE) h₁ (Expr.tensor chiE (idsE (bandRightW fb (x :: X))))
    (SymPlGH.Record.Direct.castSource (List.append_assoc (bandLeftW fa (x :: X)) u (bandRightW fb (x :: X))).symm
      (bandIdsE fa fb (x :: X) Y)) μ _ hw c
  have hc2 := assocLabels_consistent ρ _ _ _ _ (e1.2.mp hc)
  have e3 := stationRow_castGate (ML := ML) (hreaders := hreaders) (act := act) (mat := mat) (A := A) ρ hQ
    (List.append_assoc (bandLeftW fa (x :: X)) u (bandRightW fb (x :: X))).symm
    (wrapYGate eP cupE (idsE (bandRightW fb (x :: X))) chiE h₁) (bandIdsE fa fb (x :: X) Y)
    (assocLabels T readers act ρ _ _ _ (μ.1, μ.2.1, castCompLab h₁ _ _ μ.2.2)) _ hw c
  have hc3 := e3.2.mp hc2
  have hW := (castSourceLab_consistent_iff ρ _ _ _).mp
    ((castSourceLab_castSourceLabInv _ _ (wrapYLab T act ρ x X eP cupE chiE Y h₁ hQ μ).2.2).symm ▸ hc3.2.1)
  have hY := hW.2.1.1
  rw [hinner] at hY
  simp only [bandRightW] at hY
  rw [leftLift_append] at hY
  have hf : bandFront (⟨fa x, i⟩ :: tL) tX (⟨fb x, j⟩ :: tRr) =
      [⟨fa x, i⟩] ++ (bandFront tL tX tRr ++ [⟨fb x, j⟩]) := by
    simp [bandFront]
  have htX' : (bandFront tL tX tRr).letters = bandLeftW fa X ++ (w ++ bandRightW fb X) := by
    have hR' : TSel.letters tRr.reverse = bandRightW fb X := by
      rw [bandRightW_eq_reverse]
      simp only [TSel.letters, List.map_reverse] at htR ⊢
      rw [htR]
    have htL' := htL
    simp only [bandFront, TSel.letters, List.map_append] at htL' hR' ⊢
    rw [htL', hR', show List.map Sigma.fst tX = w from htX]
  have hV : bandLeftW fa (x :: X) ++ (w ++ bandRightW fb (x :: X)) =
      [fa x] ++ ((bandLeftW fa X ++ (w ++ bandRightW fb X)) ++ [fb x]) := by
    simp [bandLeftW, bandRightW, List.append_assoc]
  have hl' : ∀ y ∈ T.selWord readers hreaders ([⟨fa x, i⟩] ++ (bandFront tL tX tRr ++ [⟨fb x, j⟩]))
      (leftLift T.σ ([fa x] ++ ((bandLeftW fa X ++ (w ++ bandRightW fb X)) ++ [fb x])) ρ),
      M.isLine y.1 := by
    rw [← hf, ← hV]
    exact hl
  have key := stationRow_wrapYE_ne_zero_iff (ML := ML) hA hT hR hrow ρ x X eP cupE chiE Y h₁ hQ μ hc i j tL tRr htL htR tX htX
    c hl hch (CrossMidQ mid (R.appendPosO Lt oL (R.appendPosO Ut (fun _ => none) oR))) (by rw [hinner]; exact hgate)
    (fun hw' => by
      rw [hinner]
      exact rowsOn_stationRow_bandIds (ML := ML) hA hT hR Y _ tX htX X (leftLift T.σ [fb x] ρ) tL tRr htL htR _ hY
        (fun y hy => hl' y (selWord_inner_sub ρ _ _ i j _ htX' y hy)) hch.2 hw' mid Lt Ut hmid hLt hUt oL oR
        hoL hoR) hw
  rw [hinner] at key
  exact key

variable (T act laws mat A readers hreaders) in
/-- **The gate of the expansion of a crossing wrap by the empty string covers every row** (the premise of (14.wrap) at
the empty string): the value of the gate at the regrouped labels has a right inverse on all rows. -/
def WrapYGateRange0 (ρ : H) {wP wP' Cw u w : List (Fin n)} (eP : Expr S wP wP') (cupE : Expr S [] Cw)
    (chiE : Expr S (wP' ++ []) ([] ++ u)) (Y : Expr S u w) (h₁ : (wP' ++ []) ++ [] = wP' ++ Cw)
    (μ : Expr.Labels R.Perms readers (wrapYE eP cupE (idsE []) (idsE []) chiE Y h₁)) : Prop :=
  ∃ Z, R.selOn laws (T.word (([] ++ u) ++ []) (leftLift T.σ (([] ++ u) ++ []) ρ)) (fun _ => True) *
      (T.typedVal laws mat A readers hreaders (leftLift T.σ (wP ++ []) ρ * 1) ρ
        (wrapYGate eP cupE (idsE []) chiE h₁)
        (assocLabels T readers act ρ (Expr.tensor eP cupE)
          (SymPlGH.Record.Direct.castSource h₁ (Expr.tensor chiE (idsE (S := S) [])))
          (SymPlGH.Record.Direct.castSource (List.append_assoc ([] : List (Fin n)) u []).symm
            (Expr.tensor (idsE []) (Expr.tensor Y (idsE [])) : Expr S ([] ++ (u ++ [])) ([] ++ (w ++ []))))
          (μ.1, μ.2.1, castCompLab h₁ _ _ μ.2.2)).2.1 1 1 * Z) =
    R.selOn laws (T.word (([] ++ u) ++ []) (leftLift T.σ (([] ++ u) ++ []) ρ)) (fun _ => True)

/-- **A gate covering every row kills no nonzero value** (the composite step at a station): the value of a disc whose
term is a gate followed by a map does not vanish exactly when the value of the map does not, when the value of the
gate at the lifts has a right inverse on all rows. -/
theorem stationRow_comp_ne_zero_iff_of_range (hA : TwistLaws R A act) (ρ : H) {P V v : List (Fin n)}
    (G : Expr S P V) (W : Expr S V v) (ν : Expr.Labels R.Perms readers (Expr.comp G W))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp G W) ν)
    (hgate : ∃ Z, R.selOn laws (T.word V (leftLift T.σ V ρ)) (fun _ => True) *
        (T.typedVal laws mat A readers hreaders (leftLift T.σ P ρ * 1) ρ G ν.2.1 1 1 * Z) =
      R.selOn laws (T.word V (leftLift T.σ V ρ)) (fun _ => True))
    (tw : TSel readers) (hw : tw.letters = v) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (Expr.comp G W) ν tw hw c ≠ 0 ↔
      stationRow ML T mat A readers hreaders ρ W ν.2.2 tw hw c ≠ 0 := by
  classical
  obtain ⟨Z, hZ⟩ := hgate
  have hstep : stationRow ML T mat A readers hreaders ρ (Expr.comp G W) ν tw hw c =
      M.compP (T.word V (leftLift T.σ V ρ))
        (ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ P ρ * 1) ρ G ν.2.1 1 1))
        (stationRow ML T mat A readers hreaders ρ W ν.2.2 tw hw c) := by
    unfold stationRow
    rw [T.mrow_typedVal_comp (hreaders := hreaders) ML hA _ ρ G W ν hc 1 1 _ _ c]
    congr 1
    exact T.mrow_typedVal_lin_congr ML (mul_one _).symm ρ _ _ 1 1 _ _ c
  rw [hstep]
  constructor
  · intro h h0
    apply h
    rw [h0]
    funext p o q
    simp [MoritaLines.compP]
  · intro h h0
    apply h
    have hz := ML.compProgram_lmatM_eq_zero_of_range _ (fun _ => True) Z hZ _ (fun _ _ _ _ => trivial) h0
    funext p o q
    obtain ⟨w', r⟩ := p
    by_cases hw'' : w' = T.word V (leftLift T.σ V ρ)
    · subst hw''
      exact hz r o q
    · unfold stationRow
      exact ML.mrow_other _ _ _ c ⟨w', r⟩ (by
        intro h'
        apply hw''
        exact h'.trans (by rw [mul_one])) o q

/-- **The identities of the empty word around a disc, read on an equal source word**, have the value of the disc at a
station, at its labels read off. -/
theorem stationRow_castSource_nil (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {u w V : List (Fin n)}
    (h : [] ++ (u ++ []) = V) (Y : Expr S u w)
    (ℓ : Expr.Labels R.Perms readers (SymPlGH.Record.Direct.castSource h
      (Expr.tensor (idsE []) (Expr.tensor Y (idsE [])) : Expr S ([] ++ (u ++ [])) ([] ++ (w ++ [])))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (SymPlGH.Record.Direct.castSource h
        (Expr.tensor (idsE []) (Expr.tensor Y (idsE [])) : Expr S ([] ++ (u ++ [])) ([] ++ (w ++ [])))) ℓ)
    (tw : TSel readers) (hw : tw.letters = [] ++ (w ++ [])) (hw' : tw.letters = w) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (SymPlGH.Record.Direct.castSource h
        (Expr.tensor (idsE []) (Expr.tensor Y (idsE [])) : Expr S ([] ++ (u ++ [])) ([] ++ (w ++ [])))) ℓ tw hw c =
      stationRow ML T mat A readers hreaders ρ Y (castSourceLabInv h _ ℓ).2.2.2.1 tw hw' c := by
  subst h
  exact stationRow_eq_of_heq_unitL₂ ρ (by simp) (by simp) _ Y ℓ _
    (T.heq_unitL_sandwich_nil (hreaders := hreaders) laws hA hT ρ Y ℓ hc) tw hw c

set_option maxHeartbeats 3200000 in
/-- **(14.wrap) at the expansion of a crossing wrap by the empty string** (Lemma 14.51 with no letter): the value of the
wrap at a station is the composite step of the gate at the value of the wrapped disc at the same lift and station, and
when the gate covers every row, it does not vanish exactly when the value of the wrapped disc does not. -/
theorem stationRow_wrapYE_nil_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {wP wP' Cw u w : List (Fin n)} (eP : Expr S wP wP') (cupE : Expr S [] Cw)
    (chiE : Expr S (wP' ++ []) ([] ++ u)) (Y : Expr S u w) (h₁ : (wP' ++ []) ++ [] = wP' ++ Cw)
    (μ : Expr.Labels R.Perms readers (wrapYE eP cupE (idsE []) (idsE []) chiE Y h₁))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (wrapYE eP cupE (idsE []) (idsE []) chiE Y h₁) μ)
    (hgate : WrapYGateRange0 laws T mat A act readers hreaders ρ eP cupE chiE Y h₁ μ)
    (tw : TSel readers) (hw : tw.letters = [] ++ (w ++ [])) (hw' : tw.letters = w) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (wrapYE eP cupE (idsE []) (idsE []) chiE Y h₁) μ tw hw c ≠ 0 ↔
      stationRow ML T mat A readers hreaders ρ Y (wrapYInner μ) tw hw' c ≠ 0 := by
  have e1 := stationRow_castComp (ML := ML) (hreaders := hreaders) (act := act) (mat := mat) (A := A) ρ
    (Expr.tensor eP cupE) h₁ (Expr.tensor chiE (idsE (S := S) []))
    (SymPlGH.Record.Direct.castSource (List.append_assoc ([] : List (Fin n)) u []).symm
      (Expr.tensor (idsE []) (Expr.tensor Y (idsE [])) : Expr S ([] ++ (u ++ [])) ([] ++ (w ++ [])))) μ tw hw c
  have hc1 := e1.2.mp hc
  have e2 := stationRow_comp_assoc (ML := ML) (hreaders := hreaders) hA ρ _ _ _ _ hc1 tw hw c
  have hc2 := assocLabels_consistent ρ _ _ _ _ hc1
  refine Iff.trans (Iff.of_eq (congrArg (· ≠ 0) (e1.1.trans e2))) ?_
  refine (stationRow_comp_ne_zero_iff_of_range hA ρ _ _ _ hc2 hgate tw hw c).trans ?_
  rw [stationRow_castSource_nil hA hT ρ _ Y _ hc2.2.1 tw hw hw' c]
  have hin : (castSourceLabInv (List.append_assoc ([] : List (Fin n)) u []).symm
      (Expr.tensor (idsE []) (Expr.tensor Y (idsE [])) : Expr S ([] ++ (u ++ [])) ([] ++ (w ++ [])))
      (castCompLab h₁ _ _ μ.2.2).2.2).2.2.2.1 = wrapYInner μ := by
    rw [castCompLab_snd]
    rfl
  exact Iff.of_eq (congrArg (fun l => stationRow ML T mat A readers hreaders ρ Y l tw hw' c ≠ 0) hin)

end RuleAtPositions

end SymPlGH.Paper.Section14Record
