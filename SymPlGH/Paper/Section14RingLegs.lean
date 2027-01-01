module

public import SymPlGH.Paper.Section14RingTrace
public import SymPlGH.Paper.Section14RingCopies
public import SymPlGH.Evaluation.Odd.Record.VisibleTests
public import SymPlGH.Paper.Section14RecordPlusEntryIslandLeaf

/-!
# The labels of the ring are copies of the labels of the disc (Lemma 14.55, 'The map ρ')

The kinds and codes of the labels of an expression at a lift (`kenc`): for every node, its kind (a slot permutation, or
the reader slot of a typed letter) and its code. For the mirror image of a disc (`copies_adjE`), the ring
(`copies_ringEL`), its closure (`copies_closeStringL`) and the loops of a word around it (`copies_loopLS`), every entry is
a constant or a copy of an entry of the disc at one of the two tuples.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Paper.LoopsBridge SymPlGH.Paper.StepsRing
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d)
  (hr : ∀ a, readers a ≤ d)

/-- **The kinds and codes of the labels** of an expression at the right lift `ρ`. -/
def kenc (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
    List (LabShape R.letters × Fin d) :=
  (T.liftKinds ρ e).zip (Expr.encode code hr e ℓ)

theorem length_kenc (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
    (kenc T code hr ρ e ℓ).length = Expr.arity e := by
  simp [kenc, T.length_liftKinds, Expr.length_encode]

theorem kenc_comp (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp f g)) :
    kenc T code hr ρ (Expr.comp f g) ℓ =
      (LabShape.perm, code ℓ.1) :: (kenc T code hr ρ f ℓ.2.1 ++ kenc T code hr ρ g ℓ.2.2) := by
  simp only [kenc, LiftedLetters.liftKinds, Expr.encode, List.zip_cons_cons]
  rw [List.zip_append (by rw [T.length_liftKinds, Expr.length_encode])]

theorem kenc_tensor (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g)) :
    kenc T code hr ρ (Expr.tensor f g) ℓ =
      (LabShape.perm, code ℓ.1) :: (kenc T code hr (leftLift T.σ v' ρ) f ℓ.2.1 ++ kenc T code hr ρ g ℓ.2.2) := by
  simp only [kenc, LiftedLetters.liftKinds, Expr.encode, List.zip_cons_cons]
  rw [List.zip_append (by rw [T.length_liftKinds, Expr.length_encode])]

theorem kenc_couponCast (ρ : H) (k : Fin S.coupons) {u v : List (Fin n)} (hu : S.input k = u)
    (hv : S.output k = v) (g : R.Perms) :
    kenc T code hr ρ (Expr.couponCast k hu hv) (Expr.couponCastLabel (readers := readers) k hu hv g) =
      [(LabShape.perm, code g)] := by
  subst hu hv
  rfl

theorem kenc_head (ρ : H) : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e),
    (kenc T code hr ρ e ℓ)[0]? = some (LabShape.perm, code (Expr.top e ℓ))
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read _, _ => rfl
  | _, _, .comp f g, ℓ => by rw [kenc_comp]; rfl
  | _, _, .tensor f g, ℓ => by rw [kenc_tensor]; rfl

variable (Mr : LiftMirrors R T.dim S mat)

/-- **The labels of the mirror image are copies of the labels of the disc**: every entry of the kinds and codes of
the adjoint labels is a constant or a copy of an entry of the labels, at the same lift. -/
theorem copies_adjE : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (h : Mr.Good e),
    EntryCopies (fun μ : Expr.Labels R.Perms readers e => kenc T code hr ρ (Mr.adjE e h) (Mr.adjLM e h μ))
      (fun μ => kenc T code hr ρ e μ)
  | ρ, _, _, .coupon k, h => by
      intro j
      refine Or.inr ⟨j, fun μ => ?_⟩
      change (kenc T code hr ρ (Expr.couponCast (Mr.mir k h) (Mr.input_mir k h) (Mr.output_mir k h))
        (Expr.couponCastLabel (Mr.mir k h) (Mr.input_mir k h) (Mr.output_mir k h) μ))[j]? = _
      rw [kenc_couponCast]
      rfl
  | ρ, _, _, .id _, _ => EntryCopies.refl _
  | ρ, _, _, .read _, _ => EntryCopies.refl _
  | ρ, _, _, .comp f g, h => by
      have hF : (fun μ : Expr.Labels R.Perms readers (Expr.comp f g) =>
          kenc T code hr ρ (Mr.adjE (Expr.comp f g) h) (Mr.adjLM (Expr.comp f g) h μ)) =
          fun μ => (LabShape.perm, code μ.1) :: (kenc T code hr ρ (Mr.adjE g h.2) (Mr.adjLM g h.2 μ.2.2) ++
            kenc T code hr ρ (Mr.adjE f h.1) (Mr.adjLM f h.1 μ.2.1)) := funext fun μ => kenc_comp T code hr ρ _ _ _
      have hG : (fun μ : Expr.Labels R.Perms readers (Expr.comp f g) => kenc T code hr ρ (Expr.comp f g) μ) =
          fun μ => (LabShape.perm, code μ.1) :: (kenc T code hr ρ f μ.2.1 ++ kenc T code hr ρ g μ.2.2) :=
        funext fun μ => kenc_comp T code hr ρ _ _ _
      rw [hF, hG]
      have hT := EntryCopies.tail (fun μ : Expr.Labels R.Perms readers (Expr.comp f g) => (LabShape.perm, code μ.1))
        (fun μ => kenc T code hr ρ f μ.2.1 ++ kenc T code hr ρ g μ.2.2)
      refine EntryCopies.cons_copy _ 0 (fun _ => rfl) (EntryCopies.append (Expr.arity (Mr.adjE g h.2))
        (fun μ => length_kenc T code hr ρ _ _) ?_ ?_)
      · exact ((copies_adjE ρ g h.2).comp (fun μ : Expr.Labels R.Perms readers (Expr.comp f g) => μ.2.2)).trans
          ((EntryCopies.right _ _ (Expr.arity f)
            (fun μ : Expr.Labels R.Perms readers (Expr.comp f g) => length_kenc T code hr ρ f μ.2.1)).trans hT)
      · exact ((copies_adjE ρ f h.1).comp (fun μ : Expr.Labels R.Perms readers (Expr.comp f g) => μ.2.1)).trans
          ((EntryCopies.left _ _ (Expr.arity f)
            (fun μ : Expr.Labels R.Perms readers (Expr.comp f g) => length_kenc T code hr ρ f μ.2.1)).trans hT)
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h => by
      have hF : (fun μ : Expr.Labels R.Perms readers (Expr.tensor f g) =>
          kenc T code hr ρ (Mr.adjE (Expr.tensor f g) h) (Mr.adjLM (Expr.tensor f g) h μ)) =
          fun μ => (LabShape.perm, code μ.1) ::
            (((LabShape.perm, code (Expr.top f μ.2.1)) ::
              (kenc T code hr (leftLift T.σ v' ρ) (Mr.adjE f h.1) (Mr.adjLM f h.1 μ.2.1) ++
                [(LabShape.perm, code 1)])) ++
            ((LabShape.perm, code (Expr.top g μ.2.2)) :: ([(LabShape.perm, code 1)] ++
              kenc T code hr ρ (Mr.adjE g h.2) (Mr.adjLM g h.2 μ.2.2)))) := by
        funext μ
        simp only [LiftMirrors.adjE, LiftMirrors.adjLM, kenc_comp, kenc_tensor]
        rfl
      have hG : (fun μ : Expr.Labels R.Perms readers (Expr.tensor f g) => kenc T code hr ρ (Expr.tensor f g) μ) =
          fun μ => (LabShape.perm, code μ.1) :: (kenc T code hr (leftLift T.σ v' ρ) f μ.2.1 ++
            kenc T code hr ρ g μ.2.2) := funext fun μ => kenc_tensor T code hr ρ _ _ _
      rw [hF, hG]
      have hT := EntryCopies.tail (fun μ : Expr.Labels R.Perms readers (Expr.tensor f g) => (LabShape.perm, code μ.1))
        (fun μ => kenc T code hr (leftLift T.σ v' ρ) f μ.2.1 ++ kenc T code hr ρ g μ.2.2)
      have hlen : ∀ μ : Expr.Labels R.Perms readers (Expr.tensor f g),
          (kenc T code hr (leftLift T.σ v' ρ) f μ.2.1).length = Expr.arity f :=
        fun μ => length_kenc T code hr _ f _
      refine EntryCopies.cons_copy _ 0 (fun _ => rfl) (EntryCopies.append (2 + Expr.arity (Mr.adjE f h.1))
        (fun μ => by simp [length_kenc]; omega) ?_ ?_)
      · refine EntryCopies.cons_copy _ 1 (fun μ => ?_) (EntryCopies.append (Expr.arity (Mr.adjE f h.1))
          (fun μ => length_kenc T code hr _ _ _) ?_ (EntryCopies.const _ _))
        · change _ = ((kenc T code hr (leftLift T.σ v' ρ) f μ.2.1 ++ kenc T code hr ρ g μ.2.2))[0]?
          rw [List.getElem?_append_left (by rw [hlen μ]; exact SymPlGH.Paper.Section14Record.arity_pos_gen f), kenc_head]
        · exact ((copies_adjE (leftLift T.σ v' ρ) f h.1).comp
            (fun μ : Expr.Labels R.Perms readers (Expr.tensor f g) => μ.2.1)).trans
            ((EntryCopies.left _ _ (Expr.arity f) hlen).trans hT)
      · refine EntryCopies.cons_copy _ (1 + Expr.arity f) (fun μ => ?_) (EntryCopies.append 1 (fun _ => rfl)
          (EntryCopies.const _ _) ?_)
        · rw [show 1 + Expr.arity f = Expr.arity f + 1 by omega, List.getElem?_cons_succ,
            List.getElem?_append_right (by rw [hlen μ]), hlen μ, Nat.sub_self, kenc_head]
        · exact ((copies_adjE ρ g h.2).comp
            (fun μ : Expr.Labels R.Perms readers (Expr.tensor f g) => μ.2.2)).trans
            ((EntryCopies.right _ _ (Expr.arity f) hlen).trans hT)

theorem kenc_getElem? (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) (j : ℕ)
    (hj : j < Expr.arity e) :
    (kenc T code hr ρ e ℓ)[j]? = some ((T.liftKinds ρ e)[j]'(by rw [T.length_liftKinds]; exact hj),
      (Expr.encode code hr e ℓ)[j]'(by rw [Expr.length_encode]; exact hj)) := by
  unfold kenc
  rw [List.getElem?_zip_eq_some]
  exact ⟨List.getElem?_eq_getElem _, List.getElem?_eq_getElem _⟩

variable {T code hr} in
/-- **The relation of the blocks of a kind and code at a combination of three points**: the block at the combination
is the operation applied to the blocks at the three points, place by place. -/
def BlockRel {q : ℕ} {laws : R.Laws} (CL : RecordCodeLegs R laws q) (op : Fin q → Fin q → Fin q → Fin q)
    (a a₁ a₂ a₃ : Option (LabShape R.letters × Fin d)) : Prop :=
  ∀ σ c c₁ c₂ c₃, a = some (σ, c) → a₁ = some (σ, c₁) → a₂ = some (σ, c₂) → a₃ = some (σ, c₃) →
    ∀ b₁ b₂ b₃, CL.atomBlock code σ c₁ = some b₁ → CL.atomBlock code σ c₂ = some b₂ →
      CL.atomBlock code σ c₃ = some b₃ → CL.atomBlock code σ c = some fun t => op (b₁ t) (b₂ t) (b₃ t)

omit [Group H] in
/-- The relation of the blocks holds on the diagonal for an idempotent operation. -/
theorem blockRel_diag {q : ℕ} {laws' : R.Laws} (CL : RecordCodeLegs R laws' q) {op : Fin q → Fin q → Fin q → Fin q}
    (hidem : ∀ x, op x x x = x) (b : Option (LabShape R.letters × Fin d)) : BlockRel (code := code) CL op b b b b := by
  intro σ c c₁ c₂ c₃ h h₁ h₂ h₃ b₁ b₂ b₃ e₁ e₂ e₃
  rw [h] at h₁ h₂ h₃
  obtain rfl : c = c₁ := (Prod.mk.inj (Option.some.inj h₁)).2
  obtain rfl : c = c₂ := (Prod.mk.inj (Option.some.inj h₂)).2
  obtain rfl : c = c₃ := (Prod.mk.inj (Option.some.inj h₃)).2
  rw [e₁] at e₂ e₃
  obtain rfl := Option.some.inj e₂
  obtain rfl := Option.some.inj e₃
  rw [e₁]
  simp [hidem]

/-- The labels of a disc and its mirror image are copies of the labels of the disc. -/
theorem copies_ringBL (ρ : H) {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D) :
    EntryCopies (fun μ : Expr.Labels R.Perms readers D => kenc T code hr ρ (ringB T Mr D h) (ringBL T Mr D h μ))
      (fun μ => kenc T code hr ρ D μ) := by
  have hF : (fun μ : Expr.Labels R.Perms readers D => kenc T code hr ρ (ringB T Mr D h) (ringBL T Mr D h μ)) =
      fun μ => (LabShape.perm, code 1) :: (kenc T code hr ρ D μ ++
        kenc T code hr ρ (Mr.adjE D h) (Mr.adjLM D h μ)) := funext fun μ => kenc_comp T code hr ρ _ _ _
  rw [hF]
  exact EntryCopies.cons _ (EntryCopies.append (Expr.arity D) (fun μ => length_kenc T code hr ρ D μ) (EntryCopies.refl _)
    (copies_adjE T code hr Mr ρ D h))

/-- **The labels of the ring are copies of the labels of the disc at the two tuples.** -/
theorem copies_ringEL (ρ : H) {u v : List (Fin n)} (D : Expr S u v) (h : Mr.Good D) :
    EntryCopies (fun p : Expr.Labels R.Perms readers D × Expr.Labels R.Perms readers D =>
        kenc T code hr ρ (ringE T Mr D h) (ringEL T Mr D h p.1 p.2))
      (fun p => kenc T code hr ρ D p.1 ++ kenc T code hr ρ D p.2) := by
  have hF : (fun p : Expr.Labels R.Perms readers D × Expr.Labels R.Perms readers D =>
        kenc T code hr ρ (ringE T Mr D h) (ringEL T Mr D h p.1 p.2)) =
      fun p => (LabShape.perm, code 1) :: (kenc T code hr ρ (ringB T Mr D h) (ringBL T Mr D h p.2) ++
        kenc T code hr ρ (ringB T Mr D h) (ringBL T Mr D h p.1)) := funext fun p => kenc_comp T code hr ρ _ _ _
  rw [hF]
  have hl : ∀ p : Expr.Labels R.Perms readers D × Expr.Labels R.Perms readers D,
      (kenc T code hr ρ D p.1).length = Expr.arity D := fun p => length_kenc T code hr ρ D _
  refine EntryCopies.cons _ (EntryCopies.append (Expr.arity (ringB T Mr D h)) (fun p => length_kenc T code hr ρ _ _) ?_ ?_)
  · exact ((copies_ringBL T code hr Mr ρ D h).comp Prod.snd).trans (EntryCopies.right _ _ _ hl)
  · exact ((copies_ringBL T code hr Mr ρ D h).comp Prod.fst).trans (EntryCopies.left _ _ _ hl)

end SymPlGH.Paper.StepsDiscs

section Closure

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Paper.LoopsBridge SymPlGH.Paper.StepsRing
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ} {d : ℕ}
  (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- The labels of the closure of the first letter are copies of the labels of the map. -/
theorem copies_closeHeadL (ρ : H) (a : Fin n) {W : List (Fin n)} (G : Expr S (a :: W) (a :: W)) :
    EntryCopies (fun ℓ : Expr.Labels R.Perms readers G => kenc T code hr ρ (closeHead K a G) (closeHeadL K a ℓ))
      (fun ℓ => kenc T code hr ρ G ℓ) := by
  have hF : (fun ℓ : Expr.Labels R.Perms readers G => kenc T code hr ρ (closeHead K a G) (closeHeadL K a ℓ)) =
      fun ℓ => ((LabShape.perm, code 1) :: (LabShape.perm, code 1) ::
          (kenc T code hr ρ (Expr.tensor (K.cupE a) (Expr.id W) : Expr S W (K.dual a :: a :: W))
              ((1 : R.Perms), cupLab K a, (1 : R.Perms)) ++
            (LabShape.perm, code 1) :: kenc T code hr (leftLift T.σ (a :: W) ρ) (Expr.id (S := S) [K.dual a])
              (1 : R.Perms))) ++
        kenc T code hr ρ G ℓ ++
        kenc T code hr ρ (Expr.tensor (K.capE a) (Expr.id W) : Expr S (K.dual a :: a :: W) W)
          ((1 : R.Perms), capLab K a, (1 : R.Perms)) := by
    funext ℓ
    unfold closeHead closeHeadL
    rw [kenc_comp, kenc_comp, kenc_tensor (v' := a :: W)]
    simp only [List.cons_append, List.append_assoc]
  rw [hF]
  exact EntryCopies.sandwich _ _ _ (Expr.arity G) (fun ℓ => length_kenc T code hr ρ G ℓ)

/-- The labels of the closure of a map of a string are copies of the labels of the map. -/
theorem copies_closeStringL (ρ : H) : ∀ (u : List (Fin n)) (G : Expr S u u),
    EntryCopies (fun ℓ : Expr.Labels R.Perms readers G => kenc T code hr ρ (closeString K u G) (closeStringL K u ℓ))
      (fun ℓ => kenc T code hr ρ G ℓ)
  | [], _ => EntryCopies.refl _
  | a :: W, G => by
      have h := ((copies_closeStringL ρ W (closeHead K a G)).comp (closeHeadL K a (readers := readers))).trans
        (copies_closeHeadL K code hr ρ a G)
      exact h

/-- The labels of the loops of a word around a closed expression are copies of its labels at the inner lift. -/
theorem copies_loopLS (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (W : List (Fin n)) (ρ l : H)
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) (D : Expr S [] []) :
    EntryCopies (fun ℓ : Expr.Labels R.Perms readers D => kenc T code hr ρ (K.loopS W D) (K.loopLS hreaders W l pos ℓ))
      (fun ℓ => kenc T code hr (leftLift T.σ W ρ) D ℓ) := by
  have hF : (fun ℓ : Expr.Labels R.Perms readers D => kenc T code hr ρ (K.loopS W D) (K.loopLS hreaders W l pos ℓ)) =
      fun ℓ => (List.replicate (6 * W.length) LabShape.perm).zip (List.replicate (6 * W.length) (code 1)) ++
        kenc T code hr (leftLift T.σ W ρ) D ℓ ++
        (T.kindSuffixS W (leftLift T.σ W ρ)).zip (LoopCaps.loopSuffixS T code hr hreaders W l pos) := by
    funext ℓ
    unfold kenc
    rw [K.liftKinds_loopS, K.encode_loopS code hr (hreaders := hreaders), List.zip_append (by simp [T.length_liftKinds,
      Expr.length_encode]), List.zip_append (by simp)]
  rw [hF]
  exact EntryCopies.sandwich _ _ _ (Expr.arity D) (fun ℓ => length_kenc T code hr _ D ℓ)

end SymPlGH.Paper.StepsDiscs

end Closure
