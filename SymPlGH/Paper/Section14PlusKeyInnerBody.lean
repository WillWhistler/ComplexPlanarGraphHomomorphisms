module

public import SymPlGH.Paper.Section14PlusKeyInnerHoles

/-!
# The disc `j` of the arrangement of a body is the factor at the position of the disc `j` (Lemma 14.50, in the proof
    of Lemma 14.36)

When the factors of an expression have the fronts of the items of a body (`BodyFits`), the disc `j` of the arrangement
of the body on the expression (from the left) is the labelled subexpression standing at the position of the disc `j`
of the body in the juxtaposition, at the lift of the arrangement; the numbers of its front, when the front of the
expression is numbered at coordinates `fr`, are those at the coordinates the construction gives the disc; its list is
the top label of the factor (`c1Front_hole`). The same holds for the arrangement of the code of the body, read along
`arrOf_decode` (`c1FrontRows_cast`, `c1FrontTops_cast`).

* `subAt_mapSig`: the subexpression at a position of an expression in another signature;
* `BodyFits`, `bodyFits_dropReads`, `bodyFits_mapSig`: the factors have the fronts of the items of the body;
* `c1Front_hole`: **the disc `j` of the arrangement of a body is the factor at the position of the disc `j`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The subexpression at a position in another signature -/

section MapSig

variable {n : ℕ} {S S' : CouponSignature n} {G Z : Type} {readers : Fin n → ℕ}
  (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k)

theorem subAt_cast_coupon (k' : Fin S'.coupons) {u v : List (Fin n)} (ha : S'.input k' = u) (hb : S'.output k' = v)
    (lab : Z → Expr.Labels G readers (hb ▸ ha ▸ (Expr.coupon k' : Expr S' _ _) : Expr S' u v)) (s : Step)
    (p : List Step) : subAt (hb ▸ ha ▸ (Expr.coupon k' : Expr S' _ _) : Expr S' u v) lab (s :: p) = none := by
  subst ha hb
  cases s <;> rfl

/-- **The subexpression at a position of an expression in another signature** is the subexpression there, in the
other signature. -/
theorem subAt_mapSig : ∀ {u v : List (Fin n)} (e : Expr S u v) (lab : Z → Expr.Labels G readers e) (p : List Step),
    subAt (Expr.mapSig f hin hout e) (fun z => Expr.labelsMap G readers f hin hout e (lab z)) p =
      (subAt e lab p).map fun x => ⟨x.1, x.2.1, Expr.mapSig f hin hout x.2.2.1,
        fun z => Expr.labelsMap G readers f hin hout x.2.2.1 (x.2.2.2 z)⟩
  | _, _, e, lab, [] => by rw [subAt_nil, subAt_nil]; rfl
  | _, _, .coupon k, lab, s :: p => by
      rw [show subAt (Expr.coupon k : Expr S _ _) lab (s :: p) = none by cases s <;> rfl]
      exact subAt_cast_coupon (f k) (hin k) (hout k) _ s p
  | _, _, .id w, lab, s :: p => by cases s <;> rfl
  | _, _, .read a, lab, s :: p => by cases s <;> rfl
  | _, _, .comp g h, lab, s :: p => by
      cases s
      · exact subAt_mapSig g (fun z => (lab z).2.1) p
      · exact subAt_mapSig h (fun z => (lab z).2.2) p
      · rfl
      · rfl
  | _, _, .tensor g h, lab, s :: p => by
      cases s
      · rfl
      · rfl
      · exact subAt_mapSig g (fun z => (lab z).2.1) p
      · exact subAt_mapSig h (fun z => (lab z).2.2) p

end MapSig

/-! ## The factors have the fronts of the items of the body -/

section Fits

variable {n : ℕ} {S : CouponSignature n} {W A : Type} (wl : List W → ℕ)

/-- **The factors of an expression have the fronts of the items of a body**: at every disc of the body the left factor
of a tensor product with a front of the length of the front of the disc, at every leg one with the length of the leg. -/
def BodyFits : Body W A → ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | .nil, _, _, _ => True
  | .disc d r, _, _, .tensor (v := v₁) _ e₂ => v₁.length = dFrontLen wl d ∧ BodyFits r e₂
  | .leg w r, _, _, .tensor (v := v₁) _ e₂ => v₁.length = wl w ∧ BodyFits r e₂
  | .disc _ _, _, _, .coupon _ => False
  | .disc _ _, _, _, .id _ => False
  | .disc _ _, _, _, .read _ => False
  | .disc _ _, _, _, .comp _ _ => False
  | .leg _ _, _, _, .coupon _ => False
  | .leg _ _, _, _, .id _ => False
  | .leg _ _, _, _, .read _ => False
  | .leg _ _, _, _, .comp _ _ => False

theorem bodyFits_dropReads : ∀ (b : Body W A) {u v : List (Fin n)} (e : Expr S u v) (P : ℕ → Bool),
    BodyFits wl b e → BodyFits wl b (dropReads P e)
  | .nil, _, _, _, _, _ => trivial
  | .disc _ r, _, _, .tensor _ e₂, _, h => ⟨h.1, bodyFits_dropReads r e₂ _ h.2⟩
  | .leg _ r, _, _, .tensor _ e₂, _, h => ⟨h.1, bodyFits_dropReads r e₂ _ h.2⟩
  | .disc _ _, _, _, .coupon _, _, h => h.elim
  | .disc _ _, _, _, .id _, _, h => h.elim
  | .disc _ _, _, _, .read _, _, h => h.elim
  | .disc _ _, _, _, .comp _ _, _, h => h.elim
  | .leg _ _, _, _, .coupon _, _, h => h.elim
  | .leg _ _, _, _, .id _, _, h => h.elim
  | .leg _ _, _, _, .read _, _, h => h.elim
  | .leg _ _, _, _, .comp _ _, _, h => h.elim

variable {S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
  (hout : ∀ k, S'.output (f k) = S.output k)

theorem bodyFits_mapSig : ∀ (b : Body W A) {u v : List (Fin n)} (e : Expr S u v),
    BodyFits wl b e → BodyFits wl b (Expr.mapSig f hin hout e)
  | .nil, _, _, _, _ => trivial
  | .disc _ r, _, _, .tensor _ e₂, h => ⟨h.1, bodyFits_mapSig r e₂ h.2⟩
  | .leg _ r, _, _, .tensor _ e₂, h => ⟨h.1, bodyFits_mapSig r e₂ h.2⟩
  | .disc _ _, _, _, .coupon _, h => h.elim
  | .disc _ _, _, _, .id _, h => h.elim
  | .disc _ _, _, _, .read _, h => h.elim
  | .disc _ _, _, _, .comp _ _, h => h.elim
  | .leg _ _, _, _, .coupon _, h => h.elim
  | .leg _ _, _, _, .id _, h => h.elim
  | .leg _ _, _, _, .read _, h => h.elim
  | .leg _ _, _, _, .comp _ _, h => h.elim

end Fits

/-! ## The disc `j` of the arrangement of a body -/

section Hole

variable {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} {G Z : Type} {H : Type} [Group H] (σ : Fin n → H)
  {W A : Type} (wl : List W → ℕ) (leaf : Disc W A → Bool) (capV : List Step → Disc W A → List ℕ)

theorem c1FrontLifts_tensor_left {u v u' v' : List (Fin n)} (F₁ : C1Front S u v) (F₂ : C1Front S u' v') (ρ : H)
    (i : Fin F₁.holes) :
    c1FrontLifts σ ρ (.tensor F₁ F₂) (Fin.castAdd F₂.holes i) = c1FrontLifts σ (leftLift σ v' ρ) F₁ i :=
  Fin.append_left _ _ _

theorem c1FrontLifts_tensor_right {u v u' v' : List (Fin n)} (F₁ : C1Front S u v) (F₂ : C1Front S u' v') (ρ : H)
    (i : Fin F₂.holes) : c1FrontLifts σ ρ (.tensor F₁ F₂) (Fin.natAdd F₁.holes i) = c1FrontLifts σ ρ F₂ i :=
  Fin.append_right _ _ _

theorem c1Front_tensor_left {u v u' v' : List (Fin n)} (F₁ : C1Front S u v) (F₂ : C1Front S u' v')
    (lab : (C1Front.tensor F₁ F₂).Local readers G) (x : (C1Front.tensor F₁ F₂).Filling readers G) (i : Fin F₁.holes) :
    c1FrontFill (.tensor F₁ F₂) x (Fin.castAdd F₂.holes i) = c1FrontFill F₁ x.1 i ∧
      c1FrontNums (.tensor F₁ F₂) lab (Fin.castAdd F₂.holes i) = c1FrontNums F₁ lab.2.1 i ∧
      c1FrontTops (.tensor F₁ F₂) lab (Fin.castAdd F₂.holes i) = c1FrontTops F₁ lab.2.1 i :=
  ⟨Fin.append_left _ _ _, Fin.append_left _ _ _, Fin.append_left _ _ _⟩

theorem c1Front_tensor_right {u v u' v' : List (Fin n)} (F₁ : C1Front S u v) (F₂ : C1Front S u' v')
    (lab : (C1Front.tensor F₁ F₂).Local readers G) (x : (C1Front.tensor F₁ F₂).Filling readers G) (i : Fin F₂.holes) :
    c1FrontFill (.tensor F₁ F₂) x (Fin.natAdd F₁.holes i) = c1FrontFill F₂ x.2 i ∧
      c1FrontNums (.tensor F₁ F₂) lab (Fin.natAdd F₁.holes i) = c1FrontNums F₂ lab.2.2 i ∧
      c1FrontTops (.tensor F₁ F₂) lab (Fin.natAdd F₁.holes i) = c1FrontTops F₂ lab.2.2 i :=
  ⟨Fin.append_right _ _ _, Fin.append_right _ _ _, Fin.append_right _ _ _⟩

theorem c1LocalOf_tw_eq (b : Body W A) {u v : List (Fin n)} (e : Expr S u v) (μ : Expr.Labels G readers e)
    {tw tw' : TSel readers} (h : tw = tw') (hw : tw.letters = v) (hw' : tw'.letters = v) :
    c1LocalOf b e μ tw hw = c1LocalOf b e μ tw' hw' := by
  subst h
  rfl

set_option maxHeartbeats 1000000 in
/-- **The disc `j` of the arrangement of a body is the factor at the position of the disc `j` of the body**: it stands
there (at the lift of the arrangement), its front has the length of the front of the disc, the construction gives the
disc coordinates `fr'` of which it reads the first, and, when the front of the expression is numbered at coordinates
`fr`, the numbers of its front are those at `fr'`; its list is the top label of the factor. -/
theorem c1Front_hole (ρ : H) : ∀ (b : Body W A) {u v : List (Fin n)} (e : Expr S u v)
    (μ : Z → Expr.Labels G readers e) (N : Z → ℕ → ∀ a, Fin (readers a)) (fr : List ℕ) (q : List Step),
    BodyFits wl b e → ∀ (j : Fin (c1FrontOf b e).holes) (x : Disc W A × List Step), (bodyDiscPaths b)[j.1]? = some x →
    ∃ (u' v' : List (Fin n)) (e' : Expr S u' v') (lab' : Z → Expr.Labels G readers e') (W' : List (Fin n)) (o' : ℕ)
      (fr' : List ℕ), DiscAt σ e' lab' ρ e μ x.2 W' o' (c1FrontLifts σ ρ (c1FrontOf b e) j) ∧
      v'.length = dFrontLen wl x.1 ∧ (q ++ x.2, fr'.take (dFrontLen wl x.1)) ∈ bodyFrontVarsOf wl leaf capV q fr b ∧
      ∀ z, c1FrontFill (c1FrontOf b e) (c1FillingOf b e (μ z)) j = ⟨u', v', e', lab' z⟩ ∧
        c1FrontNums (c1FrontOf b e)
            (c1LocalOf b e (μ z) (frontOfNums v (numsAt (N z) fr)) (frontOfNums_letters _ _)) j =
          frontOfNums v' (numsAt (N z) fr') ∧
        c1FrontTops (c1FrontOf b e)
            (c1LocalOf b e (μ z) (frontOfNums v (numsAt (N z) fr)) (frontOfNums_letters _ _)) j =
          Expr.top e' (lab' z)
  | .nil, _, _, e, _, _, _, _, _, j, _, _ => Fin.elim0 j
  | .disc d r, _, _, .tensor (u := u₁) (v := v₁) (u' := u₂) (v' := v₂) e₁ e₂, μ, N, fr, q, hfit, j, x, hx => by
      obtain ⟨hlen, hfit'⟩ := hfit
      rcases fin_add_cases (m := (C1Front.disc (S := S) u₁ v₁).holes) (k := (c1FrontOf r e₂).holes) j with
        ⟨i, rfl⟩ | ⟨i, rfl⟩
      · have hi : i.1 = 0 := by
          have := i.isLt
          change i.1 < 1 at this
          omega
        have hx' : x = (d, [Step.tens_l]) := by
          have : (bodyDiscPaths (Body.disc d r))[0]? = some (d, [Step.tens_l]) := rfl
          change (bodyDiscPaths (Body.disc d r))[i.1]? = some x at hx
          rw [hi] at hx
          exact Option.some.inj (hx.symm.trans this)
        subst hx'
        have hT := fun z => c1Front_tensor_left (C1Front.disc u₁ v₁) (c1FrontOf r e₂)
          (c1LocalOf (Body.disc d r) (Expr.tensor e₁ e₂) (μ z) (frontOfNums _ (numsAt (N z) fr))
            (frontOfNums_letters _ _))
          (c1FillingOf (Body.disc d r) (Expr.tensor e₁ e₂) (μ z)) i
        refine ⟨u₁, v₁, e₁, fun z => (μ z).2.1, [] ++ v₂, 0 + 1, fr, ?_, hlen, ?_, fun z => ⟨?_, ?_, ?_⟩⟩
        · have h := DiscAt.tensL (g := e₂) (lab := μ) (DiscAt.here (σ := σ) (e' := e₁) (lab' := fun z => (μ z).2.1)
            (leftLift σ v₂ ρ))
          refine (congrArg (fun r' => DiscAt σ e₁ (fun z => (μ z).2.1) ρ (Expr.tensor e₁ e₂) μ [Step.tens_l] ([] ++ v₂)
            (0 + 1) r') ?_).mp h
          exact (c1FrontLifts_tensor_left σ (C1Front.disc u₁ v₁) (c1FrontOf r e₂) ρ i).symm
        · obtain ⟨rest, hrest⟩ := frontVarsOf_head wl leaf capV (q ++ [Step.tens_l]) fr d
          change _ ∈ frontVarsOf wl leaf capV (q ++ [Step.tens_l]) fr d ++ _
          rw [hrest]
          exact List.mem_append_left _ List.mem_cons_self
        · exact (hT z).1.trans rfl
        · exact (hT z).2.1.trans (tselTake_frontOfNums (v₁ := v₁) (v₂ := v₂) _ (frontOfNums_letters _ _))
        · exact (hT z).2.2.trans rfl
      · have hx1 : (bodyDiscPaths r)[i.1]?.map (fun y => (y.1, Step.tens_r :: y.2)) = some x := by
          rw [← hx]
          change _ = ((d, [Step.tens_l]) :: (bodyDiscPaths r).map fun y => (y.1, Step.tens_r :: y.2))[1 + i.1]?
          rw [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_map]
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx1
        obtain ⟨u', v', e', lab', W', o', fr', hd, hl, hm, hz⟩ :=
          c1Front_hole ρ r e₂ (fun z => (μ z).2.2) N (fr.drop (dFrontLen wl d)) (q ++ [Step.tens_r]) hfit' i y hy
        have hT := fun z => c1Front_tensor_right (C1Front.disc u₁ v₁) (c1FrontOf r e₂)
          (c1LocalOf (Body.disc d r) (Expr.tensor e₁ e₂) (μ z) (frontOfNums _ (numsAt (N z) fr))
            (frontOfNums_letters _ _))
          (c1FillingOf (Body.disc d r) (Expr.tensor e₁ e₂) (μ z)) i
        refine ⟨u', v', e', lab', W', o' + (1 + Expr.arity e₁), fr', ?_, hl, ?_, fun z => ⟨?_, ?_, ?_⟩⟩
        · have h := DiscAt.tensR (f := e₁) (lab := μ) hd
          refine (congrArg (fun r' => DiscAt σ e' lab' ρ (Expr.tensor e₁ e₂) μ (Step.tens_r :: y.2) W'
            (o' + (1 + Expr.arity e₁)) r') ?_).mp h
          exact (c1FrontLifts_tensor_right σ (C1Front.disc u₁ v₁) (c1FrontOf r e₂) ρ i).symm
        · change _ ∈ frontVarsOf wl leaf capV (q ++ [Step.tens_l]) fr d ++
            bodyFrontVarsOf wl leaf capV (q ++ [Step.tens_r]) (fr.drop (dFrontLen wl d)) r
          refine List.mem_append_right _ ?_
          simpa using hm
        · exact (hT z).1.trans (hz z).1
        · refine (hT z).2.1.trans (Eq.trans ?_ (hz z).2.1)
          change c1FrontNums (c1FrontOf r e₂) (c1LocalOf r e₂ (μ z).2.2 _ _) i = _
          rw [c1LocalOf_tw_eq r e₂ (μ z).2.2 (tselDrop_frontOfNums _ _) _ (frontOfNums_letters _ _), hlen,
            numsAt_shift]
        · refine (hT z).2.2.trans (Eq.trans ?_ (hz z).2.2)
          change c1FrontTops (c1FrontOf r e₂) (c1LocalOf r e₂ (μ z).2.2 _ _) i = _
          rw [c1LocalOf_tw_eq r e₂ (μ z).2.2 (tselDrop_frontOfNums _ _) _ (frontOfNums_letters _ _), hlen,
            numsAt_shift]
  | .leg w r, _, _, .tensor (u := u₁) (v := v₁) (u' := u₂) (v' := v₂) e₁ e₂, μ, N, fr, q, hfit, j, x, hx => by
      obtain ⟨hlen, hfit'⟩ := hfit
      rcases fin_add_cases (m := (C1Front.leg e₁).holes) (k := (c1FrontOf r e₂).holes) j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Fin.elim0 i
      · have hx1 : (bodyDiscPaths r)[i.1]?.map (fun y => (y.1, Step.tens_r :: y.2)) = some x := by
          rw [← hx]
          change _ = ((bodyDiscPaths r).map fun y => (y.1, Step.tens_r :: y.2))[0 + i.1]?
          rw [Nat.zero_add, List.getElem?_map]
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx1
        obtain ⟨u', v', e', lab', W', o', fr', hd, hl, hm, hz⟩ :=
          c1Front_hole ρ r e₂ (fun z => (μ z).2.2) N (fr.drop (wl w)) (q ++ [Step.tens_r]) hfit' i y hy
        have hT := fun z => c1Front_tensor_right (C1Front.leg e₁) (c1FrontOf r e₂)
          (c1LocalOf (Body.leg w r) (Expr.tensor e₁ e₂) (μ z) (frontOfNums _ (numsAt (N z) fr))
            (frontOfNums_letters _ _))
          (c1FillingOf (Body.leg w r) (Expr.tensor e₁ e₂) (μ z)) i
        refine ⟨u', v', e', lab', W', o' + (1 + Expr.arity e₁), fr', ?_, hl, ?_, fun z => ⟨?_, ?_, ?_⟩⟩
        · have h := DiscAt.tensR (f := e₁) (lab := μ) hd
          refine (congrArg (fun r' => DiscAt σ e' lab' ρ (Expr.tensor e₁ e₂) μ (Step.tens_r :: y.2) W'
            (o' + (1 + Expr.arity e₁)) r') ?_).mp h
          exact (c1FrontLifts_tensor_right σ (C1Front.leg e₁) (c1FrontOf r e₂) ρ i).symm
        · change _ ∈ bodyFrontVarsOf wl leaf capV (q ++ [Step.tens_r]) (fr.drop (wl w)) r
          simpa using hm
        · exact (hT z).1.trans (hz z).1
        · refine (hT z).2.1.trans (Eq.trans ?_ (hz z).2.1)
          change c1FrontNums (c1FrontOf r e₂) (c1LocalOf r e₂ (μ z).2.2 _ _) i = _
          rw [c1LocalOf_tw_eq r e₂ (μ z).2.2 (tselDrop_frontOfNums _ _) _ (frontOfNums_letters _ _), hlen,
            numsAt_shift]
        · refine (hT z).2.2.trans (Eq.trans ?_ (hz z).2.2)
          change c1FrontTops (c1FrontOf r e₂) (c1LocalOf r e₂ (μ z).2.2 _ _) i = _
          rw [c1LocalOf_tw_eq r e₂ (μ z).2.2 (tselDrop_frontOfNums _ _) _ (frontOfNums_letters _ _), hlen,
            numsAt_shift]
  | .disc _ _, _, _, .coupon _, _, _, _, _, h, _, _, _ => h.elim
  | .disc _ _, _, _, .id _, _, _, _, _, h, _, _, _ => h.elim
  | .disc _ _, _, _, .read _, _, _, _, _, h, _, _, _ => h.elim
  | .disc _ _, _, _, .comp _ _, _, _, _, _, h, _, _, _ => h.elim
  | .leg _ _, _, _, .coupon _, _, _, _, _, h, _, _, _ => h.elim
  | .leg _ _, _, _, .id _, _, _, _, _, h, _, _, _ => h.elim
  | .leg _ _, _, _, .read _, _, _, _, _, h, _, _, _ => h.elim
  | .leg _ _, _, _, .comp _ _, _, _, _, _, h, _, _, _ => h.elim

end Hole

end SymPlGH.Paper.Section14Record
