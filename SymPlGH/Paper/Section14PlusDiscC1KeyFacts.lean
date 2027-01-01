module

public import SymPlGH.Paper.Section14PlusDiscC1KeyData
public import SymPlGH.Paper.Section14PlusDiscC1LocalOf

/-!
# The facts of a key of Rule 1 at the data read at the code of its body (Lemma 14.50, in the proof of Lemma 14.36)

At the data of a key of Rule 1 read at the code of its body (`c1KeyLam`, `c1KeyMuLam`, `c1KeyTop`, `c1KeyLab`):

* `c1TensorsAgree_c1KeyLab`, `c1KeyTop_eq`: where the right spine of the body and the composite carry the lists their
  arms force, the tensor products of the decoded arrangement compose and the list of the disc is the product of the
  list of the arrangement and of `Λ'` (the facts `htens` and `hk` of `c1Cond_iff_of_decode`);
* `c1LegLocEq`, `legLabsEq`: local labels with the same legs, and labels of a body with the same labels at its legs;
* `c1KeyDatum_eq`: **the local data of the key (the labels of `Λ'`, the legs and the last leg) agree** at labels with
  the same labels of `Λ'` and at the legs, and the same numbers of the front;
* `c1DecodeHyp_of_fibres`: the fact `C1DecodeHyp` where the local data agree at tuples with the same local label.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite (Body Disc)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Local labels with the same legs -/

section Legs

variable {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} {G : Type} {W A : Type}

/-- **Local labels with the same legs**: the same labels and numbers at every leg; the lists of the tensor products
and of the discs and the numbers of the discs are free. -/
def c1LegLocEq : ∀ {u v : List (Fin n)} (F : C1Front S u v), F.Local readers G → F.Local readers G → Prop
  | _, _, .disc _ _, _, _ => True
  | _, _, .leg _, lab, lab' => lab = lab'
  | _, _, .tensor F₁ F₂, lab, lab' => c1LegLocEq F₁ lab.2.1 lab'.2.1 ∧ c1LegLocEq F₂ lab.2.2 lab'.2.2

/-- Local labels with the same legs, read along an equality of arrangements. -/
theorem c1LegLocEq_cast {p q : Σ u v : List (Fin n), C1Front S u v} (h : p = q) (lab lab' : p.2.2.Local readers G) :
    c1LegLocEq q.2.2 (cast (congrArg (fun p : Σ u v : List (Fin n), C1Front S u v => p.2.2.Local readers G) h) lab)
        (cast (congrArg (fun p : Σ u v : List (Fin n), C1Front S u v => p.2.2.Local readers G) h) lab') ↔
      c1LegLocEq p.2.2 lab lab' := by
  subst h
  exact Iff.rfl

/-- **Labels of a body with the same labels at its legs**: at every leg of the body the labels of its factor agree,
and at the end of the body (or where the expression is no tensor product) all the labels agree. -/
def legLabsEq : Body W A → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e →
    Expr.Labels G readers e → Prop
  | .disc _ r, _, _, .tensor _ e₂, μ, μ' => legLabsEq r e₂ μ.2.2 μ'.2.2
  | .leg _ r, _, _, .tensor _ e₂, μ, μ' => μ.2.1 = μ'.2.1 ∧ legLabsEq r e₂ μ.2.2 μ'.2.2
  | _, _, _, _, μ, μ' => μ = μ'

/-- **The local labels of the arrangement of a body have the same legs** at labels with the same labels at the legs and
the same numbers of the front. -/
theorem c1LegLocEq_c1LocalOf : ∀ (b : Body W A) {u v : List (Fin n)} (e : Expr S u v) (μ μ' : Expr.Labels G readers e)
    (tw : TSel readers) (h : tw.letters = v), legLabsEq b e μ μ' →
      c1LegLocEq (c1FrontOf b e) (c1LocalOf b e μ tw h) (c1LocalOf b e μ' tw h)
  | .nil, _, _, _, _, _, _, _, hl => by
      subst hl
      rfl
  | .disc _ r, _, _, .tensor _ e₂, μ, μ', tw, h, hl =>
      ⟨trivial, c1LegLocEq_c1LocalOf r e₂ μ.2.2 μ'.2.2 _ _ hl⟩
  | .disc _ _, _, _, .coupon _, _, _, _, _, hl => by
      subst hl
      rfl
  | .disc _ _, _, _, .id _, _, _, _, _, hl => by
      subst hl
      rfl
  | .disc _ _, _, _, .read _, _, _, _, _, hl => by
      subst hl
      rfl
  | .disc _ _, _, _, .comp _ _, _, _, _, _, hl => by
      subst hl
      rfl
  | .leg _ r, _, _, .tensor _ e₂, μ, μ', tw, h, hl => by
      refine ⟨?_, c1LegLocEq_c1LocalOf r e₂ μ.2.2 μ'.2.2 _ _ hl.2⟩
      change (μ.2.1, tselTake tw h) = (μ'.2.1, tselTake tw h)
      rw [hl.1]
  | .leg _ _, _, _, .coupon _, _, _, _, _, hl => by
      subst hl
      rfl
  | .leg _ _, _, _, .id _, _, _, _, _, hl => by
      subst hl
      rfl
  | .leg _ _, _, _, .read _, _, _, _, _, hl => by
      subst hl
      rfl
  | .leg _ _, _, _, .comp _ _, _, _, _, _, hl => by
      subst hl
      rfl

end Legs

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

set_option hygiene false in
local notation "𝐈" => C1RItem S R.Perms readers H M.blocks
set_option hygiene false in
local notation "𝐓𝐥" => C1RTail S R.Perms readers

omit [Group H] in
/-- Constant lists and left blocks at the holes do not depend on the number of the first hole. -/
theorem setHolesF_const_shift (x : R.Perms × (Fin M.blocks → Option (Fin M.blocks))) :
    ∀ (m m' : ℕ) (rl : List 𝐈), setHolesF (fun _ => x) m rl = setHolesF (fun _ => x) m' rl
  | _, _, [] => rfl
  | m, m', .hole _ _ _ _ :: l => by
      simp only [setHolesF]
      rw [setHolesF_const_shift x (m + 1) (m' + 1) l]
  | m, m', .leg _ _ _ :: l => by
      simp only [setHolesF]
      rw [setHolesF_const_shift x m m' l]

/-- **Local labels of an arrangement of a code with the same legs have the same items with their holes erased and the
same last leg.** -/
theorem c1RItems_eq_of_legLocEq (ρ : H) : ∀ (l : List (ArrItem n)) (t : List (List (Fin n)))
    (lab lab' : (decodeArr S l t).2.2.Local readers R.Perms), c1LegLocEq (decodeArr S l t).2.2 lab lab' →
      eraseHoles (c1RItems (M := M) T hreaders ρ l t lab) = eraseHoles (c1RItems (M := M) T hreaders ρ l t lab') ∧
        c1RTailOf l t lab = c1RTailOf l t lab'
  | [], t, lab, lab', h => by
      subst h
      exact ⟨rfl, rfl⟩
  | .hole u v _ _ :: l, t, lab, lab', h => by
      obtain ⟨ih1, ih2⟩ := c1RItems_eq_of_legLocEq ρ l t lab.2.2 lab'.2.2 h.2
      refine ⟨?_, ih2⟩
      unfold eraseHoles at ih1 ⊢
      simp only [c1RItems, setHolesF]
      rw [setHolesF_const_shift (M := M) _ 1 0, setHolesF_const_shift (M := M) _ 1 0, ih1]
  | .leg ws _ :: l, t, lab, lab', h => by
      obtain ⟨ih1, ih2⟩ := c1RItems_eq_of_legLocEq ρ l t lab.2.2 lab'.2.2 h.2
      have h1 : lab.2.1 = lab'.2.1 := h.1
      refine ⟨?_, ih2⟩
      unfold eraseHoles at ih1 ⊢
      simp only [c1RItems, setHolesF]
      rw [h1, ih1]

/-- The tensor products of an arrangement compose, read along an equality of arrangements. -/
theorem c1TensorsAgree_cast (ρ : H) {p q : Σ u v : List (Fin n), C1Front S u v} (h : p = q)
    (lab : p.2.2.Local readers R.Perms) :
    c1TensorsAgree T act ρ q.2.2
        (cast (congrArg (fun p : Σ u v : List (Fin n), C1Front S u v => p.2.2.Local readers R.Perms) h) lab) ↔
      c1TensorsAgree T act ρ p.2.2 lab := by
  subst h
  exact Iff.rfl

variable {W A : Type} (hw : Disc W A → List (Fin n) × List (Fin n)) (lw : List W → List (Fin n)) (b : Body W A)
  {u w v : List (Fin n)} (eΛ : Expr S u w) (eb : Expr S w v) {a : ArrCode n} (harr : arrOf hw lw b eb = some a)

/-- **The tensor products of the decoded arrangement of a key compose** (the fact `htens` of `c1Cond_iff_of_decode`)
where the right spine of the body carries the lists its arms force. -/
theorem c1TensorsAgree_c1KeyLab (ρ : H) (μ : Expr.Labels R.Perms readers (Expr.comp eΛ eb)) (tw : TSel readers)
    (htw : tw.letters = v) (hs : tensorSpine T.σ act ρ eb μ.2.2) :
    c1TensorsAgree T act ρ (decodeArr S a.1 a.2).2.2 (c1KeyLab hw lw b eΛ eb harr μ tw htw) :=
  (c1TensorsAgree_cast T act ρ (arrOf_decode hw lw b eb harr).symm _).mpr
    (c1TensorsAgree_c1LocalOf T act ρ b eb μ.2.2 tw htw hs)

theorem c1KeyTop_eq_aux (ρ : H) (μ : Expr.Labels R.Perms readers (Expr.comp eΛ eb)) (tw : TSel readers)
    (htw : tw.letters = v) (hc : μ.1 = Expr.top eb μ.2.2 * act (nodeTwist T.σ w v ρ) (Expr.top eΛ μ.2.1))
    (q : Σ u v : List (Fin n), C1Front S u v) (hq : (⟨w, v, c1FrontOf b eb⟩ : Σ u v : List (Fin n), C1Front S u v) = q)
    (hs : w = q.1) :
    μ.1 = q.2.2.topList
        (cast (congrArg (fun p : Σ u v : List (Fin n), C1Front S u v => p.2.2.Local readers R.Perms) hq)
          (c1LocalOf b eb μ.2.2 tw htw)) *
      act (nodeTwist T.σ q.1 q.2.1 ρ) (Expr.top (castOut hs eΛ) (castOutLab hs eΛ μ.2.1)) := by
  subst hq
  change μ.1 = (c1FrontOf b eb).topList (c1LocalOf b eb μ.2.2 tw htw) * act (nodeTwist T.σ w v ρ) (Expr.top eΛ μ.2.1)
  rw [topList_c1LocalOf]
  exact hc

/-- **The list of a key of Rule 1 at the decoded arrangement** (the fact `hk` of `c1Cond_iff_of_decode`; the top
`g_Δ = g_{Δ₁} ⋯ g_{Δₘ} g_Λ`): where the composite carries `top eb · act t (top eΛ)`, the list of the key is the
product of the list of the decoded arrangement and of `Λ'` moved by the twist of the composite. -/
theorem c1KeyTop_eq (ρ : H) (μ : Expr.Labels R.Perms readers (Expr.comp eΛ eb)) (tw : TSel readers)
    (htw : tw.letters = v) (hc : μ.1 = Expr.top eb μ.2.2 * act (nodeTwist T.σ w v ρ) (Expr.top eΛ μ.2.1)) :
    c1KeyTop eΛ eb μ = (decodeArr S a.1 a.2).2.2.topList (c1KeyLab hw lw b eΛ eb harr μ tw htw) *
      act (nodeTwist T.σ (decodeArr S a.1 a.2).1 (decodeArr S a.1 a.2).2.1 ρ)
        (Expr.top (c1KeyLam hw lw b eΛ eb harr) (c1KeyMuLam hw lw b eΛ eb harr μ)) :=
  c1KeyTop_eq_aux T act b eΛ eb ρ μ tw htw hc _ (arrOf_decode hw lw b eb harr).symm (c1Key_src hw lw b eb harr)

/-- **The local data of a key agree** (the legs with their holes erased and the last leg) at labels with the same
labels at the legs of the body and at the same numbers of the front. -/
theorem c1KeyDatum_eq (ρ : H) (μ μ' : Expr.Labels R.Perms readers (Expr.comp eΛ eb)) (tw : TSel readers)
    (htw : tw.letters = v) (hl : legLabsEq b eb μ.2.2 μ'.2.2) :
    eraseHoles (c1RItems (M := M) T hreaders ρ a.1 a.2 (c1KeyLab hw lw b eΛ eb harr μ tw htw)) =
        eraseHoles (c1RItems (M := M) T hreaders ρ a.1 a.2 (c1KeyLab hw lw b eΛ eb harr μ' tw htw)) ∧
      c1RTailOf a.1 a.2 (c1KeyLab hw lw b eΛ eb harr μ tw htw) =
        c1RTailOf a.1 a.2 (c1KeyLab hw lw b eΛ eb harr μ' tw htw) :=
  c1RItems_eq_of_legLocEq T hreaders ρ a.1 a.2 _ _
    ((c1LegLocEq_cast (arrOf_decode hw lw b eb harr).symm _ _).mpr
      (c1LegLocEq_c1LocalOf b eb μ.2.2 μ'.2.2 tw htw hl))

/-! ## The decoding from the fibres of the local label -/

variable {Z : Type} (dom : Z → Prop) (l₀ : List (ArrItem n)) (t₀ : List (List (Fin n)))
  {u' : List (Fin n)} (Λ' : Expr S u' (decodeArr S l₀ t₀).1)
  (μΛ : Z → Expr.Labels R.Perms readers Λ') (lab : Z → (decodeArr S l₀ t₀).2.2.Local readers R.Perms)

/-- **The fact `C1DecodeHyp` from the fibres of the local label**: when the labels of `Λ'`, the items with their holes
erased and the last leg agree at two tuples of the domain with the same local label, they are functions of the local
label on the domain. -/
theorem c1DecodeHyp_of_fibres (ρ : H) {Λs : Type} (z₀ : Z) (loc : Z → Λs)
    (hf : ∀ z z', dom z → dom z' → loc z = loc z' →
      μΛ z = μΛ z' ∧
        eraseHoles (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z)) =
          eraseHoles (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab z')) ∧
        c1RTailOf l₀ t₀ (lab z) = c1RTailOf l₀ t₀ (lab z')) :
    ∃ (μΛF : Λs → Expr.Labels R.Perms readers Λ') (itemsL : Λs → List 𝐈) (tailL : Λs → 𝐓𝐥),
      C1DecodeHyp (M := M) T hreaders dom ρ l₀ t₀ Λ' μΛ lab loc μΛF itemsL tailL := by
  have hex : ∀ x : Λs, ∃ y : Z, (∃ z, dom z ∧ loc z = x) → dom y ∧ loc y = x := fun x => by
    by_cases h : ∃ z, dom z ∧ loc z = x
    · obtain ⟨z, hz, e⟩ := h
      exact ⟨z, fun _ => ⟨hz, e⟩⟩
    · exact ⟨z₀, fun h' => absurd h' h⟩
  choose pick hpick using hex
  refine ⟨fun x => μΛ (pick x), fun x => eraseHoles (c1RItems (M := M) T hreaders ρ l₀ t₀ (lab (pick x))),
    fun x => c1RTailOf l₀ t₀ (lab (pick x)), fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hpick (loc z) ⟨z, hz, rfl⟩
  exact hf z (pick (loc z)) hz h1 h2.symm

end Lifted

end SymPlGH.Paper.Section14Record
