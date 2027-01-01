module

public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitCodes
public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitPositions
public import SymPlGH.Even.Direct.Route.RouteKeyFibres
public import SymPlGH.Even.Direct.TurnValues
public import SymPlGH.Even.Direct.Route.RouteSelections
public import SymPlGH.Even.Direct.RouteCore.RouteCoreStripsLift
public import SymPlGH.Even.Direct.RowRootSupport
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftRootRow
public import SymPlGH.Evaluation.Odd.Record.Row.RowRootDefs
public import SymPlGH.Evaluation.Odd.Record.Row.RowLeafLabels

/-!
# The positions of the walk read from the root of the text

Lemmas 14.34, 14.36 and 14.37, read in the labelled frame of Lemmas 14.24 and 14.35.

At the root of the text the variables carry their leaves at the lifts (`liftLeaf`, read from the codes of a point of the
domain; `textLeaves_liftLeaf`):

* `leavesAt_liftLeaf`: the variables from the base `0` carry the stored lists of the occurrences of the root;
* `textStarts_liftLeaf`: **a reader variable starts at the slot of its code** (the starts of the reader legs);
* `turnValue_eq_lift`: **the value of the group word of a turn slot is the value of a free word of the leaves**.

With these, `routeRoot_visitPositions`: **the root reads its input at positions of the text**, and
`routeVisit_posCodeIn`, `routeVisit_posCodeOut`: **the codes of the input and output selected words of every node
reached by the walk from the root combine under the operation** (the hypotheses `hposIn` and `hposOut` of the supports
and output classes of the nodes), when the leaves read their output selections at the consistent labellings (`hout`),
the coupons carry positions, the other leaves are untwisted with coupons natural at every lift, and the root has a
family of consistent labellings reading its codes and the turns of the oracle at the values of the group words.

At the root itself (Section 12):

* `routeRoot_posLegs`, `routeRoot_labelled`: the reader legs of the labellings of the root are at positions, and its
  legs commute with the operation (the root of `rowVisits_labelled`);
* `routeRoot_listValue`: **the stored list of the root word is the slot permutation of the top label of the root**
  read from the codes;
* `routeRoot_top_iff`, `routeRoot_code_combine`, `routeRoot_topSlot_combine`: **the top list of the root is `1` exactly
  when the stored list of the root word fixes every slot** (the list of the root is `1` in `Z_*`), and the codes of the
  images of the slots under it combine, so they are label congruences; `routeRoot_rootLabels_iff`: the list fixes every
  slot exactly when every label of the root (`rootLabels`) is the label of its slot;
* `routeVisit_legs_congruent`: **the legs of every node reached by the walk are label congruences** (the codes of
  its variables and the slots of the letters of its input selection, `legValue`);
* `routeRoot_supp_iff`, `routeSupport_iff_root`: the support of the root at a column is that of the row of the labelling
  of the point, and **the support of the record of the text is the support of the root at the reading block with the
  root list `1`** (`LiftedLetters.twRecord_ne_zero_iff_row`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The free words of the turn slots -/

section TurnWords

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {H : Type} [Fintype H]

variable (H) in
/-- **The free word of a turn slot**: the product of its member and its decorations (`turnValue`) read on the free
group of the variables. -/
def turnWord (base : List GroupWordNode) (P : DecoProgram) (data : List (SlotDatum RT)) (m : ℕ) : FreeGroup ℕ :=
  groupWordValue (productWords base (turnEntries H base P data)).1 FreeGroup.of
    ((productWords base (turnEntries H base P data)).2.getD m 0)

/-- **The value of the group word of a turn slot is the value of its free word at the stored lists of the leaves.** -/
theorem turnValue_eq_lift (τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))) (base : List GroupWordNode) (P : DecoProgram)
    (data : List (SlotDatum RT)) (leaf : ℕ → RT.Perms × H) (m : ℕ) :
    turnValue H τ base P data leaf m =
      FreeGroup.lift (fun j => twSlotList τ (leaf j).1 (leaf j).2) (turnWord H base P data m) := by
  unfold turnValue liftValue turnWord
  rw [map_groupWordValue]
  congr 1

end TurnWords

/-! ## The leaves of the root of the text -/

section Leaves

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (outP : CExpr R.signature → H)
  (houtP : ∀ (g : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {qs : List ℕ},
    CExpr.expandVars X ws g = some (E, qs) → outP g = wordPerm T.σ E.2.1)
  {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) {d : ℕ} (code : R'.Perms ↪ Fin d)

/-- **The variables from the base `0` carry the stored lists of the occurrences of the root** at the leaves read from
the codes. -/
theorem leavesAt_liftLeaf {Z : Type} (D : Z → Prop) (y : Z → List (Fin d)) :
    LeavesAt T code outP (fun z => liftLeaf T code outP c (y z)) D c 1 y 0 := by
  intro z _ i k ρ' hi
  rw [Nat.zero_add]
  show liftLeaf T code outP c (y z) i = _
  unfold liftLeaf
  rw [hi]

/-- **The kind of a coordinate at the lifts is its kind as a coordinate of the expression.** -/
theorem kindAt_val_eq_liftKindAt (ρ : H) (E : OExpr R.signature [] [])
    (j : Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity E)) :
    T.kindAt ρ E j = T.liftKindAt ρ E j := by
  unfold LiftedLetters.kindAt LiftedLetters.liftKindAt
  rw [List.getD_eq_getElem _ _ (by rw [T.length_liftKinds]; exact j.isLt)]
  rfl

/-- **A reader variable starts at the slot of its code** (Lemma 13.27, Lemma 14.35): at a point of the domain of
the text decoding into codes, the start of the reader variable of a coordinate of the kind of a reader is the slot of
the letter numbered by the code of the variable. -/
theorem textStarts_liftLeaf [R'.PrincipalReaders] {laws : R'.Laws} {q : ℕ} (hq : R'.slotWidth ≤ q) (Φ : Finset R'.sorts)
    (τ : H → Equiv.Perm (Σ s, Fin (R'.slots s)))
    (tw : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → H)
    (π : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → Equiv.Perm R'.sorts)
    (hτπ : ∀ f x, (τ (tw f) x).1 = π f x.1) (hπ : ∀ f s, π f s ∈ Φ ↔ s ∈ Φ)
    (G : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → Set R'.Perms)
    (hΦ : ∀ r, R'.letterSort (T.rdLetter e (CExpr.selectOf X ws hE) r) ∈ Φ) (words : List GroupWordNode)
    (dflt : (s : Fin (Fintype.card (T.RdVar e (CExpr.selectOf X ws hE)))) →
      Fin (R'.slots (R'.sortFrameSort Φ (R'.sortFrameCode Φ _ (hΦ s)))))
    (D : (Fin (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) → Fin q) → Prop)
    (cz : (Fin (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) → Fin q) → Fin ps.length → Fin d)
    (hdec : ∀ z, D z → Decodes (T.textWidth laws hq e (CExpr.selectOf X ws hE))
      (fun j => (RecordCodeLegs.ofSlots R' hq laws).kindBlocks code
        (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex) (cz z) z)
    (hz : ∀ z, D z → T.TextDomain laws hq e (CExpr.selectOf X ws hE) Φ τ tw π hτπ hπ G hΦ words z) :
    ∀ i, i < ps.length → ∀ x, T.kindAt 1 e (ps.getD i 0) = .reader x →
      ∃ r : Fin (Fintype.card (T.RdVar e (CExpr.selectOf X ws hE))), ∀ z, D z →
        ∃ is : Fin (R'.readerCount x), ((List.ofFn (cz z))[i]?).map Fin.val = some is.val ∧
          T.textStart laws hq e (CExpr.selectOf X ws hE) Φ τ tw π hτπ hπ G hΦ words dflt z r =
            ⟨R'.letterSort x, R'.readerSlot x is⟩ := by
  intro i hi x hx
  have hsel : ((CExpr.selectOf X ws hE ⟨i, hi⟩ : Fin _) : ℕ) = ps.getD i 0 := by
    rw [CExpr.selectOf_apply, List.get_eq_getElem, List.getD_eq_getElem]
  have hk : T.liftKindAt 1 e (CExpr.selectOf X ws hE ⟨i, hi⟩) = .reader x := by
    rw [← kindAt_val_eq_liftKindAt, hsel]
    exact hx
  obtain ⟨r, hri, hrx⟩ : ∃ r : Fin (Fintype.card (T.RdVar e (CExpr.selectOf X ws hE))),
      T.rdIdx e (CExpr.selectOf X ws hE) r = ⟨i, hi⟩ ∧ T.rdLetter e (CExpr.selectOf X ws hE) r = x := by
    have hri : T.rdIdx e (CExpr.selectOf X ws hE) (Fintype.equivFin _ ⟨⟨i, hi⟩, x, hk⟩) = ⟨i, hi⟩ := by
      unfold LiftedLetters.rdIdx
      rw [Equiv.symm_apply_apply]
    refine ⟨_, hri, ?_⟩
    have h1 := T.liftKindAt_rdIdx e (CExpr.selectOf X ws hE) (Fintype.equivFin _ ⟨⟨i, hi⟩, x, hk⟩)
    rw [hri] at h1
    exact (LabShape.reader.inj (hk.symm.trans h1)).symm
  subst hrx
  refine ⟨r, fun z hz' => ?_⟩
  obtain ⟨⟨lists, pos, hR, -, -⟩, -, -⟩ := hz z hz'
  obtain ⟨is, hc, hst⟩ := T.textStart_of_decodes laws hq e (CExpr.selectOf X ws hE) Φ τ tw π hτπ hπ G hΦ words dflt hR
    code (hdec z hz') r
  refine ⟨is, ?_, hst⟩
  rw [List.getElem?_ofFn, dite_eq_left hi, Option.map_some, ← hc, hri]

end Leaves

/-! ## The coupons of the expressions forced by a law -/

section Forced

variable {n : ℕ} {S : CouponSignature n} {good : Fin S.coupons → Prop}

/-- **Every coupon of an expression forced by a law of the coupons satisfies the law.** -/
theorem couponsAll_of_forcedBy : ∀ {u v : List (Fin n)} (e : OExpr S u v), ForcedBy good e → CouponsAll good e
  | _, _, .coupon _, h => h
  | _, _, .id _, _ => trivial
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => ⟨couponsAll_of_forcedBy f h.1, couponsAll_of_forcedBy g h.2⟩
  | _, _, .tensor f g, h => ⟨couponsAll_of_forcedBy f h.1, couponsAll_of_forcedBy g h.2⟩

/-- A read layer has no coupon. -/
theorem couponsAll_of_isReadLayer : ∀ {u v : List (Fin n)} (e : OExpr S u v),
    SymPlGH.Evaluation.Odd.Record.Expr.IsReadLayer e → CouponsAll good e
  | _, _, .coupon _, h => h.elim
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .comp _ _, h => h.elim
  | _, _, .tensor f g, h => ⟨couponsAll_of_isReadLayer f h.1, couponsAll_of_isReadLayer g h.2⟩

/-- **Every coupon of an expression forced by a law up to read layers satisfies the law** (the hypothesis `hnat` of
the leaves at the lifts, the law being naturality at every lift). -/
theorem couponsAll_of_forcedRBy : ∀ {u v : List (Fin n)} (e : OExpr S u v), ForcedRBy good e → CouponsAll good e
  | _, _, .coupon _, h => h
  | _, _, .id _, _ => trivial
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => by
      rcases h with ⟨hf, hg⟩ | ⟨hf, hg⟩ | ⟨hf, hg⟩
      · exact ⟨couponsAll_of_forcedRBy f hf, couponsAll_of_forcedRBy g hg⟩
      · exact ⟨couponsAll_of_forcedBy f hf, couponsAll_of_isReadLayer g hg⟩
      · exact ⟨couponsAll_of_isReadLayer f hf, couponsAll_of_forcedBy g hg⟩
  | _, _, .tensor f g, h => ⟨couponsAll_of_forcedRBy f h.1, couponsAll_of_forcedRBy g h.2⟩

end Forced

/-! ## The coupons carry positions -/

section Coupons

variable {L : ExactFieldPresentation} (R : RecordDatum L) (hpos : ∀ a, 0 < R.readerCount a) {K : ℕ}

/-- **The kinds of the words of a coupon keep the sorts of the letters they move** (Lemma 14.34): a passage
`[a, b] → [c, a]` whose new letter has as many slots as the old one gives the new letter the sort of the old one, and a
retyping `[x] → [c]` keeps the sort of its letter. -/
def KindSorts : List (Fin R.letters) → List (Fin R.letters) → Prop
  | [a, b], [c, a'] => a' = a → R.readerCount c = R.readerCount b → R.letterSort c = R.letterSort b
  | [x], [c] => R.letterSort c = R.letterSort x
  | _, _ => True

/-- The positions of the first slots of a word: fixed global slots. -/
def firstSlotPos : List (Fin R.letters) → List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s)))
  | [] => []
  | a :: w => (1, .inr ⟨R.letterSort a, R.readerSlot a ⟨0, hpos a⟩⟩) :: firstSlotPos w

/-- **The positions of the output selected word by kind** (`kindOutSel`): at a passage the positions of the input
exchanged, at a retyping the position of the input, at every other coupon the first slots of the output word. -/
def kindOutPos : List (Fin R.letters) → List (Fin R.letters) → List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s))) →
    List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s)))
  | [a, b], [c, a'], pd =>
      if a' = a ∧ R.readerCount c = R.readerCount b then pd.reverse else firstSlotPos R hpos [c, a']
  | [_], [_], pd => pd
  | _, v, _ => firstSlotPos R hpos v

variable {R hpos} (V : FreeGroup ℕ →* Equiv.Perm (Σ s, Fin (R.slots s))) (st : Fin K → Σ s, Fin (R.slots s))

/-- **The first slots of a word are at fixed positions.** -/
theorem selPositions_firstSlotSel : ∀ w : List (Fin R.letters),
    SelPositions V st (firstSlotSel R hpos w) (firstSlotPos R hpos w)
  | [] => List.Forall₂.nil
  | a :: w => List.Forall₂.cons (by rw [map_one]; rfl) (selPositions_firstSlotSel w)

/-- At every other coupon the output by kind is the first slots of the output word. -/
theorem kindOutSel_of_other {u v : List (Fin R.letters)} (su : SelWord R)
    (hA : ∀ a b c a', ¬ (u = [a, b] ∧ v = [c, a'])) (hB : ∀ x c, ¬ (u = [x] ∧ v = [c])) :
    kindOutSel R hpos u v su = firstSlotSel R hpos v := by
  unfold kindOutSel
  split
  · exact absurd ⟨rfl, rfl⟩ (hA _ _ _ _)
  · exact absurd ⟨rfl, rfl⟩ (hB _ _)
  · rfl

/-- At every other coupon the positions of the output by kind are the first slots of the output word. -/
theorem kindOutPos_of_other {u v : List (Fin R.letters)} (pd : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s))))
    (hA : ∀ a b c a', ¬ (u = [a, b] ∧ v = [c, a'])) (hB : ∀ x c, ¬ (u = [x] ∧ v = [c])) :
    kindOutPos R hpos u v pd = firstSlotPos R hpos v := by
  unfold kindOutPos
  split
  · exact absurd ⟨rfl, rfl⟩ (hA _ _ _ _)
  · exact absurd ⟨rfl, rfl⟩ (hB _ _)
  · rfl

/-- **The output selected word by kind is at the positions of the output by kind** (Lemmas 14.34 and 14.37) when the
kinds of the words keep the sorts of the letters they move: a passage moves the slot of its old letter to its new
letter of the same sort, a retyping keeps the slot of its letter, and first slots are fixed. -/
theorem selPositions_kindOutSel [R.PrincipalReaders] {u v : List (Fin R.letters)} (hk : KindSorts R u v)
    {su : SelWord R} (hsu : su.letters = u) {pd : List (FreeGroup ℕ × (Fin K ⊕ Σ s, Fin (R.slots s)))}
    (h : SelPositions V st su pd) :
    SelPositions V st (kindOutSel R hpos u v su) (kindOutPos R hpos u v pd) := by
  by_cases hA : ∃ a b c a', u = [a, b] ∧ v = [c, a']
  · obtain ⟨a, b, c, a', rfl, rfl⟩ := hA
    change SelPositions V st (if a' = a ∧ R.readerCount c = R.readerCount b then swapSel c su
        else firstSlotSel R hpos [c, a'])
      (if a' = a ∧ R.readerCount c = R.readerCount b then pd.reverse else firstSlotPos R hpos [c, a'])
    split_ifs with hc
    · obtain ⟨rfl, hcount⟩ := hc
      have hsort : R.letterSort c = R.letterSort b := hk rfl hcount
      match su, hsu, pd, h with
      | [s₀, ⟨b₀, j⟩], hsu, [p₀, p₁], .cons h₀ (.cons h₁ .nil) =>
        simp only [SelWord.letters, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsu
        obtain ⟨-, rfl⟩ := hsu
        have hlt : j.val < R.readerCount c := by
          rw [hcount]
          exact j.isLt
        change SelPositions V st (if h : j.val < R.readerCount c then [⟨c, ⟨j.val, h⟩⟩, s₀] else []) [p₁, p₀]
        rw [dite_eq_left hlt]
        refine List.Forall₂.cons (Eq.trans ?_ h₁) (List.Forall₂.cons h₀ List.Forall₂.nil)
        exact Sigma.ext hsort ((Fin.heq_ext_iff (congrArg R.slots hsort)).mpr
          (by simp only [RecordDatum.readerSlot_val]))
    · exact selPositions_firstSlotSel V st _
  · by_cases hB : ∃ x c, u = [x] ∧ v = [c]
    · obtain ⟨x, c, rfl, rfl⟩ := hB
      have hsort : R.letterSort c = R.letterSort x := hk
      match su, hsu, pd, h with
      | [⟨x₀, i⟩], hsu, [p₀], .cons h₀ .nil =>
        simp only [SelWord.letters, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsu
        subst hsu
        have hlt : i.val < R.readerCount c := lt_of_lt_of_eq i.isLt
          ((R.readerCount_eq_slots _).trans ((congrArg R.slots hsort).symm.trans (R.readerCount_eq_slots c).symm))
        change SelPositions V st (if h : i.val < R.readerCount c then [⟨c, ⟨i.val, h⟩⟩]
          else firstSlotSel R hpos [c]) [p₀]
        rw [dite_eq_left hlt]
        refine List.Forall₂.cons (Eq.trans ?_ h₀) List.Forall₂.nil
        exact Sigma.ext hsort ((Fin.heq_ext_iff (congrArg R.slots hsort)).mpr
          (by simp only [RecordDatum.readerSlot_val]))
    · have hA' : ∀ a b c a', ¬ (u = [a, b] ∧ v = [c, a']) := fun a b c a' h => hA ⟨a, b, c, a', h⟩
      have hB' : ∀ x c, ¬ (u = [x] ∧ v = [c]) := fun x c h => hB ⟨x, c, h⟩
      rw [kindOutSel_of_other su hA' hB', kindOutPos_of_other pd hA' hB']
      exact selPositions_firstSlotSel V st v

end Coupons

/-! ## The coupons of the lifts output by kind -/

section CouponPositions

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  (T : LiftedLetters RT n H) {readers : Fin n → ℕ} (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (hunlo : ∀ l a, un (T.lo l a) = a)
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K} (I : T.CouponImage mat)
  (hpos : ∀ a, 0 < RT.readerCount a) (τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))) {Z : Type}
  (leafV : Z → ℕ → RT.Perms × H) {K : ℕ} (st : Z → Fin K → Σ s, Fin (RT.slots s)) (D : Z → Prop)

include hunlo in
/-- **The coupons of the lifts output by kind carry positions** (Lemmas 14.34 and 14.37): when the kinds of the words
of the typed coupon of a coupon at a lift keep the sorts of the letters they move, the output of the coupon at the
lift, the output by kind of its typed coupon on the typed selected word of the input (`couponOutLOf_spec`), is at the
positions of the output by kind (`selPositions_kindOutSel`). -/
theorem posNodes_coupon_kindOut [RT.PrincipalReaders] (ρ : H) (k : Fin S.coupons)
    (hkinds : KindSorts RT (RT.signature.input (I.coupon ρ k)) (RT.signature.output (I.coupon ρ k)))
    (ℓ : Z → SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S) k)) :
    PosNodes T hreaders (couponOutLOf T readers hreaders un hun I (kindCouponOut RT hpos)) τ leafV st D ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) ℓ := by
  intro tu pd hin
  refine ⟨kindOutPos RT hpos (RT.signature.input (I.coupon ρ k)) (RT.signature.output (I.coupon ρ k)) pd,
    fun z hz => ?_⟩
  obtain ⟨hl, hp⟩ := hin z hz
  rw [← couponOutLOf_spec T readers hreaders un hun I (kindCouponOut RT hpos) hunlo (kindCouponOut_letters RT hpos) ρ k
    (ℓ z) (tu z) hl]
  exact selPositions_kindOutSel (listValue τ leafV z) (st z) hkinds
    ((T.letters_selWord readers hreaders (tu z) _ hl).trans (I.input ρ k).symm) hp

end CouponPositions

/-! ## The codes of the positions at the nodes of the walk -/

section Visits

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H] [R'.PrincipalReaders]
  (T : LiftedLetters R' R.letters H) (laws : R'.Laws) (M : MoritaLines R' laws)
  (mat : ∀ k, Matrix (WordIdx T.dim (R.signature.output k)) (WordIdx T.dim (R.signature.input k)) L.K)
  (A : H → Matrix R'.Reg R'.Reg L.K) (act : H → R'.Perms → R'.Perms) {readers : Fin R.letters → ℕ}
  (hreaders : ∀ l a, R'.readerCount (T.lo l a) = readers a) (hpos : ∀ a, 0 < readers a)
  (hcount : ∀ x, 0 < R'.readerCount x) {q d : ℕ} (hq : R'.slotWidth ≤ q) (code : R'.Perms ↪ Fin d)
  (hr : ∀ a, R'.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d) {τ : H → Equiv.Perm (Σ s, Fin (R'.slots s))}
  (hτ : SlotTwist T A act readers hreaders τ) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (wp : CExpr R.signature → List ℕ) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg R')
  (inProgram outP : CExpr R.signature → H)
  (hinP : ∀ (c : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
  (houtP : ∀ (c : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
  {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (Φ : Finset R'.sorts)
  (π : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → Equiv.Perm R'.sorts)
  (hτπ : ∀ f x, (τ (occTwist T X ws outP hE M f) x).1 = π f x.1) (hπ : ∀ f s, π f s ∈ Φ ↔ s ∈ Φ)
  (G : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → Set R'.Perms)
  (hΦ : ∀ r, R'.letterSort (T.rdLetter e (CExpr.selectOf X ws hE) r) ∈ Φ) (words : List GroupWordNode)
  (hΦall : ∀ x, R'.letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ) {op : Fin q → Fin q → Fin q → Fin q}
  (hop : TwistOperation (R'.sortFrame hq Φ) op)
  (closed : hop.Closed (T.textLayout laws hq e (CExpr.selectOf X ws hE) Φ τ (occTwist T X ws outP hE M) π hτπ hπ G hΦ
    words))
  (dflt : (s : Fin (Fintype.card (T.RdVar e (CExpr.selectOf X ws hE)))) →
    Fin (R'.slots (R'.sortFrameSort Φ (R'.sortFrameCode Φ _ (hΦ s)))))

set_option hygiene false in
/-- The tuples of the text. -/
local notation "𝒵" => Fin (∑ j, LiftedLetters.textWidth T laws hq e (CExpr.selectOf X ws hE) j) → Fin q

variable (D : 𝒵 → Prop) (hD : PreservesRelation op D)
  (hDt : ∀ z, D z → T.TextDomain laws hq e (CExpr.selectOf X ws hE) Φ τ (occTwist T X ws outP hE M) π hτπ hπ G hΦ
    words z)
  (cz : 𝒵 → Fin ps.length → Fin d)
  (hdec : ∀ z, D z → Decodes (T.textWidth laws hq e (CExpr.selectOf X ws hE))
    (fun j => (RecordCodeLegs.ofSlots R' hq laws).kindBlocks code
      (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex) (cz z) z)

set_option hygiene false in
/-- The leaves of the root read from the codes. -/
local notation "𝓁" => fun z => liftLeaf T code outP c (List.ofFn (cz z))
set_option hygiene false in
/-- The starts of the reader variables of the text. -/
local notation "𝓈" =>
  LiftedLetters.textStart T laws hq e (CExpr.selectOf X ws hE) Φ τ (occTwist T X ws outP hE M) π hτπ hπ G hΦ words dflt

variable (AL : 𝒵 → LiftSelAlg R.letters readers R'.Perms H (T.moveSel readers hreaders))
  (HoutL : (z : 𝒵) → CExpr R.signature → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
  (couponOutL : H → Fin R.signature.coupons → R'.Perms → TSel readers → TSel readers)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R.signature.input k →
    (couponOutL ρ k g tu).letters = R.signature.output k)
  (O : 𝒵 → ℕ → Asel.Sel) (Qo : CExpr R.signature → Asel.Sel → Prop)
  (Q : (z : 𝒵) → H → CExpr R.signature → List (Fin d) → ℕ → (AL z).Sel → Prop)
  (hQc : ∀ z, D z → ∀ (ρ : H) (f g : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel),
    Q z ρ (.comp f g) y off σ → Q z ρ f (y.take (nVars f)) off σ ∧
      Q z ρ g (y.drop (nVars f)) (off + nWord f)
        (outOL code act inProgram outP ws (AL z) (HoutL z) f (y.take (nVars f)) off ρ σ))
  (hQt : ∀ z, D z → ∀ (ρ : H) (f g : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel),
    Q z ρ (.tensor f g) y off σ →
      Q z (permLift (outP g) ρ) f (y.take (nVars f)) off ((AL z).move (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
        (permLift (inProgram f) (permLift (outP g) ρ)) ((AL z).take (inLen ws f) σ)) ∧
      Q z ρ g (y.drop (nVars f)) (off + nWord f) ((AL z).drop (inLen ws f) σ))
  (hQ1 : ∀ z, D z → ∀ (ρ : H) (c : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel),
    Q z ρ c y off σ → Q z ρ c y off ((AL z).move 1 (permLift (inProgram c) ρ) σ))
  (hact1 : ∀ t, act t 1 = 1)
  (hwb : ∀ c : CExpr R.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2)
  (hout : ∀ z, D z → ∀ c : CExpr R.signature, IsLeafC c → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (y : List (Fin d)) (off : ℕ) (σ : (AL z).Sel)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R'.Perms readers E.2.2), Q z ρ c y off σ →
      R'.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps y → OracleFits wp Asel (O z) Qo c off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr Asel (O z) c off) →
      ((AL z).den σ).map Sigma.fst = E.1 →
      (AL z).den (HoutL z c y off ρ σ) = T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ ((AL z).den σ))
  (hcoup : ∀ (ρ : H) (k : Fin R.signature.coupons)
    (ℓ : 𝒵 → SymPlGH.Evaluation.Odd.Record.Expr.Labels R'.Perms readers
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature) k)), CExpr.CouponOccurs X ws c k →
    PosNodes T hreaders couponOutL τ 𝓁 𝓈 D ρ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) ℓ)
  (hnat : ∀ c : CExpr R.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R.signature u v}
    {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → CouponsAll (NaturalAll T A laws mat) E.2.2)
  (hunt : ∀ c : CExpr R.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R.signature u v}
    {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → SymPlGH.Evaluation.Odd.Record.Expr.Untwisted T.σ E.2.2)
  (off₀ : ℕ) (σ₀ : ∀ z, (AL z).Sel) (hQ₀ : ∀ z, D z → Q z 1 c (List.ofFn (cz z)) off₀ (σ₀ z))
  (hden₀ : ∀ z, D z → ((AL z).den (σ₀ z)).map Sigma.fst = [])
  (hfit₀ : ∀ z, D z → OracleFits wp Asel (O z) Qo c off₀)
  (ℓ₀ : 𝒵 → SymPlGH.Evaluation.Odd.Record.Expr.Labels R'.Perms readers e)
  (hℓ₀ : ∀ z, D z → R'.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 e (ℓ₀ z) ∧
    Agrees code hrL e (ℓ₀ z) ps (List.ofFn (cz z)) ∧
    Agrees code hrL e (ℓ₀ z) (wordCoords ws X wp c) (oracleTurns hr Asel (O z) c off₀))
  (sv : ℕ → ℕ) (Wm : ℕ → FreeGroup ℕ) (lit : ℕ → Option (Σ a : Fin R'.letters, Fin (R'.readerCount a)))
  (refOK : ℕ → Prop)
  (htv : ∀ z, D z → TurnValuesAtK refOK (fun j => T.kindAt 1 e j) (wordCoords ws X wp c) ps sv
    (fun m => listValue τ 𝓁 z (Wm m)) lit (List.ofFn (cz z)) (oracleTurns hr Asel (O z) c off₀))
  (hrail : ∀ m (hm : m < (wordCoords ws X wp c).length), lit m = none → ¬ refOK m →
    ∃ p : FreeGroup ℕ × (Fin (Fintype.card (T.RdVar e (CExpr.selectOf X ws hE))) ⊕ Σ s, Fin (R'.slots s)),
      ∀ z, D z → ∀ (t : Fin d) (x : Fin R'.letters) (i : Fin (R'.readerCount x)),
        (oracleTurns hr Asel (O z) c off₀)[m]? = some t → T.kindAt 1 e (wordCoords ws X wp c)[m] = .reader x →
          t.val = i.val → (⟨R'.letterSort x, R'.readerSlot x i⟩ : Σ s, Fin (R'.slots s)) =
            listValue τ 𝓁 z p.1 (p.2.elim (𝓈 z) id))
  (hcover : ∀ j, j < SymPlGH.Evaluation.Odd.Record.Expr.arity e →
    (j ∈ ps ∨ j ∈ wordCoords ws X wp c) ∨ T.FreeCoord laws mat A 1 e j)
  (carries : Fin R.signature.coupons → Bool) (island : CExpr R.signature → Bool)

include hcount hDt hdec hℓ₀ htv hrail hcover in
/-- **The reader legs of the labellings of the root are at positions** (Lemmas 14.24, 14.36 and 14.37): the
family of consistent labellings of the root reading its codes and the turns of the oracle at the values of the group
words (`posLegs_of_turnValues`): a coordinate fixed by consistency is no reader
(`LiftedLetters.kindAt_eq_perm_of_freeCoord`), and a reader variable starts at the slot of its code
(`textStarts_liftLeaf`). -/
theorem routeRoot_posLegs : PosLegs T code hrL τ 𝓁 𝓈 D 1 e ℓ₀ := by
  refine posLegs_of_turnValues hcount ℓ₀ ps (wordCoords ws X wp c) (fun z => List.ofFn (cz z))
    (fun z => oracleTurns hr Asel (O z) c off₀) sv Wm lit refOK (fun z hz => (hℓ₀ z hz).2.1)
    (fun z hz => (hℓ₀ z hz).2.2) htv hrail (fun j hj x hx => (hcover j hj).resolve_right fun hf => ?_)
    (textStarts_liftLeaf T X ws hE code hq Φ τ (occTwist T X ws outP hE M) π hτπ hπ G hΦ words dflt D cz hdec hDt)
  rw [T.kindAt_eq_perm_of_freeCoord 1 e j hf] at hx
  cases hx

include hcount hτ hinP houtP hDt hdec couponLetters hact1 hcoup hnat hunt hQ₀ hden₀ hfit₀ hℓ₀ htv hrail hcover in
/-- **The root of the walk reads its input at positions of the text**
(Lemmas 14.24, 14.34, 14.36 and 14.37): its input is
empty, the variables from the base `0` carry the stored lists of the occurrences of the root
(`leavesAt_liftLeaf`), and the family of consistent labellings of the root reading its codes and the turns of the oracle
has its reader legs at positions (`routeRoot_posLegs`), so its nodes keep positions when its leaves do
(`posFrame_of_posLegs`, `leafPosNodes`). -/
theorem routeRoot_visitPositions :
    VisitPositions T hreaders inProgram X ws AL τ 𝓁 𝓈 D Q
      (fun ρ c' y off vb => PosFrame laws T hreaders mat A act code hr hrL X ws wp Asel O Qo D couponOutL τ 𝓁 𝓈
        outP ρ c' y off vb)
      ⟨c, off₀, 1, fun z => List.ofFn (cz z), σ₀⟩ := by
  refine visitPositions_root T hreaders inProgram X ws AL τ _ _ D Q _ hE hQ₀ (vb := 0) ?_ hden₀
  refine posFrame_of_posLegs hτ couponLetters hinP houtP (leafTop_eq_one T act X ws hact1 hnat)
    (fun c' hc hk E' _ hE' => wordPerm_eq_of_untwisted E'.2.2 (hunt c' hc hk hE'))
    (leafPosNodes T hreaders code hrL act outP X ws couponOutL τ _ _ D hτ hact1 hnat hunt)
    (fun k hk ρ ℓ => hcoup ρ k ℓ hk) (leavesAt_liftLeaf T outP code D _) hfit₀ hE ℓ₀ hℓ₀
    (routeRoot_posLegs T laws M mat A act hcount hq code hr hrL X ws wp Asel outP hE Φ π hτπ hπ G hΦ words dflt D hDt
      cz hdec O off₀ ℓ₀ hℓ₀ sv Wm lit refOK htv hrail hcover)

include hcount hDt hdec hℓ₀ htv hrail hcover hτ houtP hτΦ hD closed hΦall hwb dflt in
/-- **The family of labellings of the root has legs commuting with the operation** (Lemmas 13.27 and 14.36; the root
of `rowVisits_labelled`): its variables copy the blocks of their codes in the tuple (`hdec`), and its turn
coordinates, readers by the turn values (`htv`), are at positions (`routeRoot_posLegs`) whose codes combine on the
domain read by the layout of the text at the leaves (`LiftedLetters.slotCode_combine`, `textLeaves_liftLeaf`). -/
theorem routeRoot_labelled :
    (⟨c, off₀, 1, fun z => List.ofFn (cz z), σ₀⟩ : RowVisit R.signature H 𝒵 (fun z => (AL z).Sel) d).Labelled T mat A
      act (RecordCodeLegs.ofSlots R' hq laws) code hr hrL op X ws wp Asel O AL D := by
  unfold RowVisit.Labelled NodeLabelled
  refine ⟨⟨[], [], e⟩, ps, hE, ℓ₀, hℓ₀, ?_⟩
  refine T.commutingLegs_of_agrees (RecordCodeLegs.ofSlots R' hq laws) code hrL mat A op 1 e ps
    (wordCoords ws X wp c) D ℓ₀ (fun z => List.ofFn (cz z)) (fun z => oracleTurns hr Asel (O z) c off₀)
    (fun z hz => ⟨(hℓ₀ z hz).2.1, (hℓ₀ z hz).2.2⟩) (fun j hj hf => (hcover j hj).resolve_right hf) ?_ ?_
  · -- the variables copy the blocks of their codes
    intro i hi
    have hk : T.kindAt 1 e ps[i] = SymPlGH.Evaluation.Odd.Record.Expr.kindShape
        (T.liftKindAt 1 e (CExpr.selectOf X ws hE ⟨i, hi⟩)).kindIndex := by
      rw [T.kindShape_kindIndex_liftKindAt, ← kindAt_val_eq_liftKindAt, CExpr.selectOf_apply, List.get_eq_getElem]
    rw [hk]
    refine ⟨fun k => finSigmaFinEquiv ⟨⟨i, hi⟩, k⟩, fun z hz => ⟨cz z ⟨i, hi⟩, ?_, hdec z hz ⟨i, hi⟩⟩⟩
    simp [hi]
  · -- the turn coordinates are readers at positions
    intro m hm
    have hj : (wordCoords ws X wp c)[m] < SymPlGH.Evaluation.Odd.Record.Expr.arity e :=
      wordCoords_lt ws hwb c hE _ (List.getElem_mem hm)
    obtain ⟨κ, hκ⟩ : ∃ κ, T.kindAt 1 e (wordCoords ws X wp c)[m] = SymPlGH.Evaluation.Odd.Record.Expr.kindShape κ :=
      ⟨_, (kindAt_val_eq_liftKindAt T 1 e ⟨_, hj⟩).trans (T.kindShape_kindIndex_liftKindAt 1 e ⟨_, hj⟩).symm⟩
    -- the turn at a point of the domain is a reader label
    have hturn : ∀ z, D z → ∃ x, T.kindAt 1 e (wordCoords ws X wp c)[m] = .reader x := fun z hz => by
      obtain ⟨-, x, -, -, hk, -⟩ := (htv z hz).2 m hm
      exact ⟨x, hk⟩
    rcases Fin.eq_zero_or_eq_succ κ with rfl | ⟨x, rfl⟩
    · simp only [SymPlGH.Evaluation.Odd.Record.Expr.kindShape_zero] at hκ
      rw [hκ]
      refine ⟨fun _ => (RecordCodeLegs.ofSlots R' hq laws).resBlock 1, fun z₁ _ _ d₁ _ _ => ?_, fun z hz => ?_⟩
      · obtain ⟨x, hx⟩ := hturn z₁ d₁
        rw [hκ] at hx
        cases hx
      · obtain ⟨x, hx⟩ := hturn z hz
        rw [hκ] at hx
        cases hx
    · simp only [SymPlGH.Evaluation.Odd.Record.Expr.kindShape_succ] at hκ
      obtain ⟨p, hp⟩ := routeRoot_posLegs T laws M mat A act hcount hq code hr hrL X ws wp Asel outP hE Φ π hτπ hπ G hΦ
        words dflt D hDt cz hdec O off₀ ℓ₀ hℓ₀ sv Wm lit refOK htv hrail hcover _ hj x hκ
      rw [hκ]
      refine ⟨fun z _ => Fin.castLE hq (R'.globalSlot (listValue τ 𝓁 z p.1 (p.2.elim (𝓈 z) id))),
        fun z₁ z₂ z₃ d₁ d₂ d₃ => funext fun _ => ?_, fun z hz => ?_⟩
      · exact T.slotCode_combine laws hq e (CExpr.selectOf X ws hE) Φ τ (occTwist T X ws outP hE M) π hτπ hπ G hΦ
          words hτ.one hop closed dflt D hD 𝓁
          (fun z hz => textLeaves_liftLeaf T X ws outP houtP hE code M hq Φ τ hτΦ π hτπ hπ G hΦ words (hdec z hz)
            (hDt z hz))
          p (fun z hz => by
            obtain ⟨t, i, -, -, hslot⟩ := hp z hz
            rw [← hslot]
            exact hΦall x) z₁ z₂ z₃ d₁ d₂ d₃
      · obtain ⟨t, i, ht, hti, hslot⟩ := hp z hz
        have hag := (hℓ₀ z hz).2.2
        have hlen := (List.forall₂_iff_get.mp hag).1
        have h1 := (List.forall₂_iff_get.mp hag).2 m hm (by rw [← hlen]; exact hm)
        simp only [List.get_eq_getElem] at h1
        rw [ht] at h1
        refine ⟨t, ?_, ?_⟩
        · rw [List.getElem?_eq_getElem (by rw [← hlen]; exact hm), Option.some.inj h1]
        · have hlt : t.val < R'.readerCount x := hti ▸ i.isLt
          rw [ofSlots_atomBlock_principal hq laws code x t hlt]
          have hti' : (⟨t.val, hlt⟩ : Fin (R'.readerCount x)) = i := Fin.ext hti
          rw [hti']
          exact congrArg some (funext fun _ => congrArg (fun y => Fin.castLE hq (R'.globalSlot y)) hslot)

omit [R'.PrincipalReaders] in
/-- **A slot permutation is the list of the twist `1`.** -/
theorem twSlotList_one_right (h1 : τ 1 = 1) (g : R'.Perms) : twSlotList τ g 1 = R'.slotSigma g := by
  ext x
  · show (Equiv.sigmaCongrRight _ ((τ 1) x)).1 = _
    rw [h1]
    rfl
  · show HEq (Equiv.sigmaCongrRight _ ((τ 1) x)).2 _
    rw [h1]
    rfl

omit [R'.PrincipalReaders] in
include hτ hinP houtP hunt in
/-- **The stored list of the root word at the leaves is the slot permutation of the top label of the root**, read from
the codes of a point of the domain (Lemmas 14.24 and 14.36): the closed root has the twist `1`
(`twSlotList_topCL_eq_rootListAt`). -/
theorem routeRoot_listValue (z : 𝒵) (hz : D z) :
    listValue τ 𝓁 z (CExpr.rootListAt c FreeGroup.of 0) =
      R'.slotSigma (topCL code act inProgram outP c (List.ofFn (cz z)) 1) := by
  have hlist := twSlotList_topCL_eq_rootListAt code act inProgram outP τ hτ.act hτ.mul hinP houtP
    (fun c' hc hk E' _ hE' => wordPerm_eq_of_untwisted E'.2.2 (hunt c' hc hk hE')) (𝓁 z) c hE 1
    (List.ofFn (cz z)) 0 (leavesAt_liftLeaf T outP code D (fun z => List.ofFn (cz z)) z hz)
  have hpt : permTwist (inProgram c) (outP c) 1 = 1 := by
    rw [hinP c hE, houtP c hE]
    simp [permTwist, permLift]
  rw [hpt, CExpr.rootListAt_eq_lift, twSlotList_one_right hτ.one] at hlist
  exact hlist.symm

omit [R'.PrincipalReaders] in
include hτ hinP houtP couponLetters hact1 hnat hunt hℓ₀ in
/-- **The top list of the root is `1` exactly when the stored list of its root word fixes every slot** (Lemma 14.36: the
ordered product of the renumberings is the identity at the root on `Z_*`; Lemma 14.24): the top list of the
labelling of a point of the domain, read from its codes (`topCL_spec`), has the stored list of the root word as its
slot permutation (`routeRoot_listValue`), and a slot permutation is `1` exactly when it fixes every slot. -/
theorem routeRoot_top_iff (z : 𝒵) (hz : D z) :
    SymPlGH.Evaluation.Odd.Record.Expr.top e (ℓ₀ z) = 1 ↔
      ∀ y : Σ s, Fin (R'.slots s), listValue τ 𝓁 z (CExpr.rootListAt c FreeGroup.of 0) y = y := by
  have htopcl := topCL_spec code act inProgram outP ws hrL
    (liftedSelLaws_lift T readers hreaders mat couponOutL couponLetters) hinP houtP
    (leafTop_eq_one T act X ws hact1 hnat) c hE 1 (ℓ₀ z) (List.ofFn (cz z)) (hℓ₀ z hz).1 (hℓ₀ z hz).2.1
  rw [routeRoot_listValue T laws A act hreaders hq code hτ X ws inProgram outP hinP houtP hE D cz hunt z hz, htopcl]
  constructor
  · intro h y
    rw [h]
    rfl
  · intro h
    funext s
    apply Equiv.ext
    intro i
    exact eq_of_heq (Sigma.mk.inj_iff.mp (h ⟨s, i⟩)).2

omit [R'.PrincipalReaders] in
/-- The full row of a closed expression read on empty selected words is its row at the empty words. -/
theorem fullRowOfL_closed (W : WordLines M) (hsize : ∀ b, 0 < M.size b) (ρ : H)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R'.Perms readers e) (h : R'.Perms) (s : H) (tu tv : TSel readers)
    (eu : tu.letters = []) (ev : tv.letters = []) (col : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev col =
      W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s [] [] rfl rfl col := by
  obtain rfl : tu = [] := List.map_eq_nil_iff.mp eu
  obtain rfl : tv = [] := List.map_eq_nil_iff.mp ev
  rfl

omit [R'.PrincipalReaders] in
include hℓ₀ hcover hden₀ couponLetters in
/-- **The support of the root of the walk at a column is that of the row of the labelling of the
point** (Section 12): its input is empty, and the consistent labellings of the closed root agreeing
with its codes and the turns
of the oracle are that labelling (`LiftedLetters.eq_of_cons_of_agrees`). -/
theorem routeRoot_supp_iff (W : WordLines M) (hsize : ∀ b, 0 < M.size b) (col : Fin M.blocks) (z : 𝒵) :
    (⟨c, off₀, 1, fun z => List.ofFn (cz z), σ₀⟩ : RowVisit R.signature H 𝒵 (fun z => (AL z).Sel) d).supp W T readers
        hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D col z ↔
      D z ∧ W.fullRowOfL T readers hreaders mat A hsize 1 e (ℓ₀ z) 1 1 [] [] rfl rfl col ≠ 0 := by
  unfold RowVisit.supp
  refine and_congr_right fun hz => ⟨?_, fun hrow => ?_⟩
  · rintro ⟨E, ps', hE', ℓ, eu, ev, hc, hy, hτ', hrow⟩
    rw [hE] at hE'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE')
    obtain rfl := T.eq_of_cons_of_agrees code hrL 1 e ps (wordCoords ws X wp c) hcover ℓ (ℓ₀ z) _ _ hc
      (hℓ₀ z hz).1 hy (hℓ₀ z hz).2.1 hτ' (hℓ₀ z hz).2.2
    rwa [fullRowOfL_closed T laws M mat A hreaders W hsize] at hrow
  · have eu : TSel.letters ((AL z).den (σ₀ z)) = [] := hden₀ z hz
    refine ⟨⟨[], [], e⟩, ps, hE, ℓ₀ z, eu, T.letters_outSelL couponLetters 1 e (ℓ₀ z) _
      ((T.letters_moveSel readers hreaders 1 _ _).trans eu), (hℓ₀ z hz).1, (hℓ₀ z hz).2.1, (hℓ₀ z hz).2.2, ?_⟩
    rwa [fullRowOfL_closed T laws M mat A hreaders W hsize]

omit [R'.PrincipalReaders] in
include hτ hinP houtP couponLetters hact1 hnat hunt hℓ₀ hcover hden₀ hdec in
/-- **The support of the record of the text is the support of the root row at the reading block with the root list
`1`** (Lemmas 14.34 and 14.36: the support of the table is the support of the value at the root, the list of the root
being `1` on `Z_*`): the block record of the marginal of the record does not vanish
exactly at the points of the domain whose live labelling has a nonzero record (`marginal_support_iff_live`), that is a
nonzero row at the reading block with the top list `1` (`LiftedLetters.twRecord_ne_zero_iff_row`), the row being the
support of the root of the walk (`routeRoot_supp_iff`) and the top list `1` the stored list of the root word fixing
every slot (`routeRoot_top_iff`). -/
theorem routeSupport_iff_root (W : WordLines M) (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R' A act)
    (hT : TwistsLetters A T laws) (Dom : List (Fin d) → Prop)
    (ℓL : List (Fin d) → SymPlGH.Evaluation.Odd.Record.Expr.Labels R'.Perms readers e)
    (τL : List (Fin d) → List (Fin d))
    (hoff : ∀ y : Fin ps.length → Fin d, ¬ Dom (List.ofFn y) →
      ∑ ℓ, (if Agrees code hrL e ℓ ps (List.ofFn y) then
        twRecord R' laws T mat A readers (T.liftedReader readers hreaders) e ℓ else 0) = 0)
    (hdef : ∀ y : Fin ps.length → Fin d, Dom (List.ofFn y) →
      R'.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 e (ℓL (List.ofFn y)) ∧
        Agrees code hrL e (ℓL (List.ofFn y)) ps (List.ofFn y) ∧
        Agrees code hrL e (ℓL (List.ofFn y)) (wordCoords ws X wp c) (τL (List.ofFn y)))
    (hlive : ∀ y : Fin ps.length → Fin d, Dom (List.ofFn y) → ∀ ℓ,
      R'.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 e ℓ →
      Agrees code hrL e ℓ ps (List.ofFn y) →
        twRecord R' laws T mat A readers (T.liftedReader readers hreaders) e ℓ ≠ 0 →
        Agrees code hrL e ℓ (wordCoords ws X wp c) (τL (List.ofFn y)))
    (hsupp : ∀ t, blockRecord (T.textWidth laws hq e (CExpr.selectOf X ws hE))
      (fun j => (RecordCodeLegs.ofSlots R' hq laws).kindBlocks code
        (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex)
      (marginal (CExpr.selectOf X ws hE) (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord code
        (twRecord R' laws T mat A readers (T.liftedReader readers hreaders) e))) t ≠ 0 → D t)
    (hDom : ∀ t, D t → Dom (List.ofFn (cz t))) (hℓL : ∀ t, D t → ℓ₀ t = ℓL (List.ofFn (cz t)))
    (hcz : ∀ t y, Decodes (T.textWidth laws hq e (CExpr.selectOf X ws hE))
      (fun j => (RecordCodeLegs.ofSlots R' hq laws).kindBlocks code
        (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex) y t → cz t = y) (t : 𝒵) :
    blockRecord (T.textWidth laws hq e (CExpr.selectOf X ws hE))
        (fun j => (RecordCodeLegs.ofSlots R' hq laws).kindBlocks code
          (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex)
        (marginal (CExpr.selectOf X ws hE) (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord code
          (twRecord R' laws T mat A readers (T.liftedReader readers hreaders) e))) t ≠ 0 ↔
      D t ∧ RowVisit.suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D
          (⟨c, off₀, 1, fun z => List.ofFn (cz z), σ₀⟩ : RowVisit R.signature H 𝒵 (fun z => (AL z).Sel) d)
          M.readingBlock t ∧
        ∀ y : Σ s, Fin (R'.slots s), listValue τ 𝓁 t (CExpr.rootListAt c FreeGroup.of 0) y = y := by
  rw [marginal_support_iff_live code ws hrL hE (twRecord R' laws T mat A readers (T.liftedReader readers hreaders) e)
    (R'.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 e) (wordCoords ws X wp c) Dom ℓL τL
    (fun ℓ h => (T.cons_of_twRecord_ne_zero hA hT e ℓ h).1)
    (fun y ℓ ℓ' hc hc' hy hy' hτ' hτ'' => T.eq_of_cons_of_agrees code hrL 1 e ps (wordCoords ws X wp c) hcover ℓ ℓ'
      _ _ hc hc' hy hy' hτ' hτ'')
    hoff hdef hlive (s := T.textWidth laws hq e (CExpr.selectOf X ws hE))
    (fun j => (RecordCodeLegs.ofSlots R' hq laws).kindBlocks code
      (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex)
    (fun j a a' x h h' => (RecordCodeLegs.ofSlots R' hq laws).atomBlock_injective code _ a a' x h h')
    D (fun t ht => ⟨cz t, hdec t ht⟩) hsupp (fun t => List.ofFn (cz t)) (fun t y h => by rw [hcz t y h]) t]
  have hrow := T.twRecord_ne_zero_iff_row (mat := mat) (hreaders := hreaders) W hsize hA hT M.readOf_blockUnit_ne
    M.readOf_readingBlock e
  constructor
  · rintro ⟨hD, -, hrec⟩
    rw [← hℓL t hD] at hrec
    obtain ⟨hr₀, htop⟩ := (hrow (ℓ₀ t)).mp hrec
    exact ⟨hD, ⟨T.reached_readingBlock M, (routeRoot_supp_iff T laws M mat A act hreaders hq code hr hrL X ws wp
      Asel hE D cz AL couponOutL couponLetters O off₀ σ₀ hden₀ ℓ₀ hℓ₀ hcover W hsize _ t).mpr ⟨hD, hr₀⟩⟩,
      (routeRoot_top_iff T laws mat A act hreaders hq code hr hrL hτ X ws wp Asel inProgram outP hinP houtP hE D cz
        couponOutL couponLetters O hact1 hnat hunt off₀ ℓ₀ hℓ₀ t hD).mp htop⟩
  · rintro ⟨hD, ⟨-, hroot⟩, hcodes⟩
    obtain ⟨-, hr₀⟩ := (routeRoot_supp_iff T laws M mat A act hreaders hq code hr hrL X ws wp Asel hE D cz AL
      couponOutL couponLetters O off₀ σ₀ hden₀ ℓ₀ hℓ₀ hcover W hsize _ t).mp hroot
    refine ⟨hD, hDom t hD, ?_⟩
    rw [← hℓL t hD]
    exact (hrow (ℓ₀ t)).mpr ⟨hr₀, (routeRoot_top_iff T laws mat A act hreaders hq code hr hrL hτ X ws wp Asel inProgram
      outP hinP houtP hE D cz couponOutL couponLetters O hact1 hnat hunt off₀ ℓ₀ hℓ₀ t hD).mpr hcodes⟩

omit [R'.PrincipalReaders] in
include hτ hinP houtP hunt in
/-- **The stored list of the root word fixes every slot exactly when every label of the root is the label of its
slot** (Section 12): the labels of the root read the slot permutation of the top label of the root
(`routeRoot_listValue`, `rootLabels_fixed_iff`). -/
theorem routeRoot_rootLabels_iff {r : ℕ} (hqr : q ≤ r) (dfl : Fin r) (t : 𝒵) (ht : D t) :
    (∀ y : Σ s, Fin (R'.slots s), listValue τ 𝓁 t (CExpr.rootListAt c FreeGroup.of 0) y = y) ↔
      ∀ i : Fin R'.slotWidth, (rootLabels hq hqr (topCL code act inProgram outP c (List.ofFn (cz t)) 1)).getD i dfl =
        slotLabel hq hqr (slotOf R' i) := by
  rw [routeRoot_listValue T laws A act hreaders hq code hτ X ws inProgram outP hinP houtP hE D cz hunt t ht,
    rootLabels_fixed_iff]

include hcount hτ hinP houtP hDt hdec couponLetters hact1 hcoup hnat hunt hQ₀ hden₀ hfit₀ hℓ₀ htv hrail hcover hD hΦall
  hτΦ closed hQc hQt hQ1 hwb hout in
/-- **The codes of the input selected words of the nodes reached by the walk from the root combine**
(Lemmas 14.35, 14.36 and 14.37; the hypothesis `hposIn` of the supports of the nodes): the root
reads its input at positions of the
text (`routeRoot_visitPositions`), the frame at positions passes along the walk (`PosFrame.comp`, `PosFrame.tensor`),
the leaves keep positions at the labellings at which they read their output selections (`leafPositions_of_outSelL`,
`posFrame_leafLabels`), and on the domain the layout of the text reads the stored lists of the leaves
(`textLeaves_liftLeaf`), so the codes of the positions combine (`RowVisit.posCode_input_combine`). -/
theorem routeVisit_posCodeIn {S' : CouponSignature R.letters}
    {v : RowVisit R.signature H 𝒵 (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island ⟨c, off₀, 1, fun z => List.ofFn (cz z), σ₀⟩ v)
    {E : Σ u v, OExpr R.signature u v} {ps' : List ℕ} (hE' : CExpr.expandVars X ws v.node = some (E, ps')) :
    (∀ z, D z → TSel.letters ((AL z).den (v.σ z)) = E.1) ∧ ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
      posCode hq (T.word E.1 (leftLift T.σ E.1 v.ρ))
        (T.posOfReads hreaders E.1 (leftLift T.σ E.1 v.ρ) (Expr.selReadsLabelsOn (S := S') E.1
          (TSel.orFirst hpos E.1 ((AL fun x => op (z₁ x) (z₂ x) (z₃ x)).den
          (v.σ fun x => op (z₁ x) (z₂ x) (z₃ x)))) (TSel.letters_orFirst hpos E.1 _))) j =
        op (posCode hq (T.word E.1 (leftLift T.σ E.1 v.ρ))
            (T.posOfReads hreaders E.1 (leftLift T.σ E.1 v.ρ) (Expr.selReadsLabelsOn (S := S') E.1
              (TSel.orFirst hpos E.1 ((AL z₁).den (v.σ z₁))) (TSel.letters_orFirst hpos E.1 _))) j)
          (posCode hq (T.word E.1 (leftLift T.σ E.1 v.ρ))
            (T.posOfReads hreaders E.1 (leftLift T.σ E.1 v.ρ) (Expr.selReadsLabelsOn (S := S') E.1
              (TSel.orFirst hpos E.1 ((AL z₂).den (v.σ z₂))) (TSel.letters_orFirst hpos E.1 _))) j)
          (posCode hq (T.word E.1 (leftLift T.σ E.1 v.ρ))
            (T.posOfReads hreaders E.1 (leftLift T.σ E.1 v.ρ) (Expr.selReadsLabelsOn (S := S') E.1
              (TSel.orFirst hpos E.1 ((AL z₃).den (v.σ z₃))) (TSel.letters_orFirst hpos E.1 _))) j) :=
  RowVisit.posCode_input_combine T laws hq e (CExpr.selectOf X ws hE) Φ τ (occTwist T X ws outP hE M) π hτπ hπ G hΦ
    words hτ.one hop closed dflt D hD 𝓁
    (fun z hz => textLeaves_liftLeaf T X ws outP houtP hE code M hq Φ τ hτΦ π hτπ hπ G hΦ words (hdec z hz)
      (hDt z hz))
    hreaders hpos hΦall code act inProgram outP X ws AL HoutL hτ Q hQc hQt
    (fun ρ c' y off vb => PosFrame laws T hreaders mat A act code hr hrL X ws wp Asel O Qo D couponOutL τ 𝓁
      𝓈 outP ρ c' y off vb)
    (fun _ _ _ _ _ _ h => PosFrame.comp hwb h)
    (fun _ _ _ _ _ _ h => PosFrame.tensor houtP hwb h) (fun _ _ _ _ _ h => h.1) hinP houtP
    (fun c' hc hk E' _ hE'' => wordPerm_eq_of_untwisted E'.2.2 (hunt c' hc hk hE''))
    (leafPositions_of_outSelL T hreaders inProgram outP X ws AL HoutL couponOutL τ _ _ D Q _ hτ couponLetters hinP houtP
      (posFrame_leafLabels hout)) hQ1 hact1 carries island
    (routeRoot_visitPositions T laws M mat A act hreaders hcount hq code hr hrL hτ X ws wp Asel inProgram outP hinP
      houtP hE Φ π hτπ hπ G hΦ words dflt D hDt cz hdec AL couponOutL couponLetters O Qo Q hact1 hcoup hnat
      hunt off₀ σ₀ hQ₀ hden₀ hfit₀ ℓ₀ hℓ₀ sv Wm lit refOK htv hrail hcover) hv hE'

include hcount hτ hinP houtP hDt hdec couponLetters hact1 hcoup hnat hunt hQ₀ hden₀ hfit₀ hℓ₀ htv hrail hcover hD hΦall
  hτΦ closed hQc hQt hQ1 hwb hout in
/-- **The codes of the output selected words of the nodes reached by the walk from the root
combine** (Lemmas 14.35, 14.36 and 14.37; the hypothesis `hposOut` of the output classes of the
nodes), as `routeVisit_posCodeIn`, at the
output of every node (`RowVisit.posCode_output_combine`). -/
theorem routeVisit_posCodeOut {S' : CouponSignature R.letters}
    {v : RowVisit R.signature H 𝒵 (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island ⟨c, off₀, 1, fun z => List.ofFn (cz z), σ₀⟩ v)
    {E : Σ u v, OExpr R.signature u v} {ps' : List ℕ} (hE' : CExpr.expandVars X ws v.node = some (E, ps')) :
    (∀ z, D z → TSel.letters (v.outSel readers code act inProgram outP ws AL HoutL z) = E.2.1) ∧
      ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
        posCode hq (T.word E.2.1 (leftLift T.σ E.2.1 v.ρ))
          (T.posOfReads hreaders E.2.1 (leftLift T.σ E.2.1 v.ρ) (Expr.selReadsLabelsOn (S := S') E.2.1
            (TSel.orFirst hpos E.2.1 (v.outSel readers code act inProgram outP ws AL HoutL
            fun x => op (z₁ x) (z₂ x) (z₃ x))) (TSel.letters_orFirst hpos E.2.1 _))) j =
          op (posCode hq (T.word E.2.1 (leftLift T.σ E.2.1 v.ρ))
              (T.posOfReads hreaders E.2.1 (leftLift T.σ E.2.1 v.ρ) (Expr.selReadsLabelsOn (S := S') E.2.1
                (TSel.orFirst hpos E.2.1 (v.outSel readers code act inProgram outP ws AL HoutL z₁))
                  (TSel.letters_orFirst hpos E.2.1 _))) j)
            (posCode hq (T.word E.2.1 (leftLift T.σ E.2.1 v.ρ))
              (T.posOfReads hreaders E.2.1 (leftLift T.σ E.2.1 v.ρ) (Expr.selReadsLabelsOn (S := S') E.2.1
                (TSel.orFirst hpos E.2.1 (v.outSel readers code act inProgram outP ws AL HoutL z₂))
                  (TSel.letters_orFirst hpos E.2.1 _))) j)
            (posCode hq (T.word E.2.1 (leftLift T.σ E.2.1 v.ρ))
              (T.posOfReads hreaders E.2.1 (leftLift T.σ E.2.1 v.ρ) (Expr.selReadsLabelsOn (S := S') E.2.1
                (TSel.orFirst hpos E.2.1 (v.outSel readers code act inProgram outP ws AL HoutL z₃))
                  (TSel.letters_orFirst hpos E.2.1 _))) j) :=
  RowVisit.posCode_output_combine T laws hq e (CExpr.selectOf X ws hE) Φ τ (occTwist T X ws outP hE M) π hτπ hπ G hΦ
    words hτ.one hop closed dflt D hD 𝓁
    (fun z hz => textLeaves_liftLeaf T X ws outP houtP hE code M hq Φ τ hτΦ π hτπ hπ G hΦ words (hdec z hz)
      (hDt z hz))
    hreaders hpos hΦall code act inProgram outP X ws AL HoutL hτ Q hQc hQt
    (fun ρ c' y off vb => PosFrame laws T hreaders mat A act code hr hrL X ws wp Asel O Qo D couponOutL τ 𝓁
      𝓈 outP ρ c' y off vb)
    (fun _ _ _ _ _ _ h => PosFrame.comp hwb h)
    (fun _ _ _ _ _ _ h => PosFrame.tensor houtP hwb h) (fun _ _ _ _ _ h => h.1) hinP houtP
    (fun c' hc hk E' _ hE'' => wordPerm_eq_of_untwisted E'.2.2 (hunt c' hc hk hE''))
    (leafPositions_of_outSelL T hreaders inProgram outP X ws AL HoutL couponOutL τ _ _ D Q _ hτ couponLetters hinP houtP
      (posFrame_leafLabels hout)) hQ1 hact1 carries island
    (routeRoot_visitPositions T laws M mat A act hreaders hcount hq code hr hrL hτ X ws wp Asel inProgram outP hinP
      houtP hE Φ π hτπ hπ G hΦ words dflt D hDt cz hdec AL couponOutL couponLetters O Qo Q hact1 hcoup hnat
      hunt off₀ σ₀ hQ₀ hden₀ hfit₀ ℓ₀ hℓ₀ sv Wm lit refOK htv hrail hcover) hv hE'

include hpos hcount hτ hinP houtP hDt hdec couponLetters hact1 hcoup hnat hunt hQ₀ hden₀ hfit₀ hℓ₀ htv hrail hcover hD
  hΦall hτΦ closed hQc hQt hQ1 hwb hout in
/-- **The legs of every node reached by the walk from the root are label congruences** (Lemma 14.36,
the case of a box of
the fixed list: the
readings at the local legs; Section 12): a leg is the code of a fixed variable of the root (`RowVisits.y_eq`,
`labelCongruence_decodes`), the slot of a letter of the input selection, whose position code combines under the
operation (`routeVisit_posCodeIn`, `posOfReads_selReadsLabels_eq_iff`), or constant. -/
theorem routeVisit_legs_congruent {S' : CouponSignature R.letters} {rV : ℕ} (By Kd : ℕ) (hdr : d ≤ rV)
    (hs : Fintype.card (Σ a : Fin R.letters, Fin (readers a)) ≤ rV) (dfl : Fin rV)
    (hy₀ : ∀ z, (List.ofFn (cz z)).length ≤ nVars c) {v : RowVisit R.signature H 𝒵 (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island ⟨c, off₀, 1, fun z => List.ofFn (cz z), σ₀⟩ v)
    {E : Σ u v, OExpr R.signature u v} {ps' : List ℕ} (hE' : CExpr.expandVars X ws v.node = some (E, ps'))
    (j : ℕ) :
    SymPlGH.Core.LabelCongruence op D
      (fun z => legValue By rV hdr hs dfl (v.y z) (((AL z).den (v.σ z)).take Kd) j) := by
  have hcomp : ∀ {Y : Type} (f : 𝒵 → Y) (g : Y → Fin rV), Function.Injective g →
      SymPlGH.Core.LabelCongruence op D f → SymPlGH.Core.LabelCongruence op D (fun z => g (f z)) := by
    intro Y f g hg hf a b c' a' b' c'' ha hb hc ha' hb' hc' e₁ e₂ e₃
    exact congrArg g (hf a b c' a' b' c'' ha hb hc ha' hb' hc' (hg e₁) (hg e₂) (hg e₃))
  have hconst : ∀ k : Fin rV, SymPlGH.Core.LabelCongruence op D (fun _ => k) :=
    fun k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  unfold legValue
  by_cases hj : j < By
  · simp only [hj, ↓reduceIte]
    obtain ⟨vb, -, hvb⟩ := RowVisits.y_eq hv hy₀
    by_cases hin : j < nVars v.node ∧ vb + j < ps.length
    · have hlab : (fun z => ((v.y z).map (Fin.castLE hdr)).getD j dfl) =
          fun z => Fin.castLE hdr (cz z ⟨vb + j, hin.2⟩) := by
        funext z
        rw [hvb z, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hin.1,
          List.getElem?_drop, List.getElem?_ofFn]
        simp [hin.2]
      rw [hlab]
      exact hcomp (fun z => cz z ⟨vb + j, hin.2⟩) (Fin.castLE hdr) (Fin.castLE_injective hdr)
        (labelCongruence_decodes op D hD cz hdec
          (fun i a a' x h h' => (RecordCodeLegs.ofSlots R' hq laws).atomBlock_injective code _ a a' x h h') _)
    · have hlab : (fun z => ((v.y z).map (Fin.castLE hdr)).getD j dfl) = fun _ => dfl := by
        funext z
        rw [hvb z, List.getD_eq_getElem?_getD, List.getElem?_map]
        rcases Nat.lt_or_ge j (nVars v.node) with h1 | h1
        · have h2 : ps.length ≤ vb + j := by omega
          rw [List.getElem?_take_of_lt h1, List.getElem?_drop, List.getElem?_eq_none (by simpa using h2)]
          rfl
        · rw [List.getElem?_eq_none (by simp; omega)]
          rfl
      rw [hlab]
      exact hconst dfl
  · simp only [hj, ↓reduceIte]
    obtain ⟨hlet, hcomb⟩ := routeVisit_posCodeIn T laws M mat A act hreaders hpos hcount hq code hr hrL hτ X ws wp
      Asel inProgram outP hinP houtP hE Φ π hτπ hπ G hΦ words hΦall hτΦ hop closed dflt D hD hDt cz hdec AL HoutL
      couponOutL couponLetters O Qo Q hQc hQt hQ1 hact1 hwb hout hcoup hnat hunt off₀ σ₀ hQ₀ hden₀ hfit₀ ℓ₀ hℓ₀ sv Wm
      lit refOK htv hrail hcover carries island (S' := S') hv hE'
    have hlen : ∀ z, D z → ((AL z).den (v.σ z)).length = E.1.length := by
      intro z hz
      have := congrArg List.length (hlet z hz)
      simpa [TSel.letters] using this
    by_cases hin : j - By < Kd ∧ j - By < E.1.length
    · have hval : ∀ z (hz : D z), List.getD ((((AL z).den (v.σ z)).take Kd).map
            (slotLegCode hs)) (j - By) dfl =
          slotLegCode hs (((AL z).den (v.σ z))[j - By]'(by rw [hlen z hz]; exact hin.2)) := by
        intro z hz
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hin.1,
          List.getElem?_eq_getElem (by rw [hlen z hz]; exact hin.2)]
        rfl
      have hidx : j - By < (T.word E.1 (leftLift T.σ E.1 v.ρ)).length := by
        rw [T.length_word]
        exact hin.2
      have hor : ∀ z, D z → TSel.orFirst hpos E.1 ((AL z).den (v.σ z)) = (AL z).den (v.σ z) :=
        fun z hz => TSel.orFirst_of_letters hpos (hlet z hz)
      have hpc : ∀ z z', (TSel.orFirst hpos E.1 ((AL z).den (v.σ z)))[j - By]? =
            (TSel.orFirst hpos E.1 ((AL z').den (v.σ z')))[j - By]? ↔
          posCode hq (T.word E.1 (leftLift T.σ E.1 v.ρ)) (T.posOfReads hreaders E.1 (leftLift T.σ E.1 v.ρ)
            (Expr.selReadsLabelsOn (S := S') E.1 (TSel.orFirst hpos E.1 ((AL z).den (v.σ z)))
              (TSel.letters_orFirst hpos E.1 _))) ⟨j - By, hidx⟩ =
          posCode hq (T.word E.1 (leftLift T.σ E.1 v.ρ)) (T.posOfReads hreaders E.1 (leftLift T.σ E.1 v.ρ)
            (Expr.selReadsLabelsOn (S := S') E.1 (TSel.orFirst hpos E.1 ((AL z').den (v.σ z')))
              (TSel.letters_orFirst hpos E.1 _))) ⟨j - By, hidx⟩ := by
        intro z z'
        rw [← T.posOfReads_selReadsLabels_eq_iff (S := S') hreaders (leftLift T.σ E.1 v.ρ)
          (TSel.letters_orFirst hpos E.1 ((AL z).den (v.σ z))) (TSel.letters_orFirst hpos E.1 ((AL z').den (v.σ z')))
          ⟨j - By, hidx⟩]
        constructor
        · intro e
          unfold posCode
          rw [e]
        · intro e
          unfold posCode at e
          have e' := R'.globalSlot_injective (Fin.castLE_injective hq e)
          have e'' := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp e').2)
          exact Fin.ext (by simpa only [RecordDatum.readerSlot_val] using e'')
      have hcode : ∀ z z' (hz : D z) (hz' : D z'),
          slotLegCode hs (((AL z).den (v.σ z))[j - By]'(by rw [hlen z hz]; exact hin.2)) =
            slotLegCode hs (((AL z').den (v.σ z'))[j - By]'(by rw [hlen z' hz']; exact hin.2)) ↔
          (TSel.orFirst hpos E.1 ((AL z).den (v.σ z)))[j - By]? =
            (TSel.orFirst hpos E.1 ((AL z').den (v.σ z')))[j - By]? := by
        intro z z' hz hz'
        rw [hor z hz, hor z' hz', List.getElem?_eq_getElem (by rw [hlen z hz]; exact hin.2),
          List.getElem?_eq_getElem (by rw [hlen z' hz']; exact hin.2), Option.some.injEq]
        constructor
        · intro e
          exact slotLegCode_injective hs e
        · intro e
          rw [e]
      intro a b c' a' b' c'' ha hb hc ha' hb' hc' e₁ e₂ e₃
      have hD₁ : D (SymPlGH.Core.tupleTernaryOperation op a b c') := hD a b c' ha hb hc
      have hD₂ : D (SymPlGH.Core.tupleTernaryOperation op a' b' c'') := hD a' b' c'' ha' hb' hc'
      simp only at e₁ e₂ e₃ ⊢
      rw [hval a ha, hval a' ha'] at e₁
      rw [hval b hb, hval b' hb'] at e₂
      rw [hval c' hc, hval c'' hc'] at e₃
      rw [hval _ hD₁, hval _ hD₂, hcode _ _ hD₁ hD₂, hpc]
      have p₁ := (hpc a a').mp ((hcode a a' ha ha').mp e₁)
      have p₂ := (hpc b b').mp ((hcode b b' hb hb').mp e₂)
      have p₃ := (hpc c' c'').mp ((hcode c' c'' hc hc').mp e₃)
      refine (hcomb a b c' ha hb hc ⟨j - By, hidx⟩).trans ?_
      rw [p₁, p₂, p₃]
      exact (hcomb a' b' c'' ha' hb' hc' ⟨j - By, hidx⟩).symm
    · have hval : ∀ z, D z → List.getD ((((AL z).den (v.σ z)).take Kd).map
            (slotLegCode hs)) (j - By) dfl = dfl := by
        intro z hz
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by
          rw [List.length_take, hlen z hz]; omega)]
        rfl
      intro a b c' a' b' c'' ha hb hc ha' hb' hc' _ _ _
      have hD₁ : D (SymPlGH.Core.tupleTernaryOperation op a b c') := hD a b c' ha hb hc
      have hD₂ : D (SymPlGH.Core.tupleTernaryOperation op a' b' c'') := hD a' b' c'' ha' hb' hc'
      simp only
      rw [hval _ hD₁, hval _ hD₂]

end Visits

end SymPlGH.Record.Direct
