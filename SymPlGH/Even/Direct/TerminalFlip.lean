module

public import SymPlGH.Even.Direct.TerminalEnds

/-!
# The strands of a labelling read in the other direction

Lemma 14.34 (every strand of the expansion (Lemma 14.23) has a chosen start,
at an end or at a cut of a circle, with a variable `x_τ`).

A labelling with the letters of a set closed under the joins read in the other direction still types a recipe
(`Expr.labelTyped_revOn`). A strand from an end without a partner has one other such end, of the other direction
(`Expr.freeEnds_two`). The strands meeting no place of the boundary can be reversed independently, so every recipe typed
by labels is typed by a labelling starting each of them at a chosen end (`Expr.OutStarts`, `Expr.exists_outStarts`):
a strand with two ends without a partner enters its letters at the preferred one (`Expr.StartPref`: an end inside a
coupon of an output letter, whose start carries the variable of the output, then the current argument of a transport,
which has its own position (`Expr.ArgEnd`), and else the earlier end in the order of the recipe, `Expr.EndBefore`),
and a strand without such ends leaves its first letter at its second end. The directions
of such a labelling are then unique (`Expr.OutStarts.start_iff`, `Expr.dir_unique`): along a strand they change at every
join (`Expr.endOut_congr`), and at the boundary they are those of its labels (`Expr.endOut_eq_of_boundary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- A label segment read in the other direction. -/
def LabelSeg.rev (z : LabelSeg) : LabelSeg := (z.1, z.2.1, !z.2.2)

/-- Reversing commutes with flipping. -/
theorem LabelSeg.rev_flip (b : Bool) (z : LabelSeg) :
    LabelSeg.rev (LabelSeg.flip b z) = LabelSeg.flip b (LabelSeg.rev z) := by
  cases b <;> rfl

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

open Classical in
/-- **A labelling with the letters of a set read in the other direction.** -/
def revOn (F : ℕ × ℕ → Prop) (lab : ℕ → List LabelSeg) (a : ℕ) : List LabelSeg :=
  (lab a).mapIdx fun i z => if F (a, i) then LabelSeg.rev z else z

/-- Reversing on a set keeps the length of the labels. -/
theorem length_revOn (F : ℕ × ℕ → Prop) (lab : ℕ → List LabelSeg) (a : ℕ) :
    (revOn F lab a).length = (lab a).length := by
  simp [revOn]

open Classical in
/-- The entry at `i` of the labels reversed on `F` is the entry of `lab a` at `i`, reversed exactly
    when `(a, i)` lies in `F`. -/
theorem getElem?_revOn (F : ℕ × ℕ → Prop) (lab : ℕ → List LabelSeg) (a i : ℕ) :
    (revOn F lab a)[i]? = ((lab a)[i]?).map fun z => if F (a, i) then LabelSeg.rev z else z := by
  simp [revOn, List.getElem?_mapIdx]

open Classical in
/-- After reversing on `F`, the label at a position in range is reversed exactly when the position
    is in `F`. -/
theorem labOf_revOn (F : ℕ × ℕ → Prop) (lab : ℕ → List LabelSeg) {x : ℕ × ℕ} (hx : x.2 < (lab x.1).length) :
    labOf (revOn F lab) x = if F x then LabelSeg.rev (labOf lab x) else labOf lab x := by
  unfold labOf
  rw [List.getD_eq_getElem?_getD, getElem?_revOn, List.getElem?_eq_getElem hx, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hx]
  simp

/-- The labels of a recipe typed by labels are one per letter of its words. -/
theorem length_lab_of_labelTyped {lab : ℕ → List LabelSeg} :
    ∀ r : SymPlGH.Record.Direct.Expr, r.LabelTyped lab ws listOne tsrc →
      ∀ a ∈ r.addresses, (lab a).length = (ws.word a).length
  | .coupon _ s t, h, a, ha => by
      simp only [addresses, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact h.1
      · exact h.2.1
  | .identity w, h, a, ha => by
      simp only [addresses, List.mem_singleton] at ha
      subst ha
      exact h
  | .cup w, h, a, ha => by
      simp only [addresses, List.mem_singleton] at ha
      subst ha
      exact h
  | .cap w, h, a, ha => by
      simp only [addresses, List.mem_singleton] at ha
      subst ha
      exact h
  | .comp f g, h, a, ha => by
      rcases List.mem_append.mp ha with ha | ha
      · exact length_lab_of_labelTyped f h.1 a ha
      · exact length_lab_of_labelTyped g h.2.1 a ha
  | .tensor f g, h, a, ha => by
      rcases List.mem_append.mp ha with ha | ha
      · exact length_lab_of_labelTyped f h.1 a ha
      · exact length_lab_of_labelTyped g h.2 a ha

open Classical in
/-- **Reading a set of letters closed under the joins in the other direction keeps a labelling typing** (Lemma 14.34):
every rule of the typing compares letters joined in the recipe, equal or dual. -/
theorem labelTyped_revOn {F : ℕ × ℕ → Prop} {lab : ℕ → List LabelSeg} :
    ∀ r : SymPlGH.Record.Direct.Expr, (∀ x y φ, Joins ws listOne tsrc r x y φ → (F x ↔ F y)) →
      r.LabelTyped lab ws listOne tsrc → r.LabelTyped (revOn F lab) ws listOne tsrc
  | .coupon l s t, hF, h => by
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨by rw [length_revOn]; exact h1, by rw [length_revOn]; exact h2, fun hl j hj i hi => ?_⟩
      rw [length_revOn] at hj
      rw [length_revOn, length_revOn] at hi
      have key := h3 hl j hj i hi
      have hjt : j < (ws.word t).length := h2 ▸ hj
      rw [length_revOn, getElem?_revOn, getElem?_revOn, getElem?_revOn]
      by_cases his : i < (lab s).length
      · simp only [his, ↓reduceIte] at key ⊢
        have hJ : Joins ws listOne tsrc (.coupon l s t) (t, j) (s, i) false :=
          ⟨hl, j, i, hjt, by omega, by rw [← h1, ← h2]; exact hi, rfl, by simp [← h1, his]⟩
        rw [key]
        simp only [hF _ _ _ hJ]
      · simp only [his, ↓reduceIte] at key ⊢
        have hi2 : i - (lab s).length < (lab t).length := by
          by_contra hc
          rw [List.getElem?_eq_none (show (lab t).length ≤ i - (lab s).length by omega), Option.map_none,
            List.getElem?_eq_getElem hj] at key
          cases key
        have hJ : Joins ws listOne tsrc (.coupon l s t) (t, j) (t, i - (lab s).length) true :=
          ⟨hl, j, i, hjt, by omega, by rw [← h1, ← h2]; exact hi, rfl, by simp [← h1, his]⟩
        rw [key, Option.map_map, Option.map_map]
        congr 1
        funext z
        simp only [Function.comp_apply, hF _ _ _ hJ]
        split_ifs <;> rfl
  | .identity w, _, h => by
      show (revOn F lab w).length = (ws.word w).length
      rw [length_revOn]
      exact h
  | .cup w, _, h => by
      show (revOn F lab w).length = (ws.word w).length
      rw [length_revOn]
      exact h
  | .cap w, _, h => by
      show (revOn F lab w).length = (ws.word w).length
      rw [length_revOn]
      exact h
  | .comp f g, hF, h => by
      have hf := labelTyped_revOn f (fun x y φ hj => hF x y φ (Or.inl hj)) h.1
      have hg := labelTyped_revOn g (fun x y φ hj => hF x y φ (Or.inr (Or.inl hj))) h.2.1
      refine ⟨hf, hg, ?_⟩
      have e := h.2.2
      rw [lblTgt_eq ws listOne tsrc lab f h.1, lblSrc_eq ws listOne tsrc lab g h.2.1] at e
      rw [lblTgt_eq ws listOne tsrc _ f hf, lblSrc_eq ws listOne tsrc _ g hg]
      have hlen : (tgtPos ws f).length = (srcPos ws g).length := by
        have := congrArg List.length e
        simpa using this
      apply List.ext_getElem (by simpa using hlen)
      intro k h1 h2
      simp only [List.length_map] at h1 h2
      have ek := congrArg (fun L => L[k]?) e
      simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some,
        Option.some.injEq] at ek
      simp only [List.getElem_map]
      have hJ : Joins ws listOne tsrc (.comp f g) ((tgtPos ws f)[k]).1 ((srcPos ws g)[k]).1
          (((tgtPos ws f)[k]).2 != ((srcPos ws g)[k]).2) :=
        Or.inr (Or.inr ⟨k, ((tgtPos ws f)[k]).2, ((srcPos ws g)[k]).2, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h2, rfl⟩)
      have hx := tgtPos_mem ws f _ (List.getElem_mem h1)
      have hy := srcPos_mem ws g _ (List.getElem_mem h2)
      obtain ⟨af, haf, hxa⟩ := List.mem_flatMap.mp hx
      obtain ⟨ag, hag, hyb⟩ := List.mem_flatMap.mp hy
      obtain ⟨hxa1, hxa2⟩ := (mem_posWord ws).mp hxa
      obtain ⟨hyb1, hyb2⟩ := (mem_posWord ws).mp hyb
      have hlx : ((tgtPos ws f)[k]).1.2 < (lab ((tgtPos ws f)[k]).1.1).length := by
        rw [length_lab_of_labelTyped f h.1 _ (hxa1 ▸ haf), hxa1]
        exact hxa2
      have hly : ((srcPos ws g)[k]).1.2 < (lab ((srcPos ws g)[k]).1.1).length := by
        rw [length_lab_of_labelTyped g h.2.1 _ (hyb1 ▸ hag), hyb1]
        exact hyb2
      rw [labOf_revOn F lab hlx, labOf_revOn F lab hly]
      by_cases hFx : F ((tgtPos ws f)[k]).1
      · have hFy := (hF _ _ _ hJ).mp hFx
        simp only [hFx, hFy, ↓reduceIte]
        rw [← LabelSeg.rev_flip, ← LabelSeg.rev_flip, ek]
      · have hFy : ¬ F ((srcPos ws g)[k]).1 := fun h' => hFx ((hF _ _ _ hJ).mpr h')
        simp only [hFx, hFy, ↓reduceIte]
        exact ek
  | .tensor f g, hF, h =>
      ⟨labelTyped_revOn f (fun x y φ hj => hF x y φ (Or.inl hj)) h.1,
        labelTyped_revOn g (fun x y φ hj => hF x y φ (Or.inr hj)) h.2⟩

/-! ## The two ends without a partner of a strand -/

/-- The states of a walk between the two kinds of partners lie on the strand of its first state. -/
theorem eqvGen_of_pairSeq {r : SymPlGH.Record.Direct.Expr} {s : ((ℕ × ℕ) × Bool) × Bool} :
    ∀ (k : ℕ) {t : ((ℕ × ℕ) × Bool) × Bool}, pairSeq (endPartner ws listOne tsrc r) k s = some t →
      Relation.EqvGen (fun e e' => ∃ u, endPartner ws listOne tsrc r u e = some e') s.1 t.1
  | 0, t, h => by
      simp only [pairSeq, Option.some.injEq] at h
      rw [← h]
      exact Relation.EqvGen.refl _
  | k + 1, t, h => by
      obtain ⟨⟨x, u⟩, hx, hst⟩ := pairSeq_pred _ h
      simp only [pairStep, Option.map_eq_some_iff] at hst
      obtain ⟨y, hy, rfl⟩ := hst
      exact Relation.EqvGen.trans _ _ _ (eqvGen_of_pairSeq k hx) (Relation.EqvGen.rel _ _ ⟨u, hy⟩)

variable (lab : ℕ → List LabelSeg)

/-- **A strand from an end without a partner has one other such end, of the other direction** (Lemma 14.23: a strand is
a path with one start), in a recipe reading each address once, typed by labels, whose tables continue every letter once
and continue their letters. -/
theorem freeEnds_two {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) (hT : r.TablesOnce ws listOne tsrc)
    (hTy : r.Typed ws) (hL : r.LabelTyped lab ws listOne tsrc) (hC : TablesContinue ws listOne tsrc r)
    {a : (ℕ × ℕ) × Bool} (ha : joinPartner ws listOne tsrc r a = none) (hpos : a.1 ∈ positions ws r) :
    ∃ b, joinPartner ws listOne tsrc r b = none ∧
      Relation.EqvGen (fun e e' => ∃ u, endPartner ws listOne tsrc r u e = some e') a b ∧
      endOut lab b = !endOut lab a ∧
      ∀ e', joinPartner ws listOne tsrc r e' = none →
        Relation.EqvGen (fun e e' => ∃ u, endPartner ws listOne tsrc r u e = some e') a e' → e' = a ∨ e' = b := by
  have hinv := endPartner_inv ws listOne tsrc r hnd hT
  have hstart : endPartner ws listOne tsrc r (!true) a = none := by simpa [endPartner] using ha
  have hF : ∀ j t, pairSeq (endPartner ws listOne tsrc r) j (a, true) = some t →
      t ∈ ((positions ws r).toFinset ×ˢ (Finset.univ : Finset Bool)) ×ˢ (Finset.univ : Finset Bool) := by
    intro j t ht
    have := pairSeq_positions ws listOne tsrc (s := (a, true)) hpos j ht
    simp [Finset.mem_product, this]
  obtain ⟨L, ⟨b, u⟩, ht, htn⟩ := pairSeq_last hinv hstart _ hF
  have hu : u = false := by
    cases u
    · rfl
    · simp [pairStep, endPartner] at htn
  subst hu
  have hb : joinPartner ws listOne tsrc r b = none := by simpa [pairStep, endPartner] using htn
  have hflip := pairSeq_flip (endPartner_out ws listOne tsrc lab hL hTy hC) L ht
  refine ⟨b, hb, eqvGen_of_pairSeq L ht, ?_, fun e' he' hlink => ?_⟩
  · simp only at hflip
    cases hb' : endOut lab b <;> cases ha' : endOut lab a <;> simp_all
  · obtain ⟨k, ⟨e'', w⟩, hk, he''⟩ := pairSeq_eqvGen (s := (a, true)) hinv hstart
      (Q := fun e e' => ∃ u, endPartner ws listOne tsrc r u e = some e') (fun _ _ h => Or.inr h)
      (fun e e' ⟨u, h⟩ => ⟨u, hinv u e e' h⟩) hlink
    simp only at he''
    subst he''
    cases w
    · right
      have htn' : pairStep (endPartner ws listOne tsrc r) (e'', false) = none := by
        simpa [pairStep, endPartner] using he'
      exact congrArg Prod.fst (pairSeq_last_unique hk htn' ht htn)
    · left
      have h0 := pairSeq_eq_zero hinv hk (by simpa [endPartner] using he')
      subst h0
      simp only [pairSeq, Option.some.injEq] at hk
      exact (congrArg Prod.fst hk).symm


/-- The ends of one strand are ends of letters of the recipe together. -/
theorem mem_positions_of_eqvGen {r : SymPlGH.Record.Direct.Expr} {e e' : (ℕ × ℕ) × Bool}
    (h : Relation.EqvGen (fun x y => ∃ u, endPartner ws listOne tsrc r u x = some y) e e') :
    e.1 ∈ positions ws r ↔ e'.1 ∈ positions ws r := by
  induction h with
  | rel x y hxy =>
      obtain ⟨u, hu⟩ := hxy
      cases u
      · simp only [endPartner, Bool.false_eq_true, ↓reduceIte] at hu
        have h := joinPartner_mem ws listOne tsrc r hu
        exact iff_of_true h.1 h.2
      · simp only [endPartner, ↓reduceIte, Option.some.injEq] at hu
        subst hu
        exact Iff.rfl
  | refl => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## Starting the strands at the outputs, else at their first ends -/

/-- **The end inside a coupon of an output letter.** -/
def OutEnd (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : Prop :=
  ∃ c ∈ recipeTriples r, e.1.1 = c.2.2 ∧ e.2 = false

variable (ws listOne tsrc) in
/-- **The end inside a transport of its current argument** (Lemma 14.24: a transport has a separate position at its
current): the second end of the last input letter of a coupon of list `1` whose table shifts its letters by one, its
first output fresh. -/
def ArgEnd (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : Prop :=
  ∃ c ∈ recipeTriples r, listOne c.1 = true ∧ (∀ n m j, tsrc c.1 n m j = if j = 0 then none else some (j - 1)) ∧
    e.1.1 = c.2.1 ∧ e.1.2 + 1 = (ws.word c.2.1).length ∧ e.2 = true

variable (ws) in
/-- **An end before another** in the order of the letters of a recipe, the first end of a letter before its second. -/
def EndBefore (r : SymPlGH.Record.Direct.Expr) (e e' : (ℕ × ℕ) × Bool) : Prop :=
  (positions ws r).idxOf e.1 < (positions ws r).idxOf e'.1 ∨ (e.1 = e'.1 ∧ e.2 = false ∧ e'.2 = true)

/-- **A preference by a property, then by an order**: an element with the property before one without, and else by
the order. -/
def PrefBy {α : Type} (A : α → Prop) (P : α → α → Prop) (e e' : α) : Prop :=
  (A e ∧ ¬ A e') ∨ ((A e ↔ A e') ∧ P e e')

variable (ws listOne tsrc) in
/-- **The start preferred between two ends** (Lemma 14.34: the chosen start of a strand carries a variable): an end
inside a coupon of an output letter before one that is not, then the current argument of a transport before an end
that is not one, and else the end before the other. -/
def StartPref (r : SymPlGH.Record.Direct.Expr) : (ℕ × ℕ) × Bool → (ℕ × ℕ) × Bool → Prop :=
  PrefBy (OutEnd r) (PrefBy (ArgEnd ws listOne tsrc r) (EndBefore ws r))

/-- Preference is asymmetric when its order is. -/
theorem prefBy_asymm {α : Type} {A : α → Prop} {P : α → α → Prop} (hP : ∀ e e', P e e' → ¬ P e' e) {e e' : α}
    (h : PrefBy A P e e') : ¬ PrefBy A P e' e := by
  rintro (⟨h1', h2'⟩ | ⟨hi', hb'⟩) <;> rcases h with ⟨h1, h2⟩ | ⟨hi, hb⟩
  · exact h2' h1
  · exact h2' (hi.mpr h1')
  · exact h2 (hi'.mpr h1)
  · exact hP _ _ hb hb'

/-- Preference is total when its order is. -/
theorem prefBy_total {α : Type} {A : α → Prop} {P : α → α → Prop} {e e' : α} (hP : P e e' ∨ P e' e) :
    PrefBy A P e e' ∨ PrefBy A P e' e := by
  by_cases h1 : A e <;> by_cases h2 : A e'
  · rcases hP with h | h
    · exact Or.inl (Or.inr ⟨iff_of_true h1 h2, h⟩)
    · exact Or.inr (Or.inr ⟨iff_of_true h2 h1, h⟩)
  · exact Or.inl (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · rcases hP with h | h
    · exact Or.inl (Or.inr ⟨iff_of_false h1 h2, h⟩)
    · exact Or.inr (Or.inr ⟨iff_of_false h2 h1, h⟩)

/-- The order of ends is asymmetric. -/
theorem endBefore_asymm {r : SymPlGH.Record.Direct.Expr} {e e' : (ℕ × ℕ) × Bool} (h : EndBefore ws r e e') :
    ¬ EndBefore ws r e' e := by
  rintro (h' | ⟨h1', h2', h3'⟩) <;> rcases h with h | ⟨h1, h2, h3⟩
  · omega
  · rw [h1] at h'
    omega
  · rw [h1'] at h
    omega
  · rw [h2] at h3'
    exact Bool.false_ne_true h3'

/-- The order of ends is total on distinct ends at positions. -/
theorem endBefore_total {r : SymPlGH.Record.Direct.Expr} {e e' : (ℕ × ℕ) × Bool} (he : e.1 ∈ positions ws r)
    (hne : e ≠ e') : EndBefore ws r e e' ∨ EndBefore ws r e' e := by
  rcases Nat.lt_trichotomy ((positions ws r).idxOf e.1) ((positions ws r).idxOf e'.1) with h | h | h
  · exact Or.inl (Or.inl h)
  · have h1 : e.1 = e'.1 := (List.idxOf_inj he).mp h
    have h2 : e.2 ≠ e'.2 := fun h2 => hne (Prod.ext h1 h2)
    cases hb : e.2 <;> cases hb' : e'.2
    · exact absurd (hb.trans hb'.symm) h2
    · exact Or.inl (Or.inr ⟨h1, hb, hb'⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, hb', hb⟩)
    · exact absurd (hb.trans hb'.symm) h2
  · exact Or.inr (Or.inl h)

/-- The start preference is asymmetric. -/
theorem startPref_asymm {r : SymPlGH.Record.Direct.Expr} {e e' : (ℕ × ℕ) × Bool}
    (h : StartPref ws listOne tsrc r e e') : ¬ StartPref ws listOne tsrc r e' e :=
  prefBy_asymm (A := OutEnd r) (P := PrefBy (ArgEnd ws listOne tsrc r) (EndBefore ws r))
    (fun _ _ h' => prefBy_asymm (A := ArgEnd ws listOne tsrc r) (P := EndBefore ws r)
      (fun _ _ h'' => endBefore_asymm h'') h') h

/-- The start preference is total on distinct ends at positions. -/
theorem startPref_total {r : SymPlGH.Record.Direct.Expr} {e e' : (ℕ × ℕ) × Bool} (he : e.1 ∈ positions ws r)
    (hne : e ≠ e') : StartPref ws listOne tsrc r e e' ∨ StartPref ws listOne tsrc r e' e :=
  prefBy_total (A := OutEnd r) (P := PrefBy (ArgEnd ws listOne tsrc r) (EndBefore ws r))
    (prefBy_total (A := ArgEnd ws listOne tsrc r) (P := EndBefore ws r) (endBefore_total he hne))

variable (ws listOne tsrc) in
open Classical in
/-- **The strands meeting no place of the boundary start at a chosen end** (Lemma 14.34: every strand has a chosen
start, at an end or at a cut of a circle): of the two ends without a partner of such a strand, the one at which it
enters its letter is the preferred one (`StartPref`: the end inside a coupon of an output letter if only one of them
is, then the current argument of a transport if only one of them is, and else the end before the other); a strand
without an end without a partner leaves its first letter in the order of the recipe at its second end. -/
def OutStarts (r : SymPlGH.Record.Direct.Expr) : Prop :=
  (∀ e e', e ≠ e' → joinPartner ws listOne tsrc r e = none → joinPartner ws listOne tsrc r e' = none →
    e.1 ∈ positions ws r → Relation.EqvGen (fun x y => ∃ u, endPartner ws listOne tsrc r u x = some y) e e' →
    e ∉ srcEnds ws r → e ∉ tgtEnds ws r → e' ∉ srcEnds ws r → e' ∉ tgtEnds ws r → endOut lab e = false →
    StartPref ws listOne tsrc r e e') ∧
  ∀ y ∈ positions ws r,
    (∀ e, Relation.EqvGen (fun x z => ∃ u, endPartner ws listOne tsrc r u x = some z) (y, false) e →
      joinPartner ws listOne tsrc r e ≠ none) →
    (positions ws r).find? (fun z => decide (Linked ws listOne tsrc r y z)) = some y → (labOf lab y).2.2 = true

variable {lab} in
/-- **The start of a strand meeting no place of the boundary is its preferred end without a
partner** (Lemma 14.34): in a
recipe reading each address once, typed by labels, whose tables continue every letter once and continue their letters,
a strand meeting no place of the boundary enters its letter at one of its two ends without a partner exactly when that
end is preferred to the other. -/
theorem OutStarts.start_iff {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (hTy : r.Typed ws) (hL : r.LabelTyped lab ws listOne tsrc)
    (hC : TablesContinue ws listOne tsrc r) (h : OutStarts ws listOne tsrc lab r) {e e' : (ℕ × ℕ) × Bool}
    (hne : e ≠ e') (he : joinPartner ws listOne tsrc r e = none) (he' : joinPartner ws listOne tsrc r e' = none)
    (hpos : e.1 ∈ positions ws r)
    (hlink : Relation.EqvGen (fun x y => ∃ u, endPartner ws listOne tsrc r u x = some y) e e')
    (hes : e ∉ srcEnds ws r) (het : e ∉ tgtEnds ws r) (he's : e' ∉ srcEnds ws r) (he't : e' ∉ tgtEnds ws r) :
    endOut lab e = false ↔ StartPref ws listOne tsrc r e e' := by
  refine ⟨h.1 e e' hne he he' hpos hlink hes het he's he't, fun hp => ?_⟩
  by_contra hno
  obtain ⟨b, -, -, hbo, huniq⟩ := freeEnds_two lab hnd hT hTy hL hC he hpos
  have he'b : e' = b := (huniq e' he' hlink).resolve_left (Ne.symm hne)
  have hout' : endOut lab e' = false := by
    rw [he'b, hbo]
    cases hx : endOut lab e
    · exact absurd hx hno
    · rfl
  exact startPref_asymm hp (h.1 e' e (Ne.symm hne) he' he ((mem_positions_of_eqvGen hlink).mp hpos)
    (Relation.EqvGen.symm _ _ hlink) he's he't hes het hout')

open Classical in
/-- The direction of an end under a labelling with a set of letters read in the other direction. -/
theorem endOut_revOn (F : ℕ × ℕ → Prop) {e : (ℕ × ℕ) × Bool} (he : e.1.2 < (lab e.1.1).length) :
    endOut (revOn F lab) e = if F e.1 then !endOut lab e else endOut lab e := by
  unfold endOut
  rw [labOf_revOn F lab he]
  split_ifs
  · simp only [LabelSeg.rev]
    cases (labOf lab e.1).2.2 <;> cases e.2 <;> rfl
  · rfl

open Classical in
/-- **Every recipe typed by labels is typed by labels starting its strands at their chosen ends** (Lemma 14.34): reading
in the other direction the strands meeting no place of the boundary that enter their letters at the end not preferred,
and the strands without an end without a partner that enter their first letter at its second end, keeps the typing and
the labels of the boundary. -/
theorem exists_outStarts {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (hTy : r.Typed ws) (hC : TablesContinue ws listOne tsrc r)
    (hL : r.LabelTyped lab ws listOne tsrc) :
    ∃ lab' : ℕ → List LabelSeg, r.LabelTyped lab' ws listOne tsrc ∧ r.lblSrc lab' = r.lblSrc lab ∧
      r.lblTgt lab' = r.lblTgt lab ∧ OutStarts ws listOne tsrc lab' r := by
  -- the open strands to read in the other direction
  let Bad : (ℕ × ℕ) × Bool → (ℕ × ℕ) × Bool → Prop := fun a b =>
    joinPartner ws listOne tsrc r a = none ∧ joinPartner ws listOne tsrc r b = none ∧ a.1 ∈ positions ws r ∧
      Relation.EqvGen (fun x y => ∃ u, endPartner ws listOne tsrc r u x = some y) a b ∧ a ≠ b ∧
      b ∉ srcEnds ws r ∧ b ∉ tgtEnds ws r ∧ a ∉ srcEnds ws r ∧ a ∉ tgtEnds ws r ∧ endOut lab a = false ∧
      ¬ StartPref ws listOne tsrc r a b
  -- the closed strands to read in the other direction, by their first letters
  let BadC : ℕ × ℕ → Prop := fun y =>
    y ∈ positions ws r ∧
      (∀ e, Relation.EqvGen (fun x z => ∃ u, endPartner ws listOne tsrc r u x = some z) (y, false) e →
        joinPartner ws listOne tsrc r e ≠ none) ∧
      (positions ws r).find? (fun z => decide (Linked ws listOne tsrc r y z)) = some y ∧ (labOf lab y).2.2 = false
  let F : ℕ × ℕ → Prop := fun x => (∃ a b, Bad a b ∧ Linked ws listOne tsrc r x a.1) ∨
    ∃ y, BadC y ∧ Linked ws listOne tsrc r x y
  have hF : ∀ x y φ, Joins ws listOne tsrc r x y φ → (F x ↔ F y) := by
    intro x y φ hj
    have hxy : Linked ws listOne tsrc r x y := Relation.EqvGen.rel _ _ ⟨φ, hj⟩
    constructor
    · rintro (⟨a, b, hab, hxa⟩ | ⟨z, hz, hxz⟩)
      · exact Or.inl ⟨a, b, hab, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxy) hxa⟩
      · exact Or.inr ⟨z, hz, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxy) hxz⟩
    · rintro (⟨a, b, hab, hya⟩ | ⟨z, hz, hyz⟩)
      · exact Or.inl ⟨a, b, hab, Relation.EqvGen.trans _ _ _ hxy hya⟩
      · exact Or.inr ⟨z, hz, Relation.EqvGen.trans _ _ _ hxy hyz⟩
  have hL' := labelTyped_revOn r hF hL
  have hlen := length_lab_of_labelTyped r hL
  have hin : ∀ x ∈ positions ws r, x.2 < (lab x.1).length := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
    obtain ⟨rfl, hlt⟩ := (mem_posWord ws).mp hxa
    rw [hlen _ ha]
    exact hlt
  -- the two ends without a partner of a reversed open strand are the two ends of its bad pair
  have hends : ∀ a b, Bad a b → ∀ e, joinPartner ws listOne tsrc r e = none →
      Relation.EqvGen (fun x y => ∃ u, endPartner ws listOne tsrc r u x = some y) a e → e = a ∨ e = b := by
    intro a b hab e he hae
    obtain ⟨b₀, -, -, -, huniq⟩ := freeEnds_two lab hnd hT hTy hL hC hab.1 hab.2.2.1
    have hbb : b = b₀ := (huniq b hab.2.1 hab.2.2.2.1).resolve_left (Ne.symm hab.2.2.2.2.1)
    rcases huniq e he hae with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans hbb.symm)
  -- an end without a partner lies on no closed strand
  have hnc : ∀ e, joinPartner ws listOne tsrc r e = none → ∀ y, BadC y → ¬ Linked ws listOne tsrc r e.1 y := by
    intro e he y hy hey
    exact hy.2.1 e (eqvGen_ends ws listOne tsrc hnd (Relation.EqvGen.symm _ _ hey) false e.2) he
  -- the letters of the boundary are not reversed
  have hbd : ∀ e, (e ∈ srcEnds ws r ∨ e ∈ tgtEnds ws r) → ¬ F e.1 := by
    rintro e hb (⟨a, b, hab, hea⟩ | ⟨y, hy, hey⟩)
    · have he := joinPartner_boundary ws listOne tsrc r hnd e hb
      have hae := eqvGen_ends ws listOne tsrc hnd (Relation.EqvGen.symm _ _ hea) a.2 e.2
      rcases hends a b hab e he hae with rfl | rfl
      · rcases hb with hb | hb
        · exact hab.2.2.2.2.2.2.2.1 hb
        · exact hab.2.2.2.2.2.2.2.2.1 hb
      · rcases hb with hb | hb
        · exact hab.2.2.2.2.2.1 hb
        · exact hab.2.2.2.2.2.2.1 hb
    · exact hnc e (joinPartner_boundary ws listOne tsrc r hnd e hb) y hy hey
  refine ⟨revOn F lab, hL', ?_, ?_, ⟨?_, ?_⟩⟩
  · rw [lblSrc_eq ws listOne tsrc _ r hL', lblSrc_eq ws listOne tsrc _ r hL]
    refine List.map_congr_left fun xb hxb => ?_
    have hx := srcPos_mem ws r xb hxb
    rw [labOf_revOn F lab (hin _ hx)]
    have hnF : ¬ F xb.1 := hbd xb (Or.inl hxb)
    simp only [hnF, ↓reduceIte]
  · rw [lblTgt_eq ws listOne tsrc _ r hL', lblTgt_eq ws listOne tsrc _ r hL]
    refine List.map_congr_left fun xb hxb => ?_
    have hx := tgtPos_mem ws r xb hxb
    rw [labOf_revOn F lab (hin _ hx)]
    have hnF : ¬ F xb.1 := hbd (xb.1, !xb.2) (Or.inr (List.mem_map.mpr ⟨xb, hxb, rfl⟩))
    simp only [hnF, ↓reduceIte]
  · intro e e' hne he he' hpos hlink hes het he's he't hst
    rw [endOut_revOn lab F (hin _ hpos)] at hst
    by_cases hFe : F e.1
    · simp only [hFe, ↓reduceIte] at hst
      rcases hFe with ⟨a, b, hab, hea⟩ | ⟨y, hy, hey⟩
      · have hae := eqvGen_ends ws listOne tsrc hnd (Relation.EqvGen.symm _ _ hea) a.2 e.2
        rcases hends a b hab e he hae with hea' | heb
        · rw [hea', hab.2.2.2.2.2.2.2.2.2.1] at hst
          exact absurd hst (by decide)
        · have he'a : e' = a := by
            rcases hends a b hab e' he' (Relation.EqvGen.trans _ _ _ hab.2.2.2.1 (heb ▸ hlink)) with h | h
            · exact h
            · exact absurd (heb.trans h.symm) hne
          rw [heb, he'a]
          exact (startPref_total hab.2.2.1 hab.2.2.2.2.1).resolve_left hab.2.2.2.2.2.2.2.2.2.2
      · exact absurd hey (hnc e he y hy)
    · simp only [hFe, ↓reduceIte] at hst
      by_contra hno
      exact hFe (Or.inl ⟨e, e', ⟨he, he', hpos, hlink, hne, he's, he't, hes, het, hst, hno⟩, Relation.EqvGen.refl _⟩)
  · intro y hy hcirc hfind
    rw [labOf_revOn F lab (hin _ hy)]
    by_cases hFy : F y
    · simp only [hFy, ↓reduceIte, LabelSeg.rev]
      rcases hFy with ⟨a, b, hab, hya⟩ | ⟨y₀, hy₀, hyy₀⟩
      · exact absurd hab.1 (hcirc a (eqvGen_ends ws listOne tsrc hnd hya false a.2))
      · have hfind₀ : (positions ws r).find? (fun z => decide (Linked ws listOne tsrc r y z)) = some y₀ := by
          rw [show (fun z => decide (Linked ws listOne tsrc r y z)) = fun z => decide (Linked ws listOne tsrc r y₀ z)
            from funext fun z => decide_eq_decide.mpr ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _
              hyy₀) h, fun h => Relation.EqvGen.trans _ _ _ hyy₀ h⟩]
          exact hy₀.2.2.1
        have hyy : y = y₀ := Option.some.inj (hfind.symm.trans hfind₀)
        subst hyy
        simp [hy₀.2.2.2]
    · simp only [hFy, ↓reduceIte]
      by_contra hno
      exact hFy (Or.inr ⟨y, ⟨hy, hcirc, hfind, by simpa using hno⟩, Relation.EqvGen.refl _⟩)

end Expr

end SymPlGH.Record.Direct
