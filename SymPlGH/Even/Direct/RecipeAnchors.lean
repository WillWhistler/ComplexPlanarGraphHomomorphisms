module

public import SymPlGH.Even.Direct.TerminalCuts

/-!
# The anchored strands of a recipe

Lemma 14.34 (a strand ends at a leg of a bounded coupon that is not a
continuation, at a current argument of a transport, or it is a circle;
a transport `β_(X,M) : XM → NX` has a separate position at each of `M`, `N`),
Lemma 14.34 (every strand has a chosen start, at an end or at a cut of a circle).

In the strands of a recipe (the ends of its letters and their partners, `Expr.joinPartner`, `Expr.endPartner`), a
strand that reaches the end inside an occurrence of an input letter (`Expr.OccIn`) or a place of the target is anchored
when its other ends without a partner are ends at which a strand starts (`Expr.AnchorEnd`): the end inside an
occurrence of an output letter (`Expr.OccOut`), or one of the two current ends inside a transport, its new current
(`Expr.TransportOut`) and its current argument (`Expr.TransportArg`). An open recipe may also reach a place of its
source, which a factor feeds; two places of the target may be joined (`Expr.AnchoredOn`, no directions). A recipe is
anchored when every spelling of it reading distinct addresses is (`Expr.AnchoredRecipe`, over `Expr.WordsRel`). With
the directions of the labels, a strand leaving at a place of the target, or from the end inside an occurrence of an
input letter, ends at a start or at a place at which it enters (`Expr.InputsAnchored`).

The tools: every strand of an arm is a strand of a composite or a tensor product (`Expr.EndLinked.comp_left`, …),
the middle word joins the places of the target of the first arm to those of the source of the second
(`Expr.endLinked_comp_mid`), and a strand from an end without a partner has exactly one other such end, through the walk
between the two kinds of partners (`Expr.exists_otherEnd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)
  (tl : ℕ)

/-! ## The definitions -/

/-- **Two ends of one strand of a recipe** (for Lemma 14.24): the classes of the partners of both kinds. -/
def EndLinked (r : SymPlGH.Record.Direct.Expr) : (ℕ × ℕ) × Bool → (ℕ × ℕ) × Bool → Prop :=
  Relation.EqvGen fun e e' => ∃ u, endPartner ws listOne tsrc r u e = some e'

/-- **The end inside an occurrence of an input letter**: the second end of an input letter of a coupon of no list
`1`. -/
def OccIn (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : Prop :=
  ∃ c ∈ recipeTriples r, listOne c.1 = false ∧ e.1.1 = c.2.1 ∧ e.1.2 < (ws.word c.2.1).length ∧ e.2 = true

/-- **The end inside an occurrence of an output letter**: the first end of an output letter of a coupon of no list
`1` (Lemma 14.34: an occurrence starts the strands of its outputs). -/
def OccOut (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : Prop :=
  ∃ c ∈ recipeTriples r, listOne c.1 = false ∧ e.1.1 = c.2.2 ∧ e.1.2 < (ws.word c.2.2).length ∧ e.2 = false

/-- **The new current of a transport** (Lemma 14.34: it starts a strand read by a variable of the text): the first end
of its first output letter. -/
def TransportOut (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : Prop :=
  ∃ c ∈ recipeTriples r, c.1 = tl ∧ e.1.1 = c.2.2 ∧ e.1.2 = 0 ∧ 0 < (ws.word c.2.2).length ∧ e.2 = false

/-- **The current argument of a transport** (Lemma 14.34): the second end of its last input letter. -/
def TransportArg (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : Prop :=
  ∃ c ∈ recipeTriples r, c.1 = tl ∧ e.1.1 = c.2.1 ∧ e.1.2 + 1 = (ws.word c.2.1).length ∧ e.2 = true

/-- **The current ends inside a transport** (Lemma 14.34): its new current and its current argument. -/
def TransportEnd (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : Prop :=
  TransportOut ws tl r e ∨ TransportArg ws tl r e

/-- **An end at which a strand starts** (for Lemma 14.24): inside an occurrence of an output letter,
or a current end inside
a transport. -/
def AnchorEnd (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : Prop :=
  OccOut ws listOne r e ∨ TransportEnd ws tl r e

/-- **The anchoring of the strands of a recipe, without directions**: every strand through the end inside an occurrence
of an input letter or through a place of the target, all of whose letters are off the rails, has its other ends without
a partner at starts or at places of the source; from a place of the target also at places of the target. -/
def AnchoredOn (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ e, (OccIn ws listOne r e ∨ e ∈ tgtEnds ws r) →
    (∀ e'', EndLinked ws listOne tsrc r e e'' → rail (letterOf ws e''.1) = false) →
    ∀ e', joinPartner ws listOne tsrc r e' = none → EndLinked ws listOne tsrc r e e' → e' ≠ e →
      AnchorEnd ws listOne tl r e' ∨ e' ∈ srcEnds ws r ∨ (e ∈ tgtEnds ws r ∧ e' ∈ tgtEnds ws r)

/-- **Two recipes of one shape reading one word at every pair of matching occurrences**, in the programs `ws` and
`ws'`. -/
def WordsRel (ws' : WordProgram) : SymPlGH.Record.Direct.Expr → SymPlGH.Record.Direct.Expr → Prop
  | .coupon l s t, .coupon l' s' t' => l = l' ∧ ws'.word s' = ws.word s ∧ ws'.word t' = ws.word t
  | .identity w, .identity w' => ws'.word w' = ws.word w
  | .cup w, .cup w' => ws'.word w' = ws.word w
  | .cap w, .cap w' => ws'.word w' = ws.word w
  | .comp f g, .comp f' g' => WordsRel ws' f f' ∧ WordsRel ws' g g'
  | .tensor f g, .tensor f' g' => WordsRel ws' f f' ∧ WordsRel ws' g g'
  | _, _ => False

/-- **An anchored recipe** (Lemma 14.34): every spelling of it reading distinct addresses, typed, whose tables
continue every letter once and continue their letters, is anchored. -/
def AnchoredRecipe (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ ws' r', WordsRel ws ws' r r' → r'.addresses.Nodup → r'.TablesOnce ws' listOne tsrc → r'.Typed ws' →
    TablesContinue ws' listOne tsrc r' → AnchoredOn ws' listOne tsrc rail tl r'

variable (lab : ℕ → List LabelSeg)

/-- **The anchored inputs of a recipe** (for Lemma 14.24), the circles being cut: a strand
off the rails from the end inside an occurrence of an input letter, or from a place of the target at which it leaves,
has its other ends without a partner at starts (inside occurrences of output letters, or at the two current ends of a
transport, each with its own position) or at places of the target at which it enters. -/
def InputsAnchored (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ e, (OccIn ws listOne r e ∨ (e ∈ tgtEnds ws r ∧ endOut lab e = true)) → rail (letterOf ws e.1) = false →
    ∀ e', CutFree ws listOne tsrc (ownerCut ws listOne tsrc rail r) r e' →
      CutLinked ws listOne tsrc (ownerCut ws listOne tsrc rail r) r e e' → e' ≠ e →
        AnchorEnd ws listOne tl r e' ∨ (e' ∈ tgtEnds ws r ∧ endOut lab e' = false)

/-! ## Strands -/

variable {ws listOne tsrc}

/-- Every end is linked to itself. -/
theorem EndLinked.refl' {r : SymPlGH.Record.Direct.Expr} (e : (ℕ × ℕ) × Bool) : EndLinked ws listOne tsrc r e e :=
  Relation.EqvGen.refl e

/-- Linking of ends is symmetric. -/
theorem EndLinked.symm' {r : SymPlGH.Record.Direct.Expr} {a b : (ℕ × ℕ) × Bool}
    (h : EndLinked ws listOne tsrc r a b) : EndLinked ws listOne tsrc r b a :=
  Relation.EqvGen.symm _ _ h

/-- Linking of ends is transitive. -/
theorem EndLinked.trans' {r : SymPlGH.Record.Direct.Expr} {a b c : (ℕ × ℕ) × Bool}
    (h₁ : EndLinked ws listOne tsrc r a b) (h₂ : EndLinked ws listOne tsrc r b c) : EndLinked ws listOne tsrc r a c :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- An end is linked to its flipped end. -/
theorem endLinked_flip {r : SymPlGH.Record.Direct.Expr} (e : (ℕ × ℕ) × Bool) :
    EndLinked ws listOne tsrc r e (e.1, !e.2) :=
  Relation.EqvGen.rel _ _ ⟨true, rfl⟩

/-- An end is linked to its join partner. -/
theorem endLinked_of_joinPartner {r : SymPlGH.Record.Direct.Expr} {e e' : (ℕ × ℕ) × Bool}
    (h : joinPartner ws listOne tsrc r e = some e') : EndLinked ws listOne tsrc r e e' :=
  Relation.EqvGen.rel _ _ ⟨false, h⟩

/-- The ends of a strand through a letter of the recipe are ends of letters of the recipe. -/
theorem mem_positions_of_endLinked {r : SymPlGH.Record.Direct.Expr} {a b : (ℕ × ℕ) × Bool}
    (h : EndLinked ws listOne tsrc r a b) : a.1 ∈ positions ws r → b.1 ∈ positions ws r := by
  have key : ∀ x y, EndLinked ws listOne tsrc r x y → (x.1 ∈ positions ws r ↔ y.1 ∈ positions ws r) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
        obtain ⟨u, hu⟩ := hxy
        cases u
        · simp only [endPartner, Bool.false_eq_true, ↓reduceIte] at hu
          exact ⟨fun _ => (joinPartner_mem ws listOne tsrc r hu).2, fun _ => (joinPartner_mem ws listOne tsrc r hu).1⟩
        · simp only [endPartner, ↓reduceIte, Option.some.injEq] at hu
          rw [← hu]
    | refl => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key a b h).mp

/-- **The letters of the ends of one strand are on one strand of letters.** -/
theorem linked_of_endLinked {r : SymPlGH.Record.Direct.Expr} {a b : (ℕ × ℕ) × Bool}
    (h : EndLinked ws listOne tsrc r a b) : Linked ws listOne tsrc r a.1 b.1 := by
  induction h with
  | rel x y hxy =>
      obtain ⟨u, hu⟩ := hxy
      cases u
      · simp only [endPartner, Bool.false_eq_true, ↓reduceIte] at hu
        obtain ⟨φ, hJ, -⟩ := joinPartner_joins ws listOne tsrc r hu
        rcases hJ with hJ | hJ
        · exact Relation.EqvGen.rel _ _ ⟨φ, hJ⟩
        · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, hJ⟩)
      · simp only [endPartner, ↓reduceIte, Option.some.injEq] at hu
        rw [← hu]
        exact Relation.EqvGen.refl _
  | refl => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-! ## The strands of the arms are strands of the composite -/

/-- An end partner in the left factor is an end partner in the composite. -/
theorem endPartner_comp_left {f g : SymPlGH.Record.Direct.Expr} {u : Bool} {e e' : (ℕ × ℕ) × Bool}
    (h : endPartner ws listOne tsrc f u e = some e') : endPartner ws listOne tsrc (.comp f g) u e = some e' := by
  cases u
  · simp only [endPartner, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [joinPartner_comp, h, Option.orElse_some]
  · exact h

/-- An end partner in the right factor is an end partner in the composite. -/
theorem endPartner_comp_right {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.comp f g).addresses.Nodup) {u : Bool}
    {e e' : (ℕ × ℕ) × Bool} (h : endPartner ws listOne tsrc g u e = some e') :
    endPartner ws listOne tsrc (.comp f g) u e = some e' := by
  cases u
  · simp only [endPartner, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hpg := (joinPartner_mem ws listOne tsrc g h).1
    rw [joinPartner_comp, joinPartner_eq_none_of_not_mem ws listOne tsrc (r := f)
      (fun hpf => disjoint_positions_append ws hnd hpf hpg), Option.orElse_none, h, Option.orElse_some]
  · exact h

/-- An end partner in the left factor is an end partner in the tensor. -/
theorem endPartner_tensor_left {f g : SymPlGH.Record.Direct.Expr} {u : Bool} {e e' : (ℕ × ℕ) × Bool}
    (h : endPartner ws listOne tsrc f u e = some e') : endPartner ws listOne tsrc (.tensor f g) u e = some e' := by
  cases u
  · simp only [endPartner, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [joinPartner_tensor, h, Option.orElse_some]
  · exact h

/-- An end partner in the right factor is an end partner in the tensor. -/
theorem endPartner_tensor_right {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.tensor f g).addresses.Nodup)
    {u : Bool} {e e' : (ℕ × ℕ) × Bool} (h : endPartner ws listOne tsrc g u e = some e') :
    endPartner ws listOne tsrc (.tensor f g) u e = some e' := by
  cases u
  · simp only [endPartner, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hpg := (joinPartner_mem ws listOne tsrc g h).1
    rw [joinPartner_tensor, joinPartner_eq_none_of_not_mem ws listOne tsrc (r := f)
      (fun hpf => disjoint_positions_append ws hnd hpf hpg), Option.orElse_none, h]
  · exact h

/-- The classes of a relation whose steps are steps of another lie inside the classes of the other. -/
theorem EndLinked.mono {r r' : SymPlGH.Record.Direct.Expr}
    (step : ∀ u e e', endPartner ws listOne tsrc r u e = some e' → endPartner ws listOne tsrc r' u e = some e')
    {a b : (ℕ × ℕ) × Bool} (h : EndLinked ws listOne tsrc r a b) : EndLinked ws listOne tsrc r' a b := by
  induction h with
  | rel x y hxy =>
      obtain ⟨u, hu⟩ := hxy
      exact Relation.EqvGen.rel _ _ ⟨u, step u x y hu⟩
  | refl => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **A strand of the first arm is a strand of the composite.** -/
theorem EndLinked.comp_left {f g : SymPlGH.Record.Direct.Expr} {a b : (ℕ × ℕ) × Bool}
    (h : EndLinked ws listOne tsrc f a b) : EndLinked ws listOne tsrc (.comp f g) a b :=
  h.mono fun _ _ _ hu => endPartner_comp_left hu

/-- **A strand of the second arm is a strand of the composite.** -/
theorem EndLinked.comp_right {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.comp f g).addresses.Nodup)
    {a b : (ℕ × ℕ) × Bool} (h : EndLinked ws listOne tsrc g a b) : EndLinked ws listOne tsrc (.comp f g) a b :=
  h.mono fun _ _ _ hu => endPartner_comp_right hnd hu

/-- **A strand of the first factor is a strand of the tensor product.** -/
theorem EndLinked.tensor_left {f g : SymPlGH.Record.Direct.Expr} {a b : (ℕ × ℕ) × Bool}
    (h : EndLinked ws listOne tsrc f a b) : EndLinked ws listOne tsrc (.tensor f g) a b :=
  h.mono fun _ _ _ hu => endPartner_tensor_left hu

/-- **A strand of the second factor is a strand of the tensor product.** -/
theorem EndLinked.tensor_right {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.tensor f g).addresses.Nodup)
    {a b : (ℕ × ℕ) × Bool} (h : EndLinked ws listOne tsrc g a b) : EndLinked ws listOne tsrc (.tensor f g) a b :=
  h.mono fun _ _ _ hu => endPartner_tensor_right hnd hu

/-- **The middle word joins the places of the target of the first arm to those of the source of the second.** -/
theorem joinPartner_comp_get {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.comp f g).addresses.Nodup) {k : ℕ}
    (hf : k < (tgtEnds ws f).length) (hg : k < (srcEnds ws g).length) :
    joinPartner ws listOne tsrc (.comp f g) (tgtEnds ws f)[k] = some (srcEnds ws g)[k] := by
  have hnf := (List.nodup_append.mp hnd).1
  have hmem : (tgtEnds ws f)[k] ∈ tgtEnds ws f := List.getElem_mem hf
  have hpf := mem_positions_of_tgtEnds ws hmem
  rw [joinPartner_comp, joinPartner_boundary ws listOne tsrc f hnf _ (Or.inr hmem), Option.orElse_none,
    joinPartner_eq_none_of_not_mem ws listOne tsrc (r := g) (fun hpg => disjoint_positions_append ws hnd hpf hpg),
    Option.orElse_none]
  simp only [hmem, ↓reduceIte]
  rw [List.Nodup.idxOf_getElem (tgtEnds_nodup ws f hnf)]
  exact List.getElem?_eq_getElem hg

/-- The matching target and source ends at the middle of a composite are linked. -/
theorem endLinked_comp_mid {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.comp f g).addresses.Nodup) {k : ℕ}
    (hf : k < (tgtEnds ws f).length) (hg : k < (srcEnds ws g).length) :
    EndLinked ws listOne tsrc (.comp f g) (tgtEnds ws f)[k] (srcEnds ws g)[k] :=
  endLinked_of_joinPartner (joinPartner_comp_get hnd hf hg)

/-! ## The other end of a strand -/

/-- The states of a walk between the two kinds of partners lie on the strand of its first state. -/
theorem endLinked_of_pairSeq {r : SymPlGH.Record.Direct.Expr} {s : ((ℕ × ℕ) × Bool) × Bool} :
    ∀ (k : ℕ) {t : ((ℕ × ℕ) × Bool) × Bool}, pairSeq (endPartner ws listOne tsrc r) k s = some t →
      EndLinked ws listOne tsrc r s.1 t.1
  | 0, t, h => by
      simp only [pairSeq, Option.some.injEq] at h
      rw [← h]
      exact Relation.EqvGen.refl _
  | k + 1, t, h => by
      obtain ⟨⟨x, u⟩, hx, hst⟩ := pairSeq_pred _ h
      simp only [pairStep, Option.map_eq_some_iff] at hst
      obtain ⟨y, hy, rfl⟩ := hst
      exact Relation.EqvGen.trans _ _ _ (endLinked_of_pairSeq k hx) (Relation.EqvGen.rel _ _ ⟨u, hy⟩)

/-- **No end is its own partner** in a recipe reading each address once whose tables continue their letters. -/
theorem endPartner_ne_self {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hC : TablesContinue ws listOne tsrc r) : ∀ u x, endPartner ws listOne tsrc r u x ≠ some x := by
  intro u x h
  cases u
  · simp only [endPartner, Bool.false_eq_true, ↓reduceIte] at h
    exact joinPartner_ne_self ws listOne tsrc r hnd hC x h
  · simp only [endPartner, ↓reduceIte, Option.some.injEq] at h
    have := congrArg Prod.snd h
    cases hx : x.2 <;> simp_all

/-- **A strand from an end without a partner has exactly one other end without a partner** (Lemma 14.34: the strands are
paths), reached by the walk from the end: the last state of the walk, of the other kind. -/
theorem exists_otherEnd {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (hC : TablesContinue ws listOne tsrc r) {a : (ℕ × ℕ) × Bool}
    (ha : joinPartner ws listOne tsrc r a = none) (hpos : a.1 ∈ positions ws r) :
    ∃ b L, pairSeq (endPartner ws listOne tsrc r) L (a, true) = some (b, false) ∧ b ≠ a ∧
      joinPartner ws listOne tsrc r b = none ∧
      ∀ e', joinPartner ws listOne tsrc r e' = none → EndLinked ws listOne tsrc r a e' → e' = a ∨ e' = b := by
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
  refine ⟨b, L, ht, fun hba => ?_, hb, fun e' he' hlink => ?_⟩
  · subst hba
    have h0 : pairSeq (endPartner ws listOne tsrc r) 0 (b, true) = some (b, true) := rfl
    have hL := pairSeq_elem_unique hinv (endPartner_ne_self hnd hC) hstart L h0 (by simpa using ht)
    subst hL
    simp [pairSeq] at ht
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

/-- **The other end found is every other end**: an end without a partner on the strand of an end without a partner,
distinct from it, is every such end. -/
theorem eq_of_otherEnd {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (hC : TablesContinue ws listOne tsrc r) {a x : (ℕ × ℕ) × Bool}
    (ha : joinPartner ws listOne tsrc r a = none) (hpos : a.1 ∈ positions ws r)
    (hx : joinPartner ws listOne tsrc r x = none) (hax : EndLinked ws listOne tsrc r a x) (hxa : x ≠ a)
    {e' : (ℕ × ℕ) × Bool} (he' : joinPartner ws listOne tsrc r e' = none) (hae : EndLinked ws listOne tsrc r a e')
    (hea : e' ≠ a) : e' = x := by
  obtain ⟨b, -, -, -, -, huniq⟩ := exists_otherEnd hnd hT hC ha hpos
  rcases huniq x hx hax with h | h
  · exact absurd h hxa
  · rcases huniq e' he' hae with h' | h'
    · exact absurd h' hea
    · rw [h', h]

/-! ## Ends without a partner -/

/-- **The end inside a coupon of no list `1` has no partner.** -/
theorem joinPartner_occ {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ recipeTriples r) (hl : listOne c.1 = false) {e : (ℕ × ℕ) × Bool} (he : InsideEnd c e) :
    joinPartner ws listOne tsrc r e = none := by
  rw [joinPartner_insideEnd ws listOne tsrc r hnd c hc e he]
  simp [joinPartner, hl]

/-- An occurrence input has no join partner. -/
theorem joinPartner_of_occIn {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {e : (ℕ × ℕ) × Bool}
    (h : OccIn ws listOne r e) : joinPartner ws listOne tsrc r e = none := by
  obtain ⟨c, hc, hl, h1, -, h2⟩ := h
  exact joinPartner_occ hnd hc hl (Or.inr ⟨h1, h2⟩)

/-- An occurrence output has no join partner. -/
theorem joinPartner_of_occOut {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {e : (ℕ × ℕ) × Bool}
    (h : OccOut ws listOne r e) : joinPartner ws listOne tsrc r e = none := by
  obtain ⟨c, hc, hl, h1, -, h2⟩ := h
  exact joinPartner_occ hnd hc hl (Or.inl ⟨h1, h2⟩)

/-- An occurrence input lies at a position of the recipe. -/
theorem positions_of_occIn {r : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool} (h : OccIn ws listOne r e) :
    e.1 ∈ positions ws r := by
  obtain ⟨c, hc, -, h1, h2, -⟩ := h
  exact List.mem_flatMap.mpr ⟨c.2.1, (recipeTriples_addresses r c hc).1, (mem_posWord ws).mpr ⟨h1, h1 ▸ h2⟩⟩

/-- **A needy end has no partner**: the end inside an occurrence of an input letter, or a place of the target. -/
theorem joinPartner_of_needy {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {e : (ℕ × ℕ) × Bool}
    (h : OccIn ws listOne r e ∨ e ∈ tgtEnds ws r) : joinPartner ws listOne tsrc r e = none := by
  rcases h with h | h
  · exact joinPartner_of_occIn hnd h
  · exact joinPartner_boundary ws listOne tsrc r hnd e (Or.inr h)

/-- An occurrence input or a target end lies at a position of the recipe. -/
theorem positions_of_needy {r : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool}
    (h : OccIn ws listOne r e ∨ e ∈ tgtEnds ws r) : e.1 ∈ positions ws r := by
  rcases h with h | h
  · exact positions_of_occIn h
  · exact mem_positions_of_tgtEnds ws h

end Expr

end SymPlGH.Record.Direct
