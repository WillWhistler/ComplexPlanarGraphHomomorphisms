module

public import SymPlGH.Even.Direct.TerminalStrands
public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabelsTrace

/-!
# The ends of the strands of a recipe

Lemma 14.23 (a strand is a path through the nodes with one start; it ends at a
leg of a bounded coupon that is not a continuation) and Lemma 14.34.

Every letter of a recipe has two ends (`(x, false)`, `(x, true)`): the places where its word meets the atoms around it,
or, at a coupon, the place of the letter inside the coupon. Two ends are partners when a composite joins them along its
middle word or a table joins them inside (`Expr.joinPartner`); the two ends of one letter are partners of the other
kind. A strand is a walk alternating between the two kinds of partners. With the labels of a typed recipe every end has
a direction (`Expr.endOut`: the strand leaves the letter there), and partners of both kinds have opposite directions; so
the walk from an end with no partner reaches the one other end of its strand with no partner, of the other direction.

* `Expr.FreeEnd.strand_end`: the strand of an end of a letter off the target with no partner through a join, at which
  it enters its letter (`Expr.FreeEnd`), has one other end without a partner, at which it leaves its letter;
  `Expr.FreeEnd.port`: its strand meets at most one place of the target of the recipe, at which it leaves;
* `Expr.freeStart_end`, `Expr.freeStart_port`: the same for a leaving output letter of a coupon whose end inside the
  coupon has no partner (`Expr.FreeStart`, a free end by `Expr.freeEnd_of_freeStart`);
  `Expr.freeStart_unique`: one such start per strand;
* `Expr.linked_of_conn`: two places of the boundary joined by a strand of a typed recipe (`Expr.Conn`) carry letters of
  one strand.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## Walks alternating between two partner maps -/

section PairWalk

variable {α : Type} {P : Bool → α → Option α}

/-- **A quantity flipped by every partner flips with the kind along a walk.** -/
theorem pairSeq_flip {f : α → Bool} (hf : ∀ u x y, P u x = some y → f y = !f x) :
    ∀ (k : ℕ) {s t : α × Bool}, pairSeq P k s = some t → (f t.1 != t.2) = (f s.1 != s.2)
  | 0, s, t, h => by
      simp only [pairSeq, Option.some.injEq] at h
      rw [h]
  | k + 1, s, t, h => by
      obtain ⟨t', ht', hst⟩ := pairSeq_pred P h
      rw [← pairSeq_flip hf k ht']
      obtain ⟨x, u⟩ := t'
      simp only [pairStep, Option.map_eq_some_iff] at hst
      obtain ⟨y, hy, rfl⟩ := hst
      simp only [hf u x y hy]
      cases f x <;> cases u <;> rfl

/-- **A state without a partner of the kind it was not reached through is the first state** of a walk with involutive
partner maps. -/
theorem pairSeq_eq_zero (hinv : ∀ u x y, P u x = some y → P u y = some x) {k : ℕ} {s t : α × Bool}
    (h : pairSeq P k s = some t) (ht : P (!t.2) t.1 = none) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
      obtain ⟨t', -, hst⟩ := pairSeq_pred P h
      exact absurd hst (pairStep_ne_start hinv ht t')

/-- **A walk inside a finite set of states reaches a last state.** -/
theorem pairSeq_last (hinv : ∀ u x y, P u x = some y → P u y = some x) {s : α × Bool}
    (hstart : P (!s.2) s.1 = none) (F : Finset (α × Bool)) (hF : ∀ j t, pairSeq P j s = some t → t ∈ F) :
    ∃ L t, pairSeq P L s = some t ∧ pairStep P t = none := by
  by_contra hne
  push Not at hne
  have hall : ∀ L, ∃ t, pairSeq P L s = some t := by
    intro L
    induction L with
    | zero => exact ⟨s, rfl⟩
    | succ L ih =>
        obtain ⟨t, ht⟩ := ih
        obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.mp (hne L t ht)
        exact ⟨t', pairSeq_succ_of P ht ht'⟩
  obtain ⟨t, ht⟩ := hall F.card
  exact lt_irrefl _ (pairSeq_lt_card hinv hstart F hF ht)

/-- **The last state of a walk is unique.** -/
theorem pairSeq_last_unique {s t t' : α × Bool} {L L' : ℕ} (h : pairSeq P L s = some t)
    (hn : pairStep P t = none) (h' : pairSeq P L' s = some t') (hn' : pairStep P t' = none) : t = t' := by
  have key : ∀ {L L' : ℕ} {t t' : α × Bool}, pairSeq P L s = some t → pairStep P t = none →
      pairSeq P L' s = some t' → L' ≤ L := by
    intro L L' t t' h hn h'
    by_contra hlt
    push Not at hlt
    obtain ⟨u, hu⟩ := pairSeq_some_of_le P h' (L + 1) hlt
    rw [pairSeq_succ', h] at hu
    simp [hn] at hu
  have e : L = L' := le_antisymm (key h' hn' h) (key h hn h')
  subst e
  rw [h] at h'
  exact Option.some.inj h'

end PairWalk

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-! ## The ends and their partners -/

/-- The ends of the letters at the target of a recipe: a letter read forward ends at its second end there. -/
def tgtEnds (r : SymPlGH.Record.Direct.Expr) : List ((ℕ × ℕ) × Bool) :=
  (r.tgtPos ws).map fun xb => (xb.1, !xb.2)

/-- The ends of the letters at the source of a recipe: a letter read forward ends at its first end there. -/
def srcEnds (r : SymPlGH.Record.Direct.Expr) : List ((ℕ × ℕ) × Bool) := r.srcPos ws

/-- The letters of the words of a recipe. -/
def positions (r : SymPlGH.Record.Direct.Expr) : List (ℕ × ℕ) := r.addresses.flatMap (posWord ws)

open Classical in
/-- **The partner of an end through a join of a recipe** (for Lemma 9.14): at a table of list `1`, the end inside the
table of a continued output and that of its source (an input, or across a bend an output); at a composite, the ends
facing each other across the middle word. -/
def joinPartner : SymPlGH.Record.Direct.Expr → (ℕ × ℕ) × Bool → Option ((ℕ × ℕ) × Bool)
  | .coupon l s t, e =>
      if listOne l = true then
        if e.1.1 = t ∧ e.2 = false ∧ e.1.2 < (ws.word t).length then
          match tsrc l (ws.word s).length (ws.word t).length e.1.2 with
          | some i =>
              if i < (ws.word s).length then some ((s, i), true)
              else if i - (ws.word s).length < (ws.word t).length then some ((t, i - (ws.word s).length), false)
              else none
          | none => none
        else if e.1.1 = s ∧ e.2 = true ∧ e.1.2 < (ws.word s).length then
          ((List.range (ws.word t).length).find? fun j =>
            decide (tsrc l (ws.word s).length (ws.word t).length j = some e.1.2)).map fun j => ((t, j), false)
        else none
      else none
  | .identity _, _ => none
  | .cup _, _ => none
  | .cap _, _ => none
  | .comp f g, e =>
      (joinPartner f e).orElse fun _ => (joinPartner g e).orElse fun _ =>
        if e ∈ tgtEnds ws f then (srcEnds ws g)[(tgtEnds ws f).idxOf e]?
        else if e ∈ srcEnds ws g then (tgtEnds ws f)[(srcEnds ws g).idxOf e]?
        else none
  | .tensor f g, e => (joinPartner f e).orElse fun _ => joinPartner g e

/-- **The partners of an end**: of kind `true` the other end of its letter, of kind `false` its partner through a
join. -/
def endPartner (r : SymPlGH.Record.Direct.Expr) (u : Bool) (e : (ℕ × ℕ) × Bool) : Option ((ℕ × ℕ) × Bool) :=
  if u then some (e.1, !e.2) else joinPartner ws listOne tsrc r e

/-- **The direction of an end** under a labelling: the strand leaves its letter at the end. -/
def endOut (lab : ℕ → List LabelSeg) (e : (ℕ × ℕ) × Bool) : Bool := (labOf lab e.1).2.2 == e.2

/-! ## The ends lie on the letters of the recipe -/

/-- A target position is at a position of the recipe. -/
theorem mem_positions_of_tgtPos {r : SymPlGH.Record.Direct.Expr} {xb : (ℕ × ℕ) × Bool} (h : xb ∈ r.tgtPos ws) :
    xb.1 ∈ positions ws r := tgtPos_mem ws r xb h

/-- A source position is at a position of the recipe. -/
theorem mem_positions_of_srcPos {r : SymPlGH.Record.Direct.Expr} {xb : (ℕ × ℕ) × Bool} (h : xb ∈ r.srcPos ws) :
    xb.1 ∈ positions ws r := srcPos_mem ws r xb h

/-- A target end is at a position of the recipe. -/
theorem mem_positions_of_tgtEnds {r : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool} (h : e ∈ tgtEnds ws r) :
    e.1 ∈ positions ws r := by
  obtain ⟨xb, hxb, rfl⟩ := List.mem_map.mp h
  exact mem_positions_of_tgtPos ws (xb := xb) hxb

/-- A source end is at a position of the recipe. -/
theorem mem_positions_of_srcEnds {r : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool} (h : e ∈ srcEnds ws r) :
    e.1 ∈ positions ws r := mem_positions_of_srcPos ws h

/-- A position of the left factor is a position of the composite. -/
theorem positions_comp_left {f g : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} (h : x ∈ positions ws f) :
    x ∈ positions ws (.comp f g) := by
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨a, List.mem_append_left _ ha, hx⟩

/-- A position of the right factor is a position of the composite. -/
theorem positions_comp_right {f g : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} (h : x ∈ positions ws g) :
    x ∈ positions ws (.comp f g) := by
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨a, List.mem_append_right _ ha, hx⟩

/-- A position of the left factor is a position of the tensor. -/
theorem positions_tensor_left {f g : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} (h : x ∈ positions ws f) :
    x ∈ positions ws (.tensor f g) := by
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨a, List.mem_append_left _ ha, hx⟩

/-- A position of the right factor is a position of the tensor. -/
theorem positions_tensor_right {f g : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} (h : x ∈ positions ws g) :
    x ∈ positions ws (.tensor f g) := by
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨a, List.mem_append_right _ ha, hx⟩

/-- **The partners of an end through a join are ends of letters of the recipe**, both of them. -/
theorem joinPartner_mem : ∀ (r : SymPlGH.Record.Direct.Expr) {e e' : (ℕ × ℕ) × Bool},
    joinPartner ws listOne tsrc r e = some e' → e.1 ∈ positions ws r ∧ e'.1 ∈ positions ws r
  | .coupon l s t, e, e', h => by
      simp only [joinPartner] at h
      split_ifs at h with hl h1 h2
      · split at h
        · rename_i i _
          split_ifs at h with h3 h4
          · simp only [Option.some.injEq] at h
            subst h
            exact ⟨List.mem_flatMap.mpr ⟨t, by simp [addresses], (mem_posWord ws).mpr ⟨h1.1, h1.2.2⟩⟩,
              List.mem_flatMap.mpr ⟨s, by simp [addresses], (mem_posWord ws).mpr ⟨rfl, h3⟩⟩⟩
          · simp only [Option.some.injEq] at h
            subst h
            exact ⟨List.mem_flatMap.mpr ⟨t, by simp [addresses], (mem_posWord ws).mpr ⟨h1.1, h1.2.2⟩⟩,
              List.mem_flatMap.mpr ⟨t, by simp [addresses], (mem_posWord ws).mpr ⟨rfl, h4⟩⟩⟩
        · exact absurd h (by simp)
      · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
        have hjr := List.mem_of_find?_eq_some hj
        exact ⟨List.mem_flatMap.mpr ⟨s, by simp [addresses], (mem_posWord ws).mpr ⟨h2.1, h2.2.2⟩⟩,
          List.mem_flatMap.mpr ⟨t, by simp [addresses], (mem_posWord ws).mpr ⟨rfl, List.mem_range.mp hjr⟩⟩⟩
  | .identity _, _, _, h => by simp [joinPartner] at h
  | .cup _, _, _, h => by simp [joinPartner] at h
  | .cap _, _, _, h => by simp [joinPartner] at h
  | .comp f g, e, e', h => by
      simp only [joinPartner] at h
      cases hf : joinPartner ws listOne tsrc f e with
      | some e₁ =>
          rw [hf, Option.orElse_some, Option.some.injEq] at h
          subst h
          obtain ⟨h1, h2⟩ := joinPartner_mem f hf
          exact ⟨positions_comp_left ws h1, positions_comp_left ws h2⟩
      | none =>
          rw [hf, Option.orElse_none] at h
          cases hg : joinPartner ws listOne tsrc g e with
          | some e₂ =>
              rw [hg, Option.orElse_some, Option.some.injEq] at h
              subst h
              obtain ⟨h1, h2⟩ := joinPartner_mem g hg
              exact ⟨positions_comp_right ws h1, positions_comp_right ws h2⟩
          | none =>
              rw [hg, Option.orElse_none] at h
              split_ifs at h with h1 h2
              · exact ⟨positions_comp_left ws (mem_positions_of_tgtEnds ws h1),
                  positions_comp_right ws (mem_positions_of_srcEnds ws (List.mem_of_getElem? h))⟩
              · exact ⟨positions_comp_right ws (mem_positions_of_srcEnds ws h2),
                  positions_comp_left ws (mem_positions_of_tgtEnds ws (List.mem_of_getElem? h))⟩
  | .tensor f g, e, e', h => by
      simp only [joinPartner] at h
      cases hf : joinPartner ws listOne tsrc f e with
      | some e₁ =>
          rw [hf, Option.orElse_some, Option.some.injEq] at h
          subst h
          obtain ⟨h1, h2⟩ := joinPartner_mem f hf
          exact ⟨positions_tensor_left ws h1, positions_tensor_left ws h2⟩
      | none =>
          rw [hf, Option.orElse_none] at h
          obtain ⟨h1, h2⟩ := joinPartner_mem g h
          exact ⟨positions_tensor_right ws h1, positions_tensor_right ws h2⟩

/-! ## The ends of the arms are apart -/

/-- The two factors of a recipe with distinct addresses have disjoint positions. -/
theorem disjoint_positions_append {f g : SymPlGH.Record.Direct.Expr} (h : (f.addresses ++ g.addresses).Nodup)
    {x : ℕ × ℕ} (hf : x ∈ positions ws f) (hg : x ∈ positions ws g) : False := by
  obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hf
  obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hg
  have e1 := ((mem_posWord ws).mp hxa).1
  have e2 := ((mem_posWord ws).mp hxb).1
  exact List.disjoint_of_nodup_append h ha (e1 ▸ e2 ▸ hb)

/-- An end outside the positions has no join partner. -/
theorem joinPartner_eq_none_of_not_mem {r : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool}
    (h : e.1 ∉ positions ws r) : joinPartner ws listOne tsrc r e = none := by
  cases hj : joinPartner ws listOne tsrc r e with
  | none => rfl
  | some e' => exact absurd (joinPartner_mem ws listOne tsrc r hj).1 h

/-- **The source and the target ends of a recipe are apart.** -/
theorem srcEnds_tgtEnds_disjoint : ∀ (r : SymPlGH.Record.Direct.Expr), r.addresses.Nodup →
    ∀ e ∈ srcEnds ws r, e ∉ tgtEnds ws r
  | .coupon _ s t, hnd, e, hs, ht => by
      simp only [srcEnds, srcPos, tgtEnds, tgtPos, List.map_map, List.mem_map, Function.comp_apply] at hs ht
      obtain ⟨x, hx, rfl⟩ := hs
      obtain ⟨y, hy, he⟩ := ht
      have h1 := ((mem_posWord ws).mp hx).1
      have h2 := ((mem_posWord ws).mp hy).1
      simp only [Prod.mk.injEq] at he
      have hst : s ≠ t := by simp [addresses] at hnd; exact hnd
      exact hst (h1 ▸ h2 ▸ congrArg Prod.fst he.1).symm
  | .identity w, _, e, hs, ht => by
      simp only [srcEnds, srcPos, tgtEnds, tgtPos, List.map_map, List.mem_map, Function.comp_apply] at hs ht
      obtain ⟨x, -, rfl⟩ := hs
      obtain ⟨y, -, he⟩ := ht
      simp at he
  | .cup _, _, e, hs, _ => by simp [srcEnds, srcPos] at hs
  | .cap _, _, e, _, ht => by simp [tgtEnds, tgtPos] at ht
  | .comp f g, hnd, e, hs, ht => by
      exact disjoint_positions_append ws hnd (mem_positions_of_srcEnds ws (r := f) hs)
        (mem_positions_of_tgtEnds ws (r := g) ht)
  | .tensor f g, hnd, e, hs, ht => by
      simp only [srcEnds, srcPos, tgtEnds, tgtPos, List.map_append, List.mem_append] at hs ht
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rcases hs with hs | hs <;> rcases ht with ht | ht
      · exact srcEnds_tgtEnds_disjoint f hf e hs ht
      · exact disjoint_positions_append ws hnd (mem_positions_of_srcEnds ws (r := f) hs)
          (mem_positions_of_tgtEnds ws (r := g) ht)
      · exact disjoint_positions_append ws hnd (mem_positions_of_tgtEnds ws (r := f) ht)
          (mem_positions_of_srcEnds ws (r := g) hs)
      · exact srcEnds_tgtEnds_disjoint g hg e hs ht

/-- **The boundary ends of a recipe have no partner through a join inside it.** -/
theorem joinPartner_boundary : ∀ (r : SymPlGH.Record.Direct.Expr), r.addresses.Nodup →
    ∀ e, (e ∈ srcEnds ws r ∨ e ∈ tgtEnds ws r) → joinPartner ws listOne tsrc r e = none
  | .coupon l s t, hnd, e, he => by
      have hst : s ≠ t := by simp [addresses] at hnd; exact hnd
      simp only [srcEnds, srcPos, tgtEnds, tgtPos, List.map_map, List.mem_map, Function.comp_apply] at he
      simp only [joinPartner]
      rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · have h1 := ((mem_posWord ws).mp hx).1
        split_ifs <;> simp_all
      · have h1 := ((mem_posWord ws).mp hx).1
        split_ifs <;> simp_all
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .cap _, _, _, _ => rfl
  | .comp f g, hnd, e, he => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      simp only [joinPartner]
      rcases he with he | he
      · -- a source end of the first arm
        have hpf := mem_positions_of_srcEnds ws (r := f) he
        rw [joinPartner_boundary f hf e (Or.inl he), Option.orElse_none,
          joinPartner_eq_none_of_not_mem ws listOne tsrc (r := g)
            (fun hpg => disjoint_positions_append ws hnd hpf hpg), Option.orElse_none]
        have h1 : e ∉ tgtEnds ws f := srcEnds_tgtEnds_disjoint ws f hf e he
        have h2 : e ∉ srcEnds ws g := fun h => disjoint_positions_append ws hnd hpf (mem_positions_of_srcEnds ws h)
        simp [h1, h2]
      · -- a target end of the second arm
        have hpg := mem_positions_of_tgtEnds ws (r := g) he
        rw [joinPartner_eq_none_of_not_mem ws listOne tsrc (r := f)
            (fun hpf => disjoint_positions_append ws hnd hpf hpg), Option.orElse_none,
          joinPartner_boundary g hg e (Or.inr he), Option.orElse_none]
        have h1 : e ∉ tgtEnds ws f := fun h => disjoint_positions_append ws hnd (mem_positions_of_tgtEnds ws h) hpg
        have h2 : e ∉ srcEnds ws g := fun h => srcEnds_tgtEnds_disjoint ws g hg e h he
        simp [h1, h2]
  | .tensor f g, hnd, e, he => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      simp only [joinPartner]
      simp only [srcEnds, srcPos, tgtEnds, tgtPos, List.map_append, List.mem_append] at he
      rcases he with (he | he) | (he | he)
      · rw [joinPartner_boundary f hf e (Or.inl he), Option.orElse_none]
        exact joinPartner_eq_none_of_not_mem ws listOne tsrc
          (fun hpg => disjoint_positions_append ws hnd (mem_positions_of_srcEnds ws (r := f) he) hpg)
      · rw [joinPartner_eq_none_of_not_mem ws listOne tsrc (r := f)
          (fun hpf => disjoint_positions_append ws hnd hpf (mem_positions_of_srcEnds ws (r := g) he)),
          Option.orElse_none]
        exact joinPartner_boundary g hg e (Or.inl he)
      · rw [joinPartner_boundary f hf e (Or.inr (by simpa [tgtEnds] using he)), Option.orElse_none]
        exact joinPartner_eq_none_of_not_mem ws listOne tsrc
          (fun hpg => disjoint_positions_append ws hnd
            (mem_positions_of_tgtEnds ws (r := f) (by simpa [tgtEnds] using he)) hpg)
      · rw [joinPartner_eq_none_of_not_mem ws listOne tsrc (r := f)
          (fun hpf => disjoint_positions_append ws hnd hpf
            (mem_positions_of_tgtEnds ws (r := g) (by simpa [tgtEnds] using he))), Option.orElse_none]
        exact joinPartner_boundary g hg e (Or.inr (by simpa [tgtEnds] using he))

/-! ## The partners are involutions -/

/-- The positions of a word have no repeats. -/
theorem nodup_posWord (w : ℕ) : (posWord ws w).Nodup := by
  unfold posWord
  exact (List.nodup_range).map fun i j h => by simpa using h

/-- **The source ends of a recipe are distinct.** -/
theorem srcEnds_nodup : ∀ (r : SymPlGH.Record.Direct.Expr), r.addresses.Nodup → (srcEnds ws r).Nodup
  | .coupon _ s _, _ => (nodup_posWord ws s).map fun x y h => by simpa using h
  | .identity w, _ => (nodup_posWord ws w).map fun x y h => by simpa using h
  | .cup _, _ => List.nodup_nil
  | .cap w, _ => by
      simp only [srcEnds, srcPos]
      refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr ((nodup_posWord ws w).map fun x y h => by simpa using h),
        (nodup_posWord ws w).map fun x y h => by simpa using h, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_reverse, List.mem_map] at ha hb
      obtain ⟨x, -, rfl⟩ := ha
      obtain ⟨y, -, rfl⟩ := hb
      simp at hab
  | .comp f _, hnd => srcEnds_nodup f (List.nodup_append.mp hnd).1
  | .tensor f g, hnd => by
      simp only [srcEnds, srcPos]
      refine List.nodup_append.mpr ⟨srcEnds_nodup f (List.nodup_append.mp hnd).1,
        srcEnds_nodup g (List.nodup_append.mp hnd).2.1, ?_⟩
      intro a ha b hb hab
      subst hab
      exact disjoint_positions_append ws hnd (mem_positions_of_srcEnds ws (r := f) ha)
        (mem_positions_of_srcEnds ws (r := g) hb)

/-- **The target ends of a recipe are distinct.** -/
theorem tgtEnds_nodup : ∀ (r : SymPlGH.Record.Direct.Expr), r.addresses.Nodup → (tgtEnds ws r).Nodup
  | .coupon _ _ t, _ => by
      simp only [tgtEnds, tgtPos, List.map_map]
      exact (nodup_posWord ws t).map fun x y h => by simpa using h
  | .identity w, _ => by
      simp only [tgtEnds, tgtPos, List.map_map]
      exact (nodup_posWord ws w).map fun x y h => by simpa using h
  | .cup w, _ => by
      simp only [tgtEnds, tgtPos, List.map_append, List.map_reverse, List.map_map]
      refine List.nodup_append.mpr ⟨(nodup_posWord ws w).map fun x y h => by simpa using h,
        List.nodup_reverse.mpr ((nodup_posWord ws w).map fun x y h => by simpa using h), ?_⟩
      intro a ha b hb hab
      simp only [List.mem_reverse, List.mem_map, Function.comp_apply] at ha hb
      obtain ⟨x, -, rfl⟩ := ha
      obtain ⟨y, -, rfl⟩ := hb
      simp at hab
  | .cap _, _ => List.nodup_nil
  | .comp _ g, hnd => tgtEnds_nodup g (List.nodup_append.mp hnd).2.1
  | .tensor f g, hnd => by
      simp only [tgtEnds, tgtPos, List.map_append]
      refine List.nodup_append.mpr ⟨tgtEnds_nodup f (List.nodup_append.mp hnd).1,
        tgtEnds_nodup g (List.nodup_append.mp hnd).2.1, ?_⟩
      intro a ha b hb hab
      subst hab
      exact disjoint_positions_append ws hnd (mem_positions_of_tgtEnds ws (r := f) ha)
        (mem_positions_of_tgtEnds ws (r := g) hb)

/-- The first index in a range with a property held by one index only is that index. -/
theorem find?_range_eq {m j : ℕ} {P : ℕ → Prop} [DecidablePred P] (hj : j < m) (hP : P j)
    (huniq : ∀ j' < m, P j' → j' = j) : (List.range m).find? (fun k => decide (P k)) = some j := by
  obtain ⟨k, hk⟩ : ∃ k, (List.range m).find? (fun k => decide (P k)) = some k :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨j, List.mem_range.mpr hj, by simpa using hP⟩)
  have hkm := List.mem_range.mp (List.mem_of_find?_eq_some hk)
  have hPk : P k := by simpa using List.find?_some hk
  rw [hk, huniq k hkm hPk]

/-- **The partners through the joins are mutual**, when the recipe reads each address once and its tables continue
every letter at most once. -/
theorem joinPartner_inv : ∀ (r : SymPlGH.Record.Direct.Expr), r.addresses.Nodup → r.TablesOnce ws listOne tsrc →
    ∀ {e e' : (ℕ × ℕ) × Bool}, joinPartner ws listOne tsrc r e = some e' → joinPartner ws listOne tsrc r e' = some e
  | .coupon l s t, hnd, hT, e, e', h => by
      have hst : s ≠ t := by simp [addresses] at hnd; exact hnd
      simp only [joinPartner] at h
      split_ifs at h with hl h1 h2
      · obtain ⟨huniq, hbend⟩ := hT hl
        split at h
        · rename_i i hi
          split_ifs at h with h3 h4
          · simp only [Option.some.injEq] at h
            subst h
            obtain ⟨⟨x1, x2⟩, b⟩ := e
            simp only at h1 hi ⊢
            obtain ⟨rfl, rfl, hx⟩ := h1
            simp only [joinPartner, hl, ↓reduceIte, hst, Bool.true_eq_false, false_and, h3, and_self]
            rw [find?_range_eq hx hi fun j' hj' h' => huniq j' hj' x2 hx i h' hi]
            rfl
          · simp only [Option.some.injEq] at h
            subst h
            obtain ⟨⟨x1, x2⟩, b⟩ := e
            simp only at h1 hi ⊢
            obtain ⟨rfl, rfl, hx⟩ := h1
            have hb := hbend (i - (ws.word s).length) h4 x2 hx (by rw [hi]; congr 1; omega)
            simp only [joinPartner, hl, ↓reduceIte, h4, and_self, hb]
            simp only [show ¬ ((ws.word s).length + x2 < (ws.word s).length) by omega, ↓reduceIte,
              show (ws.word s).length + x2 - (ws.word s).length = x2 by omega, hx]
        · exact absurd h (by simp)
      · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
        have hjm := List.mem_range.mp (List.mem_of_find?_eq_some hj)
        have hsrc : tsrc l (ws.word s).length (ws.word t).length j = some e.1.2 := by
          simpa using List.find?_some hj
        obtain ⟨⟨x1, x2⟩, b⟩ := e
        simp only at h2 hsrc ⊢
        obtain ⟨rfl, rfl, hx⟩ := h2
        simp only [joinPartner, hl, ↓reduceIte, hjm, and_self, hsrc, hx]
  | .identity _, _, _, _, _, h => by simp [joinPartner] at h
  | .cup _, _, _, _, _, h => by simp [joinPartner] at h
  | .cap _, _, _, _, _, h => by simp [joinPartner] at h
  | .comp f g, hnd, hT, e, e', h => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      simp only [joinPartner] at h ⊢
      cases hfe : joinPartner ws listOne tsrc f e with
      | some e₁ =>
          rw [hfe, Option.orElse_some, Option.some.injEq] at h
          subst h
          rw [joinPartner_inv f hf hT.1 hfe, Option.orElse_some]
      | none =>
          rw [hfe, Option.orElse_none] at h
          cases hge : joinPartner ws listOne tsrc g e with
          | some e₂ =>
              rw [hge, Option.orElse_some, Option.some.injEq] at h
              subst h
              have hpg := (joinPartner_mem ws listOne tsrc g hge).2
              rw [joinPartner_eq_none_of_not_mem ws listOne tsrc (r := f)
                (fun hpf => disjoint_positions_append ws hnd hpf hpg), Option.orElse_none,
                joinPartner_inv g hg hT.2 hge, Option.orElse_some]
          | none =>
              rw [hge, Option.orElse_none] at h
              split_ifs at h with h1 h2
              · -- from a target end of the first arm to a source end of the second
                have he' : e' ∈ srcEnds ws g := List.mem_of_getElem? h
                have hpg := mem_positions_of_srcEnds ws he'
                rw [joinPartner_eq_none_of_not_mem ws listOne tsrc (r := f)
                    (fun hpf => disjoint_positions_append ws hnd hpf hpg), Option.orElse_none,
                  joinPartner_boundary ws listOne tsrc g hg e' (Or.inl he'), Option.orElse_none]
                have hn1 : e' ∉ tgtEnds ws f := fun hm =>
                  disjoint_positions_append ws hnd (mem_positions_of_tgtEnds ws hm) hpg
                simp only [hn1, he', ↓reduceIte]
                obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
                rw [List.Nodup.idxOf_getElem (srcEnds_nodup ws g hg)]
                exact List.getElem?_eq_some_iff.mpr ⟨List.idxOf_lt_length_of_mem h1, List.getElem_idxOf _⟩
              · -- from a source end of the second arm to a target end of the first
                have he' : e' ∈ tgtEnds ws f := List.mem_of_getElem? h
                have hpf := mem_positions_of_tgtEnds ws he'
                rw [joinPartner_boundary ws listOne tsrc f hf e' (Or.inr he'), Option.orElse_none,
                  joinPartner_eq_none_of_not_mem ws listOne tsrc (r := g)
                    (fun hpg => disjoint_positions_append ws hnd hpf hpg), Option.orElse_none]
                simp only [he', ↓reduceIte]
                obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
                rw [List.Nodup.idxOf_getElem (tgtEnds_nodup ws f hf)]
                exact List.getElem?_eq_some_iff.mpr ⟨List.idxOf_lt_length_of_mem h2, List.getElem_idxOf _⟩
  | .tensor f g, hnd, hT, e, e', h => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      simp only [joinPartner] at h ⊢
      cases hfe : joinPartner ws listOne tsrc f e with
      | some e₁ =>
          rw [hfe, Option.orElse_some, Option.some.injEq] at h
          subst h
          rw [joinPartner_inv f hf hT.1 hfe, Option.orElse_some]
      | none =>
          rw [hfe, Option.orElse_none] at h
          have hpg := (joinPartner_mem ws listOne tsrc g h).2
          rw [joinPartner_eq_none_of_not_mem ws listOne tsrc (r := f)
            (fun hpf => disjoint_positions_append ws hnd hpf hpg), Option.orElse_none]
          exact joinPartner_inv g hg hT.2 h


/-! ## The partners through the joins are the joins -/

/-- A target end gives the target position with the flipped bit. -/
theorem tgtPos_of_tgtEnds {r : SymPlGH.Record.Direct.Expr} {k : ℕ} {e : (ℕ × ℕ) × Bool}
    (h : (tgtEnds ws r)[k]? = some e) : (r.tgtPos ws)[k]? = some (e.1, !e.2) := by
  unfold tgtEnds at h
  rw [List.getElem?_map] at h
  obtain ⟨xb, hxb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [hxb]
  simp

/-- A target position gives the target end with the flipped bit. -/
theorem tgtEnds_of_tgtPos {r : SymPlGH.Record.Direct.Expr} {k : ℕ} {x : ℕ × ℕ} {a : Bool}
    (h : (r.tgtPos ws)[k]? = some (x, a)) : (tgtEnds ws r)[k]? = some (x, !a) := by
  unfold tgtEnds
  rw [List.getElem?_map, h]
  rfl

/-- **A partner through a join is a joined letter**, at the end facing it. -/
theorem joinPartner_joins : ∀ (r : SymPlGH.Record.Direct.Expr) {e e' : (ℕ × ℕ) × Bool},
    joinPartner ws listOne tsrc r e = some e' → ∃ φ, (Joins ws listOne tsrc r e.1 e'.1 φ ∨
      Joins ws listOne tsrc r e'.1 e.1 φ) ∧ e'.2 = (e.2 == φ)
  | .coupon l s t, e, e', h => by
      obtain ⟨⟨x1, x2⟩, b⟩ := e
      simp only [joinPartner] at h
      split_ifs at h with hl h1 h2
      · obtain ⟨rfl, rfl, hx⟩ := h1
        split at h
        · rename_i i hi
          split_ifs at h with h3 h4
          · obtain rfl := Option.some.inj h
            exact ⟨false, Or.inl ⟨hl, x2, i, hx, by omega, hi, rfl, by simp [h3]⟩, rfl⟩
          · obtain rfl := Option.some.inj h
            exact ⟨true, Or.inl ⟨hl, x2, i, hx, by omega, hi, rfl, by simp [h3]⟩, rfl⟩
        · exact absurd h (by simp)
      · obtain ⟨rfl, rfl, hx⟩ := h2
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
        have hjm := List.mem_range.mp (List.mem_of_find?_eq_some hj)
        have hsrc : tsrc l (ws.word x1).length (ws.word t).length j = some x2 := by
          simpa using List.find?_some hj
        exact ⟨false, Or.inr ⟨hl, j, x2, hjm, by omega, hsrc, rfl, by simp [hx]⟩, rfl⟩
  | .identity _, _, _, h => by simp [joinPartner] at h
  | .cup _, _, _, h => by simp [joinPartner] at h
  | .cap _, _, _, h => by simp [joinPartner] at h
  | .comp f g, e, e', h => by
      simp only [joinPartner] at h
      cases hf : joinPartner ws listOne tsrc f e with
      | some e₁ =>
          rw [hf, Option.orElse_some, Option.some.injEq] at h
          subst h
          obtain ⟨φ, hJ, he⟩ := joinPartner_joins f hf
          exact ⟨φ, hJ.imp Or.inl Or.inl, he⟩
      | none =>
          rw [hf, Option.orElse_none] at h
          cases hg : joinPartner ws listOne tsrc g e with
          | some e₂ =>
              rw [hg, Option.orElse_some, Option.some.injEq] at h
              subst h
              obtain ⟨φ, hJ, he⟩ := joinPartner_joins g hg
              exact ⟨φ, hJ.imp (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inl h)), he⟩
          | none =>
              rw [hg, Option.orElse_none] at h
              split_ifs at h with h1 h2
              · have hk := tgtPos_of_tgtEnds ws (List.getElem?_eq_some_iff.mpr
                  ⟨List.idxOf_lt_length_of_mem h1, List.getElem_idxOf _⟩)
                refine ⟨(!e.2) != e'.2, Or.inl (Or.inr (Or.inr ⟨_, !e.2, e'.2, hk, h, rfl⟩)), ?_⟩
                rcases e with ⟨_, _ | _⟩ <;> rcases e' with ⟨_, _ | _⟩ <;> rfl
              · have hk := tgtPos_of_tgtEnds ws h
                refine ⟨(!e'.2) != e.2, Or.inr (Or.inr (Or.inr ⟨_, !e'.2, e.2, hk,
                  List.getElem?_eq_some_iff.mpr ⟨List.idxOf_lt_length_of_mem h2, List.getElem_idxOf _⟩, rfl⟩)), ?_⟩
                rcases e with ⟨_, _ | _⟩ <;> rcases e' with ⟨_, _ | _⟩ <;> rfl
  | .tensor f g, e, e', h => by
      simp only [joinPartner] at h
      cases hf : joinPartner ws listOne tsrc f e with
      | some e₁ =>
          rw [hf, Option.orElse_some, Option.some.injEq] at h
          subst h
          obtain ⟨φ, hJ, he⟩ := joinPartner_joins f hf
          exact ⟨φ, hJ.imp Or.inl Or.inl, he⟩
      | none =>
          rw [hf, Option.orElse_none] at h
          obtain ⟨φ, hJ, he⟩ := joinPartner_joins g h
          exact ⟨φ, hJ.imp Or.inr Or.inr, he⟩

/-- **Joined letters are partners through the joins**, at some of their ends. -/
theorem joins_joinPartner : ∀ (r : SymPlGH.Record.Direct.Expr), r.addresses.Nodup → ∀ {x y : ℕ × ℕ} {φ : Bool},
    Joins ws listOne tsrc r x y φ → ∃ a b, joinPartner ws listOne tsrc r (x, a) = some (y, b)
  | .coupon l s t, _, x, y, φ, h => by
      obtain ⟨hl, j, i, hj, hi, hsrc, rfl, hcase⟩ := h
      by_cases hin : i < (ws.word s).length
      · simp only [hin, ↓reduceIte] at hcase
        obtain ⟨rfl, -⟩ := hcase
        exact ⟨false, true, by simp [joinPartner, hl, hj, hsrc, hin]⟩
      · simp only [hin, ↓reduceIte] at hcase
        obtain ⟨rfl, -⟩ := hcase
        have hin' : i - (ws.word s).length < (ws.word t).length := by omega
        exact ⟨false, false, by simp [joinPartner, hl, hj, hsrc, hin, hin']⟩
  | .identity _, _, _, _, _, h => (h : False).elim
  | .cup _, _, _, _, _, h => (h : False).elim
  | .cap _, _, _, _, _, h => (h : False).elim
  | .comp f g, hnd, x, y, φ, h => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      simp only [joinPartner]
      rcases h with h | h | ⟨k, a, b, hx, hy, -⟩
      · obtain ⟨a, b, hab⟩ := joins_joinPartner f hf h
        exact ⟨a, b, by rw [hab, Option.orElse_some]⟩
      · obtain ⟨a, b, hab⟩ := joins_joinPartner g hg h
        have hpg := (joinPartner_mem ws listOne tsrc g hab).1
        refine ⟨a, b, ?_⟩
        rw [joinPartner_eq_none_of_not_mem ws listOne tsrc (r := f)
          (fun hpf => disjoint_positions_append ws hnd hpf hpg), Option.orElse_none, hab, Option.orElse_some]
      · have hxe := tgtEnds_of_tgtPos ws hx
        have hxm : (x, !a) ∈ tgtEnds ws f := List.mem_of_getElem? hxe
        have hpf := mem_positions_of_tgtEnds ws hxm
        refine ⟨!a, b, ?_⟩
        rw [joinPartner_boundary ws listOne tsrc f hf (x, !a) (Or.inr hxm), Option.orElse_none,
          joinPartner_eq_none_of_not_mem ws listOne tsrc (r := g)
            (fun hpg => disjoint_positions_append ws hnd hpf hpg), Option.orElse_none]
        simp only [hxm, ↓reduceIte]
        obtain ⟨hk, hk'⟩ := List.getElem?_eq_some_iff.mp hxe
        rw [← hk', List.Nodup.idxOf_getElem (tgtEnds_nodup ws f hf)]
        exact hy
  | .tensor f g, hnd, x, y, φ, h => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      simp only [joinPartner]
      rcases h with h | h
      · obtain ⟨a, b, hab⟩ := joins_joinPartner f hf h
        exact ⟨a, b, by rw [hab, Option.orElse_some]⟩
      · obtain ⟨a, b, hab⟩ := joins_joinPartner g hg h
        have hpg := (joinPartner_mem ws listOne tsrc g hab).1
        refine ⟨a, b, ?_⟩
        rw [joinPartner_eq_none_of_not_mem ws listOne tsrc (r := f)
          (fun hpf => disjoint_positions_append ws hnd hpf hpg), Option.orElse_none]
        exact hab

variable (lab : ℕ → List LabelSeg)

/-- Flipping a label segment flips its direction by `φ`. -/
theorem labelFlip_dir (φ : Bool) (z : LabelSeg) : (LabelSeg.flip φ z).2.2 = (z.2.2 != φ) := by
  cases φ <;> simp [LabelSeg.flip, LabelSeg.dual]

/-- **Partners through the joins have opposite directions**, in a recipe typed by labels and on words, with tables
continuing their letters. -/
theorem joinPartner_out {r : SymPlGH.Record.Direct.Expr} (hL : r.LabelTyped lab ws listOne tsrc) (hT : r.Typed ws)
    (hC : TablesContinue ws listOne tsrc r) {e e' : (ℕ × ℕ) × Bool}
    (h : joinPartner ws listOne tsrc r e = some e') : endOut lab e' = !endOut lab e := by
  obtain ⟨φ, hJ, he⟩ := joinPartner_joins ws listOne tsrc r h
  have hd : (labOf lab e.1).2.2 = ((labOf lab e'.1).2.2 != φ) := by
    rcases hJ with hJ | hJ
    · rw [(labLetter_of_joins ws listOne tsrc lab r hL hT hC _ _ _ hJ).1, labelFlip_dir]
    · rw [(labLetter_of_joins ws listOne tsrc lab r hL hT hC _ _ _ hJ).1, labelFlip_dir]
      cases φ <;> simp
  unfold endOut
  rw [he, hd]
  cases (labOf lab e'.1).2.2 <;> cases φ <;> cases e.2 <;> rfl

/-- The join partner in a composite is found in the left factor, then the right factor, then at the
middle. -/
theorem joinPartner_comp (f g : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) :
    joinPartner ws listOne tsrc (.comp f g) e = (joinPartner ws listOne tsrc f e).orElse fun _ =>
      (joinPartner ws listOne tsrc g e).orElse fun _ =>
        if e ∈ tgtEnds ws f then (srcEnds ws g)[(tgtEnds ws f).idxOf e]?
        else if e ∈ srcEnds ws g then (tgtEnds ws f)[(srcEnds ws g).idxOf e]? else none := rfl

/-- The join partner in a tensor is found in the left factor, then the right factor. -/
theorem joinPartner_tensor (f g : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) :
    joinPartner ws listOne tsrc (.tensor f g) e =
      (joinPartner ws listOne tsrc f e).orElse fun _ => joinPartner ws listOne tsrc g e := rfl

/-! ## The ends inside the coupons -/

/-- **An end of a letter of a coupon inside it**: the second end of an output letter, the first end of an input
letter. -/
def InsideEnd (c : ℕ × ℕ × ℕ) (e : (ℕ × ℕ) × Bool) : Prop :=
  (e.1.1 = c.2.2 ∧ e.2 = false) ∨ (e.1.1 = c.2.1 ∧ e.2 = true)

/-- An end inside a triple lies at an address of the recipe. -/
theorem insideEnd_addr {r : SymPlGH.Record.Direct.Expr} {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r)
    {e : (ℕ × ℕ) × Bool} (he : InsideEnd c e) : e.1.1 ∈ r.addresses := by
  obtain ⟨h1, h2⟩ := recipeTriples_addresses r c hc
  rcases he with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
    exact h2
  · rw [h]
    exact h1

/-- A position of a recipe lies at one of its addresses. -/
theorem addr_of_mem_positions {r : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} (h : x ∈ positions ws r) :
    x.1 ∈ r.addresses := by
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp h
  rw [((mem_posWord ws).mp hx).1]
  exact ha

/-- **The ends of the letters of a coupon inside it are no ends of the boundary of the recipe.** -/
theorem insideEnd_not_boundary : ∀ (r : SymPlGH.Record.Direct.Expr), r.addresses.Nodup → ∀ c ∈ recipeTriples r,
    ∀ e, InsideEnd c e → e ∉ srcEnds ws r ∧ e ∉ tgtEnds ws r
  | .coupon l s t, hnd, c, hc, e, he => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      have hst : s ≠ t := by simp [addresses] at hnd; exact hnd
      simp only [InsideEnd] at he
      refine ⟨fun hs => ?_, fun ht => ?_⟩
      · simp only [srcEnds, srcPos, List.mem_map] at hs
        obtain ⟨x, hx, rfl⟩ := hs
        have h1 := ((mem_posWord ws).mp hx).1
        rcases he with ⟨h2, -⟩ | ⟨-, h3⟩
        · exact hst (h1.symm.trans h2)
        · exact Bool.noConfusion h3
      · simp only [tgtEnds, tgtPos, List.map_map, List.mem_map, Function.comp_apply] at ht
        obtain ⟨x, hx, rfl⟩ := ht
        have h1 := ((mem_posWord ws).mp hx).1
        rcases he with ⟨-, h3⟩ | ⟨h2, -⟩
        · exact Bool.noConfusion h3
        · exact hst (h2.symm.trans h1)
  | .identity _, _, c, hc, _, _ => by simp [recipeTriples] at hc
  | .cup _, _, c, hc, _, _ => by simp [recipeTriples] at hc
  | .cap _, _, c, hc, _, _ => by simp [recipeTriples] at hc
  | .comp f g, hnd, c, hc, e, he => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rcases List.mem_append.mp hc with hc | hc
      · refine ⟨(insideEnd_not_boundary f hf c hc e he).1, fun ht => ?_⟩
        exact List.disjoint_of_nodup_append hnd (insideEnd_addr hc he)
          (addr_of_mem_positions ws (mem_positions_of_tgtEnds ws (r := g) ht))
      · refine ⟨fun hs => ?_, (insideEnd_not_boundary g hg c hc e he).2⟩
        exact List.disjoint_of_nodup_append hnd
          (addr_of_mem_positions ws (mem_positions_of_srcEnds ws (r := f) hs)) (insideEnd_addr hc he)
  | .tensor f g, hnd, c, hc, e, he => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      refine ⟨fun hs => ?_, fun ht => ?_⟩
      · simp only [srcEnds, srcPos, List.mem_append] at hs
        rcases List.mem_append.mp hc with hc | hc <;> rcases hs with hs | hs
        · exact (insideEnd_not_boundary f hf c hc e he).1 hs
        · exact List.disjoint_of_nodup_append hnd (insideEnd_addr hc he)
            (addr_of_mem_positions ws (mem_positions_of_srcEnds ws (r := g) hs))
        · exact List.disjoint_of_nodup_append hnd
            (addr_of_mem_positions ws (mem_positions_of_srcEnds ws (r := f) hs)) (insideEnd_addr hc he)
        · exact (insideEnd_not_boundary g hg c hc e he).1 hs
      · simp only [tgtEnds, tgtPos, List.map_append, List.mem_append] at ht
        rcases List.mem_append.mp hc with hc | hc <;> rcases ht with ht | ht
        · exact (insideEnd_not_boundary f hf c hc e he).2 ht
        · exact List.disjoint_of_nodup_append hnd (insideEnd_addr hc he)
            (addr_of_mem_positions ws (mem_positions_of_tgtEnds ws (r := g) ht))
        · exact List.disjoint_of_nodup_append hnd
            (addr_of_mem_positions ws (mem_positions_of_tgtEnds ws (r := f) ht)) (insideEnd_addr hc he)
        · exact (insideEnd_not_boundary g hg c hc e he).2 ht

/-- **The partner of an end inside a coupon is its partner inside the coupon.** -/
theorem joinPartner_insideEnd : ∀ (r : SymPlGH.Record.Direct.Expr), r.addresses.Nodup → ∀ c ∈ recipeTriples r,
    ∀ e, InsideEnd c e → joinPartner ws listOne tsrc r e = joinPartner ws listOne tsrc (.coupon c.1 c.2.1 c.2.2) e
  | .coupon l s t, _, c, hc, e, _ => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      rfl
  | .identity _, _, c, hc, _, _ => by simp [recipeTriples] at hc
  | .cup _, _, c, hc, _, _ => by simp [recipeTriples] at hc
  | .cap _, _, c, hc, _, _ => by simp [recipeTriples] at hc
  | .comp f g, hnd, c, hc, e, he => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rcases List.mem_append.mp hc with hc' | hc'
      · have hpg : e.1 ∉ positions ws g := fun h =>
          List.disjoint_of_nodup_append hnd (insideEnd_addr hc' he) (addr_of_mem_positions ws h)
        have h1 : e ∉ tgtEnds ws f := (insideEnd_not_boundary ws f hf c hc' e he).2
        have h2 : e ∉ srcEnds ws g := fun h => hpg (mem_positions_of_srcEnds ws h)
        rw [joinPartner_comp, joinPartner_insideEnd f hf c hc' e he,
          joinPartner_eq_none_of_not_mem ws listOne tsrc hpg]
        cases joinPartner ws listOne tsrc (.coupon c.1 c.2.1 c.2.2) e with
        | some e' => rfl
        | none => simp [h1, h2]
      · have hpf : e.1 ∉ positions ws f := fun h =>
          List.disjoint_of_nodup_append hnd (addr_of_mem_positions ws h) (insideEnd_addr hc' he)
        have h1 : e ∉ tgtEnds ws f := fun h => hpf (mem_positions_of_tgtEnds ws h)
        have h2 : e ∉ srcEnds ws g := (insideEnd_not_boundary ws g hg c hc' e he).1
        rw [joinPartner_comp, joinPartner_eq_none_of_not_mem ws listOne tsrc hpf, Option.orElse_none,
          joinPartner_insideEnd g hg c hc' e he]
        cases joinPartner ws listOne tsrc (.coupon c.1 c.2.1 c.2.2) e with
        | some e' => rfl
        | none => simp [h1, h2]
  | .tensor f g, hnd, c, hc, e, he => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rcases List.mem_append.mp hc with hc' | hc'
      · have hpg : e.1 ∉ positions ws g := fun h =>
          List.disjoint_of_nodup_append hnd (insideEnd_addr hc' he) (addr_of_mem_positions ws h)
        rw [joinPartner_tensor, joinPartner_insideEnd f hf c hc' e he,
          joinPartner_eq_none_of_not_mem ws listOne tsrc hpg]
        cases joinPartner ws listOne tsrc (.coupon c.1 c.2.1 c.2.2) e with
        | some e' => rfl
        | none => rfl
      · have hpf : e.1 ∉ positions ws f := fun h =>
          List.disjoint_of_nodup_append hnd (addr_of_mem_positions ws h) (insideEnd_addr hc' he)
        rw [joinPartner_tensor, joinPartner_eq_none_of_not_mem ws listOne tsrc hpf, Option.orElse_none]
        exact joinPartner_insideEnd g hg c hc' e he

/-! ## The strand of a start as a walk between its ends -/

/-- **The partners of the ends are mutual**, when the recipe reads each address once and its tables continue every
letter at most once. -/
theorem endPartner_inv (r : SymPlGH.Record.Direct.Expr) (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) :
    ∀ u e e', endPartner ws listOne tsrc r u e = some e' → endPartner ws listOne tsrc r u e' = some e
  | true, e, e', h => by
      simp only [endPartner, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h
      simp
  | false, e, e', h => by
      simp only [endPartner, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact joinPartner_inv ws listOne tsrc r hnd hT h

/-- **Partners have opposite directions.** -/
theorem endPartner_out {r : SymPlGH.Record.Direct.Expr} (hL : r.LabelTyped lab ws listOne tsrc) (hT : r.Typed ws)
    (hC : TablesContinue ws listOne tsrc r) :
    ∀ u e e', endPartner ws listOne tsrc r u e = some e' → endOut lab e' = !endOut lab e
  | true, e, e', h => by
      simp only [endPartner, ↓reduceIte, Option.some.injEq] at h
      subst h
      dsimp only [endOut]
      cases (labOf lab e.1).2.2 <;> cases e.2 <;> rfl
  | false, e, e', h => by
      simp only [endPartner, Bool.false_eq_true, ↓reduceIte] at h
      exact joinPartner_out ws listOne tsrc lab hL hT hC h

/-- The ends of a walk from an end of a letter of the recipe are ends of letters of the recipe. -/
theorem pairSeq_positions {r : SymPlGH.Record.Direct.Expr} {s : ((ℕ × ℕ) × Bool) × Bool}
    (hs : s.1.1 ∈ positions ws r) :
    ∀ (k : ℕ) {t : ((ℕ × ℕ) × Bool) × Bool}, pairSeq (endPartner ws listOne tsrc r) k s = some t →
      t.1.1 ∈ positions ws r
  | 0, t, h => by
      simp only [pairSeq, Option.some.injEq] at h
      rw [← h]
      exact hs
  | k + 1, t, h => by
      obtain ⟨t', ht', hst⟩ := pairSeq_pred _ h
      have ih := pairSeq_positions hs k ht'
      obtain ⟨x, u⟩ := t'
      simp only [pairStep, Option.map_eq_some_iff] at hst
      obtain ⟨y, hy, rfl⟩ := hst
      cases u
      · simp only [endPartner, Bool.false_eq_true, ↓reduceIte] at hy
        exact (joinPartner_mem ws listOne tsrc r hy).2
      · simp only [endPartner, ↓reduceIte, Option.some.injEq] at hy
        rw [← hy]
        exact ih

/-- **The ends of the letters of one strand are joined by partners.** -/
theorem eqvGen_ends {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {x y : ℕ × ℕ}
    (h : Linked ws listOne tsrc r x y) (a b : Bool) :
    Relation.EqvGen (fun e e' => ∃ u, endPartner ws listOne tsrc r u e = some e') (x, a) (y, b) := by
  have hflip : ∀ z (a b : Bool),
      Relation.EqvGen (fun e e' => ∃ u, endPartner ws listOne tsrc r u e = some e') (z, a) (z, b) := by
    intro z a b
    by_cases hab : b = a
    · subst hab
      exact Relation.EqvGen.refl _
    · have hb : b = !a := by cases a <;> cases b <;> simp_all
      subst hb
      exact Relation.EqvGen.rel _ _ ⟨true, by simp [endPartner]⟩
  induction h generalizing a b with
  | rel x y hxy =>
      obtain ⟨φ, hJ⟩ := hxy
      obtain ⟨a', b', hab⟩ := joins_joinPartner ws listOne tsrc r hnd hJ
      have hstep : Relation.EqvGen (fun e e' => ∃ u, endPartner ws listOne tsrc r u e = some e') (x, a') (y, b') :=
        Relation.EqvGen.rel _ _ ⟨false, by simpa [endPartner] using hab⟩
      exact Relation.EqvGen.trans _ _ _ (hflip x a a') (Relation.EqvGen.trans _ _ _ hstep (hflip y b' b))
  | refl x => exact hflip x a b
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ (ih b a)
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ (ih₁ a false) (ih₂ false b)

/-- **A start of a strand at a coupon** (Lemma 14.23: a strand ends at a leg of a bounded coupon that is not a
continuation): a leaving output letter of a coupon of the recipe whose end inside the coupon has no partner there. -/
def FreeStart (r : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ) : Prop :=
  ∃ c ∈ recipeTriples r, x.1 = c.2.2 ∧ x.2 < (ws.word c.2.2).length ∧ (labOf lab x).2.2 = true ∧
    joinPartner ws listOne tsrc (.coupon c.1 c.2.1 c.2.2) (x, false) = none

/-- A free start has no join partner and is not a target end. -/
theorem freeStart_props {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {x : ℕ × ℕ}
    (hx : FreeStart ws listOne tsrc lab r x) :
    joinPartner ws listOne tsrc r (x, false) = none ∧ (x, false) ∉ tgtEnds ws r ∧ x ∈ positions ws r ∧
      endOut lab (x, false) = false := by
  obtain ⟨c, hc, h1, h2, h3, h4⟩ := hx
  have hin : InsideEnd c (x, false) := Or.inl ⟨h1, rfl⟩
  refine ⟨by rw [joinPartner_insideEnd ws listOne tsrc r hnd c hc _ hin]; exact h4,
    (insideEnd_not_boundary ws r hnd c hc _ hin).2, ?_, by simp [endOut, h3]⟩
  exact List.mem_flatMap.mpr ⟨c.2.2, (recipeTriples_addresses r c hc).2, (mem_posWord ws).mpr ⟨h1, h2⟩⟩

/-- **An end at which a strand starts** (Section 14): an end of a letter of the recipe off its target, with no partner
through a join, at which the strand does not leave its letter. -/
def FreeEnd (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : Prop :=
  e.1 ∈ positions ws r ∧ joinPartner ws listOne tsrc r e = none ∧ e ∉ tgtEnds ws r ∧ endOut lab e = false

/-- **The end inside its coupon of a start at a coupon is free.** -/
theorem freeEnd_of_freeStart {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {x : ℕ × ℕ}
    (hx : FreeStart ws listOne tsrc lab r x) : FreeEnd ws listOne tsrc lab r (x, false) := by
  obtain ⟨h1, h2, h3, h4⟩ := freeStart_props ws listOne tsrc lab hnd hx
  exact ⟨h3, h1, h2, h4⟩

/-- **The strand of a free end meets one other end without a partner, at which it leaves its letter** (Section 14). -/
theorem FreeEnd.strand_end {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (hL : r.LabelTyped lab ws listOne tsrc) (hTy : r.Typed ws)
    (hC : TablesContinue ws listOne tsrc r) {e₀ : (ℕ × ℕ) × Bool} (he : FreeEnd ws listOne tsrc lab r e₀) :
    ∃ e₁, endOut lab e₁ = true ∧ ∀ y, Linked ws listOne tsrc r e₀.1 y → ∀ b,
      joinPartner ws listOne tsrc r (y, b) = none → (y, b) = e₀ ∨ (y, b) = e₁ := by
  obtain ⟨hpos, hfree, -, hout⟩ := he
  have hinv := endPartner_inv ws listOne tsrc r hnd hT
  have hstart : endPartner ws listOne tsrc r (!true) e₀ = none := by
    simpa [endPartner] using hfree
  have hF : ∀ j t, pairSeq (endPartner ws listOne tsrc r) j (e₀, true) = some t →
      t ∈ ((positions ws r).toFinset ×ˢ (Finset.univ : Finset Bool)) ×ˢ (Finset.univ : Finset Bool) := by
    intro j t ht
    have := pairSeq_positions ws listOne tsrc (s := (e₀, true)) hpos j ht
    simp [Finset.mem_product, this]
  obtain ⟨L, t, ht, htn⟩ := pairSeq_last hinv hstart _ hF
  obtain ⟨⟨y₁, b₁⟩, u₁⟩ := t
  have hu₁ : u₁ = false := by
    cases u₁
    · rfl
    · simp [pairStep, endPartner] at htn
  subst hu₁
  have hflip := pairSeq_flip (endPartner_out ws listOne tsrc lab hL hTy hC) L ht
  refine ⟨(y₁, b₁), ?_, fun y hy b hb => ?_⟩
  · simp only [hout] at hflip
    simpa using hflip
  · obtain ⟨k, ⟨e', u⟩, hk, he'⟩ := pairSeq_eqvGen (s := (e₀, true)) hinv hstart
      (Q := fun e e' => ∃ u, endPartner ws listOne tsrc r u e = some e') (fun _ _ h => Or.inr h)
      (fun e e' ⟨u, h⟩ => ⟨u, hinv u e e' h⟩) (eqvGen_ends ws listOne tsrc hnd hy e₀.2 b)
    simp only at he'
    subst he'
    cases u
    · right
      have htn' : pairStep (endPartner ws listOne tsrc r) ((y, b), false) = none := by
        simpa [pairStep, endPartner] using hb
      exact congrArg Prod.fst (pairSeq_last_unique hk htn' ht htn)
    · left
      have h0 := pairSeq_eq_zero hinv hk (by simpa [endPartner] using hb)
      subst h0
      simp only [pairSeq, Option.some.injEq] at hk
      exact (congrArg Prod.fst hk).symm

/-- **The strand of a start meets one other end without a partner, at which it leaves its letter** (Section 14): every
end without a partner through a join on the strand of a start at a coupon is the end of the start inside its coupon or
one end, at which the strand leaves its letter. -/
theorem freeStart_end {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) (hT : r.TablesOnce ws listOne tsrc)
    (hL : r.LabelTyped lab ws listOne tsrc) (hTy : r.Typed ws) (hC : TablesContinue ws listOne tsrc r) {x : ℕ × ℕ}
    (hx : FreeStart ws listOne tsrc lab r x) :
    ∃ e₁, endOut lab e₁ = true ∧ ∀ y, Linked ws listOne tsrc r x y → ∀ b,
      joinPartner ws listOne tsrc r (y, b) = none → (y, b) = (x, false) ∨ (y, b) = e₁ :=
  FreeEnd.strand_end ws listOne tsrc lab hnd hT hL hTy hC (freeEnd_of_freeStart ws listOne tsrc lab hnd hx)

/-- **One start per strand** (Lemmas 14.23 and 14.34: every strand has one start). -/
theorem freeStart_unique {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (hL : r.LabelTyped lab ws listOne tsrc) (hTy : r.Typed ws)
    (hC : TablesContinue ws listOne tsrc r) {x x' : ℕ × ℕ} (hx : FreeStart ws listOne tsrc lab r x)
    (hx' : FreeStart ws listOne tsrc lab r x') (h : Linked ws listOne tsrc r x x') : x = x' := by
  obtain ⟨e₁, he₁, hend⟩ := freeStart_end ws listOne tsrc lab hnd hT hL hTy hC hx
  obtain ⟨hfree', -, -, hout'⟩ := freeStart_props ws listOne tsrc lab hnd hx'
  rcases hend x' h false hfree' with h1 | h1
  · exact (congrArg Prod.fst h1).symm
  · rw [h1, he₁] at hout'
    simp at hout'

/-- **The strand of a free end meets at most one place of the target, at which it leaves** (Section 14). -/
theorem FreeEnd.port {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) (hT : r.TablesOnce ws listOne tsrc)
    (hL : r.LabelTyped lab ws listOne tsrc) (hTy : r.Typed ws) (hC : TablesContinue ws listOne tsrc r)
    {e₀ : (ℕ × ℕ) × Bool} (he : FreeEnd ws listOne tsrc lab r e₀) {k : ℕ} {y : ℕ × ℕ} {b : Bool}
    (hk : (r.tgtPos ws)[k]? = some (y, b)) (hxy : Linked ws listOne tsrc r e₀.1 y) :
    endOut lab (y, !b) = true ∧ ∀ (k' : ℕ) (y' : ℕ × ℕ) (b' : Bool), (r.tgtPos ws)[k']? = some (y', b') →
      Linked ws listOne tsrc r e₀.1 y' → k' = k := by
  obtain ⟨e₁, he₁, hend⟩ := FreeEnd.strand_end ws listOne tsrc lab hnd hT hL hTy hC he
  have hnot := he.2.2.1
  have hport : ∀ (k' : ℕ) (y' : ℕ × ℕ) (b' : Bool), (r.tgtPos ws)[k']? = some (y', b') →
      Linked ws listOne tsrc r e₀.1 y' → (y', !b') = e₁ := by
    intro k' y' b' hk' hxy'
    have hmem : (y', !b') ∈ tgtEnds ws r := List.mem_of_getElem? (tgtEnds_of_tgtPos ws hk')
    rcases hend y' hxy' (!b') (joinPartner_boundary ws listOne tsrc r hnd _ (Or.inr hmem)) with h1 | h1
    · rw [h1] at hmem
      exact absurd hmem hnot
    · exact h1
  refine ⟨by rw [hport k y b hk hxy]; exact he₁, fun k' y' b' hk' hxy' => ?_⟩
  have e : (y', !b') = (y, !b) := (hport k' y' b' hk' hxy').trans (hport k y b hk hxy).symm
  have h1 := tgtEnds_of_tgtPos ws hk'
  have h2 := tgtEnds_of_tgtPos ws hk
  rw [e, ← h2] at h1
  exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp (tgtEnds_of_tgtPos ws hk')).1
    (tgtEnds_nodup ws r hnd)).mp h1

/-! ## The strands through the places of the boundary -/

/-- The position of a word at an index in range is that index. -/
theorem getElem?_posWord {w i : ℕ} (hi : i < (ws.word w).length) : (posWord ws w)[i]? = some (w, i) := by
  simp [posWord, hi]

/-- There is one source position per source letter. -/
theorem length_srcPos : ∀ r : SymPlGH.Record.Direct.Expr, (r.srcPos ws).length = r.srcLen ws
  | .coupon _ s _ => by simp only [srcPos, srcLen, List.length_map, length_posWord]
  | .identity w => by simp only [srcPos, srcLen, List.length_map, length_posWord]
  | .cup _ => rfl
  | .cap w => by
      simp only [srcPos, srcLen, List.length_append, List.length_reverse, List.length_map, length_posWord]
      omega
  | .comp f _ => length_srcPos f
  | .tensor f g => by simp only [srcPos, srcLen, List.length_append, length_srcPos f, length_srcPos g]

/-- There is one target position per target letter. -/
theorem length_tgtPos : ∀ r : SymPlGH.Record.Direct.Expr, (r.tgtPos ws).length = r.tgtLen ws
  | .coupon _ _ t => by simp only [tgtPos, tgtLen, List.length_map, length_posWord]
  | .identity w => by simp only [tgtPos, tgtLen, List.length_map, length_posWord]
  | .cup w => by
      simp only [tgtPos, tgtLen, List.length_append, List.length_reverse, List.length_map, length_posWord]
      omega
  | .cap _ => rfl
  | .comp _ g => length_tgtPos g
  | .tensor f g => by simp only [tgtPos, tgtLen, List.length_append, length_tgtPos f, length_tgtPos g]

/-- The letter at a place of the source (`false`) or of the target (`true`) of a recipe. -/
def placeLetter (r : SymPlGH.Record.Direct.Expr) (a : Bool × ℕ) : Option (ℕ × ℕ) :=
  ((if a.1 then r.tgtPos ws else r.srcPos ws)[a.2]?).map Prod.fst

/-- The letter at a place of an identity is the letter of its word. -/
theorem placeLetter_identity {w : ℕ} {a : Bool × ℕ} (ha : a.2 < (ws.word w).length) :
    placeLetter ws (.identity w) a = some (w, a.2) := by
  obtain ⟨_ | _, i⟩ := a <;>
    simp [placeLetter, srcPos, tgtPos, List.getElem?_map, getElem?_posWord ws ha]

/-- The letter at the target place `j` of a cup is the letter of its word at `j` when `j` is below
    the word length, and at `2 * len - 1 - j` otherwise. -/
theorem placeLetter_cup {w j : ℕ} (hj : j < 2 * (ws.word w).length) :
    placeLetter ws (.cup w) (true, j) =
      some (w, if j < (ws.word w).length then j else 2 * (ws.word w).length - 1 - j) := by
  unfold placeLetter
  simp only [↓reduceIte, tgtPos]
  by_cases h : j < (ws.word w).length
  · rw [List.getElem?_append_left (by simpa [length_posWord] using h)]
    simp [List.getElem?_map, getElem?_posWord ws h, h]
  · rw [List.getElem?_append_right (by simp [length_posWord]; omega),
      List.getElem?_reverse (by simp [length_posWord]; omega)]
    simp only [List.length_map, length_posWord, List.getElem?_map]
    rw [getElem?_posWord ws (by omega)]
    simp only [Option.map_some, h, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

/-- The letter at the source place `i` of a cap is the letter of its word at `len - 1 - i` when `i`
    is below the word length, and at `i - len` otherwise. -/
theorem placeLetter_cap {w i : ℕ} (hi : i < 2 * (ws.word w).length) :
    placeLetter ws (.cap w) (false, i) =
      some (w, if i < (ws.word w).length then (ws.word w).length - 1 - i else i - (ws.word w).length) := by
  unfold placeLetter
  simp only [Bool.false_eq_true, ↓reduceIte, srcPos]
  by_cases h : i < (ws.word w).length
  · rw [List.getElem?_append_left (by simpa [length_posWord] using h),
      List.getElem?_reverse (by simpa [length_posWord] using h)]
    simp only [List.length_map, length_posWord, List.getElem?_map]
    rw [getElem?_posWord ws (by omega)]
    simp [h]
  · rw [List.getElem?_append_right (by simp [length_posWord]; omega)]
    simp only [List.length_reverse, List.length_map, length_posWord, List.getElem?_map]
    rw [getElem?_posWord ws (by omega)]
    simp [h]

/-- A letter at a place of the left factor of a tensor is a letter of the tensor. -/
theorem placeLetter_tensor_left {f g : SymPlGH.Record.Direct.Expr} {a : Bool × ℕ} {x : ℕ × ℕ}
    (h : placeLetter ws f a = some x) : placeLetter ws (.tensor f g) a = some x := by
  obtain ⟨_ | _, i⟩ := a
  · unfold placeLetter at h ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, srcPos] at h ⊢
    obtain ⟨xb, hxb, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hxb).1, hxb]
    rfl
  · unfold placeLetter at h ⊢
    simp only [↓reduceIte, tgtPos] at h ⊢
    obtain ⟨xb, hxb, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hxb).1, hxb]
    rfl

/-- A letter at a place of the right factor of a tensor is a letter of the tensor at the shifted
place. -/
theorem placeLetter_tensor_right {f g : SymPlGH.Record.Direct.Expr} {c : Bool × ℕ} {x : ℕ × ℕ}
    (h : placeLetter ws g c = some x) :
    placeLetter ws (.tensor f g) (shiftPlace (f.srcLen ws) (f.tgtLen ws) c) = some x := by
  obtain ⟨_ | _, i⟩ := c
  · unfold placeLetter at h
    unfold placeLetter shiftPlace
    simp only [Bool.false_eq_true, ↓reduceIte, srcPos] at h ⊢
    rw [List.getElem?_append_right (by rw [length_srcPos]; omega), length_srcPos, Nat.add_sub_cancel]
    exact h
  · unfold placeLetter at h
    unfold placeLetter shiftPlace
    simp only [↓reduceIte, tgtPos] at h ⊢
    rw [List.getElem?_append_right (by rw [length_tgtPos]; omega), length_tgtPos, Nat.add_sub_cancel]
    exact h

/-- Linking is monotone in the joins. -/
theorem linked_mono {r r' : SymPlGH.Record.Direct.Expr}
    (h : ∀ x y φ, Joins ws listOne tsrc r x y φ → Joins ws listOne tsrc r' x y φ) {x y : ℕ × ℕ}
    (hxy : Linked ws listOne tsrc r x y) : Linked ws listOne tsrc r' x y := by
  induction hxy with
  | rel a b hab =>
      obtain ⟨φ, hab⟩ := hab
      exact Relation.EqvGen.rel _ _ ⟨φ, h a b φ hab⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The two places a table joins carry joined letters. -/
theorem tableJoin_letters {l s t : ℕ} (hl : listOne l = true) {a b : Bool × ℕ}
    (h : TableJoin tsrc l (ws.word s).length (ws.word t).length a b) :
    ∃ x y, placeLetter ws (.coupon l s t) a = some x ∧ placeLetter ws (.coupon l s t) b = some y ∧
      ∃ φ, Joins ws listOne tsrc (.coupon l s t) x y φ := by
  obtain ⟨ha1, ha2, i, hi, hsrc, hb⟩ := h
  obtain ⟨a1, j⟩ := a
  simp only at ha1 ha2 hsrc
  subst ha1
  have hx : placeLetter ws (.coupon l s t) (true, j) = some (t, j) := by
    simp [placeLetter, tgtPos, List.getElem?_map, getElem?_posWord ws ha2]
  by_cases hin : i < (ws.word s).length
  · simp only [hin, ↓reduceIte] at hb
    subst hb
    exact ⟨(t, j), (s, i), hx, by simp [placeLetter, srcPos, List.getElem?_map, getElem?_posWord ws hin], false,
      hl, j, i, ha2, hi, hsrc, rfl, by simp [hin]⟩
  · simp only [hin, ↓reduceIte] at hb
    subst hb
    have hin' : i - (ws.word s).length < (ws.word t).length := by omega
    exact ⟨(t, j), (t, i - (ws.word s).length), hx,
      by simp [placeLetter, tgtPos, List.getElem?_map, getElem?_posWord ws hin'], true,
      hl, j, i, ha2, hi, hsrc, rfl, by simp [hin]⟩

/-- **The letters facing each other across the middle word of a typed composite are on one strand.** -/
theorem comp_middle {f g : SymPlGH.Record.Direct.Expr} (hfg : f.tgt ws = g.src ws) {i : ℕ} {y : ℕ × ℕ} {b : Bool}
    (hy : (g.srcPos ws)[i]? = some (y, b)) :
    ∃ x a, (f.tgtPos ws)[i]? = some (x, a) ∧ Linked ws listOne tsrc (.comp f g) x y := by
  have hlen : (f.tgtPos ws).length = (g.srcPos ws).length := by
    have := congrArg List.length hfg
    rwa [tgt_eq ws f, src_eq ws g, List.length_map, List.length_map] at this
  have hi : i < (f.tgtPos ws).length := by
    rw [hlen]
    exact (List.getElem?_eq_some_iff.mp hy).1
  obtain ⟨⟨x, a⟩, hx⟩ : ∃ xa, (f.tgtPos ws)[i]? = some xa := ⟨_, List.getElem?_eq_getElem hi⟩
  exact ⟨x, a, hx, Relation.EqvGen.rel _ _ ⟨a != b, Or.inr (Or.inr ⟨i, a, b, hx, hy, rfl⟩)⟩⟩

/-- **Two places of the boundary joined by a strand of a typed recipe carry letters of one strand** (Section 14). -/
theorem linked_of_conn : ∀ (r : SymPlGH.Record.Direct.Expr), r.Typed ws → ∀ {a b : Bool × ℕ},
    Conn ws listOne tsrc r a b → a = b ∨ ∃ x y, placeLetter ws r a = some x ∧ placeLetter ws r b = some y ∧
      Linked ws listOne tsrc r x y
  | .coupon l s t, _, a, b, h => by
      right
      obtain ⟨hl, hab | hab⟩ := h
      · obtain ⟨x, y, hx, hy, φ, hJ⟩ := tableJoin_letters ws listOne tsrc hl hab
        exact ⟨x, y, hx, hy, Relation.EqvGen.rel _ _ ⟨φ, hJ⟩⟩
      · obtain ⟨x, y, hx, hy, φ, hJ⟩ := tableJoin_letters ws listOne tsrc hl hab
        exact ⟨y, x, hy, hx, Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, hJ⟩)⟩
  | .identity w, _, a, b, h => by
      right
      obtain ⟨hab, ha⟩ := h
      exact ⟨(w, a.2), (w, a.2), placeLetter_identity ws ha,
        by rw [placeLetter_identity ws (hab ▸ ha), hab], Relation.EqvGen.refl _⟩
  | .cup w, _, a, b, h => by
      right
      obtain ⟨ha, hb, hab⟩ := h
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      simp only at ha hb hab
      subst ha hb
      have e : (if a2 < (ws.word w).length then a2 else 2 * (ws.word w).length - 1 - a2) =
          (if b2 < (ws.word w).length then b2 else 2 * (ws.word w).length - 1 - b2) := by
        split_ifs <;> omega
      exact ⟨_, _, placeLetter_cup ws (by omega), placeLetter_cup ws (by omega), by
        rw [e]
        exact Relation.EqvGen.refl _⟩
  | .cap w, _, a, b, h => by
      right
      obtain ⟨ha, hb, hab⟩ := h
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      simp only at ha hb hab
      subst ha hb
      have e : (if a2 < (ws.word w).length then (ws.word w).length - 1 - a2 else a2 - (ws.word w).length) =
          (if b2 < (ws.word w).length then (ws.word w).length - 1 - b2 else b2 - (ws.word w).length) := by
        split_ifs <;> omega
      exact ⟨_, _, placeLetter_cap ws (by omega), placeLetter_cap ws (by omega), by
        rw [e]
        exact Relation.EqvGen.refl _⟩
  | .comp f g, hT, a, b, h => by
      obtain ⟨hTf, hTg, hfg⟩ := hT
      let cl : ℕ × ℕ → Option (ℕ × ℕ) := fun z =>
        if z.1 = 0 then ((f.srcPos ws)[z.2]?).map Prod.fst
        else if z.1 = 1 then ((f.tgtPos ws)[z.2]?).map Prod.fst else ((g.tgtPos ws)[z.2]?).map Prod.fst
      have hfirst : ∀ c, cl (compFirst c) = placeLetter ws f c := by
        intro c
        obtain ⟨_ | _, c2⟩ := c <;> rfl
      have hsecond : ∀ c y, placeLetter ws g c = some y → ∃ x, cl (compSecond c) = some x ∧
          Linked ws listOne tsrc (.comp f g) x y := by
        rintro ⟨_ | _, c2⟩ y hy
        · obtain ⟨⟨y', b'⟩, hy', rfl⟩ := Option.map_eq_some_iff.mp hy
          obtain ⟨x, a', hx, hxy⟩ := comp_middle ws listOne tsrc hfg hy'
          exact ⟨x, by simp [cl, compSecond, hx], hxy⟩
        · exact ⟨y, hy, Relation.EqvGen.refl _⟩
      have key : ∀ z z', Relation.EqvGen (CompRel ws listOne tsrc f g) z z' → z = z' ∨
          ∃ x y, cl z = some x ∧ cl z' = some y ∧ Linked ws listOne tsrc (.comp f g) x y := by
        intro z z' hzz
        induction hzz with
        | rel z z' hzz =>
            rcases hzz with ⟨c, d, hcd, rfl, rfl⟩ | ⟨c, d, hcd, rfl, rfl⟩
            · rcases linked_of_conn f hTf hcd with rfl | ⟨x, y, hx, hy, hxy⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨x, y, by rw [hfirst]; exact hx, by rw [hfirst]; exact hy,
                  linked_mono ws listOne tsrc (r' := .comp f g) (fun _ _ _ h => Or.inl h) hxy⟩
            · rcases linked_of_conn g hTg hcd with rfl | ⟨x, y, hx, hy, hxy⟩
              · exact Or.inl rfl
              · obtain ⟨x', hx', hx'x⟩ := hsecond c x hx
                obtain ⟨y', hy', hy'y⟩ := hsecond d y hy
                exact Or.inr ⟨x', y', hx', hy', Relation.EqvGen.trans _ _ _ hx'x (Relation.EqvGen.trans _ _ _
                  (linked_mono ws listOne tsrc (r' := .comp f g) (fun _ _ _ h => Or.inr (Or.inl h)) hxy)
                  (Relation.EqvGen.symm _ _ hy'y))⟩
        | refl z => exact Or.inl rfl
        | symm z z' _ ih =>
            rcases ih with rfl | ⟨x, y, hx, hy, hxy⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨y, x, hy, hx, Relation.EqvGen.symm _ _ hxy⟩
        | trans z z' z'' _ _ ih₁ ih₂ =>
            rcases ih₁ with rfl | ⟨x, y, hx, hy, hxy⟩
            · exact ih₂
            · rcases ih₂ with rfl | ⟨y', w', hy', hw', hyw⟩
              · exact Or.inr ⟨x, y, hx, hy, hxy⟩
              · rw [hy] at hy'
                obtain rfl := Option.some.inj hy'
                exact Or.inr ⟨x, w', hx, hw', Relation.EqvGen.trans _ _ _ hxy hyw⟩
      rcases key _ _ h with e | ⟨x, y, hx, hy, hxy⟩
      · exact Or.inl (compOuter_inj e)
      · refine Or.inr ⟨x, y, ?_, ?_, hxy⟩
        · obtain ⟨_ | _, a2⟩ := a <;> exact hx
        · obtain ⟨_ | _, b2⟩ := b <;> exact hy
  | .tensor f g, hT, a, b, h => by
      obtain ⟨hTf, hTg⟩ := hT
      rcases h with h | ⟨c, d, hcd, rfl, rfl⟩
      · rcases linked_of_conn f hTf h with rfl | ⟨x, y, hx, hy, hxy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x, y, placeLetter_tensor_left ws hx, placeLetter_tensor_left ws hy,
            linked_mono ws listOne tsrc (r' := .tensor f g) (fun _ _ _ h => Or.inl h) hxy⟩
      · rcases linked_of_conn g hTg hcd with rfl | ⟨x, y, hx, hy, hxy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x, y, placeLetter_tensor_right ws hx, placeLetter_tensor_right ws hy,
            linked_mono ws listOne tsrc (r' := .tensor f g) (fun _ _ _ h => Or.inr h) hxy⟩

end Expr

end SymPlGH.Record.Direct
