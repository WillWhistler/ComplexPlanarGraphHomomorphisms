module

public import SymPlGH.Even.Direct.RecipeAnchors

/-!
# Composing anchored recipes

Lemma 14.34 (a later constructor joins words of earlier strands by continuations)
and Lemmas 14.20 and 14.23 (the composites and tensor products of the owner normal form).

The anchoring of a composite or a tensor product follows from that of its arms. A recipe is fed (`Expr.Fed`) when its
strands from the ends inside occurrences of input letters and from the places of its target reach starts or places of
its source: occurrences, identities, caps and transports are fed, cups are anchored, and a composite whose first arm is
fed is anchored when its second arm is (`Expr.anchoredOn_comp`), fed when both arms are (`Expr.fed_comp`). A composite
whose second arm has no occurrence of an input letter, and whose strands from the places of its source reach starts or
places of its boundary, is anchored when its first arm is (`Expr.anchoredOn_comp_src`). In every case the other end of a
strand is found by following it through the arms (`Expr.anchoredOn_of_other`): a strand has one other end without a
partner (`Expr.exists_otherEnd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)
  (tl : ℕ)

/-- The letters of the strand of an end are off the rails. -/
def OffRails (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : Prop :=
  ∀ e'', EndLinked ws listOne tsrc r e e'' → rail (letterOf ws e''.1) = false

/-- **A fed recipe**: every strand off the rails through the end inside an occurrence of an input letter or through a
place of the target has its other ends without a partner at starts or at places of the source. -/
def Fed (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ e, (OccIn ws listOne r e ∨ e ∈ tgtEnds ws r) → OffRails ws listOne tsrc rail r e →
    ∀ e', joinPartner ws listOne tsrc r e' = none → EndLinked ws listOne tsrc r e e' → e' ≠ e →
      AnchorEnd ws listOne tl r e' ∨ e' ∈ srcEnds ws r

variable {ws listOne tsrc rail tl}

/-- A fed recipe is anchored. -/
theorem Fed.anchored_on {r : SymPlGH.Record.Direct.Expr} (h : Fed ws listOne tsrc rail tl r) :
    AnchoredOn ws listOne tsrc rail tl r := fun e he hoff e' h' hl hne =>
  (h e he hoff e' h' hl hne).elim Or.inl (fun hs => Or.inr (Or.inl hs))

/-! ## Boundary facts -/

/-- There is one target end per target letter. -/
theorem length_tgtEnds (r : SymPlGH.Record.Direct.Expr) : (tgtEnds ws r).length = (r.tgt ws).length := by
  rw [tgt_eq ws r]
  simp [tgtEnds]

/-- There is one source end per source letter. -/
theorem length_srcEnds (r : SymPlGH.Record.Direct.Expr) : (srcEnds ws r).length = (r.src ws).length := by
  rw [src_eq ws r]
  simp [srcEnds]

/-- In a typed composite the target of the first arm and the source of the second have equally many places. -/
theorem length_mid {f g : SymPlGH.Record.Direct.Expr} (hTy : (Expr.comp f g).Typed ws) :
    (tgtEnds ws f).length = (srcEnds ws g).length := by
  rw [length_tgtEnds, length_srcEnds, hTy.2.2]

/-- The source ends of a composite are those of its left factor. -/
theorem srcEnds_comp (f g : SymPlGH.Record.Direct.Expr) : srcEnds ws (.comp f g) = srcEnds ws f := rfl

/-- The target ends of a composite are those of its right factor. -/
theorem tgtEnds_comp (f g : SymPlGH.Record.Direct.Expr) : tgtEnds ws (.comp f g) = tgtEnds ws g := rfl

/-- The source ends of a tensor are those of its two factors. -/
theorem srcEnds_tensor (f g : SymPlGH.Record.Direct.Expr) :
    srcEnds ws (.tensor f g) = srcEnds ws f ++ srcEnds ws g := rfl

/-- The target ends of a tensor are those of its two factors. -/
theorem tgtEnds_tensor (f g : SymPlGH.Record.Direct.Expr) :
    tgtEnds ws (.tensor f g) = tgtEnds ws f ++ tgtEnds ws g := by
  simp [tgtEnds, tgtPos]

/-- A position of a composite is a position of one of its factors. -/
theorem positions_comp {f g : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} (h : x ∈ positions ws (.comp f g)) :
    x ∈ positions ws f ∨ x ∈ positions ws g := by
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp ha with ha | ha
  · exact Or.inl (List.mem_flatMap.mpr ⟨a, ha, hx⟩)
  · exact Or.inr (List.mem_flatMap.mpr ⟨a, ha, hx⟩)

/-- A position of a tensor is a position of one of its factors. -/
theorem positions_tensor {f g : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} (h : x ∈ positions ws (.tensor f g)) :
    x ∈ positions ws f ∨ x ∈ positions ws g := by
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp ha with ha | ha
  · exact Or.inl (List.mem_flatMap.mpr ⟨a, ha, hx⟩)
  · exact Or.inr (List.mem_flatMap.mpr ⟨a, ha, hx⟩)

/-- **An end of the first arm off the middle word has its partner in the arm.** -/
theorem joinPartner_comp_of_left {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.comp f g).addresses.Nodup)
    {x : (ℕ × ℕ) × Bool} (hx : x.1 ∈ positions ws f) (ht : x ∉ tgtEnds ws f) :
    joinPartner ws listOne tsrc (.comp f g) x = joinPartner ws listOne tsrc f x := by
  rw [joinPartner_comp, joinPartner_eq_none_of_not_mem ws listOne tsrc (r := g)
    (fun hg => disjoint_positions_append ws hnd hx hg)]
  have hs : x ∉ srcEnds ws g := fun h => disjoint_positions_append ws hnd hx (mem_positions_of_srcEnds ws h)
  cases joinPartner ws listOne tsrc f x <;> simp [ht, hs]

/-- **An end of the second arm off the middle word has its partner in the arm.** -/
theorem joinPartner_comp_of_right {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.comp f g).addresses.Nodup)
    {x : (ℕ × ℕ) × Bool} (hx : x.1 ∈ positions ws g) (hs : x ∉ srcEnds ws g) :
    joinPartner ws listOne tsrc (.comp f g) x = joinPartner ws listOne tsrc g x := by
  rw [joinPartner_comp, joinPartner_eq_none_of_not_mem ws listOne tsrc (r := f)
    (fun hf => disjoint_positions_append ws hnd hf hx), Option.orElse_none]
  have ht : x ∉ tgtEnds ws f := fun h => disjoint_positions_append ws hnd (mem_positions_of_tgtEnds ws h) hx
  cases joinPartner ws listOne tsrc g x <;> simp [ht, hs]

/-- The join partner in a tensor of an end of the left factor is that in the left factor. -/
theorem joinPartner_tensor_of_left {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.tensor f g).addresses.Nodup)
    {x : (ℕ × ℕ) × Bool} (hx : x.1 ∈ positions ws f) :
    joinPartner ws listOne tsrc (.tensor f g) x = joinPartner ws listOne tsrc f x := by
  rw [joinPartner_tensor, joinPartner_eq_none_of_not_mem ws listOne tsrc (r := g)
    (fun hg => disjoint_positions_append ws hnd hx hg)]
  cases joinPartner ws listOne tsrc f x <;> rfl

/-- The join partner in a tensor of an end of the right factor is that in the right factor. -/
theorem joinPartner_tensor_of_right {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.tensor f g).addresses.Nodup)
    {x : (ℕ × ℕ) × Bool} (hx : x.1 ∈ positions ws g) :
    joinPartner ws listOne tsrc (.tensor f g) x = joinPartner ws listOne tsrc g x := by
  rw [joinPartner_tensor, joinPartner_eq_none_of_not_mem ws listOne tsrc (r := f)
    (fun hf => disjoint_positions_append ws hnd hf hx), Option.orElse_none]

/-! ## Starts and occurrences in the arms -/

/-- An occurrence input stays one in a recipe containing all its triples. -/
theorem occIn_of_sub {r r' : SymPlGH.Record.Direct.Expr} (h : ∀ c ∈ recipeTriples r, c ∈ recipeTriples r')
    {e : (ℕ × ℕ) × Bool} (he : OccIn ws listOne r e) : OccIn ws listOne r' e := by
  obtain ⟨c, hc, h1⟩ := he
  exact ⟨c, h c hc, h1⟩

/-- An anchor end stays one in a recipe containing all its triples. -/
theorem anchorEnd_of_sub {r r' : SymPlGH.Record.Direct.Expr} (h : ∀ c ∈ recipeTriples r, c ∈ recipeTriples r')
    {e : (ℕ × ℕ) × Bool} (he : AnchorEnd ws listOne tl r e) : AnchorEnd ws listOne tl r' e := by
  rcases he with ⟨c, hc, h1⟩ | ⟨c, hc, h1⟩ | ⟨c, hc, h1⟩
  · exact Or.inl ⟨c, h c hc, h1⟩
  · exact Or.inr (Or.inl ⟨c, h c hc, h1⟩)
  · exact Or.inr (Or.inr ⟨c, h c hc, h1⟩)

/-- The triples of the left factor are triples of the composite. -/
theorem sub_comp_left (f g : SymPlGH.Record.Direct.Expr) :
    ∀ c ∈ recipeTriples f, c ∈ recipeTriples (.comp f g) := fun _ hc => List.mem_append_left _ hc

/-- The triples of the right factor are triples of the composite. -/
theorem sub_comp_right (f g : SymPlGH.Record.Direct.Expr) :
    ∀ c ∈ recipeTriples g, c ∈ recipeTriples (.comp f g) := fun _ hc => List.mem_append_right _ hc

/-- The triples of the left factor are triples of the tensor. -/
theorem sub_tensor_left (f g : SymPlGH.Record.Direct.Expr) :
    ∀ c ∈ recipeTriples f, c ∈ recipeTriples (.tensor f g) := fun _ hc => List.mem_append_left _ hc

/-- The triples of the right factor are triples of the tensor. -/
theorem sub_tensor_right (f g : SymPlGH.Record.Direct.Expr) :
    ∀ c ∈ recipeTriples g, c ∈ recipeTriples (.tensor f g) := fun _ hc => List.mem_append_right _ hc

/-- An occurrence input of a composite is one of a factor. -/
theorem occIn_comp {f g : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool} (h : OccIn ws listOne (.comp f g) e) :
    OccIn ws listOne f e ∨ OccIn ws listOne g e := by
  obtain ⟨c, hc, h1⟩ := h
  rcases List.mem_append.mp hc with hc | hc
  · exact Or.inl ⟨c, hc, h1⟩
  · exact Or.inr ⟨c, hc, h1⟩

/-- An occurrence input of a tensor is one of a factor. -/
theorem occIn_tensor {f g : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool}
    (h : OccIn ws listOne (.tensor f g) e) : OccIn ws listOne f e ∨ OccIn ws listOne g e := by
  obtain ⟨c, hc, h1⟩ := h
  rcases List.mem_append.mp hc with hc | hc
  · exact Or.inl ⟨c, hc, h1⟩
  · exact Or.inr ⟨c, hc, h1⟩

/-- **A start lies inside a coupon**, off the boundary of the recipe. -/
theorem anchorEnd_insideEnd {r : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool}
    (h : AnchorEnd ws listOne tl r e) : ∃ c ∈ recipeTriples r, InsideEnd c e := by
  rcases h with ⟨c, hc, -, h1, -, h2⟩ | ⟨c, hc, -, h1, -, -, h2⟩ | ⟨c, hc, -, h1, -, h2⟩
  · exact ⟨c, hc, Or.inl ⟨h1, h2⟩⟩
  · exact ⟨c, hc, Or.inl ⟨h1, h2⟩⟩
  · exact ⟨c, hc, Or.inr ⟨h1, h2⟩⟩

/-- An anchor end of a recipe with distinct addresses is not a boundary end. -/
theorem anchorEnd_not_boundary {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {e : (ℕ × ℕ) × Bool}
    (h : AnchorEnd ws listOne tl r e) : e ∉ srcEnds ws r ∧ e ∉ tgtEnds ws r := by
  obtain ⟨c, hc, hin⟩ := anchorEnd_insideEnd h
  exact insideEnd_not_boundary ws r hnd c hc e hin

/-- An occurrence input of a recipe with distinct addresses is not a boundary end. -/
theorem occIn_not_boundary {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {e : (ℕ × ℕ) × Bool}
    (h : OccIn ws listOne r e) : e ∉ srcEnds ws r ∧ e ∉ tgtEnds ws r := by
  obtain ⟨c, hc, -, h1, -, h2⟩ := h
  exact insideEnd_not_boundary ws r hnd c hc e (Or.inr ⟨h1, h2⟩)

/-! ## Finding the other end -/

/-- **Anchoring from the other ends found**: a recipe is anchored when, for every needy end off the rails, some other
end without a partner on its strand is a start, a place of the source, or from a place of the target a place of the
target. -/
theorem anchoredOn_of_other {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (hC : TablesContinue ws listOne tsrc r)
    (h : ∀ e, (OccIn ws listOne r e ∨ e ∈ tgtEnds ws r) → OffRails ws listOne tsrc rail r e →
      ∃ x, joinPartner ws listOne tsrc r x = none ∧ EndLinked ws listOne tsrc r e x ∧ x ≠ e ∧
        (AnchorEnd ws listOne tl r x ∨ x ∈ srcEnds ws r ∨ (e ∈ tgtEnds ws r ∧ x ∈ tgtEnds ws r))) :
    AnchoredOn ws listOne tsrc rail tl r := by
  intro e he hoff e' he' hl hne
  obtain ⟨x, hx, hxl, hxe, hxa⟩ := h e he hoff
  rw [eq_of_otherEnd hnd hT hC (joinPartner_of_needy hnd he) (positions_of_needy he) hx hxl hxe he' hl hne]
  exact hxa

/-- A recipe is fed when every occurrence input and target end reaches a feeding end. -/
theorem fed_of_other {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (hC : TablesContinue ws listOne tsrc r)
    (h : ∀ e, (OccIn ws listOne r e ∨ e ∈ tgtEnds ws r) → OffRails ws listOne tsrc rail r e →
      ∃ x, joinPartner ws listOne tsrc r x = none ∧ EndLinked ws listOne tsrc r e x ∧ x ≠ e ∧
        (AnchorEnd ws listOne tl r x ∨ x ∈ srcEnds ws r)) :
    Fed ws listOne tsrc rail tl r := by
  intro e he hoff e' he' hl hne
  obtain ⟨x, hx, hxl, hxe, hxa⟩ := h e he hoff
  rw [eq_of_otherEnd hnd hT hC (joinPartner_of_needy hnd he) (positions_of_needy he) hx hxl hxe he' hl hne]
  exact hxa

/-- The other end of a needy end of an anchored recipe. -/
theorem AnchoredOn.other {r : SymPlGH.Record.Direct.Expr} (hA : AnchoredOn ws listOne tsrc rail tl r)
    (hnd : r.addresses.Nodup) (hT : r.TablesOnce ws listOne tsrc) (hC : TablesContinue ws listOne tsrc r)
    {e : (ℕ × ℕ) × Bool} (he : OccIn ws listOne r e ∨ e ∈ tgtEnds ws r)
    (hoff : OffRails ws listOne tsrc rail r e) :
    ∃ x, joinPartner ws listOne tsrc r x = none ∧ EndLinked ws listOne tsrc r e x ∧ x ≠ e ∧
      (AnchorEnd ws listOne tl r x ∨ x ∈ srcEnds ws r ∨ (e ∈ tgtEnds ws r ∧ x ∈ tgtEnds ws r)) := by
  obtain ⟨b, L, hw, hbe, hb, -⟩ := exists_otherEnd hnd hT hC (joinPartner_of_needy hnd he) (positions_of_needy he)
  have hl : EndLinked ws listOne tsrc r e b := endLinked_of_pairSeq L hw
  exact ⟨b, hb, hl, hbe, hA e he hoff b hb hl hbe⟩

/-- In a fed recipe with distinct addresses, tables used once and continuing, every occurrence
    input or target end off the rails is linked to a different free end that is an anchor end or a
    source end. -/
theorem Fed.other {r : SymPlGH.Record.Direct.Expr} (hA : Fed ws listOne tsrc rail tl r)
    (hnd : r.addresses.Nodup) (hT : r.TablesOnce ws listOne tsrc) (hC : TablesContinue ws listOne tsrc r)
    {e : (ℕ × ℕ) × Bool} (he : OccIn ws listOne r e ∨ e ∈ tgtEnds ws r)
    (hoff : OffRails ws listOne tsrc rail r e) :
    ∃ x, joinPartner ws listOne tsrc r x = none ∧ EndLinked ws listOne tsrc r e x ∧ x ≠ e ∧
      (AnchorEnd ws listOne tl r x ∨ x ∈ srcEnds ws r) := by
  obtain ⟨b, L, hw, hbe, hb, -⟩ := exists_otherEnd hnd hT hC (joinPartner_of_needy hnd he) (positions_of_needy he)
  have hl : EndLinked ws listOne tsrc r e b := endLinked_of_pairSeq L hw
  exact ⟨b, hb, hl, hbe, hA e he hoff b hb hl hbe⟩

/-- The letters of a strand of an arm off the rails at a composite are off the rails. -/
theorem OffRails.mono {r r' : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool}
    (lift : ∀ a b, EndLinked ws listOne tsrc r a b → EndLinked ws listOne tsrc r' a b)
    (h : OffRails ws listOne tsrc rail r' e) : OffRails ws listOne tsrc rail r e :=
  fun e'' hl => h e'' (lift _ _ hl)

/-- An end on the strand of an end off the rails is off the rails. -/
theorem OffRails.of_linked {r : SymPlGH.Record.Direct.Expr} {e e₁ : (ℕ × ℕ) × Bool}
    (h : OffRails ws listOne tsrc rail r e) (hl : EndLinked ws listOne tsrc r e e₁) :
    OffRails ws listOne tsrc rail r e₁ :=
  fun e'' hl' => h e'' (hl.trans' hl')

/-! ## Composites and tensor products -/

section Compose

variable {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.comp f g).addresses.Nodup)
  (hT : (Expr.comp f g).TablesOnce ws listOne tsrc) (hTy : (Expr.comp f g).Typed ws)
  (hC : TablesContinue ws listOne tsrc (.comp f g))

include hnd in
/-- An end of the first arm without a partner there, off its target, has no partner in the composite. -/
theorem free_comp_left {x : (ℕ × ℕ) × Bool} (hx : x.1 ∈ positions ws f) (ht : x ∉ tgtEnds ws f)
    (hfree : joinPartner ws listOne tsrc f x = none) : joinPartner ws listOne tsrc (.comp f g) x = none := by
  rw [joinPartner_comp_of_left hnd hx ht, hfree]

include hnd in
/-- A free end of the right factor that is not a source end is free in the composite. -/
theorem free_comp_right {x : (ℕ × ℕ) × Bool} (hx : x.1 ∈ positions ws g) (hs : x ∉ srcEnds ws g)
    (hfree : joinPartner ws listOne tsrc g x = none) : joinPartner ws listOne tsrc (.comp f g) x = none := by
  rw [joinPartner_comp_of_right hnd hx hs, hfree]

include hnd hTy in
/-- **A place of the source of the second arm faces a place of the target of the first** across the middle word. -/
theorem exists_mid_of_src {x : (ℕ × ℕ) × Bool} (hx : x ∈ srcEnds ws g) :
    ∃ t ∈ tgtEnds ws f, joinPartner ws listOne tsrc (.comp f g) t = some x := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hkf : k < (tgtEnds ws f).length := (length_mid (ws := ws) hTy) ▸ hk
  exact ⟨(tgtEnds ws f)[k], List.getElem_mem hkf, joinPartner_comp_get hnd hkf hk⟩

include hnd hTy in
/-- A target end of the left factor has a join partner in the composite at the middle. -/
theorem exists_mid_of_tgt {t : (ℕ × ℕ) × Bool} (ht : t ∈ tgtEnds ws f) :
    ∃ x ∈ srcEnds ws g, joinPartner ws listOne tsrc (.comp f g) t = some x := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
  have hkg : k < (srcEnds ws g).length := (length_mid (ws := ws) hTy).symm ▸ hk
  exact ⟨(srcEnds ws g)[k], List.getElem_mem hkg, joinPartner_comp_get hnd hk hkg⟩

include hnd hT hTy in
/-- The places of the middle word have partners in the composite. -/
theorem not_free_of_src {x : (ℕ × ℕ) × Bool} (hx : x ∈ srcEnds ws g) :
    joinPartner ws listOne tsrc (.comp f g) x ≠ none := by
  obtain ⟨t, -, ht⟩ := exists_mid_of_src (listOne := listOne) (tsrc := tsrc) hnd hTy hx
  rw [joinPartner_inv ws listOne tsrc _ hnd hT ht]
  exact Option.some_ne_none t

include hnd hTy in
/-- A target end of the left factor is not free in the composite. -/
theorem not_free_of_tgt {t : (ℕ × ℕ) × Bool} (ht : t ∈ tgtEnds ws f) :
    joinPartner ws listOne tsrc (.comp f g) t ≠ none := by
  obtain ⟨x, -, hx⟩ := exists_mid_of_tgt (listOne := listOne) (tsrc := tsrc) hnd hTy ht
  rw [hx]
  exact Option.some_ne_none x

include hnd hT hC in
/-- The other end, through the first arm, of a needy end of a fed first arm: a start or a place of the source. -/
theorem fed_via_left (hf : Fed ws listOne tsrc rail tl f) {t : (ℕ × ℕ) × Bool}
    (ht : OccIn ws listOne f t ∨ t ∈ tgtEnds ws f) (hoff : OffRails ws listOne tsrc rail f t) :
    ∃ y, joinPartner ws listOne tsrc (.comp f g) y = none ∧ EndLinked ws listOne tsrc f t y ∧ y ≠ t ∧
      y.1 ∈ positions ws f ∧ (AnchorEnd ws listOne tl (.comp f g) y ∨ y ∈ srcEnds ws (.comp f g)) := by
  have hnf := (List.nodup_append.mp hnd).1
  obtain ⟨y, hy, hyl, hyt, hya⟩ := Fed.other hf hnf hT.1 hC.1 ht hoff
  have hpy := mem_positions_of_endLinked hyl (positions_of_needy ht)
  have hyt' : y ∉ tgtEnds ws f := by
    rcases hya with hya | hya
    · exact (anchorEnd_not_boundary hnf hya).2
    · exact srcEnds_tgtEnds_disjoint ws f hnf y hya
  exact ⟨y, free_comp_left hnd hpy hyt' hy, hyl, hyt, hpy, hya.imp (anchorEnd_of_sub (sub_comp_left f g)) id⟩

include hnd hT hTy hC in
/-- The other end of a needy end of the second arm reaching a place of its source, through a fed first arm. -/
theorem fed_via_mid (hf : Fed ws listOne tsrc rail tl f) {e x : (ℕ × ℕ) × Bool} (hpe : e.1 ∈ positions ws g)
    (hxl : EndLinked ws listOne tsrc g e x) (hxs : x ∈ srcEnds ws g)
    (hoff : OffRails ws listOne tsrc rail (.comp f g) e) :
    ∃ y, joinPartner ws listOne tsrc (.comp f g) y = none ∧ EndLinked ws listOne tsrc (.comp f g) e y ∧ y ≠ e ∧
      (AnchorEnd ws listOne tl (.comp f g) y ∨ y ∈ srcEnds ws (.comp f g)) := by
  obtain ⟨t, htm, ht⟩ := exists_mid_of_src (listOne := listOne) (tsrc := tsrc) hnd hTy hxs
  have het : EndLinked ws listOne tsrc (.comp f g) e t :=
    (hxl.comp_right hnd).trans' (endLinked_of_joinPartner ht).symm'
  obtain ⟨y, hy, hyl, -, hpy, hya⟩ := fed_via_left hnd hT hC hf (Or.inr htm)
    ((hoff.of_linked het).mono fun _ _ h => h.comp_left)
  refine ⟨y, hy, het.trans' hyl.comp_left, fun h => ?_, hya⟩
  rw [h] at hpy
  exact disjoint_positions_append ws hnd hpy hpe

include hnd hT hTy hC in
/-- **A composite with a fed first arm and an anchored second arm is anchored.** -/
theorem anchoredOn_comp (hf : Fed ws listOne tsrc rail tl f) (hg : AnchoredOn ws listOne tsrc rail tl g) :
    AnchoredOn ws listOne tsrc rail tl (.comp f g) := by
  have hng := (List.nodup_append.mp hnd).2.1
  refine anchoredOn_of_other hnd hT hC fun e he hoff => ?_
  have caseG : (OccIn ws listOne g e ∨ e ∈ tgtEnds ws g) → ∃ x, joinPartner ws listOne tsrc (.comp f g) x = none ∧
      EndLinked ws listOne tsrc (.comp f g) e x ∧ x ≠ e ∧ (AnchorEnd ws listOne tl (.comp f g) x ∨
        x ∈ srcEnds ws (.comp f g) ∨ (e ∈ tgtEnds ws (.comp f g) ∧ x ∈ tgtEnds ws (.comp f g))) := by
    intro heg
    have hpe := positions_of_needy heg
    obtain ⟨x, hx, hxl, hxe, hxa⟩ := AnchoredOn.other hg hng hT.2 hC.2 heg (hoff.mono fun _ _ h => h.comp_right hnd)
    have hpx := mem_positions_of_endLinked hxl hpe
    rcases hxa with hxa | hxs | ⟨het, hxt⟩
    · exact ⟨x, free_comp_right hnd hpx (anchorEnd_not_boundary hng hxa).1 hx, hxl.comp_right hnd, hxe,
        Or.inl (anchorEnd_of_sub (sub_comp_right f g) hxa)⟩
    · obtain ⟨y, hy, hyl, hye, hya⟩ := fed_via_mid hnd hT hTy hC hf hpe hxl hxs hoff
      exact ⟨y, hy, hyl, hye, hya.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    · exact ⟨x, joinPartner_boundary ws listOne tsrc _ hnd x (Or.inr hxt), hxl.comp_right hnd, hxe,
        Or.inr (Or.inr ⟨het, hxt⟩)⟩
  rcases he with he | he
  · rcases occIn_comp he with hef | heg
    · obtain ⟨y, hy, hyl, hye, -, hya⟩ := fed_via_left hnd hT hC hf (Or.inl hef)
        (hoff.mono fun _ _ h => h.comp_left)
      exact ⟨y, hy, hyl.comp_left, hye, hya.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    · exact caseG (Or.inl heg)
  · exact caseG (Or.inr he)

include hnd hT hTy hC in
/-- **A composite of fed arms is fed.** -/
theorem fed_comp (hf : Fed ws listOne tsrc rail tl f) (hg : Fed ws listOne tsrc rail tl g) :
    Fed ws listOne tsrc rail tl (.comp f g) := by
  have hng := (List.nodup_append.mp hnd).2.1
  refine fed_of_other hnd hT hC fun e he hoff => ?_
  have caseG : (OccIn ws listOne g e ∨ e ∈ tgtEnds ws g) → ∃ x, joinPartner ws listOne tsrc (.comp f g) x = none ∧
      EndLinked ws listOne tsrc (.comp f g) e x ∧ x ≠ e ∧
        (AnchorEnd ws listOne tl (.comp f g) x ∨ x ∈ srcEnds ws (.comp f g)) := by
    intro heg
    have hpe := positions_of_needy heg
    obtain ⟨x, hx, hxl, hxe, hxa⟩ := Fed.other hg hng hT.2 hC.2 heg (hoff.mono fun _ _ h => h.comp_right hnd)
    have hpx := mem_positions_of_endLinked hxl hpe
    rcases hxa with hxa | hxs
    · exact ⟨x, free_comp_right hnd hpx (anchorEnd_not_boundary hng hxa).1 hx, hxl.comp_right hnd, hxe,
        Or.inl (anchorEnd_of_sub (sub_comp_right f g) hxa)⟩
    · exact fed_via_mid hnd hT hTy hC hf hpe hxl hxs hoff
  rcases he with he | he
  · rcases occIn_comp he with hef | heg
    · obtain ⟨y, hy, hyl, hye, -, hya⟩ := fed_via_left hnd hT hC hf (Or.inl hef)
        (hoff.mono fun _ _ h => h.comp_left)
      exact ⟨y, hy, hyl.comp_left, hye, hya⟩
    · exact caseG (Or.inl heg)
  · exact caseG (Or.inr he)

include hnd hT hTy hC in
/-- **A composite with an anchored first arm is anchored** when its second arm is anchored, has no occurrence of an
input letter, and its strands off the rails from the places of its source reach starts or places of its boundary. -/
theorem anchoredOn_comp_src (hf : AnchoredOn ws listOne tsrc rail tl f) (hg : AnchoredOn ws listOne tsrc rail tl g)
    (hocc : ∀ e, ¬ OccIn ws listOne g e)
    (hsrc : ∀ s ∈ srcEnds ws g, OffRails ws listOne tsrc rail g s → ∀ x, joinPartner ws listOne tsrc g x = none →
      EndLinked ws listOne tsrc g s x → x ≠ s → AnchorEnd ws listOne tl g x ∨ x ∈ srcEnds ws g ∨ x ∈ tgtEnds ws g) :
    AnchoredOn ws listOne tsrc rail tl (.comp f g) := by
  have hnf := (List.nodup_append.mp hnd).1
  have hng := (List.nodup_append.mp hnd).2.1
  intro e he hoff e' he' hl hne
  have hpe := positions_of_needy he
  have hpe' : e'.1 ∈ positions ws (.comp f g) := mem_positions_of_endLinked hl hpe
  have hoffR : OffRails ws listOne tsrc rail (.comp f g) e := hoff
  -- the uniqueness of the other end in the composite
  have huniq : ∀ c, joinPartner ws listOne tsrc (.comp f g) c = none → EndLinked ws listOne tsrc (.comp f g) e c →
      c = e ∨ c = e' := by
    intro c hc hec
    obtain ⟨b, -, -, -, -, hu⟩ := exists_otherEnd hnd hT hC (joinPartner_of_needy hnd he) hpe
    rcases hu e' he' hl with h | h
    · exact absurd h hne
    · rw [h]
      exact hu c hc hec
  rcases he with he | he
  · -- an occurrence of an input letter, of the first arm: its strand stays in the first arm
    rcases occIn_comp he with hef | heg
    · obtain ⟨x, hx, hxl, hxe, hxa⟩ := AnchoredOn.other hf hnf hT.1 hC.1 (Or.inl hef)
        (hoffR.mono fun _ _ h => h.comp_left)
      have hpx := mem_positions_of_endLinked hxl (positions_of_occIn hef)
      rcases hxa with hxa | hxs | ⟨het, -⟩
      · have hxc : joinPartner ws listOne tsrc (.comp f g) x = none :=
          free_comp_left hnd hpx (anchorEnd_not_boundary hnf hxa).2 hx
        rcases huniq x hxc hxl.comp_left with h | h
        · exact absurd h hxe
        · rw [← h]
          exact Or.inl (anchorEnd_of_sub (sub_comp_left f g) hxa)
      · have hxc : joinPartner ws listOne tsrc (.comp f g) x = none :=
          free_comp_left hnd hpx (srcEnds_tgtEnds_disjoint ws f hnf x hxs) hx
        rcases huniq x hxc hxl.comp_left with h | h
        · exact absurd h hxe
        · rw [← h]
          exact Or.inr (Or.inl hxs)
      · exact absurd het (occIn_not_boundary hnf hef).2
    · exact absurd heg (hocc e)
  · -- a place of the target: the other end of the composite, read in the arm holding it
    have heg : e ∈ tgtEnds ws g := he
    have hpeg : e.1 ∈ positions ws g := mem_positions_of_tgtEnds ws heg
    rcases positions_comp hpe' with hpf | hpg
    · -- in the first arm: the strand of the arm through it ends at a place of its target
      have hnt : e' ∉ tgtEnds ws f := fun h => not_free_of_tgt (listOne := listOne) (tsrc := tsrc) hnd hTy h he'
      have hef' : joinPartner ws listOne tsrc f e' = none := by
        rw [← joinPartner_comp_of_left hnd hpf hnt]
        exact he'
      obtain ⟨c, L, hw, hce', hc, -⟩ := exists_otherEnd hnf hT.1 hC.1 hef' hpf
      have hcl : EndLinked ws listOne tsrc f e' c := endLinked_of_pairSeq L hw
      have hpc : c.1 ∈ positions ws f := mem_positions_of_endLinked hcl hpf
      by_cases hct : c ∈ tgtEnds ws f
      · have hoffc : OffRails ws listOne tsrc rail f c :=
          (hoffR.of_linked (hl.trans' hcl.comp_left)).mono fun _ _ h => h.comp_left
        rcases hf c (Or.inr hct) hoffc e' hef' hcl.symm' (Ne.symm hce') with h | h | ⟨-, h⟩
        · exact Or.inl (anchorEnd_of_sub (sub_comp_left f g) h)
        · exact Or.inr (Or.inl h)
        · exact absurd h hnt
      · have hcc : joinPartner ws listOne tsrc (.comp f g) c = none := free_comp_left hnd hpc hct hc
        rcases huniq c hcc (hl.trans' hcl.comp_left) with h | h
        · rw [h] at hpc
          exact absurd (disjoint_positions_append ws hnd hpc hpeg) id
        · exact absurd h hce'
    · -- in the second arm
      have hns : e' ∉ srcEnds ws g := fun h => not_free_of_src (listOne := listOne) (tsrc := tsrc) hnd hT hTy h he'
      have heg' : joinPartner ws listOne tsrc g e' = none := by
        rw [← joinPartner_comp_of_right hnd hpg hns]
        exact he'
      obtain ⟨c, L, hw, hce', hc, -⟩ := exists_otherEnd hng hT.2 hC.2 heg' hpg
      have hcl : EndLinked ws listOne tsrc g e' c := endLinked_of_pairSeq L hw
      have hpc : c.1 ∈ positions ws g := mem_positions_of_endLinked hcl hpg
      by_cases hcs : c ∈ srcEnds ws g
      · have hoffc : OffRails ws listOne tsrc rail g c :=
          (hoffR.of_linked (hl.trans' (hcl.comp_right hnd))).mono fun _ _ h => h.comp_right hnd
        rcases hsrc c hcs hoffc e' heg' hcl.symm' (Ne.symm hce') with h | h | h
        · exact Or.inl (anchorEnd_of_sub (sub_comp_right f g) h)
        · exact absurd h hns
        · exact Or.inr (Or.inr ⟨heg, h⟩)
      · have hcc : joinPartner ws listOne tsrc (.comp f g) c = none := free_comp_right hnd hpc hcs hc
        rcases huniq c hcc (hl.trans' (hcl.comp_right hnd)) with h | h
        · -- the strand of the second arm from the place of the target ends at the other end
          subst h
          rcases hg c (Or.inr heg) (hoffR.mono fun _ _ h => h.comp_right hnd) e' heg' hcl.symm' hne with
            h | h | ⟨-, h⟩
          · exact Or.inl (anchorEnd_of_sub (sub_comp_right f g) h)
          · exact absurd h hns
          · exact Or.inr (Or.inr ⟨heg, h⟩)
        · exact absurd h hce'

end Compose

/-! ## Tensor products -/

section Tensor

variable {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.tensor f g).addresses.Nodup)
  (hT : (Expr.tensor f g).TablesOnce ws listOne tsrc) (hC : TablesContinue ws listOne tsrc (.tensor f g))

include hnd hT hC in
/-- **A tensor product of anchored recipes is anchored.** -/
theorem anchoredOn_tensor (hf : AnchoredOn ws listOne tsrc rail tl f) (hg : AnchoredOn ws listOne tsrc rail tl g) :
    AnchoredOn ws listOne tsrc rail tl (.tensor f g) := by
  have hnf := (List.nodup_append.mp hnd).1
  have hng := (List.nodup_append.mp hnd).2.1
  refine anchoredOn_of_other hnd hT hC fun e he hoff => ?_
  have hne : (OccIn ws listOne f e ∨ e ∈ tgtEnds ws f) ∨ (OccIn ws listOne g e ∨ e ∈ tgtEnds ws g) := by
    rcases he with he | he
    · rcases occIn_tensor he with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rw [tgtEnds_tensor] at he
      rcases List.mem_append.mp he with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  rcases hne with hef | heg
  · obtain ⟨x, hx, hxl, hxe, hxa⟩ := AnchoredOn.other hf hnf hT.1 hC.1 hef (hoff.mono fun _ _ h => h.tensor_left)
    have hpx := mem_positions_of_endLinked hxl (positions_of_needy hef)
    refine ⟨x, by rw [joinPartner_tensor_of_left hnd hpx, hx], hxl.tensor_left, hxe, ?_⟩
    rcases hxa with h | h | ⟨h1, h2⟩
    · exact Or.inl (anchorEnd_of_sub (sub_tensor_left f g) h)
    · exact Or.inr (Or.inl (by rw [srcEnds_tensor]; exact List.mem_append_left _ h))
    · exact Or.inr (Or.inr ⟨by rw [tgtEnds_tensor]; exact List.mem_append_left _ h1,
        by rw [tgtEnds_tensor]; exact List.mem_append_left _ h2⟩)
  · obtain ⟨x, hx, hxl, hxe, hxa⟩ := AnchoredOn.other hg hng hT.2 hC.2 heg
      (hoff.mono fun _ _ h => h.tensor_right hnd)
    have hpx := mem_positions_of_endLinked hxl (positions_of_needy heg)
    refine ⟨x, by rw [joinPartner_tensor_of_right hnd hpx, hx], hxl.tensor_right hnd, hxe, ?_⟩
    rcases hxa with h | h | ⟨h1, h2⟩
    · exact Or.inl (anchorEnd_of_sub (sub_tensor_right f g) h)
    · exact Or.inr (Or.inl (by rw [srcEnds_tensor]; exact List.mem_append_right _ h))
    · exact Or.inr (Or.inr ⟨by rw [tgtEnds_tensor]; exact List.mem_append_right _ h1,
        by rw [tgtEnds_tensor]; exact List.mem_append_right _ h2⟩)

include hnd hT hC in
/-- **A tensor product of fed recipes is fed.** -/
theorem fed_tensor (hf : Fed ws listOne tsrc rail tl f) (hg : Fed ws listOne tsrc rail tl g) :
    Fed ws listOne tsrc rail tl (.tensor f g) := by
  have hnf := (List.nodup_append.mp hnd).1
  have hng := (List.nodup_append.mp hnd).2.1
  refine fed_of_other hnd hT hC fun e he hoff => ?_
  have hne : (OccIn ws listOne f e ∨ e ∈ tgtEnds ws f) ∨ (OccIn ws listOne g e ∨ e ∈ tgtEnds ws g) := by
    rcases he with he | he
    · rcases occIn_tensor he with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rw [tgtEnds_tensor] at he
      rcases List.mem_append.mp he with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  rcases hne with hef | heg
  · obtain ⟨x, hx, hxl, hxe, hxa⟩ := Fed.other hf hnf hT.1 hC.1 hef (hoff.mono fun _ _ h => h.tensor_left)
    have hpx := mem_positions_of_endLinked hxl (positions_of_needy hef)
    refine ⟨x, by rw [joinPartner_tensor_of_left hnd hpx, hx], hxl.tensor_left, hxe, ?_⟩
    rcases hxa with h | h
    · exact Or.inl (anchorEnd_of_sub (sub_tensor_left f g) h)
    · exact Or.inr (by rw [srcEnds_tensor]; exact List.mem_append_left _ h)
  · obtain ⟨x, hx, hxl, hxe, hxa⟩ := Fed.other hg hng hT.2 hC.2 heg (hoff.mono fun _ _ h => h.tensor_right hnd)
    have hpx := mem_positions_of_endLinked hxl (positions_of_needy heg)
    refine ⟨x, by rw [joinPartner_tensor_of_right hnd hpx, hx], hxl.tensor_right hnd, hxe, ?_⟩
    rcases hxa with h | h
    · exact Or.inl (anchorEnd_of_sub (sub_tensor_right f g) h)
    · exact Or.inr (by rw [srcEnds_tensor]; exact List.mem_append_right _ h)

end Tensor

end Expr

end SymPlGH.Record.Direct
