module

public import SymPlGH.Even.Direct.RecipeAnchorsCompose

/-!
# The anchored atoms of a recipe

Lemma 14.34 (the continuations are two-legged on each letter; a strand ends at a
leg of a bounded coupon that is not a continuation or at a current argument of a transport) and Lemma 14.34 (only the
travelling word of a transport has a continuation).

An occurrence, an identity and a cap are fed (`Expr.fed_coupon_occ`, `Expr.fed_identity`, `Expr.fed_cap`), a cup is
anchored (`Expr.anchoredOn_cup`), a table writing letters on the rails is fed off the rails (`Expr.fed_coupon_rail`),
and a transport `X M → N X` is fed (`Expr.fed_coupon_transport`): its new current starts a strand and every letter of
its travelling word continues an input letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

/-! ## The ends of the atoms -/

/-- The source ends of a coupon are the ends of its source word. -/
theorem mem_srcEnds_coupon {l s t : ℕ} {e : (ℕ × ℕ) × Bool} :
    e ∈ srcEnds ws (.coupon l s t) ↔ e.1.1 = s ∧ e.1.2 < (ws.word s).length ∧ e.2 = false := by
  obtain ⟨⟨a, i⟩, b⟩ := e
  simp only [srcEnds, srcPos, List.mem_map, mem_posWord]
  constructor
  · rintro ⟨⟨a', i'⟩, ⟨h1, h2⟩, h3⟩
    simp only [Prod.mk.injEq] at h3
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h3
    exact ⟨h1, h1 ▸ h2, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(a, i), ⟨h1, h1 ▸ h2⟩, by simp [h3]⟩

/-- The target ends of a coupon are the ends of its target word. -/
theorem mem_tgtEnds_coupon {l s t : ℕ} {e : (ℕ × ℕ) × Bool} :
    e ∈ tgtEnds ws (.coupon l s t) ↔ e.1.1 = t ∧ e.1.2 < (ws.word t).length ∧ e.2 = true := by
  obtain ⟨⟨a, i⟩, b⟩ := e
  simp only [tgtEnds, tgtPos, List.map_map, List.mem_map, Function.comp_apply, mem_posWord]
  constructor
  · rintro ⟨⟨a', i'⟩, ⟨h1, h2⟩, h3⟩
    simp only [Prod.mk.injEq, Bool.not_false] at h3
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h3
    exact ⟨h1, h1 ▸ h2, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(a, i), ⟨h1, h1 ▸ h2⟩, by simp [h3]⟩

/-- The source ends of an identity are the ends of its word. -/
theorem mem_srcEnds_identity {w : ℕ} {e : (ℕ × ℕ) × Bool} :
    e ∈ srcEnds ws (.identity w) ↔ e.1.1 = w ∧ e.1.2 < (ws.word w).length ∧ e.2 = false := by
  obtain ⟨⟨a, i⟩, b⟩ := e
  simp only [srcEnds, srcPos, List.mem_map, mem_posWord]
  constructor
  · rintro ⟨⟨a', i'⟩, ⟨h1, h2⟩, h3⟩
    simp only [Prod.mk.injEq] at h3
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h3
    exact ⟨h1, h1 ▸ h2, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(a, i), ⟨h1, h1 ▸ h2⟩, by simp [h3]⟩

/-- The target ends of an identity are the ends of its word. -/
theorem mem_tgtEnds_identity {w : ℕ} {e : (ℕ × ℕ) × Bool} :
    e ∈ tgtEnds ws (.identity w) ↔ e.1.1 = w ∧ e.1.2 < (ws.word w).length ∧ e.2 = true := by
  obtain ⟨⟨a, i⟩, b⟩ := e
  simp only [tgtEnds, tgtPos, List.map_map, List.mem_map, Function.comp_apply, mem_posWord]
  constructor
  · rintro ⟨⟨a', i'⟩, ⟨h1, h2⟩, h3⟩
    simp only [Prod.mk.injEq, Bool.not_false] at h3
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h3
    exact ⟨h1, h1 ▸ h2, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(a, i), ⟨h1, h1 ▸ h2⟩, by simp [h3]⟩

/-- The target ends of a cup are the ends of its word in both orientations. -/
theorem mem_tgtEnds_cup {w : ℕ} {e : (ℕ × ℕ) × Bool} :
    e ∈ tgtEnds ws (.cup w) ↔ e.1.1 = w ∧ e.1.2 < (ws.word w).length := by
  obtain ⟨⟨a, i⟩, b⟩ := e
  simp only [tgtEnds, tgtPos, List.map_append, List.map_reverse, List.map_map, List.mem_append, List.mem_reverse,
    List.mem_map, Function.comp_apply, mem_posWord]
  constructor
  · rintro (⟨⟨a', i'⟩, ⟨h1, h2⟩, h3⟩ | ⟨⟨a', i'⟩, ⟨h1, h2⟩, h3⟩) <;>
    · simp only [Prod.mk.injEq] at h3
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h3
      exact ⟨h1, h1 ▸ h2⟩
  · rintro ⟨h1, h2⟩
    cases b
    · exact Or.inr ⟨(a, i), ⟨h1, h1 ▸ h2⟩, by simp⟩
    · exact Or.inl ⟨(a, i), ⟨h1, h1 ▸ h2⟩, by simp⟩

/-- A cap has no target ends. -/
theorem tgtEnds_cap (w : ℕ) : tgtEnds ws (.cap w) = [] := rfl

/-- An identity has no join partners. -/
theorem joinPartner_identity (w : ℕ) (e : (ℕ × ℕ) × Bool) :
    joinPartner ws listOne tsrc (.identity w) e = none := rfl

/-- A cup has no join partners. -/
theorem joinPartner_cup (w : ℕ) (e : (ℕ × ℕ) × Bool) : joinPartner ws listOne tsrc (.cup w) e = none := rfl

/-- A cap has no join partners. -/
theorem joinPartner_cap (w : ℕ) (e : (ℕ × ℕ) × Bool) : joinPartner ws listOne tsrc (.cap w) e = none := rfl

/-- A coupon not of list one has no join partners. -/
theorem joinPartner_coupon_occ {l s t : ℕ} (hl : listOne l = false) (e : (ℕ × ℕ) × Bool) :
    joinPartner ws listOne tsrc (.coupon l s t) e = none := by
  simp [joinPartner, hl]

/-- A recipe without triples has no occurrence inputs. -/
theorem not_occIn_of_triples {r : SymPlGH.Record.Direct.Expr} (h : recipeTriples r = []) (e : (ℕ × ℕ) × Bool) :
    ¬ OccIn ws listOne r e := by
  rintro ⟨c, hc, -⟩
  rw [h] at hc
  exact List.not_mem_nil hc

/-! ## The atoms -/

/-- **An occurrence is fed**: the strand of an input letter reaches the source, that of an output letter starts at the
occurrence. -/
theorem fed_coupon_occ {l s t : ℕ} (hnd : (Expr.coupon l s t).addresses.Nodup) (hl : listOne l = false) :
    Fed ws listOne tsrc rail tl (.coupon l s t) := by
  refine fed_of_other hnd (fun h => absurd h (by simp [hl])) (fun h => absurd h (by simp [hl])) fun e he _ => ?_
  refine ⟨(e.1, !e.2), joinPartner_coupon_occ hl _, endLinked_flip e, fun h => ?_, ?_⟩
  · have := congrArg Prod.snd h
    cases hb : e.2 <;> simp_all
  · rcases he with ⟨c, hc, -, h1, h2, h3⟩ | he
    · simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      refine Or.inr (mem_srcEnds_coupon.mpr ⟨h1, h2, by simp [h3]⟩)
    · obtain ⟨h1, h2, h3⟩ := mem_tgtEnds_coupon.mp he
      exact Or.inl (Or.inl ⟨(l, s, t), by simp [recipeTriples], hl, h1, h2, by simp [h3]⟩)

/-- **An identity is fed**: the strand of a letter of its target reaches its source. -/
theorem fed_identity (w : ℕ) : Fed ws listOne tsrc rail tl (.identity w) := by
  refine fed_of_other (by simp [addresses]) trivial trivial fun e he _ => ?_
  rcases he with he | he
  · exact absurd he (not_occIn_of_triples rfl e)
  · obtain ⟨h1, h2, h3⟩ := mem_tgtEnds_identity.mp he
    refine ⟨(e.1, !e.2), joinPartner_identity w _, endLinked_flip e, fun h => ?_,
      Or.inr (mem_srcEnds_identity.mpr ⟨h1, h2, by simp [h3]⟩)⟩
    have := congrArg Prod.snd h
    cases hb : e.2 <;> simp_all

/-- **A cap is fed**: it has no place of its target. -/
theorem fed_cap (w : ℕ) : Fed ws listOne tsrc rail tl (.cap w) := by
  intro e he
  rcases he with he | he
  · exact absurd he (not_occIn_of_triples rfl e)
  · rw [tgtEnds_cap] at he
    exact absurd he List.not_mem_nil

/-- **A cup is anchored**: the two places of a letter of its target are joined. -/
theorem anchoredOn_cup (w : ℕ) : AnchoredOn ws listOne tsrc rail tl (.cup w) := by
  refine anchoredOn_of_other (by simp [addresses]) trivial trivial fun e he _ => ?_
  rcases he with he | he
  · exact absurd he (not_occIn_of_triples rfl e)
  · obtain ⟨h1, h2⟩ := mem_tgtEnds_cup.mp he
    refine ⟨(e.1, !e.2), joinPartner_cup w _, endLinked_flip e, fun h => ?_,
      Or.inr (Or.inr ⟨he, mem_tgtEnds_cup.mpr ⟨h1, h2⟩⟩)⟩
    have := congrArg Prod.snd h
    cases hb : e.2 <;> simp_all

/-- **A table writing letters on the rails is fed**: no strand off the rails meets its target. -/
theorem fed_coupon_rail {l s t : ℕ} (hl : listOne l = true)
    (hrail : ∀ j < (ws.word t).length, rail (letterOf ws (t, j)) = true) :
    Fed ws listOne tsrc rail tl (.coupon l s t) := by
  intro e he hoff
  rcases he with ⟨c, hc, hc1, -⟩ | he
  · simp only [recipeTriples, List.mem_singleton] at hc
    subst hc
    simp [hl] at hc1
  · obtain ⟨h1, h2, -⟩ := mem_tgtEnds_coupon.mp he
    have := hoff e (EndLinked.refl' e)
    rw [show e.1 = (t, e.1.2) from Prod.ext h1 rfl, hrail _ (by simpa [h1] using h2)] at this
    exact absurd this (by decide)

/-! ## The places of the atoms by their index -/

/-- The target end of a coupon at an index `k` below the length of its target word is the end of
    that word at `k` with the flag `true`. -/
theorem tgtEnds_coupon_get {l s t k : ℕ} (hk : k < (ws.word t).length) :
    (tgtEnds ws (.coupon l s t))[k]? = some ((t, k), true) := by
  simp [tgtEnds, tgtPos, posWord, hk]

/-- The source end of a coupon at an index `k` below the length of its source word is the end of
    that word at `k` with the flag `false`. -/
theorem srcEnds_coupon_get {l s t k : ℕ} (hk : k < (ws.word s).length) :
    (srcEnds ws (.coupon l s t))[k]? = some ((s, k), false) := by
  simp [srcEnds, srcPos, posWord, hk]

/-- The target end of an identity at an index `k` below the length of its word is the end of the
    word at `k` with the flag `true`. -/
theorem tgtEnds_identity_get {w k : ℕ} (hk : k < (ws.word w).length) :
    (tgtEnds ws (.identity w))[k]? = some ((w, k), true) := by
  simp [tgtEnds, tgtPos, posWord, hk]

/-- The source end of an identity at an index `k` below the length of its word is the end of the
    word at `k` with the flag `false`. -/
theorem srcEnds_identity_get {w k : ℕ} (hk : k < (ws.word w).length) :
    (srcEnds ws (.identity w))[k]? = some ((w, k), false) := by
  simp [srcEnds, srcPos, posWord, hk]

/-- The target end of a cup at an index `k` below the length of its word is the end of the word at
    `k` with the flag `true`. -/
theorem tgtEnds_cup_get_fst {w k : ℕ} (hk : k < (ws.word w).length) :
    (tgtEnds ws (.cup w))[k]? = some ((w, k), true) := by
  simp only [tgtEnds, tgtPos, List.map_append, List.map_reverse, List.map_map]
  rw [List.getElem?_append_left (by simpa [posWord] using hk)]
  simp [posWord, hk]

/-- The target end of a cup at an index `k` with `len ≤ k < 2 * len`, for the length `len` of its
    word, is the end of the word at `2 * len - 1 - k` with the flag `false`. -/
theorem tgtEnds_cup_get_snd {w k : ℕ} (hk₁ : (ws.word w).length ≤ k) (hk₂ : k < 2 * (ws.word w).length) :
    (tgtEnds ws (.cup w))[k]? = some ((w, 2 * (ws.word w).length - 1 - k), false) := by
  simp only [tgtEnds, tgtPos, List.map_append, List.map_reverse, List.map_map]
  rw [List.getElem?_append_right (by simpa [posWord] using hk₁)]
  simp only [List.length_map, posWord, List.length_range]
  rw [List.getElem?_reverse (by simp; omega)]
  simp only [List.length_map, List.length_range, List.getElem?_map]
  rw [List.getElem?_range (by omega)]
  simp only [Option.map_some, Function.comp_apply, Bool.not_true]
  congr 3
  omega

/-- The source end of a cap at an index `k` below the length of its word is the end of the word at
    the mirrored index `length - 1 - k` with the flag `true`. -/
theorem srcEnds_cap_get_fst {w k : ℕ} (hk : k < (ws.word w).length) :
    (srcEnds ws (.cap w))[k]? = some ((w, (ws.word w).length - 1 - k), true) := by
  simp only [srcEnds, srcPos]
  rw [List.getElem?_append_left (by simpa [posWord] using hk)]
  simp only [posWord]
  rw [List.getElem?_reverse (by simp; omega)]
  simp only [List.length_map, List.length_range, List.getElem?_map]
  rw [List.getElem?_range (by omega)]
  rfl

/-- The source end of a cap at an index `k` with `len ≤ k < 2 * len`, for the length `len` of its
    word, is the end of the word at `k - len` with the flag `false`. -/
theorem srcEnds_cap_get_snd {w k : ℕ} (hk₁ : (ws.word w).length ≤ k) (hk₂ : k < 2 * (ws.word w).length) :
    (srcEnds ws (.cap w))[k]? = some ((w, k - (ws.word w).length), false) := by
  simp only [srcEnds, srcPos]
  rw [List.getElem?_append_right (by simpa [posWord] using hk₁)]
  simp only [List.length_reverse, List.length_map, posWord, List.length_range, List.getElem?_map]
  rw [List.getElem?_range (by omega)]
  rfl

/-- The target end of a tensor at a left index is that of the left factor. -/
theorem tgtEnds_tensor_get_left {f g : SymPlGH.Record.Direct.Expr} {k : ℕ} (hk : k < (tgtEnds ws f).length) :
    (tgtEnds ws (.tensor f g))[k]? = (tgtEnds ws f)[k]? := by
  rw [tgtEnds_tensor, List.getElem?_append_left hk]

/-- The target end of a tensor at a right index is that of the right factor. -/
theorem tgtEnds_tensor_get_right {f g : SymPlGH.Record.Direct.Expr} {k : ℕ} (hk : (tgtEnds ws f).length ≤ k) :
    (tgtEnds ws (.tensor f g))[k]? = (tgtEnds ws g)[k - (tgtEnds ws f).length]? := by
  rw [tgtEnds_tensor, List.getElem?_append_right hk]

/-- The source end of a tensor at a left index is that of the left factor. -/
theorem srcEnds_tensor_get_left {f g : SymPlGH.Record.Direct.Expr} {k : ℕ} (hk : k < (srcEnds ws f).length) :
    (srcEnds ws (.tensor f g))[k]? = (srcEnds ws f)[k]? := by
  rw [srcEnds_tensor, List.getElem?_append_left hk]

/-- The source end of a tensor at a right index is that of the right factor. -/
theorem srcEnds_tensor_get_right {f g : SymPlGH.Record.Direct.Expr} {k : ℕ} (hk : (srcEnds ws f).length ≤ k) :
    (srcEnds ws (.tensor f g))[k]? = (srcEnds ws g)[k - (srcEnds ws f).length]? := by
  rw [srcEnds_tensor, List.getElem?_append_right hk]

/-- **The middle word joins the places with one index**, read by `getElem?`. -/
theorem endLinked_comp_mid' {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.comp f g).addresses.Nodup) {k : ℕ}
    {a b : (ℕ × ℕ) × Bool} (ha : (tgtEnds ws f)[k]? = some a) (hb : (srcEnds ws g)[k]? = some b) :
    EndLinked ws listOne tsrc (.comp f g) a b := by
  obtain ⟨hka, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hkb, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact endLinked_comp_mid hnd hka hkb

/-- Matching ends at the middle of a composite are join partners. -/
theorem joinPartner_comp_get' {f g : SymPlGH.Record.Direct.Expr} (hnd : (Expr.comp f g).addresses.Nodup) {k : ℕ}
    {a b : (ℕ × ℕ) × Bool} (ha : (tgtEnds ws f)[k]? = some a) (hb : (srcEnds ws g)[k]? = some b) :
    joinPartner ws listOne tsrc (.comp f g) a = some b := by
  obtain ⟨hka, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hkb, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact joinPartner_comp_get hnd hka hkb

/-- The partner of an output letter of a transport continuing an input letter. -/
theorem joinPartner_transport_out {s t : ℕ} (hl : listOne tl = true) {j : ℕ} (hj : j < (ws.word t).length)
    (hsrc : tsrc tl (ws.word s).length (ws.word t).length j = some (j - 1)) (hjs : j - 1 < (ws.word s).length) :
    joinPartner ws listOne tsrc (.coupon tl s t) ((t, j), false) = some ((s, j - 1), true) := by
  simp [joinPartner, hl, hj, hsrc, hjs]

end Expr

end SymPlGH.Record.Direct
