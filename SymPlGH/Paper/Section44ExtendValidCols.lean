module

public import SymPlGH.Paper.Section44ExtendDefs
public import SymPlGH.Decision.Compile.Bal.Graded.OddSound

/-!
# Theorem 44.4, (VB2): the checks of the odd branch with slots and identities appended

The checks of the odd branch (`oddRV oddMoreW`) read the slots of a shape only at the palette, which comes first, and
at the basis slots of its layout, and they read its further identities only through membership and through the first
identity of a given form (`decSlot`). The other data they read are kept when slots are appended after those of the
shape and identities after its further identities (`Shape.appendSI`). So a shape whose layout names basis slots below
its number of slots passes the checks with any slots and identities appended (`oddRV_appendSI`), with and without
bridges.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Branch SymPlGH.Decision.Run

/-! ### Membership in a longer list -/

/-- A member of a list is a member of the list with further entries appended. -/
theorem memE_append {α : Type} [DecidableEq α] {e : α} {l : List α} (m : List α) (h : memE e l = true) :
    memE e (l ++ m) = true := by
  unfold memE at *
  rw [List.any_append, h, Bool.true_or]

/-- Members of a list are members of the list with further entries appended. -/
theorem all_memE_append {α : Type} [DecidableEq α] {L l : List α} (m : List α)
    (h : (L.all fun e => memE e l) = true) : (L.all fun e => memE e (l ++ m)) = true := by
  rw [List.all_eq_true] at *
  exact fun e he => memE_append m (h e he)

variable (vs : List DSlot) (ids : List (List MTok × List MTok))

/-! ### The checks that read slots -/

/-- **The palette comes first** at the shape with slots appended. -/
theorem palOK_appendSI {P : Pal} {t : Shape} (h : palOK P t.view = true) :
    palOK P (t.appendSI vs ids).view = true := by
  unfold palOK at *
  rw [decide_eq_true_eq] at *
  have e := Encodable.encode_injective h
  have hl : P.length ≤ t.mats.length := by
    have hlen := congrArg List.length e
    change (t.mats.take P.length).length = _ at hlen
    rw [List.length_take, List.length_map] at hlen
    omega
  change Encodable.encode ((t.mats ++ vs.map DSlot.entry).take P.length) = _
  rw [List.take_append_of_le_length hl]
  exact h

/-- **The basis slots are literal unit columns** at the shape with slots appended, when they are slots of the
shape. -/
theorem basisOK_appendSI {t : Shape} {lay : RowsLayout} (hb : ∀ k ∈ lay.1.2.2.2.1, k < t.mats.length)
    (h : basisOK t.view lay = true) : basisOK (t.appendSI vs ids).view lay = true := by
  unfold basisOK at *
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at *
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun i hi => ?_⟩
  have hi' : i < t.view.2.2.2.1 := hi
  have hil : i < lay.1.2.2.2.1.length := by rw [h1]; exact hi'
  have hk : lay.1.2.2.2.1.getD i 0 < t.mats.length := hb _ (by
    rw [List.getD_eq_getElem _ _ hil]
    exact List.getElem_mem hil)
  have h3 := h2 i hi'
  change Encodable.encode (((t.mats ++ vs.map DSlot.entry).getD (lay.1.2.2.2.1.getD i 0) (0, 0, none)).2.2) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]
  exact h3

/-! ### The checks of the branch -/

/-- **The checks of a shape in column form** pass at the shape with slots and identities appended, when the basis
slots of the layout are slots of the shape. -/
theorem colsCore_appendSI {t : Shape} {lay : Cols.ColsLayout} {P : Pal} {pb : List MTok × ℕ}
    (hb : ∀ k ∈ lay.1.2.2.2.1, k < t.mats.length) (h : Cols.colsCore t lay P pb = true) :
    Cols.colsCore (t.appendSI vs ids) lay P pb = true := by
  unfold Cols.colsCore at *
  simp only [Bool.and_eq_true] at *
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨⟨⟨⟨⟨⟨palOK_appendSI vs ids h1, h2⟩, h3⟩, h4⟩, h5⟩, basisOK_appendSI vs ids hb h6⟩,
    all_memE_append ids h7⟩

/-- A shape passing the checks in column form has further identities. -/
theorem extra_ne_of_colsCore {t : Shape} {lay : Cols.ColsLayout} {P : Pal} {pb : List MTok × ℕ}
    (h : Cols.colsCore t lay P pb = true) : t.extra ≠ [] := by
  unfold Cols.colsCore at h
  simp only [Bool.and_eq_true] at h
  have h7 := List.all_eq_true.1 h.2
  have hd : ∀ e ∈ Cols.decReqC t lay pb, memE e t.extra = true := fun e he => h7 e (by
    unfold Cols.colIds
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr he))))
  intro he
  have h8 := hd _ (by unfold Cols.decReqC; exact List.mem_singleton_self _)
  rw [he] at h8
  simp [memE] at h8

/-- The checks of the cyclic datum are those of the shape with slots and identities appended. -/
theorem oddCheckW_appendSI (c : SheetCode) (w : PrimCert) (t : Shape) (lay : Cols.ColsLayout) :
    OddPal.oddCheckW c w (t.appendSI vs ids) lay = OddPal.oddCheckW c w t lay := by
  rw [OddPal.oddCheckW_eq, OddPal.oddCheckW_eq]
  rfl

/-- **The block checks** pass at the shape with slots and identities appended. -/
theorem blkOK_appendSI {t : Shape} {lay : RowsLayout} (h : blkOK t lay = true) :
    blkOK (t.appendSI vs ids) lay = true := by
  unfold blkOK at *
  simp only [Bool.and_eq_true] at *
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, all_memE_append ids h5⟩, h6⟩

/-- **The checks without bridges** pass at the shape with slots and identities appended. -/
theorem oddRVplain_appendSI {c : SheetCode} {w : PrimCert} {t : Shape} {lay : Cols.ColsLayout}
    (hb : ∀ k ∈ lay.1.2.2.2.1, k < t.mats.length) (h : oddRVplain oddMoreW c w t lay = true) :
    oddRVplain oddMoreW c w (t.appendSI vs ids) lay = true := by
  unfold oddRVplain at *
  simp only [Bool.and_eq_true] at *
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨⟨⟨colsCore_appendSI vs ids hb h1, (oddCheckW_appendSI vs ids c w t lay).trans h2⟩,
    blkOK_appendSI vs ids h3⟩, all_memE_append ids h4⟩

/-- The column shape of the shape with slots and identities appended is the column shape with them appended. -/
theorem colShape_appendSI (s : Shape) (g : GPart) (lay : Cols.ColsLayout) :
    colShape (s.appendSI vs ids) g lay = (colShape s g lay).appendSI vs ids := rfl

/-- The column shape has the further identities of the shape. -/
theorem colShape_extra (s : Shape) (g : GPart) (lay : Cols.ColsLayout) : (colShape s g lay).extra = s.extra := rfl

/-- The first identity of a given form is still found among the further identities with identities appended. -/
theorem decSlot_isSome_appendSI {s : Shape} {ts : List MTok} (h : (decSlot s ts).isSome = true) :
    (decSlot (s.appendSI vs ids) ts).isSome = true := by
  have key : ∀ t : Shape, (decSlot t ts).isSome = decide (t.extra.findIdx (slotIdOf ts) < t.extra.length) := by
    intro t
    unfold decSlot
    split_ifs with hc <;> simp [hc]
  rw [key] at *
  rw [decide_eq_true_eq] at *
  rw [List.findIdx_lt_length] at *
  obtain ⟨x, hx, hp⟩ := h
  exact ⟨x, by rw [Shape.extra_appendSI]; exact List.mem_append_left _ hx, hp⟩

/-- **The checks of the decoding** pass at the shape with slots and identities appended. -/
theorem decOK_appendSI {s : Shape} {g : GPart} {lay : Cols.ColsLayout} (h : decOK s g lay = true) :
    decOK (s.appendSI vs ids) g lay = true := by
  unfold decOK at *
  simp only [Bool.and_eq_true] at *
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨⟨⟨h1, ?_⟩, ?_⟩, ?_⟩
  · unfold mapOK at *
    rw [List.all_eq_true] at *
    intro e he
    have h5 := h2 e he
    simp only [Bool.and_eq_true] at *
    exact ⟨h5.1, all_memE_append ids h5.2⟩
  · rw [List.all_eq_true] at *
    intro e he
    have h5 := h3 e he
    unfold testB at *
    simp only [Bool.and_eq_true] at *
    exact ⟨h5.1, all_memE_append ids h5.2⟩
  · rw [List.all_eq_true] at *
    intro e he
    have h5 := h4 e he
    simp only [Bool.and_eq_true] at *
    exact ⟨⟨h5.1.1, decSlot_isSome_appendSI vs ids h5.1.2⟩, decSlot_isSome_appendSI vs ids h5.2⟩

/-- **The checks with bridges** pass at the shape with slots and identities appended, when the basis slots of the
layout are slots of the shape. -/
theorem oddRVbrg_appendSI {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {lay : Cols.ColsLayout}
    (hb : ∀ k ∈ lay.1.2.2.2.1, k < s.mats.length) (h : oddRVbrg oddMoreW c w s g lay = true) :
    oddRVbrg oddMoreW c w (s.appendSI vs ids) g lay = true := by
  unfold oddRVbrg at *
  rw [colShape_appendSI]
  simp only [Bool.and_eq_true] at *
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨⟨⟨⟨⟨colsCore_appendSI vs ids hb h1, (oddCheckW_appendSI vs ids c w _ lay).trans h2⟩, h3⟩, ?_⟩,
    all_memE_append ids h5⟩, decOK_appendSI vs ids h6⟩
  unfold blkSzOK at *
  exact all_memE_append ids h4

/-! ### The layout -/

/-- The header of a shape with further identities is kept when identities are appended. -/
theorem header_appendSI {s : Shape} (hne : s.extra ≠ []) : (s.appendSI vs ids).header = s.header := by
  obtain ⟨e, es, he⟩ := List.exists_cons_of_ne_nil hne
  unfold Shape.header
  rw [Shape.extra_appendSI, he, List.cons_append]
  rcases e with ⟨_ | ⟨_, _⟩, _⟩ <;> rfl

/-- The layout of a shape with further identities is kept when slots and identities are appended. -/
theorem layout_appendSI {s : Shape} (hne : s.extra ≠ []) :
    (s.appendSI vs ids).layout Cols.ColsLayout = s.layout Cols.ColsLayout := by
  unfold Shape.layout
  rw [header_appendSI vs ids hne]

/-! ### The checks of the branch -/

/-- **Theorem 44.4, (VB2): the checks of the odd branch** pass at the shape with slots and identities appended, when
the slots read by the shape lie below its number of slots. -/
theorem oddRV_appendSI {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {vs : List DSlot}
    {ids : List (List MTok × List MTok)} (hB : SlotsBelow s g s.mats.length) (h : oddRV oddMoreW c w s g = true) :
    oddRV oddMoreW c w (s.appendSI vs ids) g = true := by
  unfold oddRV at h ⊢
  cases hl : s.layout Cols.ColsLayout with
  | none =>
    rw [hl] at h
    exact absurd h (by simp [Option.elim])
  | some lay =>
    rw [hl] at h
    simp only [Option.elim] at h
    have hb : ∀ k ∈ lay.1.2.2.2.1, k < s.mats.length := fun k hk => hB.lay lay hl k (by simp [laySlots, hk])
    by_cases hg : g.brg = []
    · simp only [hg, ↓reduceIte] at h
      have hne : s.extra ≠ [] := by
        unfold oddRVplain at h
        simp only [Bool.and_eq_true] at h
        exact extra_ne_of_colsCore h.1.1.1
      rw [layout_appendSI vs ids hne, hl]
      simp only [Option.elim]
      simp only [hg, ↓reduceIte]
      exact oddRVplain_appendSI vs ids hb h
    · simp only [hg, ↓reduceIte] at h
      have hne : s.extra ≠ [] := by
        unfold oddRVbrg at h
        simp only [Bool.and_eq_true] at h
        have h0 := extra_ne_of_colsCore (t := colShape s g lay) h.1.1.1.1.1
        rwa [colShape_extra] at h0
      rw [layout_appendSI vs ids hne, hl]
      simp only [Option.elim]
      simp only [hg, ↓reduceIte]
      exact oddRVbrg_appendSI vs ids hb h

end SymPlGH.Paper.PrintedRows
