module

public import SymPlGH.Paper.Section44ExtendDefs
public import SymPlGH.Decision.Compile.Bal.Graded.Requests
public import SymPlGH.Decision.Compile.Bal.Graded.MemFormulas

/-!
# The checks of the grading part after appending slots and identities (Theorem 44.4)

The test of a grading part (`gpOK`) reads the slots of the shape only at the basis slots and at the action slots of
the letters and of the outer letters, all below the slots appended (`SlotsBelow`); it reads the further identities
only through their membership, which appending keeps. So it passes after appending slots and identities
(`gpOK_appendSI`), and so does the listing of the generators of the plain calculus (`plainGensListed_appendSI`).
The completion by the universal diagram lists commutes with appending (`fillUniv_appendSI`), and the requests of a
grading part are unchanged (`fillReq_appendSI`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded

variable {s : Shape} {g : GPart} {vs : List DSlot} {ids : List (List MTok × List MTok)}

/-! ### Slots below the appended ones -/

theorem getD_mats_appendSI {k : ℕ} (hk : k < s.mats.length) (d : ℕ × ℕ × Option (List (List SymPlGH.Decision.Run.NumC))) :
    (s.appendSI vs ids).mats.getD k d = s.mats.getD k d := by
  rw [Shape.mats_appendSI, List.getD_append _ _ _ _ hk]

theorem rows_appendSI {k : ℕ} (hk : k < s.mats.length) : (s.appendSI vs ids).rows k = s.rows k := by
  unfold Shape.rows; rw [getD_mats_appendSI hk]

theorem cols_appendSI {k : ℕ} (hk : k < s.mats.length) : (s.appendSI vs ids).cols k = s.cols k := by
  unfold Shape.cols; rw [getD_mats_appendSI hk]

theorem memE_extra_appendSI {e : List MTok × List MTok} (h : memE e s.extra = true) :
    memE e (s.appendSI vs ids).extra = true := by
  rw [Shape.extra_appendSI]; unfold memE at h ⊢; rw [List.any_append, h, Bool.true_or]

theorem all_congr_mem {α : Type} {l : List α} {f f' : α → Bool} (h : ∀ x ∈ l, f' x = f x) :
    l.all f' = l.all f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, List.all_cons, h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem getD_lt_of {l : List ℕ} {N : ℕ} (hl : ∀ k ∈ l, k < N) (h0 : 0 < N) (i : ℕ) : l.getD i 0 < N := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact hl _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; exact h0

theorem getD_getD_lt_of {L : List (List ℕ)} {N : ℕ} (hL : ∀ row ∈ L, ∀ k ∈ row, k < N) (h0 : 0 < N) (c i : ℕ) :
    (L.getD c []).getD i 0 < N := by
  rcases lt_or_ge c L.length with hc | hc
  · rw [List.getD_eq_getElem _ _ hc]; exact getD_lt_of (hL _ (List.getElem_mem hc)) h0 i
  · rw [List.getD_eq_default _ _ hc]; exact getD_lt_of (by simp) h0 i

theorem basis_lt (hB : SlotsBelow s g s.mats.length) {k : ℕ} (hk : k ∈ g.basis) : k < s.mats.length :=
  hB.gslots k (by simp [gSlots, hk])

theorem outer_lt (hB : SlotsBelow s g s.mats.length) {o : OuterC} (ho : o ∈ g.outer) {k : ℕ}
    (hk : k ∈ o.2.1 ∨ k ∈ o.2.2) : k < s.mats.length :=
  hB.gslots k (by
    simp only [gSlots, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨o, ho, hk⟩)

/-! ### The literal basis and the sizes of the action slots -/

theorem basisLit_appendSI (hB : SlotsBelow s g s.mats.length) :
    basisLit (s.appendSI vs ids) g = basisLit s g := by
  unfold basisLit
  by_cases hl : g.basis.length = s.kdim
  · congr 1
    refine all_congr_mem fun i hi => ?_
    have hi' : i < g.basis.length := hl ▸ List.mem_range.1 hi
    have hk : g.basis.getD i 0 < s.mats.length := by
      rw [List.getD_eq_getElem _ _ hi']; exact basis_lt hB (List.getElem_mem hi')
    rw [rows_appendSI hk, cols_appendSI hk, getD_mats_appendSI hk]
    rfl
  · have h1 : decide (g.basis.length = (s.appendSI vs ids).kdim) = false := decide_eq_false hl
    have h2 : decide (g.basis.length = s.kdim) = false := decide_eq_false hl
    rw [h1, h2, Bool.false_and, Bool.false_and]

theorem basisLit_false (hB : SlotsBelow s g s.mats.length) (hk : 0 < s.kdim) (hN : s.mats.length = 0) :
    basisLit s g = false := by
  unfold basisLit
  by_cases hl : g.basis.length = s.kdim
  · have h0 : 0 < g.basis.length := hl ▸ hk
    have := basis_lt hB (List.getElem_mem h0)
    omega
  · rw [decide_eq_false hl, Bool.false_and]

theorem actSizesB_appendSI (hB : SlotsBelow s g s.mats.length) (hK : 0 < s.kdim → 0 < s.mats.length) :
    actSizesB (s.appendSI vs ids) = actSizesB s := by
  unfold actSizesB
  refine all_congr_mem fun c _ => all_congr_mem fun i hi => ?_
  have h0 : 0 < s.mats.length := hK (Nat.lt_of_le_of_lt (Nat.zero_le _) (List.mem_range.1 hi))
  have hL : (s.appendSI vs ids).actLIdx c i < s.mats.length := getD_getD_lt_of hB.actL h0 c i
  have hR : (s.appendSI vs ids).actRIdx c i < s.mats.length := getD_getD_lt_of hB.actR h0 c i
  rw [rows_appendSI hL, cols_appendSI hL, rows_appendSI hR, cols_appendSI hR]
  rfl

theorem outerSizesB_appendSI (hB : SlotsBelow s g s.mats.length) (hK : 0 < s.kdim → 0 < s.mats.length) :
    outerSizesB (s.appendSI vs ids) g = outerSizesB s g := by
  unfold outerSizesB
  refine all_congr_mem fun m hm => all_congr_mem fun i hi => ?_
  have h0 : 0 < s.mats.length := hK (Nat.lt_of_le_of_lt (Nat.zero_le _) (List.mem_range.1 hi))
  have hm' : m < g.outer.length := List.mem_range.1 hm
  have ho : g.outer.getD m default ∈ g.outer := by
    rw [List.getD_eq_getElem _ _ hm']; exact List.getElem_mem hm'
  have hL : (g.outer.getD m default).2.1.getD i 0 < s.mats.length :=
    getD_lt_of (fun k hk => outer_lt hB ho (Or.inl hk)) h0 i
  have hR : (g.outer.getD m default).2.2.getD i 0 < s.mats.length :=
    getD_lt_of (fun k hk => outer_lt hB ho (Or.inr hk)) h0 i
  rw [rows_appendSI hL, cols_appendSI hL, rows_appendSI hR, cols_appendSI hR]

theorem outerSizesB_guard :
    (decide (g.outer.length = 0) && outerSizesB (s.appendSI vs ids) g) =
      (decide (g.outer.length = 0) && outerSizesB s g) := by
  by_cases ho : g.outer.length = 0
  · unfold outerSizesB; rw [ho]; rfl
  · rw [decide_eq_false ho, Bool.false_and, Bool.false_and]

theorem basisAct_appendSI (hB : SlotsBelow s g s.mats.length) :
    (basisLit (s.appendSI vs ids) g && actSizesB (s.appendSI vs ids)) = (basisLit s g && actSizesB s) := by
  by_cases hK : 0 < s.kdim → 0 < s.mats.length
  · rw [basisLit_appendSI hB, actSizesB_appendSI hB hK]
  · have hk : 0 < s.kdim := by by_contra h; exact hK fun h' => absurd h' h
    have hN : s.mats.length = 0 := by by_contra h; exact hK fun _ => Nat.pos_of_ne_zero h
    rw [basisLit_appendSI hB, basisLit_false hB hk hN, Bool.false_and, Bool.false_and]

theorem outerOK_appendSI (hB : SlotsBelow s g s.mats.length) :
    outerOK (s.appendSI vs ids) g = outerOK s g := by
  by_cases hK : 0 < s.kdim → 0 < s.mats.length
  · unfold outerOK
    rw [basisLit_appendSI hB, actSizesB_appendSI hB hK, outerSizesB_appendSI hB hK]
    rfl
  · have hk : 0 < s.kdim := by by_contra h; exact hK fun h' => absurd h' h
    have hN : s.mats.length = 0 := by by_contra h; exact hK fun _ => Nat.pos_of_ne_zero h
    unfold outerOK
    rw [basisLit_appendSI hB, basisLit_false hB hk hN]
    simp only [Bool.and_false, Bool.false_and, Bool.or_false]
    exact outerSizesB_guard

theorem envOK_appendSI (hB : SlotsBelow s g s.mats.length) :
    envOK (s.appendSI vs ids) g = envOK s g := by
  unfold envOK
  rw [basisAct_appendSI hB]
  rfl

theorem combOK_appendSI (hB : SlotsBelow s g s.mats.length) :
    combOK (s.appendSI vs ids) g = combOK s g := by
  unfold combOK
  rw [outerOK_appendSI hB, basisAct_appendSI hB]
  rfl

/-! ### The test of a grading part -/

theorem all_memE_appendSI {L : List (List MTok × List MTok)} (h : (L.all fun e => memE e s.extra) = true) :
    (L.all fun e => memE e (s.appendSI vs ids).extra) = true := by
  rw [List.all_eq_true] at h ⊢
  exact fun e he => memE_extra_appendSI (h e he)

theorem gpExtra_appendSI (h : gpExtra s g = true) : gpExtra (s.appendSI vs ids) g = true := by
  unfold gpExtra at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨h1, h2⟩, fun x hx e he => memE_extra_appendSI (h3 x hx e he)⟩

theorem gpIn_appendSI (hB : SlotsBelow s g s.mats.length) (h : gpIn s g = true) :
    gpIn (s.appendSI vs ids) g = true := by
  unfold gpIn at h ⊢
  rw [envOK_appendSI hB]
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨h1, fun a ha => ?_⟩, ?_⟩
  · obtain ⟨⟨h4, h5⟩, h6⟩ := h2 a ha
    exact ⟨⟨h4, fun e he => memE_extra_appendSI (h5 e he)⟩, h6⟩
  · rcases h3 with h3 | ⟨h3, h4⟩
    · exact Or.inl h3
    · exact Or.inr ⟨h3, fun e he => memE_extra_appendSI (h4 e he)⟩

/-- **The test of a grading part passes after appending slots and identities** (Theorem 44.4, (VB2)). -/
theorem gpOK_appendSI (hB : SlotsBelow s g s.mats.length) (h : gpOK s g = true) :
    gpOK (s.appendSI vs ids) g = true := by
  unfold gpOK at h ⊢
  rw [combOK_appendSI hB]
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨⟨⟨⟨h1, all_memE_appendSI h2⟩, h3⟩, gpExtra_appendSI h4⟩, gpIn_appendSI hB h5⟩

theorem rcode_odec (t : Shape) (k : ℕ) :
    t.rcode (t.odec k) = if k = 0 then 0 else if k - 1 < t.nrem then t.nsym + (k - 1) + 1 else 0 := by
  unfold Shape.odec; split_ifs <;> rfl

theorem sharpItems_appendSI : (s.appendSI vs ids).sharpItems = s.sharpItems := by
  unfold Shape.sharpItems; simp only [rcode_odec]; rfl

/-- **The generators of the plain calculus stay listed after appending slots and identities** (Theorem 44.4). -/
theorem plainGensListed_appendSI (_hB : SlotsBelow s g s.mats.length) (h : s.plainGensListed = true) :
    (s.appendSI vs ids).plainGensListed = true := by
  unfold Shape.plainGensListed at h ⊢
  rw [sharpItems_appendSI]
  rw [List.all_eq_true] at h ⊢
  intro x hx
  have hx' := h x hx
  unfold Shape.covered at hx' ⊢
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hx' ⊢
  obtain ⟨e, he, h1, h2⟩ := hx'
  exact ⟨e, he, h1, h2.imp id memE_extra_appendSI⟩

theorem univQ_appendSI (u v : List ℕ) : (s.appendSI vs ids).univQ u v = s.univQ u v := by
  unfold Shape.univQ Shape.univN
  congr 1

/-- **Completing by the universal diagram lists commutes with appending slots and identities** (Theorem 44.4). -/
theorem fillUniv_appendSI : (s.appendSI vs ids).fillUniv = s.fillUniv.appendSI vs ids := by
  unfold Shape.fillUniv
  simp only [univQ_appendSI]
  rfl

/-- The header of a shape with further identities is read from the first of them, which appending keeps. -/
theorem header_appendSI_ofNe (hx : s.extra ≠ []) : (s.appendSI vs ids).header = s.header := by
  obtain ⟨e, l, he⟩ := List.exists_cons_of_ne_nil hx
  unfold Shape.header
  rw [Shape.extra_appendSI, he, List.cons_append]
  rcases e with ⟨_ | ⟨t, _⟩, _⟩ <;> rfl

/-- **The requests of a grading part are unchanged by appending slots and identities** (Theorem 44.4), for a shape
with further identities (its layout is numbered by the first of them). -/
theorem fillReq_appendSI (_hB : SlotsBelow s g s.mats.length) (hx : s.extra ≠ []) :
    fillReq (s.appendSI vs ids) g = fillReq s g := by
  have h1 : reqMems (s.appendSI vs ids) g = reqMems s g := rfl
  have h2 : ltabOf (s.appendSI vs ids) g = ltabOf s g := rfl
  have h3 : (s.appendSI vs ids).layout Cols.ColsLayout = s.layout Cols.ColsLayout := by
    unfold Shape.layout; rw [header_appendSI_ofNe hx]
  have h5 : gclO (s.appendSI vs ids) g = gclO s g := rfl
  have h4 : ∀ lay, ansTestsAll (s.appendSI vs ids) g lay = ansTestsAll s g lay := fun lay => by
    unfold ansTestsAll genForms; rw [h2, h5]
  unfold fillReq reqTable reqList
  rw [h1, h2, h3]
  simp only [h4]

end SymPlGH.Paper.PrintedRows

