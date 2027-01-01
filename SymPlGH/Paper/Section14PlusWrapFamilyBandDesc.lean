module

public import SymPlGH.Paper.Section14PlusStringSel
public import SymPlGH.Paper.Section14DecorationsNames

/-!
# Lemma 14.36: the entries of the selected word of a node at an occurrence

The entry at the position `j` of the selected word of a node `Y` (`stringSelOf`) is the letter of a leaf reached from
`Y` along the child slots (`selDesc`: a concatenation to its first or second part by the position, a dual to its node
at the reversed position), at the slot of its name. When the names of `Y` are the bijection `aOcc x` of an occurrence
`x` on its path, the name of that leaf is the bijection of the occurrence reached, which is on the path of the leaf
(`selOf_get_desc`, Lemma 14.47: the names of a node at a slot are those of its child moved by `bSlot`).

* `selDesc`: the leaf of the position `j` of a node and the slots prepended to the occurrence on the way;
* `aOcc_mul_bSlot`: the bijection of an occurrence of a parent moved by the bijection of a slot is the bijection of the
  part of the occurrence at that slot;
* `length_selOf_len`: the selected word of a node has the number of letters of the node;
* `selOf_get_desc`: **the entry at the position `j` is read at the leaf of `selDesc`, at the bijection of the
  occurrence reached**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations.RibbonDiagram

variable (D : RibbonDiagram)

/-- **The leaf of the position `j` of a node** and the slots prepended to an occurrence on the way there: a
concatenation passes to its first part when the position is inside it and to its second part otherwise, a
concatenation whose second part is the node itself to its first part, a dual to its node at the reversed position. -/
def selDesc : ℕ → ℕ → List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | Y, j, s => match D.progNode Y with
    | .leaf => (Y, s)
    | .cat Y₁ Y₂ =>
        if h : Y₁ < Y ∧ Y₂ < Y then
          if j < D.len Y₁ then selDesc Y₁ j ((Y, 0) :: s) else selDesc Y₂ (j - D.len Y₁) ((Y, 1) :: s)
        else if _h' : Y₁ < Y ∧ Y₂ = Y then selDesc Y₁ j ((Y, 0) :: s) else (Y, s)
    | .dual Y₁ => if h : Y₁ < Y then selDesc Y₁ (D.len Y₁ - 1 - j) ((Y, 0) :: s) else (Y, s)
    | .empty => (Y, s)
termination_by Y => Y
decreasing_by all_goals omega

theorem selDesc_eq (Y j : ℕ) (s : List (ℕ × ℕ)) : D.selDesc Y j s = match D.progNode Y with
    | .leaf => (Y, s)
    | .cat Y₁ Y₂ =>
        if h : Y₁ < Y ∧ Y₂ < Y then
          if j < D.len Y₁ then D.selDesc Y₁ j ((Y, 0) :: s) else D.selDesc Y₂ (j - D.len Y₁) ((Y, 1) :: s)
        else if _h' : Y₁ < Y ∧ Y₂ = Y then D.selDesc Y₁ j ((Y, 0) :: s) else (Y, s)
    | .dual Y₁ => if h : Y₁ < Y then D.selDesc Y₁ (D.len Y₁ - 1 - j) ((Y, 0) :: s) else (Y, s)
    | .empty => (Y, s) := by
  rw [selDesc]

theorem len_eq (Y : ℕ) : D.len Y = match D.progNode Y with
    | .empty => 0
    | .leaf => 1
    | .cat a b => (if _h : a < Y then D.len a else 0) + (if _h : b < Y then D.len b else 0)
    | .dual a => if _h : a < Y then D.len a else 0 := by
  rw [len]
  rfl

variable {D}

/-- **The bijection of an occurrence of a parent moved by the bijection of a slot is the bijection of the part of the
occurrence at that slot** (the slot of a child with letters, on the path of the parent). -/
theorem aOcc_mul_bSlot {M : Type*} [Group M] (lv : ℕ → M) (hD : D.PathsWF) {P c ch : ℕ} (hP : P < D.nNodes)
    (h : D.slotChild P c = some ch) (hl : 0 < D.len ch) {x : Occ} (hx : x ∈ D.path P) :
    D.aOcc lv P x.1 x.2 * D.bSlot lv P c ch = D.aOcc lv ch (partOcc P c x).1 (partOcc P c x).2 := by
  have hd := descOf_ne_nil_of_mem hx
  obtain ⟨rv, hrv⟩ := hD.cover P c ch hP hd h hl
  have hidx : D.segIdx ch (.inr (P, c)) < (D.descOf ch).length := by
    unfold segIdx
    have := List.idxOf_lt_length_of_mem (List.mem_map_of_mem (f := key) hrv)
    simpa [key] using this
  unfold bSlot
  simp only [hd, hidx, ↓reduceDIte]
  rfl

end SymPlGH.Paper.Decorations.RibbonDiagram

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Finite H]
  {T : LiftedLetters R n H} {D : RibbonDiagram} {letterOf : ℕ → Fin n}
  {Z G Nm : Type*} [Group G] [SMul G Nm] (lv : Z → ℕ → G) (nu : ℕ → Z → Nm)
  (slotOf : ∀ Y, Nm → ∀ l, Fin (R.readerCount (T.lo l (letterOf Y))))
  (hrc : ∀ x, R.readerCount (R.dual x) = R.readerCount x)
  (hcat : ∀ Y a b, D.progNode Y = .cat a b → a < Y ∧ b ≤ Y)

include hcat in
/-- **The selected word of a node has the number of letters of the node**, at a program whose concatenations refer
to earlier nodes or, in the second part, to the node itself. -/
theorem length_selOf_len : ∀ (Y : ℕ) (a : G) (z : Z) (l : H),
    (stringSelOf D lv nu letterOf slotOf hrc Y a z l).length = D.len Y := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
  intro a z l
  rw [selOf_eq, D.len_eq]
  cases hY : D.progNode Y with
  | leaf => rfl
  | empty => rfl
  | cat Y₁ Y₂ =>
      obtain ⟨h1, h2⟩ := hcat Y Y₁ Y₂ hY
      rcases Nat.lt_or_eq_of_le h2 with h2 | h2
      · simp only [h1, h2, and_self, ↓reduceDIte, ↓reduceDIte, List.length_append, ih Y₁ h1, ih Y₂ h2]
      · subst h2
        simp only [h1, lt_irrefl, and_false, and_self, ↓reduceDIte, ↓reduceDIte, Nat.add_zero, ih Y₁ h1]
  | dual Y₁ =>
      by_cases h : Y₁ < Y
      · simp only [h, ↓reduceDIte, ↓reduceDIte, dualSel, List.length_map, List.length_reverse, ih Y₁ h]
      · simp [h]

include hcat in
/-- **The entry at the position `j` of the selected word of a node at the bijection of an occurrence is read at the
leaf of `selDesc`, at the bijection of the occurrence reached** (Lemma 14.47): for a node `Y` of the diagram and an
occurrence `x` on its path, the leaf `selDesc Y j x.1` is a leaf of the program, the occurrence reached is on its path,
and the number of the entry at `j` is the value `F` of the letter of the entry at the name of the leaf moved by the
bijection of that occurrence, for every valuation `F` of the slots kept by the duals. -/
theorem selOf_get_desc (hD : D.PathsWF) (F : Fin R.letters → Nm → ℕ)
    (hF : ∀ Y x l, ((slotOf Y x l : Fin _) : ℕ) = F (T.lo l (letterOf Y)) x)
    (hFd : ∀ e x, F (R.dual e) x = F e x) :
    ∀ (Y : ℕ) (x : Occ), Y < D.nNodes → x ∈ D.path Y → ∀ j < D.len Y,
      D.progNode (D.selDesc Y j x.1).1 = .leaf ∧ ((D.selDesc Y j x.1).2, x.2) ∈ D.path (D.selDesc Y j x.1).1 ∧
      ∀ (z : Z) (l : H), ∃ e, (stringSelOf D lv nu letterOf slotOf hrc Y (D.aOcc (lv z) Y x.1 x.2) z l)[j]? = some e ∧
        (e.2 : ℕ) = F e.1 (D.aOcc (lv z) (D.selDesc Y j x.1).1 (D.selDesc Y j x.1).2 x.2 •
          nu (D.selDesc Y j x.1).1 z) := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
  intro x hYn hx j hj
  have hlen := length_selOf_len lv nu slotOf hrc hcat
  rw [D.len_eq] at hj
  rw [D.selDesc_eq]
  cases hY : D.progNode Y with
  | empty => simp [hY] at hj
  | leaf =>
      simp only [hY] at hj
      obtain rfl : j = 0 := by omega
      refine ⟨hY, hx, fun z l => ?_⟩
      rw [selOf_eq]
      simp only [hY, List.getElem?_cons_zero, Option.some.injEq, exists_eq_left']
      exact hF _ _ _
  | cat Y₁ Y₂ =>
      simp only [hY] at hj
      obtain ⟨h1, h2⟩ := hcat Y Y₁ Y₂ hY
      have hs0 : D.slotChild Y 0 = some Y₁ := by simp [RibbonDiagram.slotChild, hY, h1]
      rcases Nat.lt_or_eq_of_le h2 with h2 | h2
      · simp only [h1, h2, ↓reduceDIte] at hj
        have hj' : j < D.len Y₁ + D.len Y₂ := hj
        have hs1 : D.slotChild Y 1 = some Y₂ := by simp [RibbonDiagram.slotChild, hY, h2]
        simp only [h1, h2, and_self, ↓reduceDIte]
        by_cases hj1 : j < D.len Y₁
        · simp only [hj1, ↓reduceDIte]
          have hl : 0 < D.len Y₁ := by omega
          have hx1 := RibbonDiagram.mem_path_part hD hYn hs0 hl hx
          obtain ⟨a1, a2, a3⟩ := ih Y₁ h1 (partOcc Y 0 x) (h1.trans hYn) hx1 j hj1
          refine ⟨a1, a2, fun z l => ?_⟩
          obtain ⟨e, he, hev⟩ := a3 z ((nodePerm (T := T) D letterOf Y₂)⁻¹ * l)
          refine ⟨e, ?_, hev⟩
          rw [selOf_eq]
          simp only [hY, h1, h2, and_self, ↓reduceDIte]
          rw [List.getElem?_append_left (by rw [hlen]; exact hj1), RibbonDiagram.aOcc_mul_bSlot (lv z) hD hYn hs0 hl hx]
          exact he
        · simp only [hj1, ↓reduceDIte]
          have hl : 0 < D.len Y₂ := by
            rcases Nat.eq_zero_or_pos (D.len Y₂) with h0 | h0
            · rw [h0, Nat.add_zero] at hj'; exact absurd hj' hj1
            · exact h0
          have hx2 := RibbonDiagram.mem_path_part hD hYn hs1 hl hx
          obtain ⟨a1, a2, a3⟩ := ih Y₂ h2 (partOcc Y 1 x) (h2.trans hYn) hx2 (j - D.len Y₁) (by omega)
          refine ⟨a1, a2, fun z l => ?_⟩
          obtain ⟨e, he, hev⟩ := a3 z l
          refine ⟨e, ?_, hev⟩
          rw [selOf_eq]
          simp only [hY, h1, h2, and_self, ↓reduceDIte]
          rw [List.getElem?_append_right (by rw [hlen]; omega), hlen,
            RibbonDiagram.aOcc_mul_bSlot (lv z) hD hYn hs1 hl hx]
          exact he
      · have h2' : ¬ Y₂ < Y := by omega
        simp only [h1, h2', ↓reduceDIte, Nat.add_zero] at hj
        simp only [h2, h1, lt_irrefl, and_false, true_and, ↓reduceDIte]
        have hl : 0 < D.len Y₁ := by omega
        have hx1 := RibbonDiagram.mem_path_part hD hYn hs0 hl hx
        obtain ⟨a1, a2, a3⟩ := ih Y₁ h1 (partOcc Y 0 x) (h1.trans hYn) hx1 j hj
        refine ⟨a1, a2, fun z l => ?_⟩
        obtain ⟨e, he, hev⟩ := a3 z l
        refine ⟨e, ?_, hev⟩
        rw [selOf_eq]
        simp only [hY, h2, h1, lt_irrefl, and_false, true_and, ↓reduceDIte]
        rw [RibbonDiagram.aOcc_mul_bSlot (lv z) hD hYn hs0 hl hx]
        exact he
  | dual Y₁ =>
      simp only [hY] at hj
      by_cases h1 : Y₁ < Y
      · simp only [h1, ↓reduceDIte] at hj
        simp only [h1, ↓reduceDIte]
        have hs0 : D.slotChild Y 0 = some Y₁ := by simp [RibbonDiagram.slotChild, hY, h1]
        have hl : 0 < D.len Y₁ := by omega
        have hx1 := RibbonDiagram.mem_path_part hD hYn hs0 hl hx
        obtain ⟨a1, a2, a3⟩ := ih Y₁ h1 (partOcc Y 0 x) (h1.trans hYn) hx1 (D.len Y₁ - 1 - j) (by omega)
        refine ⟨a1, a2, fun z l => ?_⟩
        obtain ⟨e, he, hev⟩ := a3 z (nodePerm (T := T) D letterOf Y₁ * l)
        refine ⟨dualLetterSel hrc e, ?_, ?_⟩
        · rw [selOf_eq]
          simp only [hY, h1, ↓reduceDIte, dualSel]
          rw [List.getElem?_map, List.getElem?_reverse (by rw [hlen]; omega), hlen,
            RibbonDiagram.aOcc_mul_bSlot (lv z) hD hYn hs0 hl hx, he]
          rfl
        · simp only [dualLetterSel, Fin.val_cast, hFd]
          exact hev
      · simp [h1] at hj

end SymPlGH.Paper.Section14Record
