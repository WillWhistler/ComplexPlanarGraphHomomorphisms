module

public import SymPlGH.Paper.Section14PlusStringVisible
public import SymPlGH.Evaluation.Odd.Record.ReadCupRows

/-!
# The selected word of a node of the program, and its matching (proof of Lemma 14.36)

At a node `Y` of the program standing with its right end at the lift `l`, with the names `a ∘ ν_Y`, the selected
typed word of the node (`stringSelOf`) is read along the program: a leaf is its letter at the left lift `σ_a⁻¹ l` at the
slot of its name, a concatenation `Y₁ Y₂` the selected word of `Y₁` at the left lift of `Y₂` followed by that of `Y₂`,
the names moved by `b₁`, `b₂`, a dual of `Y₁` the reversed word of the duals of the letters of `Y₁` standing at the
lift at which `Y₁` ends at `l`, each at the slot of its letter (`dualSel`), the names moved by `b`.

* `matchOf_fst`: the matching of a node moves the lift of every pair by the inverse permutation of the node;
* `leftOf_dualSel`: at Morita lines with the transposed lines of the duals, the reversed word of the duals returns the
  blocks of a word of line letters;
* `leftOf_selOf`: **the composite partial bijection of the selected word of a node is its matching**, computed along
  the program (Lemma 14.48(b),(c)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H] [Finite H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {act : H → R.Perms → R.Perms}
  (M : MoritaLines R laws) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {dual : Fin n → Fin n}
  (hL : T.TotalLines M dual) (D : RibbonDiagram) {Z G Nm : Type*} [Group G] [SMul G Nm]
  (c₀ : Fin M.blocks) (lv : Z → ℕ → G) (nu : ℕ → Z → Nm) (letterOf : ℕ → Fin n)
  (hx : ∀ Y l, M.isLine (T.lo l (letterOf Y))) (slotOf : ∀ Y, Nm → ∀ l, Fin (R.readerCount (T.lo l (letterOf Y))))
  (hrc : ∀ x, R.readerCount (R.dual x) = R.readerCount x)

/-- **The dual of a selected letter**: the dual letter at the slot of the same number. -/
def dualLetterSel (s : Σ x : Fin R.letters, Fin (R.readerCount x)) : Σ x : Fin R.letters, Fin (R.readerCount x) :=
  ⟨R.dual s.1, Fin.cast (hrc s.1).symm s.2⟩

/-- **The reversed word of the duals of a selected word.** -/
def dualSel (sw : SelWord R) : SelWord R := sw.reverse.map (dualLetterSel hrc)

/-- **The selected word of a node of the program** standing with its right end at the lift `l`, with the names
`a ∘ ν_Y`. -/
def stringSelOf (Y : ℕ) (a : G) (z : Z) (l : H) : SelWord R :=
  match D.progNode Y with
  | .leaf => [⟨T.lo ((T.σ (letterOf Y))⁻¹ * l) (letterOf Y), slotOf Y (a • nu Y z) ((T.σ (letterOf Y))⁻¹ * l)⟩]
  | .cat Y₁ Y₂ =>
      if h : Y₁ < Y ∧ Y₂ < Y then
        stringSelOf Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z ((nodePerm (T := T) D letterOf Y₂)⁻¹ * l) ++
          stringSelOf Y₂ (a * D.bSlot (lv z) Y 1 Y₂) z l
      else if _h' : Y₁ < Y ∧ Y₂ = Y then stringSelOf Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z l
      else []
  | .dual Y₁ =>
      if h : Y₁ < Y then dualSel hrc (stringSelOf Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z (nodePerm (T := T) D letterOf Y₁ * l))
      else []
  | .empty => []
termination_by Y
decreasing_by all_goals omega

theorem selOf_eq (Y : ℕ) (a : G) (z : Z) (l : H) : stringSelOf D lv nu letterOf slotOf hrc Y a z l =
    match D.progNode Y with
    | .leaf => [⟨T.lo ((T.σ (letterOf Y))⁻¹ * l) (letterOf Y), slotOf Y (a • nu Y z) ((T.σ (letterOf Y))⁻¹ * l)⟩]
    | .cat Y₁ Y₂ =>
        if h : Y₁ < Y ∧ Y₂ < Y then
          stringSelOf D lv nu letterOf slotOf hrc Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z
            ((nodePerm (T := T) D letterOf Y₂)⁻¹ * l) ++
            stringSelOf D lv nu letterOf slotOf hrc Y₂ (a * D.bSlot (lv z) Y 1 Y₂) z l
        else if _h' : Y₁ < Y ∧ Y₂ = Y then stringSelOf D lv nu letterOf slotOf hrc Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z l
        else []
    | .dual Y₁ =>
        if h : Y₁ < Y then dualSel hrc (stringSelOf D lv nu letterOf slotOf hrc Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z
          (nodePerm (T := T) D letterOf Y₁ * l))
        else []
    | .empty => [] := by
  rw [stringSelOf]

/-- **The reversed word of the duals returns the blocks of a word of line letters**, at Morita lines with the
transposed lines of the duals. -/
theorem leftOf_dualSel (hDL : M.DualLines) (hld : ∀ x, M.isLine x → M.isLine (R.dual x)) :
    ∀ sw : SelWord R, (∀ s ∈ sw, M.isLine s.1) → ∀ c c', M.leftOf sw c' = some c →
      M.leftOf (dualSel hrc sw) c = some c'
  | [], _, c, c', h => by
      simp only [MoritaLines.leftOf, Option.some.injEq] at h
      subst h; rfl
  | ⟨x, i⟩ :: rest, hl, c, c', h => by
      have hrest : ∀ s ∈ rest, M.isLine s.1 := fun s hs => hl s (List.mem_cons_of_mem _ hs)
      have hx : M.isLine x := hl ⟨x, i⟩ List.mem_cons_self
      rw [show (⟨x, i⟩ :: rest : SelWord R) = [⟨x, i⟩] ++ rest from rfl, MoritaLines.leftOf_append] at h
      obtain ⟨c₁, hc₁, h₁⟩ := Option.bind_eq_some_iff.mp h
      have hd : M.leftOf [dualLetterSel hrc ⟨x, i⟩] c = some c₁ := by
        apply M.leftOf_single (hld x hx)
        exact (hDL x i (Fin.cast (hrc x).symm i) rfl hx (hld x hx) c c₁).mpr (M.mult_of_leftOf_single h₁)
      unfold dualSel
      rw [List.reverse_cons, List.map_append, MoritaLines.leftOf_append]
      simp only [List.map_cons, List.map_nil]
      rw [hd, Option.bind_some]
      exact leftOf_dualSel hDL hld rest hrest c₁ c' hc₁

variable {hL}

/-- **The matching of a node moves the lift of every pair by the inverse permutation of the node.** -/
theorem matchOf_fst : ∀ (Y : ℕ) (a : G) (z : Z) (ς : H) (p : H × Fin M.blocks),
    (matchOf (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf)
      (fun Y x _ => letterPerm M hL (letterOf Y) (hx Y) (slotOf Y x)) Y a z ς p).1 =
      (nodePerm (T := T) D letterOf Y)⁻¹ * p.1 := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
  intro a z ς p
  rw [matchOf_eq, nodePerm_eq D letterOf Y]
  cases hY : D.progNode Y with
  | leaf => rfl
  | empty => simp
  | cat Y₁ Y₂ =>
      by_cases hl : Y₁ < Y ∧ Y₂ < Y
      · simp only [hl, and_self, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply, mul_inv_rev]
        rw [ih Y₁ hl.1, ih Y₂ hl.2, mul_assoc]
      · by_cases hd : Y₁ < Y ∧ Y₂ = Y
        · obtain ⟨hd1, hd2⟩ := hd; subst Y₂
          simp only [hl, hd1, lt_irrefl, and_false, and_self, ↓reduceDIte]
          exact ih Y₁ hd1 _ z ς p
        · simp [hl, hd]
  | dual Y₁ =>
      by_cases hl : Y₁ < Y
      · simp only [hl, ↓reduceDIte, inv_inv]
        set m := matchOf (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf)
          (fun Y x _ => letterPerm M hL (letterOf Y) (hx Y) (slotOf Y x)) Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z
          ((visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).offD Y₁ ς)
        have e := ih Y₁ hl (a * D.bSlot (lv z) Y 0 Y₁) z
          ((visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).offD Y₁ ς) (m⁻¹ p)
        rw [show m (m⁻¹ p) = p from by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]] at e
        rw [e, mul_inv_cancel_left]
        rfl
      · simp [hl]

/-- **The composite partial bijection of the selected word of a node is its matching** (Lemma 14.48(b),(c)): at the
pair `(l, c)`, the selected word of the node standing at `l` carries `c` to the block of the image of the pair. -/
theorem leftOf_selOf (hDL : M.DualLines) (hld : ∀ x, M.isLine x → M.isLine (R.dual x)) :
    ∀ (Y : ℕ) (a : G) (z : Z) (ς l : H) (c : Fin M.blocks),
      (∀ s ∈ stringSelOf D lv nu letterOf slotOf hrc Y a z l, M.isLine s.1) ∧
      M.leftOf (stringSelOf D lv nu letterOf slotOf hrc Y a z l) c =
        some (matchOf (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf)
          (fun Y x _ => letterPerm M hL (letterOf Y) (hx Y) (slotOf Y x)) Y a z ς (l, c)).2 := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
  intro a z ς l c
  rw [selOf_eq, matchOf_eq]
  cases hY : D.progNode Y with
  | leaf =>
      refine ⟨fun s hs => ?_, ?_⟩
      · simp only [List.mem_singleton] at hs
        subst hs
        exact hx Y _
      · exact letterEquiv_spec M hL (letterOf Y) _ (hx Y _) (slotOf Y (a • nu Y z) _) c
  | empty => exact ⟨fun s hs => by simp at hs, rfl⟩
  | cat Y₁ Y₂ =>
      by_cases hl : Y₁ < Y ∧ Y₂ < Y
      · simp only [hl, and_self, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply]
        obtain ⟨hl₂, h₂⟩ := ih Y₂ hl.2 (a * D.bSlot (lv z) Y 1 Y₂) z ς l c
        set p₂ := matchOf (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf)
          (fun Y x _ => letterPerm M hL (letterOf Y) (hx Y) (slotOf Y x)) Y₂ (a * D.bSlot (lv z) Y 1 Y₂) z ς (l, c)
        have hf : p₂.1 = (nodePerm (T := T) D letterOf Y₂)⁻¹ * l :=
          matchOf_fst K readers hreaders M hA hT D c₀ lv nu letterOf hx slotOf Y₂ _ z ς (l, c)
        have hp : p₂ = ((nodePerm (T := T) D letterOf Y₂)⁻¹ * l, p₂.2) := Prod.ext hf rfl
        obtain ⟨hl₁, h₁⟩ := ih Y₁ hl.1 (a * D.bSlot (lv z) Y 0 Y₁) z
          ((visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).offR Y₂ ς)
          ((nodePerm (T := T) D letterOf Y₂)⁻¹ * l) p₂.2
        refine ⟨fun s hs => ?_, ?_⟩
        · rcases List.mem_append.mp hs with hs | hs
          · exact hl₁ s hs
          · exact hl₂ s hs
        · rw [MoritaLines.leftOf_append, h₂, Option.bind_some, h₁]
          congr 3
          exact hp.symm
      · by_cases hd : Y₁ < Y ∧ Y₂ = Y
        · obtain ⟨hd1, hd2⟩ := hd; subst Y₂
          simp only [hl, hd1, lt_irrefl, and_false, and_self, ↓reduceDIte]
          exact ih Y₁ hd1 _ z ς l c
        · simp only [hl, hd, ↓reduceDIte]
          exact ⟨fun s hs => by simp at hs, rfl⟩
  | dual Y₁ =>
      by_cases hl : Y₁ < Y
      · simp only [hl, ↓reduceDIte]
        set m := matchOf (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf)
          (fun Y x _ => letterPerm M hL (letterOf Y) (hx Y) (slotOf Y x)) Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z
          ((visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).offD Y₁ ς)
        have hmq : m (m⁻¹ (l, c)) = (l, c) := by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        set q := m⁻¹ (l, c)
        have hq1 : q.1 = nodePerm (T := T) D letterOf Y₁ * l := by
          have e := matchOf_fst K readers hreaders M hA hT (hL := hL) D c₀ lv nu letterOf hx slotOf Y₁
            (a * D.bSlot (lv z) Y 0 Y₁) z ((visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).offD
              Y₁ ς) q
          rw [hmq] at e
          simp only at e
          rw [e, mul_inv_cancel_left]
        obtain ⟨hl₁, h₁⟩ := ih Y₁ hl (a * D.bSlot (lv z) Y 0 Y₁) z
          ((visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).offD Y₁ ς)
          (nodePerm (T := T) D letterOf Y₁ * l) q.2
        have hq : (nodePerm (T := T) D letterOf Y₁ * l, q.2) = q := Prod.ext hq1.symm rfl
        rw [hq, hmq] at h₁
        refine ⟨fun s hs => ?_, ?_⟩
        · unfold dualSel at hs
          obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
          exact hld _ (hl₁ s' (List.mem_reverse.mp hs'))
        · exact leftOf_dualSel M hrc hDL hld _ hl₁ c q.2 h₁
      · simp only [hl, ↓reduceDIte]
        exact ⟨fun s hs => by simp at hs, rfl⟩

end SymPlGH.Paper.Section14Record
