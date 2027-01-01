module

public import SymPlGH.Paper.Section14PlusStringClasses

/-!
# The letters of a string along the program, and a recursion threaded through them (proof of Lemma 14.36, Lemma 14.37
for a string)

When a string wraps a disc, Rule 2 is applied once for each letter, from the outside in (Lemma 14.51): each letter,
standing at a station of the outer disc, gives the station of the disc inside it (the matching of its dual letter at
its number), and the value of the outer disc is read off the value of the inner one. A string of the program is too
long to be followed letter by letter; its letters are listed along the program (`stringStages`): a leaf is one letter
with its name, a concatenation lists its two parts (the first outermost), a dual lists the letters of its node in the
reverse order, each read as its dual. The names are moved by the bijections `b₁`, `b₂`, `b` of the slots (Lemma 14.47),
as in the rule for the class that a string reaches.

A recursion threaded through a list of letters (`threadRun`): a state passed from the outside in (`next`: the station
and the offset of the next letter) and a datum passed from the inside out (`step`: the direction of the value). It is
compositional (`threadRun_append`, `threadNext_append`), so along the program it is computed once for each node and
each value of the state and the datum, from those of the children (`stringRun_cat`, `stringRun_dual`): polynomially many
steps for a string of exponential length (the proof of Lemma 14.37, Rule 2).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations

/-! ## A recursion threaded through a list -/

section Thread

variable {α S Δ : Type*} (next : α → S → S) (step : α → S → Δ → Δ)

/-- **A recursion threaded through a list**: the state passed from the first member on (`next`), the datum from the
last member back (`step`, at the state of the member). -/
def threadRun : List α → S → Δ → Δ
  | [], _, d => d
  | x :: xs, s, d => step x s (threadRun xs (next x s) d)

/-- **The state after a list.** -/
def threadNext : List α → S → S
  | [], s => s
  | x :: xs, s => threadNext xs (next x s)

theorem threadNext_append : ∀ (l₁ l₂ : List α) (s : S),
    threadNext next (l₁ ++ l₂) s = threadNext next l₂ (threadNext next l₁ s)
  | [], _, _ => rfl
  | x :: xs, l₂, s => threadNext_append xs l₂ (next x s)

/-- **The recursion is compositional**: along `l₁ ++ l₂`, the run of `l₁` at the run of `l₂` from the state after
`l₁`. -/
theorem threadRun_append : ∀ (l₁ l₂ : List α) (s : S) (d : Δ),
    threadRun next step (l₁ ++ l₂) s d = threadRun next step l₁ s (threadRun next step l₂ (threadNext next l₁ s) d)
  | [], _, _, _ => rfl
  | x :: xs, l₂, s, d => by
      simp only [List.cons_append, threadRun, threadNext]
      rw [threadRun_append xs l₂ (next x s) d]

end Thread

/-! ## The letters of a string along the program -/

section Stages

variable (D : RibbonDiagram) {Z G Nm : Type*} [Group G] [SMul G Nm] (lv : Z → ℕ → G) (nu : ℕ → Z → Nm)

/-- **The letters of a node of the program** with the bijection `a` of the names, at the point `z`, the first
outermost, each as its leaf, its name and whether it is read as its dual (`b = true` for the node read as its dual): a
leaf is one letter named `a • ν_Y`; a concatenation `Y₁ Y₂` lists `Y₁` then `Y₂` (read as its dual: `Y₂` then `Y₁`), the
names moved by `b₁` and `b₂`; a dual of `Y₁` lists `Y₁` read the other way, the names moved by `b`; the empty node and
the nodes whose children are not earlier list nothing. -/
def stringStages (b : Bool) (Y : ℕ) (a : G) (z : Z) : List (ℕ × Nm × Bool) :=
  match D.progNode Y with
  | .empty => []
  | .leaf => [(Y, a • nu Y z, b)]
  | .cat Y₁ Y₂ =>
      if h : Y₁ < Y ∧ Y₂ < Y then
        if b then stringStages b Y₂ (a * D.bSlot (lv z) Y 1 Y₂) z ++ stringStages b Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z
        else stringStages b Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z ++ stringStages b Y₂ (a * D.bSlot (lv z) Y 1 Y₂) z
      else []
  | .dual Y₁ => if h : Y₁ < Y then stringStages (!b) Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z else []
termination_by Y
decreasing_by all_goals omega

variable {D lv nu}

theorem stringStages_leaf {Y : ℕ} (h : D.progNode Y = .leaf) (b : Bool) (a : G) (z : Z) :
    stringStages D lv nu b Y a z = [(Y, a • nu Y z, b)] := by
  rw [stringStages]; simp only [h]

theorem stringStages_empty {Y : ℕ} (h : D.progNode Y = .empty) (b : Bool) (a : G) (z : Z) :
    stringStages D lv nu b Y a z = [] := by
  rw [stringStages]; simp only [h]

theorem stringStages_cat {Y Y₁ Y₂ : ℕ} (h : D.progNode Y = .cat Y₁ Y₂) (h₁ : Y₁ < Y) (h₂ : Y₂ < Y) (b : Bool)
    (a : G) (z : Z) :
    stringStages D lv nu b Y a z =
      if b then stringStages D lv nu b Y₂ (a * D.bSlot (lv z) Y 1 Y₂) z ++
          stringStages D lv nu b Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z
      else stringStages D lv nu b Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z ++
          stringStages D lv nu b Y₂ (a * D.bSlot (lv z) Y 1 Y₂) z := by
  rw [stringStages]; simp only [h, h₁, h₂, and_self, ↓reduceDIte]

theorem stringStages_dual {Y Y₁ : ℕ} (h : D.progNode Y = .dual Y₁) (h₁ : Y₁ < Y) (b : Bool) (a : G) (z : Z) :
    stringStages D lv nu b Y a z = stringStages D lv nu (!b) Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z := by
  rw [stringStages]; simp only [h, h₁, ↓reduceDIte]

/-- The letter read the other way: its dual. -/
def flipStage (e : ℕ × Nm × Bool) : ℕ × Nm × Bool := (e.1, e.2.1, !e.2.2)

/-- **A node read as its dual lists the letters of the node in the reverse order, each as its dual.** -/
theorem stringStages_not (Y : ℕ) : ∀ (b : Bool) (a : G) (z : Z),
    stringStages D lv nu (!b) Y a z = (stringStages D lv nu b Y a z).reverse.map flipStage := by
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
  intro b a z
  cases hY : D.progNode Y with
  | empty => simp [stringStages_empty hY]
  | leaf => simp [stringStages_leaf hY, flipStage]
  | cat Y₁ Y₂ =>
      by_cases hc : Y₁ < Y ∧ Y₂ < Y
      · rw [stringStages_cat hY hc.1 hc.2, stringStages_cat hY hc.1 hc.2]
        have t₁ := fun a => ih Y₁ hc.1 false a z
        have t₂ := fun a => ih Y₂ hc.2 false a z
        have f₁ := fun a => ih Y₁ hc.1 true a z
        have f₂ := fun a => ih Y₂ hc.2 true a z
        simp only [Bool.not_false, Bool.not_true] at t₁ t₂ f₁ f₂
        cases b
        · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, t₁, t₂, List.reverse_append, List.map_append,
            List.map_reverse]
        · simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true, f₁, f₂, List.reverse_append, List.map_append,
            List.map_reverse]
      · rw [stringStages, stringStages]
        simp only [hY, hc, ↓reduceDIte, List.reverse_nil, List.map_nil]
  | dual Y₁ =>
      by_cases hc : Y₁ < Y
      · rw [stringStages_dual hY hc, stringStages_dual hY hc, ih Y₁ hc]
      · rw [stringStages, stringStages]
        simp only [hY, hc, ↓reduceDIte, List.reverse_nil, List.map_nil]

end Stages

/-! ## The recursion along the program -/

section Run

variable (D : RibbonDiagram) {Z G Nm S Δ : Type*} [Group G] [SMul G Nm] (lv : Z → ℕ → G) (nu : ℕ → Z → Nm)
  (next : ℕ × Nm × Bool → S → S) (step : ℕ × Nm × Bool → S → Δ → Δ)

/-- **The recursion threaded through the letters of a node**: the datum at the outside from the datum `d` at the inside,
the state `s` at the outside. -/
def stringRun (b : Bool) (Y : ℕ) (a : G) (z : Z) (s : S) (d : Δ) : Δ :=
  threadRun next step (stringStages D lv nu b Y a z) s d

/-- **The state at the inside of a node**, from the state `s` at the outside. -/
def stringNext (b : Bool) (Y : ℕ) (a : G) (z : Z) (s : S) : S :=
  threadNext next (stringStages D lv nu b Y a z) s

variable {D lv nu next step}

/-- **The rule for a letter.** -/
theorem stringRun_leaf {Y : ℕ} (h : D.progNode Y = .leaf) (b : Bool) (a : G) (z : Z) (s : S) (d : Δ) :
    stringRun D lv nu next step b Y a z s d = step (Y, a • nu Y z, b) s d := by
  simp only [stringRun, stringStages_leaf h, threadRun]

theorem stringNext_leaf {Y : ℕ} (h : D.progNode Y = .leaf) (b : Bool) (a : G) (z : Z) (s : S) :
    stringNext D lv nu next b Y a z s = next (Y, a • nu Y z, b) s := by
  simp only [stringNext, stringStages_leaf h, threadNext]

/-- **The rule for a concatenation** `Y = Y₁ Y₂`, read directly: `Y₁` outside, at the run of `Y₂` from the state at the
inside of `Y₁`, the names moved by `b₁` and `b₂`. -/
theorem stringRun_cat {Y Y₁ Y₂ : ℕ} (h : D.progNode Y = .cat Y₁ Y₂) (h₁ : Y₁ < Y) (h₂ : Y₂ < Y) (a : G) (z : Z)
    (s : S) (d : Δ) :
    stringRun D lv nu next step false Y a z s d =
      stringRun D lv nu next step false Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z s
        (stringRun D lv nu next step false Y₂ (a * D.bSlot (lv z) Y 1 Y₂) z
          (stringNext D lv nu next false Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z s) d) := by
  simp only [stringRun, stringNext, stringStages_cat h h₁ h₂, Bool.false_eq_true, ↓reduceIte, threadRun_append]

theorem stringNext_cat {Y Y₁ Y₂ : ℕ} (h : D.progNode Y = .cat Y₁ Y₂) (h₁ : Y₁ < Y) (h₂ : Y₂ < Y) (a : G) (z : Z)
    (s : S) :
    stringNext D lv nu next false Y a z s =
      stringNext D lv nu next false Y₂ (a * D.bSlot (lv z) Y 1 Y₂) z
        (stringNext D lv nu next false Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z s) := by
  simp only [stringNext, stringStages_cat h h₁ h₂, Bool.false_eq_true, ↓reduceIte, threadNext_append]

/-- **The rule for a concatenation read as its dual**: `Y₂` read as its dual outside, at the run of `Y₁` read as its dual
from the state at the inside of `Y₂`. -/
theorem stringRun_cat_dual {Y Y₁ Y₂ : ℕ} (h : D.progNode Y = .cat Y₁ Y₂) (h₁ : Y₁ < Y) (h₂ : Y₂ < Y) (a : G) (z : Z)
    (s : S) (d : Δ) :
    stringRun D lv nu next step true Y a z s d =
      stringRun D lv nu next step true Y₂ (a * D.bSlot (lv z) Y 1 Y₂) z s
        (stringRun D lv nu next step true Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z
          (stringNext D lv nu next true Y₂ (a * D.bSlot (lv z) Y 1 Y₂) z s) d) := by
  simp only [stringRun, stringNext, stringStages_cat h h₁ h₂, ↓reduceIte, threadRun_append]

theorem stringNext_cat_dual {Y Y₁ Y₂ : ℕ} (h : D.progNode Y = .cat Y₁ Y₂) (h₁ : Y₁ < Y) (h₂ : Y₂ < Y) (a : G)
    (z : Z) (s : S) :
    stringNext D lv nu next true Y a z s =
      stringNext D lv nu next true Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z
        (stringNext D lv nu next true Y₂ (a * D.bSlot (lv z) Y 1 Y₂) z s) := by
  simp only [stringNext, stringStages_cat h h₁ h₂, ↓reduceIte, threadNext_append]

/-- **The rule for a dual** of `Y₁`: `Y₁` read the other way, the names moved by `b`. -/
theorem stringRun_dual {Y Y₁ : ℕ} (h : D.progNode Y = .dual Y₁) (h₁ : Y₁ < Y) (b : Bool) (a : G) (z : Z) (s : S)
    (d : Δ) :
    stringRun D lv nu next step b Y a z s d =
      stringRun D lv nu next step (!b) Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z s d := by
  simp only [stringRun, stringStages_dual h h₁]

theorem stringNext_dual {Y Y₁ : ℕ} (h : D.progNode Y = .dual Y₁) (h₁ : Y₁ < Y) (b : Bool) (a : G) (z : Z) (s : S) :
    stringNext D lv nu next b Y a z s = stringNext D lv nu next (!b) Y₁ (a * D.bSlot (lv z) Y 0 Y₁) z s := by
  simp only [stringNext, stringStages_dual h h₁]

/-- The empty node changes nothing. -/
theorem stringRun_empty {Y : ℕ} (h : D.progNode Y = .empty) (b : Bool) (a : G) (z : Z) (s : S) (d : Δ) :
    stringRun D lv nu next step b Y a z s d = d := by
  simp only [stringRun, stringStages_empty h, threadRun]

theorem stringNext_empty {Y : ℕ} (h : D.progNode Y = .empty) (b : Bool) (a : G) (z : Z) (s : S) :
    stringNext D lv nu next b Y a z s = s := by
  simp only [stringNext, stringStages_empty h, threadNext]

end Run

end SymPlGH.Paper.Section14Record
