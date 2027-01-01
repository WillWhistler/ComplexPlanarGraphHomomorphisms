module

public import SymPlGH.Paper.Section14DecorationsWords

@[expose] public section

noncomputable section

/-!
# The products as a straight-line program (Section 14.10, Lemma 14.47, "The computation" and "The count")

The products of Lemma 14.47 may have exponentially many factors; they are obtained by polynomially many
multiplications of two bijections, each a list of a leaf, an inverse, or a product obtained before. Here such a
sequence of multiplications is a list of instructions (`Instr`): each writes into a register the product of the values
of two registers, each inverted or not. The registers of the leaves hold the lists of the leaves at the start, and every
other register holds `1` (`RibbonDiagram.env0`).

`RibbonDiagram.slp` is the sequence of Lemma 14.47, read off the diagram alone: the lists of the discs ((NR3), from the
innermost discs outwards), the transitions, then the nodes from the last written to the first, each by one pass along
its path, and the bijections of the slots and of the leaves of the program. After it the registers hold the products
of Lemma 14.47 (`RibbonDiagram.slp_AV`, `RibbonDiagram.slp_CV`, `RibbonDiagram.slp_r`, `RibbonDiagram.slp_bSlot`, `RibbonDiagram.slp_wLeaf`);
the bijection of any occurrence is obtained from them by at most one further multiplication for each slot of the
occurrence (`RibbonDiagram.occCode`, `RibbonDiagram.slp_occ`). The number of multiplications is at most six times the size of the
diagram (`RibbonDiagram.length_slp`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Decorations

/-- A register. -/
abbrev Reg := ℕ × ℕ × ℕ × ℕ

/-- **An instruction**: write into `dst` the product of the values of `a` and `b`, inverted when `ia`, `ib`. -/
structure Instr where
  dst : Reg
  a : Reg
  ia : Bool
  b : Reg
  ib : Bool

section Run

variable {M : Type*} [Group M]

/-- A value, inverted when the flag is set. -/
def invIf (x : M) (i : Bool) : M := if i then x⁻¹ else x

/-- The value that an instruction writes. -/
def Instr.val (e : Reg → M) (i : Instr) : M := invIf (e i.a) i.ia * invIf (e i.b) i.ib

/-- One instruction. -/
def stepInstr (e : Reg → M) (i : Instr) : Reg → M := Function.update e i.dst (i.val e)

/-- **A run of a list of instructions.** -/
def runInstrs (L : List Instr) (e : Reg → M) : Reg → M := L.foldl stepInstr e

/-- The registers written by a list of instructions. -/
def dsts (L : List Instr) : Set Reg := {x | ∃ i ∈ L, i.dst = x}

/-- **Every instruction reads registers that hold a value**: given at the start (`S`) or written before. -/
def OK : Set Reg → List Instr → Prop
  | _, [] => True
  | S, i :: L => i.a ∈ S ∧ i.b ∈ S ∧ OK (insert i.dst S) L

theorem run_append (L₁ L₂ : List Instr) (e : Reg → M) : runInstrs (L₁ ++ L₂) e = runInstrs L₂ (runInstrs L₁ e) := by
  simp [runInstrs, List.foldl_append]

theorem run_frame : ∀ (L : List Instr) (e : Reg → M) (x : Reg), (∀ i ∈ L, i.dst ≠ x) → runInstrs L e x = e x
  | [], e, x, _ => rfl
  | i :: L, e, x, h => by
    simp only [runInstrs, List.foldl_cons]
    rw [show List.foldl stepInstr (stepInstr e i) L = runInstrs L (stepInstr e i) from rfl,
      run_frame L _ x (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    simp [stepInstr, Function.update_of_ne (h i (List.mem_cons_self ..)).symm]

/-- **A run computes the intended values**: if every instruction writes the product that `regVal` asks for, of registers
that hold their values, every register given at the start or written holds its value of `regVal` after the run. -/
theorem run_agree (regVal : Reg → M) : ∀ (L : List Instr) (S : Set Reg) (e : Reg → M), (∀ x ∈ S, e x = regVal x) →
    OK S L → (∀ i ∈ L, regVal i.dst = i.val regVal) → ∀ x, (x ∈ S ∨ x ∈ dsts L) → runInstrs L e x = regVal x
  | [], S, e, he, _, _, x, hx => by
    rcases hx with hx | ⟨i, hi, _⟩
    · exact he x hx
    · simp at hi
  | i :: L, S, e, he, ⟨ha, hb, hok⟩, hs, x, hx => by
    simp only [runInstrs, List.foldl_cons]
    have hv : i.val e = regVal i.dst := by
      rw [hs i (List.mem_cons_self ..)]; simp [Instr.val, he _ ha, he _ hb]
    apply run_agree regVal L (insert i.dst S) (stepInstr e i) _ hok (fun j hj => hs j (List.mem_cons_of_mem _ hj))
    · rcases hx with hx | ⟨j, hj, rfl⟩
      · exact Or.inl (Set.mem_insert_of_mem _ hx)
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact Or.inl (Set.mem_insert _ _)
        · exact Or.inr ⟨j, hj, rfl⟩
    · intro y hy
      by_cases h : y = i.dst
      · subst h; simp [stepInstr, hv]
      · rcases Set.mem_insert_iff.mp hy with h' | hy
        · exact absurd h' h
        · simp [stepInstr, Function.update_of_ne h, he y hy]

theorem ok_mono : ∀ (L : List Instr) {S S' : Set Reg}, S ⊆ S' → OK S L → OK S' L
  | [], _, _, _, _ => trivial
  | i :: L, S, S', h, ⟨ha, hb, hok⟩ => ⟨h ha, h hb, ok_mono L (Set.insert_subset_insert h) hok⟩

theorem ok_append : ∀ (L₁ L₂ : List Instr) (S : Set Reg), OK S L₁ → OK (S ∪ dsts L₁) L₂ → OK S (L₁ ++ L₂)
  | [], L₂, S, _, h => ok_mono L₂ (fun x hx => by simpa [dsts] using hx) h
  | i :: L₁, L₂, S, ⟨ha, hb, hok⟩, h => by
    refine ⟨ha, hb, ok_append L₁ L₂ _ hok (ok_mono L₂ ?_ h)⟩
    intro x hx
    rcases hx with hx | ⟨j, hj, rfl⟩
    · exact Or.inl (Set.mem_insert_of_mem _ hx)
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inl (Set.mem_insert _ _)
      · exact Or.inr ⟨j, hj, rfl⟩

theorem mem_dsts_flatMap {α : Type*} (f : α → List Instr) {l : List α} {a : α} (ha : a ∈ l) {x : Reg}
    (hx : x ∈ dsts (f a)) : x ∈ dsts (l.flatMap f) := by
  obtain ⟨i, hi, rfl⟩ := hx
  exact ⟨i, List.mem_flatMap.mpr ⟨a, ha, hi⟩, rfl⟩

theorem mem_dsts_append_left {L₁ L₂ : List Instr} {x : Reg} (h : x ∈ dsts L₁) : x ∈ dsts (L₁ ++ L₂) := by
  obtain ⟨i, hi, rfl⟩ := h; exact ⟨i, List.mem_append_left _ hi, rfl⟩

theorem mem_dsts_append_right {L₁ L₂ : List Instr} {x : Reg} (h : x ∈ dsts L₂) : x ∈ dsts (L₁ ++ L₂) := by
  obtain ⟨i, hi, rfl⟩ := h; exact ⟨i, List.mem_append_right _ hi, rfl⟩

theorem ok_flatMap {α : Type*} (f : α → List Instr) : ∀ (l : List α) (S : Set Reg),
    (∀ pre a post, l = pre ++ a :: post → OK (S ∪ dsts (pre.flatMap f)) (f a)) → OK S (l.flatMap f)
  | [], _, _ => trivial
  | a :: l, S, h => by
    rw [List.flatMap_cons]
    refine ok_append _ _ _ (ok_mono _ ?_ (h [] a l rfl)) (ok_flatMap f l _ fun pre b post hl => ?_)
    · exact fun x hx => by simpa [dsts] using hx
    · refine ok_mono _ ?_ (h (a :: pre) b post (by rw [hl]; rfl))
      intro x hx
      rcases hx with hx | ⟨i, hi, rfl⟩
      · exact Or.inl (Or.inl hx)
      · rw [List.flatMap_cons] at hi
        rcases List.mem_append.mp hi with hi | hi
        · exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
        · exact Or.inr ⟨i, hi, rfl⟩

end Run

/-! ## Lists of numbers -/

theorem range_split {n e : ℕ} {pre post : List ℕ} (h : List.range n = pre ++ e :: post) : pre = List.range e := by
  have hl : pre.length < n := by
    have := congrArg List.length h; simp at this; omega
  have he : e = pre.length := by
    have h1 : (List.range n)[pre.length]? = some pre.length := by simp [List.getElem?_range hl]
    rw [h] at h1; simpa using h1
  have : pre = (List.range n).take pre.length := by rw [h]; simp
  rw [this, List.take_range, he]; congr 1; omega

theorem range_reverse_split {n Y : ℕ} {pre post : List ℕ} (h : (List.range n).reverse = pre ++ Y :: post)
    {P : ℕ} (h1 : Y < P) (h2 : P < n) : P ∈ pre := by
  have h' : List.range n = post.reverse ++ Y :: pre.reverse := by
    rw [← List.reverse_reverse (List.range n), h]; simp
  have hpost := range_split h'
  have hP : P ∈ List.range n := List.mem_range.mpr h2
  rw [h'] at hP
  rcases List.mem_append.mp hP with hP | hP
  · rw [hpost, List.mem_range] at hP; omega
  · rcases List.mem_cons.mp hP with hP | hP
    · omega
    · exact List.mem_reverse.mp hP

theorem listSum_map_le {α : Type*} (l : List α) (f g : α → ℕ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ## Products of lists of factors -/

/-- The register that holds `1`. -/
def oneR : Reg := (11, 0, 0, 0)

/-- The instructions after the first of a product, from the place `j`. -/
def prodTail (t a b : ℕ) (ar : Atom → Reg) : ℕ → List (Atom × Bool) → List Instr
  | _, [] => []
  | j, x :: l => ⟨(t, a, b, j + 1), (t, a, b, j), false, ar x.1, x.2⟩ :: prodTail t a b ar (j + 1) l

/-- **The product of a list of factors** into the registers `(t, a, b, j)`, the partial products. -/
def prodCode (t a b : ℕ) (ar : Atom → Reg) (l : List (Atom × Bool)) : List Instr :=
  ⟨(t, a, b, 0), oneR, false, oneR, false⟩ :: prodTail t a b ar 0 l

theorem length_prodTail (t a b : ℕ) (ar : Atom → Reg) : ∀ j l, (prodTail t a b ar j l).length = l.length
  | _, [] => rfl
  | j, x :: l => by simp [prodTail, length_prodTail t a b ar (j + 1) l]

theorem length_prodCode (t a b : ℕ) (ar : Atom → Reg) (l : List (Atom × Bool)) :
    (prodCode t a b ar l).length = l.length + 1 := by
  simp [prodCode, length_prodTail]

theorem mem_prodTail (t a b : ℕ) (ar : Atom → Reg) : ∀ j l i, i ∈ prodTail t a b ar j l →
    ∃ m, ∃ hm : m < l.length, i = ⟨(t, a, b, j + m + 1), (t, a, b, j + m), false, ar l[m].1, l[m].2⟩
  | _, [], i, h => by simp [prodTail] at h
  | j, x :: l, i, h => by
    simp only [prodTail, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨m, hm, rfl⟩ := mem_prodTail t a b ar (j + 1) l i h
      exact ⟨m + 1, by simp; omega, by simp; omega⟩

theorem ok_prodTail (t a b : ℕ) (ar : Atom → Reg) : ∀ j l (S : Set Reg), (t, a, b, j) ∈ S →
    (∀ x ∈ l, ar x.1 ∈ S) → OK S (prodTail t a b ar j l)
  | _, [], _, _, _ => trivial
  | j, x :: l, S, hj, hl =>
    ⟨hj, hl x (List.mem_cons_self ..), ok_prodTail t a b ar (j + 1) l _ (Set.mem_insert _ _)
      (fun y hy => Set.mem_insert_of_mem _ (hl y (List.mem_cons_of_mem _ hy)))⟩

theorem ok_prodCode (t a b : ℕ) (ar : Atom → Reg) (l : List (Atom × Bool)) (S : Set Reg) (h1 : oneR ∈ S)
    (hl : ∀ x ∈ l, ar x.1 ∈ S) : OK S (prodCode t a b ar l) :=
  ⟨h1, h1, ok_prodTail t a b ar 0 l _ (Set.mem_insert _ _) (fun y hy => Set.mem_insert_of_mem _ (hl y hy))⟩

theorem prodCode_dst (t a b : ℕ) (ar : Atom → Reg) (l : List (Atom × Bool)) :
    (t, a, b, l.length) ∈ dsts (prodCode t a b ar l) := by
  cases l using List.reverseRecOn with
  | nil => exact ⟨_, List.mem_cons_self .., rfl⟩
  | append_singleton l x _ =>
    refine ⟨⟨(t, a, b, l.length + 1), (t, a, b, l.length), false, ar x.1, x.2⟩, ?_, by simp⟩
    refine List.mem_cons_of_mem _ ?_
    have key : ∀ j (l : List (Atom × Bool)) x, ⟨(t, a, b, j + l.length + 1), (t, a, b, j + l.length), false, ar x.1,
        x.2⟩ ∈ prodTail t a b ar j (l ++ [x]) := by
      intro j l
      induction l generalizing j with
      | nil => intro x; simp [prodTail]
      | cons y l ih =>
        intro x
        simp only [List.cons_append, prodTail, List.mem_cons]
        right
        have := ih (j + 1) x
        simp only [List.length_cons] at this ⊢
        rw [show j + (l.length + 1) = j + 1 + l.length by omega]
        exact this
    simpa using key 0 l x

section Sound

variable {M : Type*} [Group M]

/-- **The registers at the start**: the lists of the leaves, and `1` everywhere else. -/
def env0 (lv : ℕ → M) : Reg → M := fun x => if x.1 = 0 then lv x.2.1 else 1

theorem prodCode_sound (regVal : Reg → M) (t a b : ℕ) (ar : Atom → Reg) (l : List (Atom × Bool)) (v : Atom → M)
    (hV : ∀ j, regVal (t, a, b, j) = RibbonDiagram.prodF v (l.take j)) (hone : regVal oneR = 1) (har : ∀ x ∈ l, regVal (ar x.1) = v x.1) :
    ∀ i ∈ prodCode t a b ar l, regVal i.dst = i.val regVal := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · simp [Instr.val, invIf, hV, hone, RibbonDiagram.prodF]
  · obtain ⟨m, hm, rfl⟩ := mem_prodTail t a b ar 0 l i hi
    simp only [Instr.val, invIf, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [hV, hV, har _ (List.getElem_mem hm), List.take_add_one, List.getElem?_eq_getElem hm]
    simp only [RibbonDiagram.prodF, Option.toList_some, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rfl

end Sound

namespace RibbonDiagram

variable (D : RibbonDiagram)

/-! ## The sequence of the multiplications -/

/-- The register of a factor of a transition. -/
def atomR : Atom → Reg
  | .leaf ℓ => (0, ℓ, 0, 0)
  | .disc d => (1, d, 0, (D.discOf d).length)

/-- The register of a factor of the list of the disc `d`: an earlier disc, or a leaf. -/
def discAtomR (d : ℕ) : Atom → Reg
  | .leaf ℓ => (0, ℓ, 0, 0)
  | .disc e => if e < d then (1, e, 0, (D.discOf e).length) else oneR

/-- The register of the product along the path of a later node `P`, or `1`. -/
def rGR (Y P : ℕ) : Reg := if Y < P ∧ P < D.nNodes then (6, P, 0, 0) else oneR

/-- **One piece of a path**: the product at its last occurrence, at the first occurrence of the next piece, and the
factor of the piece. -/
def segCode (Y k : ℕ) : List Instr :=
  match D.segOf Y k with
  | .own _ => [⟨(5, Y, k, 0), oneR, false, (4, Y, k, 0), false⟩,
      ⟨(4, Y, k + 1, 0), (2, Y, k, (D.transOf Y k).length), false, (5, Y, k, 0), false⟩,
      ⟨(7, Y, k, 0), oneR, false, (4, Y, k, 0), false⟩]
  | .portion P _ rv => [⟨(5, Y, k, 0), D.rGR Y P, rv, (4, Y, k, 0), false⟩,
      ⟨(4, Y, k + 1, 0), (2, Y, k, (D.transOf Y k).length), false, (5, Y, k, 0), false⟩,
      ⟨(7, Y, k, 0), (if rv then D.rGR Y P else oneR), rv, (4, Y, k, 0), false⟩]

/-- **One node**: one pass along its path. -/
def nodeCode (Y : ℕ) : List Instr :=
  ⟨(4, Y, 0, 0), oneR, false, oneR, false⟩ :: ((List.range (D.descOf Y).length).flatMap (D.segCode Y) ++
    [⟨(6, Y, 0, 0), (if (D.descOf Y).length = 0 then oneR else (5, Y, (D.descOf Y).length - 1, 0)), false, oneR,
      false⟩])

/-- The bijection of the slot `c` of `Y`. -/
def bCode (Y c : ℕ) : List Instr :=
  match D.slotChild Y c with
  | none => []
  | some ch => [⟨(8, Y, c, 0), (if D.descOf Y = [] then oneR else
      if D.segIdx ch (.inr (Y, c)) < (D.descOf ch).length then (7, ch, D.segIdx ch (.inr (Y, c)), 0) else oneR),
      false, oneR, false⟩]

/-- The bijection of a leaf of the program. -/
def leafInstr (Y : ℕ) : Instr :=
  if D.descOf Y = [] then ⟨(9, Y, 0, 0), oneR, false, oneR, false⟩
  else if D.startEndOf Y then ⟨(9, Y, 0, 0), (6, Y, 0, 0), true, (3, Y, 0, (D.startTrOf Y).length), false⟩
  else ⟨(9, Y, 0, 0), oneR, false, (3, Y, 0, (D.startTrOf Y).length), false⟩

/-- The bijection of a leaf of the program, if `Y` is one. -/
def progLeafCode (Y : ℕ) : List Instr := if D.progNode Y = .leaf then [D.leafInstr Y] else []

/-- The lists of the discs, from the innermost outwards. -/
def discCode : List Instr :=
  (List.range D.discs.length).flatMap fun d => prodCode 1 d 0 (D.discAtomR d) (D.discOf d)

/-- The transitions of all paths and of the bands from the starts. -/
def transCode : List Instr :=
  (List.range D.nNodes).flatMap fun Y => (List.range (D.descOf Y).length).flatMap
    (fun k => prodCode 2 Y k D.atomR (D.transOf Y k)) ++ prodCode 3 Y 0 D.atomR (D.startTrOf Y)

/-- The nodes, from the last written to the first. -/
def nodesCode : List Instr := (List.range D.nNodes).reverse.flatMap D.nodeCode

/-- The bijections of the slots and of the leaves of the program. -/
def finalCode : List Instr := (List.range D.nNodes).flatMap fun Y => D.bCode Y 0 ++ D.bCode Y 1 ++ D.progLeafCode Y

/-- **The sequence of the multiplications of Lemma 14.47**, read off the diagram alone. -/
def slp : List Instr := D.discCode ++ D.transCode ++ D.nodesCode ++ D.finalCode

/-- **The size of the diagram**: the numbers of discs, of their factors, of nodes, of the pieces of their paths and of
the factors of their transitions. -/
def diagSize : ℕ :=
  ((List.range D.discs.length).map fun d => (D.discOf d).length + 1).sum +
    ((List.range D.nNodes).map fun Y => 1 + (D.descOf Y).length +
      ((List.range (D.descOf Y).length).map fun k => (D.transOf Y k).length).sum + (D.startTrOf Y).length).sum

/-! ## The values of the registers -/

section Values

variable {M : Type*} [Group M] (lv : ℕ → M)

/-- The value of a factor of the list of the disc `d`. -/
def discAV (d : ℕ) : Atom → M
  | .leaf ℓ => lv ℓ
  | .disc e => if h : e < d then D.discV lv e else 1

theorem discV_eq (d : ℕ) : D.discV lv d = prodF (D.discAV lv d) (D.discOf d) := by
  rw [discV]; congr 1

/-- The bijection of the slot `c` of `Y`, `1` if there is no such slot. -/
def bV (Y c : ℕ) : M :=
  match D.slotChild Y c with
  | none => 1
  | some ch => D.bSlot lv Y c ch

/-- **The values that the registers are to hold.** -/
def regVal : Reg → M
  | (0, ℓ, _, _) => lv ℓ
  | (1, d, _, j) => prodF (D.discAV lv d) ((D.discOf d).take j)
  | (2, Y, k, j) => prodF (D.atomV lv) ((D.transOf Y k).take j)
  | (3, Y, _, j) => prodF (D.atomV lv) ((D.startTrOf Y).take j)
  | (4, Y, k, _) => D.AV lv Y k
  | (5, Y, k, _) => D.EV lv Y k
  | (6, Y, _, _) => D.r lv Y
  | (7, Y, k, _) => D.CV lv Y k
  | (8, Y, c, _) => D.bV lv Y c
  | (9, Y, _, _) => D.wLeaf lv Y
  | _ => 1

/-- The registers whose value at the start is the intended one. -/
def availStart : Set Reg := {x | env0 lv x = D.regVal lv x}

theorem V_one : D.regVal lv oneR = 1 := rfl
theorem V_three (Y j : ℕ) : D.regVal lv (3, Y, j, (D.startTrOf Y).length) = D.stTrV lv Y := by simp [regVal, stTrV]
theorem V_two (Y k : ℕ) : D.regVal lv (2, Y, k, (D.transOf Y k).length) = D.trV lv Y k := by simp [regVal, trV]
theorem V_four (Y k j : ℕ) : D.regVal lv (4, Y, k, j) = D.AV lv Y k := rfl
theorem V_five (Y k j : ℕ) : D.regVal lv (5, Y, k, j) = D.EV lv Y k := rfl
theorem V_six (Y k j : ℕ) : D.regVal lv (6, Y, k, j) = D.r lv Y := rfl
theorem V_seven (Y k j : ℕ) : D.regVal lv (7, Y, k, j) = D.CV lv Y k := rfl
theorem V_eight (Y c j : ℕ) : D.regVal lv (8, Y, c, j) = D.bV lv Y c := rfl
theorem V_nine (Y k j : ℕ) : D.regVal lv (9, Y, k, j) = D.wLeaf lv Y := rfl

theorem oneR_mem : oneR ∈ D.availStart lv := by show env0 lv oneR = D.regVal lv oneR; rfl

theorem leaf_mem (ℓ : ℕ) : ((0, ℓ, 0, 0) : Reg) ∈ D.availStart lv := by simp [availStart, env0, regVal]

theorem V_atomR (a : Atom) : D.regVal lv (D.atomR a) = D.atomV lv a := by
  cases a with
  | leaf ℓ => rfl
  | disc d => simp [atomR, regVal, atomV, discV_eq]

theorem V_discAtomR (d : ℕ) (a : Atom) : D.regVal lv (D.discAtomR d a) = D.discAV lv d a := by
  cases a with
  | leaf ℓ => rfl
  | disc e =>
    simp only [discAtomR, discAV]
    split_ifs with h
    · simp [regVal, discV_eq]
    · rfl

theorem V_rGR (Y P : ℕ) : D.regVal lv (D.rGR Y P) = D.rG lv Y P := by
  unfold rGR rG; split_ifs <;> rfl

/-! ## Every instruction writes its intended value -/

theorem segCode_sound (Y k : ℕ) : ∀ i ∈ D.segCode Y k, D.regVal lv i.dst = i.val (D.regVal lv) := by
  intro i hi
  unfold segCode at hi
  cases hs : D.segOf Y k with
  | own o =>
    rw [hs] at hi
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · simp [Instr.val, invIf, V_one, V_four, V_five, EV, IV, hs, innerV]
    · simp [Instr.val, invIf, V_two, V_four, V_five, AV, startV, EV]
    · simp [Instr.val, invIf, V_one, V_four, V_seven, CV, hs, corr]
  | portion P c rv =>
    rw [hs] at hi
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · cases rv <;> simp [Instr.val, invIf, V_rGR, V_four, V_five, EV, IV, hs, innerV]
    · simp [Instr.val, invIf, V_two, V_four, V_five, AV, startV, EV]
    · cases rv <;> simp [Instr.val, invIf, V_rGR, V_one, V_four, V_seven, CV, hs, corr]

theorem nodeCode_sound (Y : ℕ) : ∀ i ∈ D.nodeCode Y, D.regVal lv i.dst = i.val (D.regVal lv) := by
  intro i hi
  unfold nodeCode at hi
  rcases List.mem_cons.mp hi with rfl | hi
  · simp [Instr.val, invIf, V_one, V_four, AV, startV]
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hi
    exact D.segCode_sound lv Y k i hk
  · simp only [List.mem_singleton] at hi
    subst hi
    simp only [Instr.val, invIf, Bool.false_eq_true, ↓reduceIte]
    rw [V_six, r_eq]
    split_ifs <;> simp [V_one, V_five, EV]

theorem bCode_sound (Y c : ℕ) : ∀ i ∈ D.bCode Y c, D.regVal lv i.dst = i.val (D.regVal lv) := by
  intro i hY
  unfold bCode at hY
  cases hc : D.slotChild Y c with
  | none => rw [hc] at hY; simp at hY
  | some ch =>
    rw [hc] at hY
    simp only [List.mem_singleton] at hY
    subst hY
    simp only [Instr.val, invIf, Bool.false_eq_true, ↓reduceIte]
    rw [V_eight]
    unfold bV bSlot
    rw [hc]
    by_cases h1 : D.descOf Y = [] <;>
      by_cases h2 : D.segIdx ch (.inr (Y, c)) < (D.descOf ch).length <;>
      simp [h1, h2, V_one, V_seven]

theorem slp_sound : ∀ i ∈ D.slp, D.regVal lv i.dst = i.val (D.regVal lv) := by
  intro i hi
  simp only [slp, List.mem_append] at hi
  rcases hi with ((hi | hi) | hi) | hi
  · obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp hi
    exact prodCode_sound (D.regVal lv) 1 d 0 (D.discAtomR d) (D.discOf d) (D.discAV lv d) (fun j => rfl)
      (V_one D lv) (fun x _ => D.V_discAtomR lv d x.1) i hd
  · obtain ⟨Y, -, hY⟩ := List.mem_flatMap.mp hi
    rcases List.mem_append.mp hY with hY | hY
    · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp hY
      exact prodCode_sound (D.regVal lv) 2 Y k D.atomR _ (D.atomV lv) (fun j => rfl) (V_one D lv)
        (fun x _ => D.V_atomR lv x.1) i hk
    · exact prodCode_sound (D.regVal lv) 3 Y 0 D.atomR _ (D.atomV lv) (fun j => rfl) (V_one D lv)
        (fun x _ => D.V_atomR lv x.1) i hY
  · obtain ⟨Y, -, hY⟩ := List.mem_flatMap.mp hi
    exact D.nodeCode_sound lv Y i hY
  · obtain ⟨Y, -, hY⟩ := List.mem_flatMap.mp hi
    simp only [List.mem_append] at hY
    rcases hY with (hY | hY) | hY
    all_goals first
      | (unfold progLeafCode at hY
         split_ifs at hY with hl
         · simp only [List.mem_singleton] at hY
           subst hY
           unfold leafInstr
           split_ifs <;> simp [Instr.val, invIf, V_one, V_nine, V_six, V_three, wLeaf, *]
         · simp at hY)
      | exact D.bCode_sound lv Y _ i hY

end Values

end RibbonDiagram

end SymPlGH.Paper.Decorations
