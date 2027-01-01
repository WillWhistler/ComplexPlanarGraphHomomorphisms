module

public import SymPlGH.Paper.Section14RecordMoveWLPHub
public import SymPlGH.Paper.Section14OpenUnmarkedStrip

/-!
# The cleared tree of the hub on a record (Lemma 14.11)

After the clearing, the tree of the hub in the open state is an equality tensor whose first leg is a stack of strips
on the leaf of the corner `P_z` (`stackOn ps (.leaf P_z)` of the open state), with its marks made trivial; in the
record it is an equality tensor whose first leg is the leg of a corner leaf, crossed by the string `U` or by no string
(`hubSplit`).
When the two agree, the stack is the crossing: the corner names are equal, the first and second sides of the stack
are the near and far sides of the crossing, and the word of the stack is its string; and the further legs agree
(`hubTree_agrees`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open scoped BigOperators

local notation "OstackOn" => SymPlGH.Decision.Even.Open.stackOn
local notation "OstackWord" => SymPlGH.Decision.Even.Open.stackWord
local notation "OstackA" => SymPlGH.Decision.Even.Open.stackA
local notation "OstackB" => SymPlGH.Decision.Even.Open.stackB

/-! ## Contours -/

/-- **The first non-leg of two contours**: two contours that begin with legs and then a leaf are equal up to the
leaf when they are equal. -/
theorem inl_prefix_cancel {L₁ M₁ : List ℕ} {x y : ℕ} {T T' : List SymPlGH.Decision.Even.Open.Item}
    (h : L₁.map (Sum.inl : ℕ → SymPlGH.Decision.Even.Open.Item) ++ Sum.inr x :: T =
      M₁.map (Sum.inl : ℕ → SymPlGH.Decision.Even.Open.Item) ++ Sum.inr y :: T') : L₁ = M₁ ∧ x = y ∧ T = T' := by
  induction L₁ generalizing M₁ with
  | nil =>
    cases M₁ with
    | nil => simp only [List.map_nil, List.nil_append, List.cons.injEq, Sum.inr.injEq] at h; exact ⟨rfl, h.1, h.2⟩
    | cons m M₁ => simp at h
  | cons l L₁ ih =>
    cases M₁ with
    | nil => simp at h
    | cons m M₁ =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Sum.inl.injEq] at h
      obtain ⟨e₁, e₂, e₃⟩ := ih h.2
      exact ⟨by rw [h.1, e₁], e₂, e₃⟩

theorem flatMap_eq_map_flatten {α β : Type} (f : α → List β) : ∀ l : List α, l.flatMap f = (l.map f).flatten
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, flatMap_eq_map_flatten f l]; rfl

theorem stackA_eq (ps : StripStack) : OstackA ps = (stackFirst ps).map Sum.inl := by
  rw [SymPlGH.Decision.Even.Open.stackA, stackFirst, flatMap_eq_map_flatten]

theorem stackB_eq (ps : StripStack) : OstackB ps = (stackSecond ps).map Sum.inl := by
  rw [SymPlGH.Decision.Even.Open.stackB, stackSecond, flatMap_eq_map_flatten, List.map_reverse]

/-- The sides of a well-formed stack are as long as its word. -/
theorem ostack_lengths (ps : StripStack) (hl : ∀ x ∈ ps, x.2.1.length = x.1.length ∧ x.2.2.length = x.1.length) :
    (stackFirst ps).length = (OstackWord ps).length ∧ (stackSecond ps).length = (OstackWord ps).length := by
  induction ps with
  | nil => simp [stackFirst, stackSecond, SymPlGH.Decision.Even.Open.stackWord]
  | cons x ps ih =>
    have h₀ := hl x List.mem_cons_self
    have h₁ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    simp only [stackFirst, stackSecond, SymPlGH.Decision.Even.Open.stackWord, List.map_cons, List.flatten_cons,
      List.reverse_cons, List.flatten_append, List.length_append, List.flatten_cons, List.flatten_nil,
      List.append_nil] at h₁ ⊢
    omega

/-- The contour word of a stack on a leaf. -/
theorem word_stackOn_leaf (K : StrandKit) (k : ℕ) :
    ∀ ps : StripStack, (OstackOn ps (.leaf k)).word K = WordNode.dualWord (OstackWord ps) ++ OstackWord ps
  | [] => by simp [SymPlGH.Decision.Even.Open.stackOn, SymPlGH.Decision.Even.Open.stackWord, CTree.word,
    WordNode.dualWord]
  | x :: ps => by
    simp only [SymPlGH.Decision.Even.Open.stackOn, CTree.word, word_stackOn_leaf K k ps]
    simp [SymPlGH.Decision.Even.Open.stackWord, List.map_cons, List.reverse_cons, List.flatten_append,
      WordNode.dualWord_append]

/-- A stack on a leaf that is not a mark has no mark to strip. -/
theorem stripMarks_stackOn_leaf {k : ℕ} (hk : k ≠ markOne ∧ k ≠ markTwo) :
    ∀ ps : StripStack, CTree.stripMarks (OstackOn ps (.leaf k)) = OstackOn ps (.leaf k)
  | [] => by simp [CTree.stripMarks, SymPlGH.Decision.Even.Open.stackOn, CTree.substAt, hk.1, hk.2]
  | x :: ps => by
    have := stripMarks_stackOn_leaf hk ps
    simp only [CTree.stripMarks, SymPlGH.Decision.Even.Open.stackOn, CTree.substAt] at this ⊢
    rw [this]

/-- The forest with its marks made trivial. -/
def CForest.stripMarks (cs : CForest) : CForest := (cs.substAt markOne (.copy .nil)).substAt markTwo (.copy .nil)

theorem stripMarks_copy_cons (A : CTree) (G : CForest) :
    CTree.stripMarks (.copy (.cons A G)) = .copy (.cons (CTree.stripMarks A) (CForest.stripMarks G)) := rfl

/-! ## Legs and leaves in the contour -/

mutual
theorem CTree.mem_legs_iff : ∀ (t : CTree) (n : ℕ), n ∈ t.legs ↔ Sum.inl n ∈ t.items
  | .copy cs, n => by simp only [CTree.legs, CTree.items]; exact CForest.mem_legs_iff cs n
  | .strip W a b c, n => by
    simp only [CTree.legs, CTree.items, List.mem_append, List.mem_map, Sum.inl.injEq, exists_eq_right,
      CTree.mem_legs_iff c n]
  | .decoder d a, n => by simp [CTree.legs, CTree.items]
  | .leaf k, n => by simp [CTree.legs, CTree.items]

theorem CForest.mem_legs_iff : ∀ (cs : CForest) (n : ℕ), n ∈ cs.legs ↔ Sum.inl n ∈ cs.items
  | .nil, n => by simp [CForest.legs, CForest.items]
  | .cons t rest, n => by
    simp only [CForest.legs, CForest.items, List.mem_append, CTree.mem_legs_iff t n, CForest.mem_legs_iff rest n]
end

mutual
theorem CTree.mem_leaves_iff : ∀ (t : CTree) (k : ℕ), k ∈ t.leaves ↔ Sum.inr k ∈ t.items
  | .copy cs, k => by simp only [CTree.leaves, CTree.items]; exact CForest.mem_leaves_iff cs k
  | .strip W a b c, k => by
    simp only [CTree.leaves, CTree.items, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false,
      false_or, or_false, CTree.mem_leaves_iff c k]
  | .decoder d a, k => by simp [CTree.leaves, CTree.items]
  | .leaf j, k => by simp [CTree.leaves, CTree.items, eq_comm]

theorem CForest.mem_leaves_iff : ∀ (cs : CForest) (k : ℕ), k ∈ cs.leaves ↔ Sum.inr k ∈ cs.items
  | .nil, k => by simp [CForest.leaves, CForest.items]
  | .cons t rest, k => by
    simp only [CForest.leaves, CForest.items, List.mem_append, CTree.mem_leaves_iff t k,
      CForest.mem_leaves_iff rest k]
end

/-! ## The cleared hub -/

/-- The first leg of the cleared tree of the hub in the record: the leg of the corner, crossed by `U` or by no
string. -/
def hubFirst : Option (ℕ × ℕ × Bool) → ℕ → RTree
  | some (k, p, inv), cz => .crossing k p inv (.corner cz)
  | none, cz => .corner cz

/-- **The stack of the hub is the crossing of the record**: the word of the stack is the string of the crossing, its
first and second sides the near and far sides (no string, no sides, without a crossing). -/
def StackIsCrossing (ws : WordProgram) (nm : Naming) (ps : StripStack) : Option (ℕ × ℕ × Bool) → Prop
  | some (k, p, inv) => OstackWord ps = crossWord ws p inv ∧
      stackFirst ps = names nm k nearSide 0 (crossWord ws p inv).length ∧
      stackSecond ps = names nm k farSide 0 (crossWord ws p inv).length
  | none => OstackWord ps = [] ∧ stackFirst ps = [] ∧ stackSecond ps = []

/-- **The cleared tree of the hub agrees with the record**: the corner names, the stack and the crossing, and the
further legs. -/
theorem hubTree_agrees {Kt : OpenKit} {letters : List ℕ} {s : Bool}
    (M : MagicBlocks Kt.dim letters Kt.q (Kt.pass s))
    (hdim : ∀ x ∈ letters, 0 < Kt.dim x) {ps : StripStack} {Pi : ℕ} {G : CForest}
    (hPi : Pi ≠ markOne ∧ Pi ≠ markTwo)
    (hwf : ∀ x ∈ ps, x.2.1.length = x.1.length ∧ x.2.2.length = x.1.length ∧ MagicBlocks.OnWord letters x.1)
    (hnd : (CTree.stripMarks (.copy (.cons (OstackOn ps (.leaf Pi)) G))).items.Nodup)
    {ws : WordProgram} {nm : Naming} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hA : CTree.Agrees Kt s (CTree.stripMarks (.copy (.cons (OstackOn ps (.leaf Pi)) G)))
      ((RTree.equality (.cons (hubFirst U cz) th)).toCTree ws nm)) :
    Pi = cz ∧ StackIsCrossing ws nm ps U ∧
      CTree.Agrees Kt s (.copy (CForest.stripMarks G)) ((RTree.equality th).toCTree ws nm) := by
  rw [stripMarks_copy_cons, stripMarks_stackOn_leaf hPi] at hA hnd
  have hl : ∀ x ∈ ps, x.2.1.length = x.1.length ∧ x.2.2.length = x.1.length := fun x hx =>
    ⟨(hwf x hx).1, (hwf x hx).2.1⟩
  obtain ⟨lF, lS⟩ := ostack_lengths ps hl
  have hOn : MagicBlocks.OnWord letters (OstackWord ps) := by
    intro a ha
    simp only [SymPlGH.Decision.Even.Open.stackWord, List.mem_flatten, List.mem_reverse, List.mem_map] at ha
    obtain ⟨_, ⟨x, hx, rfl⟩, hax⟩ := ha
    exact (hwf x hx).2.2 a hax
  -- the record side as a strip over the leaf, with the string `W` and the sides `na`, `fa`
  obtain ⟨W, na, fa, hA', hna, hfa, hcase⟩ : ∃ (W : Word) (na fa : List ℕ),
      ((hubFirst U cz).toCTree ws nm = .strip W na fa (.leaf cz) ∨
        ((hubFirst U cz).toCTree ws nm = .leaf cz ∧ W = [] ∧ na = [] ∧ fa = [])) ∧
      na.length = W.length ∧ fa.length = W.length ∧
      ((OstackWord ps = W ∧ stackFirst ps = na ∧ stackSecond ps = fa) → StackIsCrossing ws nm ps U) := by
    cases U with
    | none => exact ⟨[], [], [], .inr ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun h => h⟩
    | some u =>
      obtain ⟨k, p, inv⟩ := u
      exact ⟨crossWord ws p inv, names nm k nearSide 0 (crossWord ws p inv).length,
        names nm k farSide 0 (crossWord ws p inv).length, .inl rfl, length_names _ _ _ _ _,
        length_names _ _ _ _ _, fun h => h⟩
  set A := OstackOn ps (.leaf Pi) with hAdef
  set A' := (hubFirst U cz).toCTree ws nm with hA'def
  have iA : A.items = (stackFirst ps).map Sum.inl ++ Sum.inr Pi :: (stackSecond ps).map Sum.inl := by
    rw [hAdef, items_stackOn, stackA_eq, stackB_eq]; simp [CTree.items]
  have iA' : A'.items = na.map Sum.inl ++ Sum.inr cz :: fa.map Sum.inl := by
    rcases hA' with h | ⟨h, rfl, rfl, rfl⟩ <;> rw [h] <;> simp [CTree.items]
  have wA : A.word (Kt.strand s) = WordNode.dualWord (OstackWord ps) ++ OstackWord ps :=
    word_stackOn_leaf _ Pi ps
  have wA' : A'.word (Kt.strand s) = WordNode.dualWord W ++ W := by
    rcases hA' with h | ⟨h, rfl, rfl, rfl⟩ <;> rw [h] <;> simp [CTree.word, WordNode.dualWord]
  set thC := th.toCForest ws nm with hthC
  have hrec : (RTree.equality (.cons (hubFirst U cz) th)).toCTree ws nm = .copy (.cons A' thC) := rfl
  rw [hrec] at hA
  -- the contours
  have hi := hA.1
  simp only [CTree.items, CForest.items, CForest.stripMarks] at hi
  rw [iA, iA', List.append_assoc, List.append_assoc, List.cons_append, List.cons_append] at hi
  obtain ⟨eF, ePi, hrest⟩ := inl_prefix_cancel hi
  have lens : (stackSecond ps).length = fa.length := by rw [lS, hfa, ← hna, ← eF, lF]
  obtain ⟨eS', eG⟩ := List.append_inj hrest (by simp [lens])
  have eS : stackSecond ps = fa := List.map_injective_iff.mpr Sum.inl_injective eS'
  -- the words
  have hwW : OstackWord ps = W := by
    have e := hA.2.1
    simp only [CTree.word, CForest.word] at e
    rw [wA, wA'] at e
    have l₁ : (WordNode.dualWord (OstackWord ps) ++ OstackWord ps).length = (WordNode.dualWord W ++ W).length := by
      simp only [List.length_append, Decision.Even.Open.length_dualWord, ← lF, eF, hna]
    have e₁ := (List.append_inj e l₁).1
    exact (List.append_inj' e₁ (by rw [← lF, eF, hna])).2
  refine ⟨ePi, hcase ⟨hwW, eF, eS⟩, ?_⟩
  have hiAA' : A.items = A'.items := by rw [iA, iA', eF, ePi, eS]
  have hnd' := hnd
  simp only [CTree.items, CForest.items] at hnd'
  have disj := (List.nodup_append.mp hnd').2.2
  have czG : ∀ k ∈ (CForest.stripMarks G).leaves, k ≠ cz := fun k hk e =>
    disj (Sum.inr Pi) (by rw [iA]; simp) (Sum.inr Pi)
      ((CForest.mem_leaves_iff _ _).1 (by rw [ePi, ← e]; exact hk)) rfl
  have legG : ∀ n ∈ (CForest.stripMarks G).legs, n ∉ na ∧ n ∉ fa := fun n hn => by
    have hn' := (CForest.mem_legs_iff _ _).1 hn
    refine ⟨fun h => disj (Sum.inl n) (by rw [iA, eF]; simp [h]) _ hn' rfl,
      fun h => disj (Sum.inl n) (by rw [iA, eS]; simp [h]) _ hn' rfl⟩
  have czT : ∀ k ∈ thC.leaves, k ≠ cz := fun k hk =>
    czG k ((CForest.mem_leaves_iff _ _).2 (eG ▸ (CForest.mem_leaves_iff _ _).1 hk))
  have legT : ∀ n ∈ thC.legs, n ∉ na ∧ n ∉ fa := fun n hn =>
    legG n ((CForest.mem_legs_iff _ _).2 (eG ▸ (CForest.mem_legs_iff _ _).1 hn))
  refine copy_cons_cancel hA hiAA' (by rw [wA, wA', hwW]) fun p hp κ ℓ => ?_
  have hWl : MagicBlocks.OnWord letters W := hwW ▸ hOn
  obtain ⟨i, hi, hne⟩ := strip_leaf_ne_zero (K := Kt.strand s) M W hWl (fun x hx => hdim _ (hWl x hx))
    na fa hna hfa cz p hp κ ℓ
  set ℓ' : ℕ → ℕ := fun n => if n ∈ na ∨ n ∈ fa then 0 else ℓ n
  have valA : CTree.val (Kt.strand s) A p (Function.update κ cz i) ℓ' =
      wordBlock Kt.q (Kt.pass s) W p i (na.map ℓ').reverse (fa.map ℓ') := by
    rw [hAdef, val_stackOn_leaf ps hl Pi p hp _ ℓ' (by rw [ePi, Function.update_self]; exact hi), ePi,
      Function.update_self, hwW, eF, eS]
    rfl
  have valA' : CTree.val (Kt.strand s) A' p (Function.update κ cz i) ℓ' =
      wordBlock Kt.q (Kt.pass s) W p i (na.map ℓ').reverse (fa.map ℓ') := by
    rcases hA' with h | ⟨h, rfl, rfl, rfl⟩
    · rw [h, val_strip_leaf W na fa cz p _ ℓ' (by rw [Function.update_self]; exact hi), Function.update_self]
      rfl
    · rw [h]
      simp [CTree.val, wordBlock, eq_comm]
  refine ⟨Function.update κ cz i, ℓ', fun k hk => Function.update_of_ne (czG k hk) _ _,
    fun k hk => Function.update_of_ne (czT k hk) _ _, fun n hn => ?_, fun n hn => ?_, by rw [valA, valA'], ?_⟩
  · have := legG n hn; simp [ℓ', this.1, this.2]
  · have := legT n hn; simp [ℓ', this.1, this.2]
  · rw [valA]; exact hne

end SymPlGH.Paper.Section14Record
