module

public import SymPlGH.Even.Direct.TD.TDOracleMerge
public import SymPlGH.Even.Direct.Replay.ReplayDecoSorts
public import SymPlGH.Even.Direct.Elim.ElimSlots
public import SymPlGH.Even.Direct.DerivedCuts

/-!
# A port of one letter is typed exactly when its letter is

Lemma 14.37, read at a node of one letter. A twist types a node by recursion on the node
(`TypesNode`); a node reading the empty word is typed by every twist (`typesNode_of_word_nil`), and a node reading one
letter is typed by some twist exactly when some twist carries the sort of the start reader of the label of the letter
to the sort of the letter at the lift `1` (`exists_typesNode_iff_letter`): the twists of the parts of a concatenation
and of a dual differ by a fixed permutation, and a letter and its dual are typed alike (`SortsDualShift`, from the
twists of the sorts and the sort of a dual letter, `sortsDualShift_of`). So a port of one letter is typed by some twist
exactly when its letter is (`exists_typesPort_iff_letter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H)

/-- **A letter is typed** (Lemma 14.37): some twist carries the sort of the start reader of its label to the
sort of the letter at the lift `1`. -/
def DecoLetterTyped (t : DecoLetter) : Prop :=
  ∃ u : H, RT.letterSort (T.lo ((st t.2.1).1 * u⁻¹) (st t.2.1).2) = RT.letterSort (T.lo 1 (lo t.1))

/-- **A letter and its dual are typed alike** (Lemma 14.37): for every start reader, some twist carries its sort
to the sort of a dual letter at the lift `1` exactly when some twist carries it to the sort of the letter. -/
def SortsDualShift : Prop :=
  ∀ (x : Letter) (s : H) (a : Fin R₀.letters),
    (∃ u : H, RT.letterSort (T.lo (s * u⁻¹) a) = RT.letterSort (T.lo 1 (lo (dualLetter x)))) ↔
      ∃ u : H, RT.letterSort (T.lo (s * u⁻¹) a) = RT.letterSort (T.lo 1 (lo x))

/-- **Letters and their duals are typed alike** when equal sorts stay equal under a common twist of their lifts and
the dual letter read after the permutation of the letter has the sort of the letter. -/
theorem sortsDualShift_of
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
    (hdl : ∀ (x : Letter) (c : H), RT.letterSort (T.lo (T.σ (lo x) * c) (lo (dualLetter x))) =
      RT.letterSort (T.lo c (lo x))) :
    SortsDualShift T lo := by
  intro x s a
  have h1 : RT.letterSort (T.lo 1 (lo (dualLetter x))) = RT.letterSort (T.lo (T.σ (lo x))⁻¹ (lo x)) := by
    have := hdl x (T.σ (lo x))⁻¹
    rwa [mul_inv_cancel] at this
  rw [h1]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(T.σ (lo x))⁻¹ * u, ?_⟩
    have := hsortR _ _ _ _ (T.σ (lo x)) hu
    rw [inv_mul_cancel] at this
    rwa [show s * ((T.σ (lo x))⁻¹ * u)⁻¹ = s * u⁻¹ * T.σ (lo x) by group]
  · rintro ⟨u, hu⟩
    refine ⟨T.σ (lo x) * u, ?_⟩
    have := hsortR _ _ _ _ (T.σ (lo x))⁻¹ hu
    rw [one_mul] at this
    rwa [show s * (T.σ (lo x) * u)⁻¹ = s * u⁻¹ * (T.σ (lo x))⁻¹ by group]

variable {T lo st}

omit [Group H] in
/-- An existence over a group is unchanged by a left translation. -/
theorem exists_mul_left_iff {G : Type} [Group G] (g : G) (Q : G → Prop) : (∃ u, Q (g * u)) ↔ ∃ u, Q u :=
  ⟨fun ⟨u, h⟩ => ⟨_, h⟩, fun ⟨u, h⟩ => ⟨g⁻¹ * u, by rw [mul_inv_cancel_left]; exact h⟩⟩

/-- **A dual letter is typed exactly when its letter is**, letters and their duals being typed alike. -/
theorem decoLetterTyped_dual (hinv : SortsDualShift T lo) (t : DecoLetter) :
    DecoLetterTyped T lo st (DecoLetter.dual t) ↔ DecoLetterTyped T lo st t :=
  hinv t.1 (st t.2.1).1 (st t.2.1).2

variable (T lo st)

/-- **A node reading one letter is typed by some twist exactly when its letter is**, in a plain program, letters and
their duals being typed alike. -/
theorem exists_typesNode_iff_letter {P : DecoProgram} (hP : P.Plain)
    (hinv : SortsDualShift T lo) :
    ∀ i (t : DecoLetter), P.word i = [t] → ((∃ u, TypesNode T lo st tw P i u) ↔ DecoLetterTyped T lo st t) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro t hw
    have hr := DecoProgram.word_eq_node P i
    rcases hni : P.node i with _ | p | ⟨j, k⟩ | j | ⟨g, j⟩
    · rw [hni] at hr
      simp [DecoNode.read, hw] at hr
    · rw [hni] at hr
      simp only [DecoNode.read, hw, List.cons.injEq, and_true] at hr
      subst hr
      have hu : ∀ u, TypesNode T lo st tw P i u ↔
          RT.letterSort (T.lo ((st p.2).1 * u⁻¹) (st p.2).2) = RT.letterSort (T.lo 1 (lo p.1)) := fun u => by
        rw [TypesNode]
        simp only [hni]
      exact exists_congr hu
    · rw [hni] at hr
      simp only [DecoNode.read, hw] at hr
      by_cases hj : j < i <;> by_cases hk : k < i
      · simp only [hj, hk, ↓reduceIte] at hr
        simp only [typesNode_cat_iff T lo st tw P hni hj hk]
        rcases List.append_eq_singleton_iff.mp hr.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1]
          simp only [List.map_nil, wordPerm_nil, one_mul]
          rw [← ih k hk t h2]
          exact exists_congr fun u => ⟨fun h => h.2, fun h => ⟨typesNode_of_word_nil T lo st tw P j h1 u, h⟩⟩
        · rw [← ih j hj t h1]
          exact exists_congr fun u => ⟨fun h => h.1, fun h => ⟨h, typesNode_of_word_nil T lo st tw P k h2 _⟩⟩
      · simp only [hj, hk, ↓reduceIte, List.append_nil] at hr
        simp only [typesNode_cat_left_iff T lo st tw P hni hj hk]
        exact ih j hj t hr.symm
      · simp only [hj, hk, ↓reduceIte, List.nil_append] at hr
        simp only [typesNode_cat_right_iff T lo st tw P hni hj hk]
        exact ih k hk t hr.symm
      · simp [hj, hk] at hr
    · rw [hni] at hr
      simp only [DecoNode.read, hw] at hr
      by_cases hj : j < i
      · simp only [hj, ↓reduceIte] at hr
        have hl : (P.word j).length = 1 := by
          have := congrArg List.length hr
          simpa using this.symm
        obtain ⟨t₀, ht₀⟩ := List.length_eq_one_iff.mp hl
        rw [ht₀] at hr
        simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hr
        subst hr
        simp only [typesNode_dual_iff T lo st tw P hni hj]
        rw [exists_mul_left_iff _ (fun u => TypesNode T lo st tw P j u), ih j hj t₀ ht₀, decoLetterTyped_dual hinv]
      · simp [hj] at hr
    · exact (node_ne_deco hP i g j hni).elim

/-- **A port of one letter is typed by some twist exactly when its letter is** (Lemma 14.37), in a plain
program, letters and their duals being typed alike. -/
theorem exists_typesPort_iff_letter {P : DecoProgram} (hP : P.Plain)
    (hinv : SortsDualShift T lo)
    (n : ℕ) (b : Bool) (t : DecoLetter) (h : decoWordAt P n b = [t]) :
    (∃ u, TypesPort T lo st tw P (n, b) u) ↔ DecoLetterTyped T lo st t := by
  cases b
  · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte] at h
    have hl : (P.word n).length = 1 := by
      have := congrArg List.length h
      simpa using this
    obtain ⟨t₀, ht₀⟩ := List.length_eq_one_iff.mp hl
    rw [ht₀] at h
    simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    subst h
    simp only [TypesPort, Bool.false_eq_true, ↓reduceIte]
    rw [exists_mul_left_iff _ (fun u => TypesNode T lo st tw P n u),
      exists_typesNode_iff_letter T lo st tw hP hinv n t₀ ht₀, decoLetterTyped_dual hinv]
  · simp only [decoWordAt, ↓reduceIte] at h
    simp only [TypesPort, ↓reduceIte]
    exact exists_typesNode_iff_letter T lo st tw hP hinv n t h

end SymPlGH.Record.Direct
