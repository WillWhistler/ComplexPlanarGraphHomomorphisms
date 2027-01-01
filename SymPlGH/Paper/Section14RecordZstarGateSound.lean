module

public import SymPlGH.Paper.Section14RecordZstarGateNames
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandWalk

/-!
# The readers carrying names give a compatible reading (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.47; Lemma 14.23)

A position at a letter of an expression is **named** when it is the slot of a reader of a text variable moved along a
chain of letters with share steps from the letter of that reader (`NamedAt`). When any two names of one letter agree
(`NamesAgree`), the turn slots of the turn tuple are names of the letters that carry them, and the leaves have the
hypotheses of their tests (`LeafHypsC`: a read cup and a read cap read slots of their letters; a table tests named
inputs, and every letter of its target off the summed letters is passed or carries a turn slot), the reading is
compatible at every node, and its positions off the summed letters are named (`compat_of_named`): by induction on the
expression, a reader reads its name at its slot, a read cup and a read cap read names at their two mirrored slots
(one letter carries both), a cap reads named inputs, the band of a composite moves a name along its step, and the
first arm of a tensor product reads its input moved as the band of its letters moves it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Defs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (sm : Fin R₀.letters → Bool) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram) (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (c₀ : CExpr R₀.signature) (ρ₀ : H) (y t : List (Fin d))

/-- **A named position at a letter**: the slot of a reader of a text variable moved along a chain of letters with
share steps from the letter of that reader. -/
def NamedAt (x : ℕ × ℕ) (v : ℕ) : Prop :=
  ∃ x₀ v₀ p, (x₀, v₀) ∈ varLetters c₀ 0 0 ∧ LetterChainS sm X ws letterCup passes tabTurns c₀ x₀ p x ∧
    v = chainTransportS T code act inProgram outP X ws ρ₀ c₀ y p (slotVal y v₀)

/-- **Any two names of one letter agree.** -/
def NamesAgree : Prop :=
  ∀ x v v', NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y x v →
    NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y x v' → v = v'

/-- **A letter carrying turn slots**: no cap of `c₀` whose expansion reads no slot stands at its leaf. -/
def CarrierAt (x : ℕ × ℕ) : Prop :=
  ∀ q, (x.1, CExpr.cap q) ∈ leavesFrom c₀ 0 → turnCoords X letterCup ws (.cap q) ≠ []

/-- **The turn slots are names of the letters carrying them.** -/
def TurnsNamed : Prop :=
  ∀ x k, (x, k) ∈ turnLetters X ws letterCup tabTurns c₀ 0 0 → CarrierAt X ws letterCup c₀ x →
    NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y x (slotVal t k)

/-- **A part of the expression at its place**: the expression `S` whose variables start at `vb`, whose turn slots
start at `tb` and whose first leaf is `o`, read at the lift `ρ`, has its bands (with their moves), leaves, readers,
turn letters and free selections among those of `c₀`. -/
structure SubAt (S : CExpr R₀.signature) (ρ : H) (vb tb o : ℕ) : Prop where
  pairs : ∀ i P, (compPairs ws S o)[i]? = some P → ∃ i', (compPairs ws c₀ 0)[i']? = some P ∧
    (compMoves T code act inProgram outP X ws ρ₀ c₀ 0 y).getD i' (fun _ => []) =
      (compMoves T code act inProgram outP X ws ρ S vb y).getD i (fun _ => [])
  leaves : ∀ e ∈ leavesFrom S o, e ∈ leavesFrom c₀ 0
  vars : ∀ e ∈ varLetters S vb o, e ∈ varLetters c₀ 0 0
  turns : ∀ e ∈ turnLetters X ws letterCup tabTurns S tb o, e ∈ turnLetters X ws letterCup tabTurns c₀ 0 0
  frees : ∀ e ∈ freeSelects S o, e ∈ freeSelects c₀ 0

/-- **The hypotheses of the tests of the leaves**: a read cup and a read cap read slots of their letters; a table
passes its test on named inputs, and every letter of its target off the summed letters is passed from a letter of its
source off the summed letters or carries a turn slot. -/
def LeafHypsC : CExpr R₀.signature → H → ℕ → ℕ → Prop
  | .comp f g, ρ, tb, o => LeafHypsC f ρ tb o ∧ LeafHypsC g ρ (tb + nTurns X ws letterCup f) (o + leafCount f)
  | .tensor f g, ρ, tb, o => LeafHypsC f (permLift (outP g) ρ) tb o ∧
      LeafHypsC g ρ (tb + nTurns X ws letterCup f) (o + leafCount f)
  | .cup q, _, tb, _ => ∃ tw : TSel R₀.readerCount, readsSel (readers := R₀.readerCount)
      ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf)
      ((t.drop tb).take (nTurns X ws letterCup (.cup q))) = some tw
  | .cap q, _, tb, _ => turnCoords X letterCup ws (.cap q) ≠ [] → ∃ tw : TSel R₀.readerCount,
      readsSel (readers := R₀.readerCount) ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf)
      ((t.drop tb).take (nTurns X ws letterCup (.cap q))) = some tw
  | .table l s t', ρ, tb, o =>
      (∀ σ : TSel R₀.readerCount, TSel.letters σ = (portWordAt ws s).map X.letterOf →
        (∀ k (hk : k < ((portWordAt ws s).map X.letterOf).length), sm (((portWordAt ws s).map X.letterOf)[k]) = false →
          NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y (o, k) (σ.pos k)) →
        (∀ p ∈ tabTurns l s t',
          NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y
            (o, (portWordAt ws s).length + p.1) (slotVal t (tb + p.2))) →
        (∀ j < (portWordAt ws t').length, passes l s t' j →
          ∀ h : tableCont ws s (portWordAt ws s).length j < ((portWordAt ws s).map X.letterOf).length,
          sm (((portWordAt ws s).map X.letterOf)[tableCont ws s (portWordAt ws s).length j]) = false →
          NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y (o, (portWordAt ws s).length + j)
            (σ.pos (tableCont ws s (portWordAt ws s).length j))) →
        tabC l s t' ρ ((t.drop tb).take (nTurns X ws letterCup (.table l s t'))) σ) ∧
      ∀ j (hj : j < ((portWordAt ws t').map X.letterOf).length), sm (((portWordAt ws t').map X.letterOf)[j]) = false →
        (passes l s t' j ∧ ∀ h : tableCont ws s (portWordAt ws s).length j < ((portWordAt ws s).map X.letterOf).length,
          sm (((portWordAt ws s).map X.letterOf)[tableCont ws s (portWordAt ws s).length j]) = false) ∨
        ∃ p ∈ tabTurns l s t', p.1 = j
  | _, _, _, _ => True

end Defs

section Named

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {sm : Fin R₀.letters → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d}
  {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature}
  {ws : WordProgram} {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {c₀ : CExpr R₀.signature} {ρ₀ : H} {y : List (Fin d)}

/-- **The slot of a reader is a name of its letter.** -/
theorem namedAt_var {x : ℕ × ℕ} {v : ℕ} (h : (x, v) ∈ varLetters c₀ 0 0) :
    NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y x (slotVal y v) :=
  ⟨x, v, [], h, rfl, rfl⟩

/-- **A name moves along a step.** -/
theorem namedAt_step {x x' : ℕ × ℕ} {v : ℕ} {st : FlowStep}
    (h : NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y x v)
    (hs : StepJoins ws passes c₀ st x x') :
    NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y x'
      (stepPerm T code act inProgram outP X ws ρ₀ c₀ y st true v) := by
  obtain ⟨x₀, v₀, p, h0, hp, rfl⟩ := h
  refine ⟨x₀, v₀, p ++ [(some st, true)], h0,
    letterChainS_append sm X ws letterCup passes tabTurns c₀ p _ x₀ x x' hp ⟨x', hs, rfl⟩, ?_⟩
  rw [chainTransportS_append]
  simp [chainTransportS]

end Named

section Sub

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d}
  {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature}
  {ws : WordProgram} {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {c₀ : CExpr R₀.signature} {ρ₀ : H} {y : List (Fin d)}

theorem subAt_root : SubAt T code act inProgram outP X ws letterCup tabTurns c₀ ρ₀ y c₀ ρ₀ 0 0 0 :=
  ⟨fun i P h => ⟨i, h, rfl⟩, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem zsGetD_cons_append_left {α : Type} (a : α) (l₁ l₂ : List α) (dflt : α) {i : ℕ} (hi : i < l₁.length) :
    (a :: (l₁ ++ l₂)).getD (1 + i) dflt = l₁.getD i dflt := by
  rw [Nat.add_comm]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_append_left hi]

theorem zsGetD_cons_append_right {α : Type} (a : α) (l₁ l₂ : List α) (dflt : α) (i : ℕ) :
    (a :: (l₁ ++ l₂)).getD (1 + l₁.length + i) dflt = l₂.getD i dflt := by
  rw [show 1 + l₁.length + i = (l₁.length + i) + 1 by omega]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem zsGetD_append_left {α : Type} (l₁ l₂ : List α) (dflt : α) {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i dflt = l₁.getD i dflt := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem zsGetD_append_right {α : Type} (l₁ l₂ : List α) (dflt : α) (i : ℕ) :
    (l₁ ++ l₂).getD (l₁.length + i) dflt = l₂.getD i dflt := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem subAt_comp_left {f g : CExpr R₀.signature} {ρ : H} {vb tb o : ℕ}
    (h : SubAt T code act inProgram outP X ws letterCup tabTurns c₀ ρ₀ y (.comp f g) ρ vb tb o) :
    SubAt T code act inProgram outP X ws letterCup tabTurns c₀ ρ₀ y f ρ vb tb o := by
  refine ⟨fun i P hP => ?_, fun e he => h.leaves e ?_, fun e he => h.vars e ?_, fun e he => h.turns e ?_,
    fun e he => h.frees e ?_⟩
  · have hi : i < (compPairs ws f o).length := (List.getElem?_eq_some_iff.mp hP).1
    obtain ⟨i', h1, h2⟩ := h.pairs (1 + i) P (by
      rw [Nat.add_comm]; simp only [compPairs, List.getElem?_cons_succ, List.getElem?_append_left hi]; exact hP)
    refine ⟨i', h1, h2.trans ?_⟩
    simp only [compMoves]
    exact zsGetD_cons_append_left _ _ _ _ (by rw [length_compMoves T code act inProgram outP X ws ρ f vb y o]; exact hi)
  · simp only [leavesFrom, List.mem_append]; exact Or.inl he
  · simp only [varLetters, List.mem_append]; exact Or.inl he
  · simp only [turnLetters, List.mem_append]; exact Or.inl he
  · simp only [freeSelects, List.mem_append]; exact Or.inl he

theorem subAt_comp_right {f g : CExpr R₀.signature} {ρ : H} {vb tb o : ℕ} (hx : selAfterOcc f g = false)
    (h : SubAt T code act inProgram outP X ws letterCup tabTurns c₀ ρ₀ y (.comp f g) ρ vb tb o) :
    SubAt T code act inProgram outP X ws letterCup tabTurns c₀ ρ₀ y g ρ (vb + nVars f) (tb + nTurns X ws letterCup f)
      (o + leafCount f) := by
  refine ⟨fun i P hP => ?_, fun e he => h.leaves e ?_, fun e he => h.vars e ?_, fun e he => h.turns e ?_,
    fun e he => h.frees e ?_⟩
  · obtain ⟨i', h1, h2⟩ := h.pairs (1 + (compPairs ws f o).length + i) P (by
      rw [show 1 + (compPairs ws f o).length + i = ((compPairs ws f o).length + i) + 1 by omega]
      simp only [compPairs, List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact hP)
    refine ⟨i', h1, h2.trans ?_⟩
    simp only [compMoves]
    rw [← length_compMoves T code act inProgram outP X ws ρ f vb y o]
    exact zsGetD_cons_append_right _ _ _ _ _
  · simp only [leavesFrom, List.mem_append]; exact Or.inr he
  · simp only [varLetters, List.mem_append]; exact Or.inr he
  · simp only [turnLetters, List.mem_append]; exact Or.inr he
  · simp only [freeSelects, hx, List.mem_append]; exact Or.inr he

theorem subAt_tensor_left {f g : CExpr R₀.signature} {ρ : H} {vb tb o : ℕ}
    (h : SubAt T code act inProgram outP X ws letterCup tabTurns c₀ ρ₀ y (.tensor f g) ρ vb tb o) :
    SubAt T code act inProgram outP X ws letterCup tabTurns c₀ ρ₀ y f (permLift (outP g) ρ) vb tb o := by
  refine ⟨fun i P hP => ?_, fun e he => h.leaves e ?_, fun e he => h.vars e ?_, fun e he => h.turns e ?_,
    fun e he => h.frees e ?_⟩
  · have hi : i < (compPairs ws f o).length := (List.getElem?_eq_some_iff.mp hP).1
    obtain ⟨i', h1, h2⟩ := h.pairs i P (by
      simp only [compPairs, List.getElem?_append_left hi]; exact hP)
    refine ⟨i', h1, h2.trans ?_⟩
    simp only [compMoves]
    exact zsGetD_append_left _ _ _ (by
      rw [length_compMoves T code act inProgram outP X ws (permLift (outP g) ρ) f vb y o]; exact hi)
  · simp only [leavesFrom, List.mem_append]; exact Or.inl he
  · simp only [varLetters, List.mem_append]; exact Or.inl he
  · simp only [turnLetters, List.mem_append]; exact Or.inl he
  · simp only [freeSelects, List.mem_append]; exact Or.inl he

theorem subAt_tensor_right {f g : CExpr R₀.signature} {ρ : H} {vb tb o : ℕ}
    (h : SubAt T code act inProgram outP X ws letterCup tabTurns c₀ ρ₀ y (.tensor f g) ρ vb tb o) :
    SubAt T code act inProgram outP X ws letterCup tabTurns c₀ ρ₀ y g ρ (vb + nVars f) (tb + nTurns X ws letterCup f)
      (o + leafCount f) := by
  refine ⟨fun i P hP => ?_, fun e he => h.leaves e ?_, fun e he => h.vars e ?_, fun e he => h.turns e ?_,
    fun e he => h.frees e ?_⟩
  · obtain ⟨i', h1, h2⟩ := h.pairs ((compPairs ws f o).length + i) P (by
      simp only [compPairs, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact hP)
    refine ⟨i', h1, h2.trans ?_⟩
    simp only [compMoves]
    rw [← length_compMoves T code act inProgram outP X ws (permLift (outP g) ρ) f vb y o]
    exact zsGetD_append_right _ _ _ _
  · simp only [leavesFrom, List.mem_append]; exact Or.inr he
  · simp only [varLetters, List.mem_append]; exact Or.inr he
  · simp only [turnLetters, List.mem_append]; exact Or.inr he
  · simp only [freeSelects, List.mem_append]; exact Or.inr he

/-- **The band of a composite at its place** is a band of `c₀`, moved as the second arm moves its source. -/
theorem subAt_band {f g : CExpr R₀.signature} {ρ : H} {vb tb o : ℕ}
    (h : SubAt T code act inProgram outP X ws letterCup tabTurns c₀ ρ₀ y (.comp f g) ρ vb tb o) :
    ∃ i', (compPairs ws c₀ 0)[i']? = some ((runTgt ws f o).map Prod.fst, (runSrc ws g (o + leafCount f)).map Prod.fst) ∧
      ∀ k, bandMoves T code act inProgram outP X ws ρ₀ c₀ y i' k =
        srcMoves T code act inProgram outP X ws ρ g (vb + nVars f) y k := by
  obtain ⟨i', h1, h2⟩ := h.pairs 0 ((runTgt ws f o).map Prod.fst, (runSrc ws g (o + leafCount f)).map Prod.fst)
    (by simp [compPairs])
  refine ⟨i', h1, fun k => ?_⟩
  unfold bandMoves
  rw [h2]
  simp [compMoves]

end Sub

section Leaves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {sm : Fin R₀.letters → Bool} {occVal : ℕ → Fin d}
  {c₀ : CExpr R₀.signature} {ρ₀ : H} {y t : List (Fin d)}

/-- **A reader reads its name.** -/
theorem compat_read_named
    (hU : NamesAgree T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y) (a : Fin R₀.letters) (ρ : H)
    (vb tb o : ℕ) (σ : TSel R₀.readerCount)
    (hsub : SubAt T code act inProgram outP X ws letterCup tabTurns c₀ ρ₀ y (.read a) ρ vb tb o)
    (hlen : vb + 1 ≤ y.length)
    (hin : NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y (o, 0) (σ.pos 0)) :
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ (.read a)
      ((y.drop vb).take (nVars (CExpr.read (S := R₀.signature) a))) ((t.drop tb).take (nTurns X ws letterCup (.read a)))
      σ := by
  have hvar : NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y (o, 1) (slotVal y vb) :=
    namedAt_var (hsub.vars _ (by simp [varLetters]))
  have hst : StepJoins ws passes c₀ (.read o) (o, 1) (o, 0) :=
    ⟨⟨a, Or.inl (hsub.leaves _ (by simp [leavesFrom]))⟩, rfl, rfl⟩
  have h2 := namedAt_step hvar hst
  have e1 : stepPerm T code act inProgram outP X ws ρ₀ c₀ y (.read o) true (slotVal y vb) = slotVal y vb := by
    simp [stepPerm, stepMoves, movesPerm]
  rw [e1] at h2
  have heq := hU _ _ _ hin h2
  have hn : nVars (CExpr.read (S := R₀.signature) a) = 1 := rfl
  have hvb : vb < y.length := by omega
  have hY : (y.drop vb).take (nVars (CExpr.read (S := R₀.signature) a)) = [y[vb]] := by
    rw [hn, List.drop_eq_getElem_cons hvb]
    rfl
  have hsv : slotVal y vb = (y[vb]).val := by simp [slotVal, List.getElem?_eq_getElem hvb]
  rw [hY]
  simp only [LiftedLetters.StrandCompatibleCL, List.head?_cons]
  rw [heq, hsv]

/-- **A free singleton selection reads its name.** -/
theorem compat_select_named
    (hU : NamesAgree T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y) (ls : List (Fin R₀.letters))
    (hls : ls.length ≤ 1) (ρ : H) (vb tb o : ℕ) (σ : TSel R₀.readerCount)
    (hsub : SubAt T code act inProgram outP X ws letterCup tabTurns c₀ ρ₀ y (.select ls) ρ vb tb o)
    (hlen : vb + ls.length ≤ y.length)
    (hr : ∀ j (hj : j < ls.length), slotVal y (vb + j) < R₀.readerCount ls[j])
    (hin : ∀ k < ls.length, NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y (o, k) (σ.pos k)) :
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ (.select ls)
      ((y.drop vb).take (nVars (CExpr.select (S := R₀.signature) ls)))
      ((t.drop tb).take (nTurns X ws letterCup (.select ls))) σ := by
  have nsel : nVars (CExpr.select (S := R₀.signature) ls) = ls.length := by simp [nVars, CExpr.varKinds]
  obtain ⟨tw, htw⟩ := readsSel_isSome (readers := R₀.readerCount) ls ((y.drop vb).take ls.length)
    (by simp; omega) fun j hj => by rw [slotVal_loc y vb _ hj]; exact hr j hj
  rw [nsel]
  simp only [LiftedLetters.StrandCompatibleCL, htw]
  intro k hk
  rw [pos_of_readsSel _ _ tw htw k hk, slotPos_eq_slotVal, slotVal_loc y vb _ hk]
  match ls, hls, hk, hsub, hin with
  | [a], _, hk, hsub, hin =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    have hvar : NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y (o, 1) (slotVal y (vb + 0)) :=
      namedAt_var (hsub.vars _ (by simp [varLetters]))
    have hst : StepJoins ws passes c₀ (.read o) (o, 1) (o, 0) :=
      ⟨⟨a, Or.inr (hsub.frees _ (by simp [freeSelects]))⟩, rfl, rfl⟩
    have h2 := namedAt_step hvar hst
    have e1 : stepPerm T code act inProgram outP X ws ρ₀ c₀ y (.read o) true (slotVal y (vb + 0)) = slotVal y (vb + 0) := by
      simp [stepPerm, stepMoves, movesPerm]
    rw [e1] at h2
    exact hU _ _ _ (hin 0 (by simp)) h2

end Leaves

section Bends

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {sm : Fin R₀.letters → Bool}
  {c₀ : CExpr R₀.signature} {ρ₀ : H} {y t : List (Fin d)}

/-- The slot of a reader layer of a node at its place is the turn slot at its coordinate. -/
theorem pos_readsSel_slice (ls : List (Fin R₀.letters)) (tb n : ℕ) (tw : TSel R₀.readerCount)
    (htw : readsSel (readers := R₀.readerCount) ls ((t.drop tb).take n) = some tw) {k : ℕ} (hk : k < ls.length) :
    tw.pos k = slotVal t (tb + k) := by
  have hl := readsSel_length_le ls _ tw htw
  have hkn : k < n := by
    have : ((t.drop tb).take n).length ≤ n := by simp
    omega
  rw [pos_of_readsSel _ _ tw htw k hk, slotPos_eq_slotVal, slotVal_loc t tb n hkn]

theorem cup_turn_mem (q : ℕ × Bool) (tb o : ℕ) {k : ℕ}
    (hk : k < (portWordAt ws q).length + (portWordAt ws q).length) :
    ((if k < (portWordAt ws q).length then (o, k) else (o, (portWordAt ws q).length + (portWordAt ws q).length - 1 - k)),
      tb + k) ∈ turnLetters X ws letterCup tabTurns (.cup q) tb o := by
  have e := getD_cupTgt o (portWordAt ws q).length hk
  simp only [turnLetters, List.mem_map, List.mem_range]
  refine ⟨k, by simp [runTgt, lettersAt]; omega, ?_⟩
  simp only [runTgt]
  rw [e]
  split_ifs <;> rfl

theorem cap_turn_mem (q : ℕ × Bool) (tb o : ℕ) {k : ℕ}
    (hk : k < (portWordAt ws q).length + (portWordAt ws q).length) :
    ((if k < (portWordAt ws q).length then (o, (portWordAt ws q).length - 1 - k) else (o, k - (portWordAt ws q).length)),
      tb + k) ∈ turnLetters X ws letterCup tabTurns (.cap q) tb o := by
  have e := getD_capSrc o (portWordAt ws q).length hk
  simp only [turnLetters, List.mem_map, List.mem_range]
  refine ⟨k, by simp [runSrc, lettersAt]; omega, ?_⟩
  simp only [runSrc]
  rw [e]
  split_ifs <;> rfl

/-- **A read cup reads one name at its two mirrored slots.** -/
theorem compat_cup_named
    (hU : NamesAgree T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y)
    (hO : TurnsNamed T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y t) (q : ℕ × Bool) (ρ : H)
    (vb tb o : ℕ) (σ : TSel R₀.readerCount)
    (hsub : SubAt T code act inProgram outP X ws letterCup tabTurns c₀ ρ₀ y (.cup q) ρ vb tb o)
    (hL : ∃ tw : TSel R₀.readerCount, readsSel (readers := R₀.readerCount)
      ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf)
      ((t.drop tb).take (nTurns X ws letterCup (.cup q))) = some tw) :
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ (.cup q)
      ((y.drop vb).take (nVars (CExpr.cup (S := R₀.signature) q))) ((t.drop tb).take (nTurns X ws letterCup (.cup q)))
      σ := by
  obtain ⟨tw, htw⟩ := hL
  simp only [LiftedLetters.StrandCompatibleCL, htw]
  intro k hk
  set n := (portWordAt ws q).length with hn
  have hlen : ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf).length = n + n := by
    simp [hn, SymPlGH.Record.Direct.length_dualWord]
  rw [pos_readsSel_slice _ tb _ tw htw (by omega), pos_readsSel_slice _ tb _ tw htw (by omega)]
  have h1 := hsub.turns _ (cup_turn_mem (letterCup := letterCup) (tabTurns := tabTurns) q tb o (k := k) (by omega))
  have h2 := hsub.turns _ (cup_turn_mem (letterCup := letterCup) (tabTurns := tabTurns) q tb o
    (k := n + n - 1 - k) (by omega))
  rw [← hn] at h1 h2
  simp only [show k < n from hk, ite_true, show ¬ (n + n - 1 - k < n) by omega, ite_false,
    show n + n - 1 - (n + n - 1 - k) = k by omega] at h1 h2
  have hca : CarrierAt X ws letterCup c₀ (o, k) := fun q' hq' =>
    absurd (leaf_unique hq' (hsub.leaves (o, CExpr.cup q) (by simp [leavesFrom]))) (by simp)
  exact hU _ _ _ (hO _ _ h1 hca) (hO _ _ h2 hca)

/-- **A read cap reads named inputs, one name at its two mirrored slots.** -/
theorem compat_cap_named
    (hU : NamesAgree T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y)
    (hO : TurnsNamed T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y t) (q : ℕ × Bool) (ρ : H)
    (vb tb o : ℕ) (σ : TSel R₀.readerCount)
    (hsub : SubAt T code act inProgram outP X ws letterCup tabTurns c₀ ρ₀ y (.cap q) ρ vb tb o)
    (hL : turnCoords X letterCup ws (.cap q) ≠ [] → ∃ tw : TSel R₀.readerCount,
      readsSel (readers := R₀.readerCount) ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf)
      ((t.drop tb).take (nTurns X ws letterCup (.cap q))) = some tw)
    (hin : turnCoords X letterCup ws (.cap q) ≠ [] → ∀ k < (portWordAt ws q).length + (portWordAt ws q).length,
      CarrierAt X ws letterCup c₀ ((runSrc ws (CExpr.cap (S := R₀.signature) q) o).getD k letDflt).1 ∧
      NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y
        ((runSrc ws (CExpr.cap (S := R₀.signature) q) o).getD k letDflt).1 (σ.pos k)) :
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ (.cap q)
      ((y.drop vb).take (nVars (CExpr.cap (S := R₀.signature) q))) ((t.drop tb).take (nTurns X ws letterCup (.cap q)))
      σ := by
  by_cases h0 : turnCoords X letterCup ws (.cap q) = []
  · simp [LiftedLetters.StrandCompatibleCL, h0]
  simp only [LiftedLetters.StrandCompatibleCL, h0, ite_false]
  obtain ⟨tw, htw⟩ := hL h0
  simp only [htw]
  set n := (portWordAt ws q).length with hn
  have hlen : ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf).length = n + n := by
    simp [hn, SymPlGH.Record.Direct.length_dualWord]
  have hca : CarrierAt X ws letterCup c₀ (o, n - 1 - 0) := fun q' hq' => by
    have e2 := leaf_unique hq' (hsub.leaves (o, CExpr.cap q) (by simp [leavesFrom]))
    simp only [CExpr.cap.injEq] at e2
    rw [e2]; exact h0
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  swap
  · rw [pos_readsSel_slice _ tb _ tw htw (by omega), pos_readsSel_slice _ tb _ tw htw (by omega)]
    have h1 := hsub.turns _ (cap_turn_mem (letterCup := letterCup) (tabTurns := tabTurns) q tb o (k := k) (by omega))
    have h2 := hsub.turns _ (cap_turn_mem (letterCup := letterCup) (tabTurns := tabTurns) q tb o
      (k := n + n - 1 - k) (by omega))
    rw [← hn] at h1 h2
    simp only [show k < n from hk, ite_true, show ¬ (n + n - 1 - k < n) by omega, ite_false,
      show n + n - 1 - k - n = n - 1 - k by omega] at h1 h2
    have hca' : CarrierAt X ws letterCup c₀ (o, n - 1 - k) := fun q' hq' => hca q' hq'
    exact hU _ _ _ (hO _ _ h1 hca') (hO _ _ h2 hca')
  rw [hlen] at hk
  rw [pos_readsSel_slice _ tb _ tw htw (by omega)]
  have h1 := hsub.turns _ (cap_turn_mem (letterCup := letterCup) (tabTurns := tabTurns) q tb o (k := k) hk)
  have e := getD_capSrc o n hk
  obtain ⟨hru, hk2⟩ := hin h0 k hk
  simp only [runSrc] at hk2 hru
  rw [← hn, e] at hk2 hru
  rw [← hn] at h1
  have h1' : ((if k < n then ((o, n - 1 - k), true) else ((o, k - n), false)) : (ℕ × ℕ) × Bool).1 =
      (if k < n then (o, n - 1 - k) else (o, k - n)) := by split_ifs <;> rfl
  rw [h1'] at hk2 hru
  exact hU _ _ _ hk2 (hO _ _ h1 hru)

end Bends

section OccRead

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {sm : Fin R₀.letters → Bool}
  {c₀ : CExpr R₀.signature} {ρ₀ : H} {y t : List (Fin d)}

/-- **An occurrence read at its output gives the names of its readers.** -/
theorem out_named_occSel (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (ρ : H) (vb tb o : ℕ) (σ : TSel R₀.readerCount)
    (hsub : SubAt T code act inProgram outP X ws letterCup tabTurns c₀ ρ₀ y (.comp (.occ k) (.select ls)) ρ vb tb o)
    (hfg : R₀.signature.output k = ls) (hσ : TSel.letters σ = R₀.signature.input k)
    (hlen : vb + nVars (CExpr.comp (S := R₀.signature) (.occ k) (.select ls)) ≤ y.length)
    (hr : ∀ i a, (CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k) (.select ls)))[i]? = some (some a) →
      slotVal y (vb + i) < R₀.readerCount a) :
    ∀ j (hj : j < (outLettersC X ws (CExpr.comp (S := R₀.signature) (.occ k) (.select ls))).length),
      NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y
        ((runTgt ws (CExpr.comp (S := R₀.signature) (.occ k) (.select ls)) o).getD j letDflt).1
        ((flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.comp (.occ k) (.select ls)) vb tb y t
          σ).pos j) := by
  intro j hj
  have hj' : j < ls.length := by simpa [outLettersC] using hj
  have nsel : nVars (CExpr.select (S := R₀.signature) ls) = ls.length := by simp [nVars, CExpr.varKinds]
  have nocc : nVars (CExpr.occ (S := R₀.signature) k) = 1 := rfl
  have hk : ∀ j (hj : j < ls.length),
      (CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k) (.select ls)))[1 + j]? = some (some ls[j]) := by
    intro j hj
    rw [show CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k) (.select ls)) =
      CExpr.varKinds (CExpr.occ (S := R₀.signature) k) ++ CExpr.varKinds (CExpr.select (S := R₀.signature) ls)
        from rfl, ← nocc, varKinds_append_right]
    simp [CExpr.varKinds, hj]
  have hl := hlen
  rw [nVars_comp, nocc, nsel] at hl
  have hlet : TSel.letters (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.occ k) vb tb y t
      σ) = ls := (couponLettersL ρ k _ σ hσ).trans hfg
  have hlen' : (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.occ k) vb tb y t σ).length =
      ls.length := by
    have := congrArg List.length hlet
    simpa [TSel.letters] using this
  obtain ⟨-, hpos⟩ := select_pos (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
    (outP := outP) (X := X) (ws := ws) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF) ρ ls
    (vb + nVars (CExpr.occ (S := R₀.signature) k)) (tb + nTurns X ws letterCup (.occ k)) y t _ (le_of_eq hlen')
    (by rw [nocc]; omega) (fun j hj => by
      rw [nocc]
      have := hr (1 + j) _ (hk j hj)
      rwa [← Nat.add_assoc] at this)
  rw [flowAt_comp, hpos j hj']
  have hv := hsub.vars ((o + 1, ls.length + j), vb + 1 + j) (by
    simp only [varLetters, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨j, hj', by simp [leafCount, nocc]⟩)
  have e : ((runTgt ws (CExpr.comp (S := R₀.signature) (.occ k) (.select ls)) o).getD j letDflt).1 =
      (o + 1, ls.length + j) := by
    simp [runTgt, leafCount, List.getD_eq_getElem?_getD, hj']
  rw [e, nocc]
  exact namedAt_var hv

/-- **A decoder read at its output beside the identity of its leg gives the names of its readers** at the letters
off the summed letters, the leg being a word of summed letters. -/
theorem out_named_occLeg (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (w : ℕ × Bool) (ρ : H) (vb tb o : ℕ)
    (σ : TSel R₀.readerCount)
    (hsub : SubAt T code act inProgram outP X ws letterCup tabTurns c₀ ρ₀ y
      (.comp (.occ k) (.tensor (.select ls) (.identity w))) ρ vb tb o)
    (hfg : R₀.signature.output k = ls ++ (portWordAt ws w).map X.letterOf) (hσ : TSel.letters σ = R₀.signature.input k)
    (hleg : ∀ a ∈ (portWordAt ws w).map X.letterOf, sm a = true)
    (hlen : vb + nVars (CExpr.comp (S := R₀.signature) (.occ k) (.tensor (.select ls) (.identity w))) ≤ y.length)
    (hr : ∀ i a, (CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k)
      (.tensor (.select ls) (.identity w))))[i]? = some (some a) → slotVal y (vb + i) < R₀.readerCount a) :
    ∀ j (hj : j < (outLettersC X ws (CExpr.comp (S := R₀.signature) (.occ k)
        (.tensor (.select ls) (.identity w)))).length),
      sm ((outLettersC X ws (CExpr.comp (S := R₀.signature) (.occ k) (.tensor (.select ls) (.identity w))))[j]) =
        false →
      NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y
        ((runTgt ws (CExpr.comp (S := R₀.signature) (.occ k) (.tensor (.select ls) (.identity w))) o).getD j
          letDflt).1
        ((flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
          (.comp (.occ k) (.tensor (.select ls) (.identity w))) vb tb y t σ).pos j) := by
  intro j hj hsm
  have hout : outLettersC X ws (CExpr.comp (S := R₀.signature) (.occ k) (.tensor (.select ls) (.identity w))) =
      ls ++ (portWordAt ws w).map X.letterOf := rfl
  have hj' : j < ls.length := by
    by_contra hjn
    have hmem : (outLettersC X ws (CExpr.comp (S := R₀.signature) (.occ k)
        (.tensor (.select ls) (.identity w))))[j] ∈ (portWordAt ws w).map X.letterOf := by
      simp only [hout]
      rw [List.getElem_append_right (by omega)]
      exact List.getElem_mem _
    rw [hleg _ hmem] at hsm
    exact absurd hsm (by simp)
  have nsel : nVars (CExpr.select (S := R₀.signature) ls) = ls.length := by simp [nVars, CExpr.varKinds]
  have nocc : nVars (CExpr.occ (S := R₀.signature) k) = 1 := rfl
  have nleg : nVars (CExpr.tensor (S := R₀.signature) (.select ls) (.identity w)) = ls.length := by
    rw [nVars_tensor, nsel]; rfl
  have hk : ∀ j (hj : j < ls.length), (CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k)
      (.tensor (.select ls) (.identity w))))[1 + j]? = some (some ls[j]) := by
    intro j hj
    rw [show CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k) (.tensor (.select ls) (.identity w))) =
      CExpr.varKinds (CExpr.occ (S := R₀.signature) k) ++
        CExpr.varKinds (CExpr.tensor (S := R₀.signature) (.select ls) (.identity w)) from rfl,
      ← nocc, varKinds_append_right]
    simp [CExpr.varKinds, hj]
  have hl := hlen
  rw [nVars_comp, nocc, nleg] at hl
  obtain ⟨hσl, hσp⟩ := select_pos (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
    (outP := outP) (X := X) (ws := ws) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF)
    (permLift (outP (.identity w)) ρ) ls (vb + nVars (CExpr.occ (S := R₀.signature) k))
    (tb + nTurns X ws letterCup (.occ k)) y t
    (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP (.identity w)
      ((y.drop (vb + nVars (CExpr.occ (S := R₀.signature) k) + nVars (CExpr.select (S := R₀.signature) ls))).take
        (nVars (CExpr.identity (S := R₀.signature) w))) ρ)
      (permLift (inProgram (.select ls)) (permLift (outP (.identity w)) ρ))
      ((flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.occ k) vb tb y t σ).take
        (inLen ws (CExpr.select (S := R₀.signature) ls))))
    (by rw [length_moveSel (T := T) (hreaders := hreaders), List.length_take]; exact Nat.min_le_left _ _)
    (by rw [nocc]; omega) (fun j hj => by
      rw [nocc]
      have := hr (1 + j) _ (hk j hj)
      rwa [← Nat.add_assoc] at this)
  rw [flowAt_comp, flowAt_tensor, pos_append_of _ _ hσl j, if_pos hj', hσp j hj']
  have hv := hsub.vars ((o + 1, ls.length + j), vb + 1 + j) (by
    simp only [varLetters, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr (Or.inl ⟨j, hj', by simp [leafCount, nocc]⟩))
  have e : ((runTgt ws (CExpr.comp (S := R₀.signature) (.occ k) (.tensor (.select ls) (.identity w))) o).getD j
      letDflt).1 = (o + 1, ls.length + j) := by
    simp only [runTgt, leafCount, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simpa using hj')]
    simp [hj']
  rw [e, nocc]
  exact namedAt_var hv

end OccRead

section Main

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool} {isStrip : ℕ → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {sm : Fin R₀.letters → Bool} {occVal : ℕ → Fin d}
  {c₀ : CExpr R₀.signature} {ρ₀ : H} {y t : List (Fin d)}

theorem occRead_of_selAfterOcc (hcar : ∀ k, carries k = false) {f g : CExpr R₀.signature}
    (hx : selAfterOcc f g = true) : (occReadNode carries f g || occReadLeg carries f g) = true := by
  unfold selAfterOcc at hx
  split at hx
  · simp [occReadNode, hcar]
  · simp [occReadNode, occReadLeg, hcar]
  · exact absurd hx (by simp)

/-- **The readers carrying names give a compatible reading whose positions off the summed letters are named**:
at a part of the expression at its place, typed by letters, whose tables have their values and pass their letters,
whose occurrences are read at their outputs, blind to the summed letters, with the hypotheses of the tests of its
leaves, on an input whose positions off the summed letters are named where their leaves read them, the reading is
compatible and the positions of its output off the summed letters are named. -/
theorem compat_of_named (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hcar : ∀ k, carries k = false)
    (hU : NamesAgree T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y)
    (hO : TurnsNamed T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y t)
    (hSel : ∀ o ls, (o, CExpr.select ls) ∈ freeSelects c₀ 0 → ls.length ≤ 1) :
    ∀ (S : CExpr R₀.signature) (ρ : H) (vb tb o : ℕ) (σ : TSel R₀.readerCount),
      SubAt T code act inProgram outP X ws letterCup tabTurns c₀ ρ₀ y S ρ vb tb o →
      LetTyped X ws S → TablesValL X ws letterCup tabC tabF tabOrig tabSteps S →
      TablesPassL X ws letterCup tabC tabF passes tabTurns S → CExpr.OccReadS carries S →
      CExpr.SumBlindC X ws carries isStrip sm S →
      LeafHypsC T sm code act inProgram outP X ws letterCup passes tabTurns tabC c₀ ρ₀ y t S ρ tb o →
      TSel.letters σ = inLettersC X ws S → vb + nVars S ≤ y.length →
      (∀ i a, (CExpr.varKinds S)[i]? = some (some a) → slotVal y (vb + i) < R₀.readerCount a) →
      (∀ i, (CExpr.varKinds S)[i]? = some none → y[vb + i]? = some (occVal (vb + i))) →
      tb + nTurns X ws letterCup S ≤ t.length →
      (∀ k (hk : k < (inLettersC X ws S).length), sm ((inLettersC X ws S)[k]) = false →
        NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y ((runSrc ws S o).getD k letDflt).1
          (movesPerm (srcMoves T code act inProgram outP X ws ρ S vb y k) (σ.pos k))) →
      T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ S
          ((y.drop vb).take (nVars S)) ((t.drop tb).take (nTurns X ws letterCup S)) σ ∧
        ∀ k (hk : k < (outLettersC X ws S).length), sm ((outLettersC X ws S)[k]) = false →
          NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y ((runTgt ws S o).getD k letDflt).1
            ((flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ S vb tb y t σ).pos k)
  | .occ k, _, _, _, _, _, _, _, _, _, hOR, _, _, _, _, _, _, _, _ => by
      have : carries k = true := hOR
      rw [hcar k] at this
      exact absurd this (by simp)
  | .read a, ρ, vb, tb, o, σ, hsub, _, _, _, _, hSB, _, hσ, hlen, hr, ho, htl, hin => by
      have hb : sm a = false := hSB
      have hin0 : NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y (o, 0) (σ.pos 0) := by
        have := hin 0 (by simp [inLettersC]) (by simpa [inLettersC] using hb)
        simpa [runSrc, lettersAt, srcMoves, movesPerm] using this
      have hc := compat_read_named (hreaders := hreaders) (couponOutL := couponOutL) (carries := carries)
        (tabC := tabC) (tabF := tabF) (t := t) hU a ρ vb tb o σ hsub hlen hin0
      refine ⟨hc, fun k hk hsm => ?_⟩
      have hH : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.read a)
          vb tb y t σ := ⟨hσ, hlen, hr, ho, htl, hc⟩
      have LF := leafFacts_read (passes := passes) (tabTurns := tabTurns) ρ a vb tb y t σ hH
      have hk0 : k = 0 := by simpa [outLettersC] using hk
      subst hk0
      have hvar : NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y (o, 1) (slotVal y vb) :=
        namedAt_var (hsub.vars _ (by simp [varLetters]))
      have e : ((runTgt ws (CExpr.read (S := R₀.signature) a) o).getD 0 letDflt).1 = (o, 1) := rfl
      rw [e, LF.1]
      exact hvar
  | .select ls, ρ, vb, tb, o, σ, hsub, _, _, _, _, hSB, _, hσ, hlen, hr, ho, htl, hin => by
      have hb : ∀ a ∈ ls, sm a = false := hSB
      have nsel : nVars (CExpr.select (S := R₀.signature) ls) = ls.length := by simp [nVars, CExpr.varKinds]
      have hr' : ∀ j (hj : j < ls.length), slotVal y (vb + j) < R₀.readerCount ls[j] :=
        fun j hj => hr j ls[j] (by simp [CExpr.varKinds, hj])
      have hin' : ∀ k < ls.length, NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y (o, k)
          (σ.pos k) := by
        intro k hk
        have := hin k (by simpa [inLettersC] using hk) (hb _ (List.getElem_mem _))
        simpa [runSrc, lettersAt, srcMoves, movesPerm, List.getD_eq_getElem?_getD, hk] using this
      have hc := compat_select_named (hreaders := hreaders) (couponOutL := couponOutL) (carries := carries)
        (tabC := tabC) (tabF := tabF) (t := t) hU ls (hSel o ls (hsub.frees _ (by simp [freeSelects]))) ρ vb tb o σ
        hsub (by rw [← nsel]; exact hlen) hr' hin'
      refine ⟨hc, fun k hk _ => ?_⟩
      have hH : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ
          (.select ls) vb tb y t σ := ⟨hσ, hlen, hr, ho, htl, hc⟩
      have LF := leafFacts_select (passes := passes) (tabTurns := tabTurns) ρ ls vb tb y t σ hH
      have hk' : k < ls.length := by simpa [outLettersC] using hk
      have hvar := namedAt_var (T := T) (sm := sm) (code := code) (act := act) (inProgram := inProgram) (outP := outP) (X := X)
        (ws := ws) (letterCup := letterCup) (passes := passes) (tabTurns := tabTurns) (ρ₀ := ρ₀) (y := y)
        (hsub.vars ((o, ls.length + k), vb + k) (by
          simp only [varLetters, List.mem_map, List.mem_range]; exact ⟨k, hk', rfl⟩))
      have e : ((runTgt ws (CExpr.select (S := R₀.signature) ls) o).getD k letDflt).1 = (o, ls.length + k) := by
        simp [runTgt, List.getD_eq_getElem?_getD, hk']
      rw [e, LF k hk']
      exact hvar
  | .identity w, ρ, vb, tb, o, σ, _, _, _, _, _, _, _, _, _, _, _, _, hin => by
      refine ⟨trivial, fun k hk hsm => ?_⟩
      have := hin k hk hsm
      simpa [srcMoves, movesPerm, runSrc, runTgt, flowAt, LiftedLetters.flowCL] using this
  | .cup q, ρ, vb, tb, o, σ, hsub, _, _, _, _, _, hL, hσ, hlen, hr, ho, htl, _ => by
      have hc := compat_cup_named (hreaders := hreaders) (couponOutL := couponOutL) (carries := carries)
        (tabC := tabC) (tabF := tabF) hU hO q ρ vb tb o σ hsub hL
      refine ⟨hc, fun k hk hsm => ?_⟩
      have hH : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.cup q)
          vb tb y t σ := ⟨hσ, hlen, hr, ho, htl, hc⟩
      have LF := leafFacts_cup (passes := passes) (tabTurns := tabTurns) ρ q vb tb y t σ hH
      have hk' : k < (portWordAt ws q).length + (portWordAt ws q).length := by
        simpa [outLettersC, SymPlGH.Record.Direct.length_dualWord] using hk
      rw [(LF k hk').1]
      refine hO _ _ (hsub.turns _ ?_) (fun q' hq' => ?_)
      swap
      · have e1 : ((runTgt ws (CExpr.cup (S := R₀.signature) q) o).getD k letDflt).1.1 = o := by
          simp only [runTgt, getD_cupTgt o _ hk']; split_ifs <;> rfl
        rw [e1] at hq'
        exact absurd (leaf_unique hq' (hsub.leaves (o, CExpr.cup q) (by simp [leavesFrom]))) (by simp)
      simp only [turnLetters, List.mem_map, List.mem_range]
      exact ⟨k, by simp [runTgt, lettersAt]; omega, rfl⟩
  | .cap q, ρ, vb, tb, o, σ, hsub, _, _, _, _, hSB, hL, _, _, _, _, _, hin => by
      have hc := compat_cap_named (hreaders := hreaders) (couponOutL := couponOutL) (carries := carries)
        (tabC := tabC) (tabF := tabF) hU hO q ρ vb tb o σ hsub hL (fun h0 k hk => by
          have hu := unsummed_of_sumBlindC_cap hSB h0
          have hk' : k < (inLettersC X ws (CExpr.cap (S := R₀.signature) q)).length := by
            simpa [inLettersC, SymPlGH.Record.Direct.length_dualWord] using hk
          have hs := hu _ (List.getElem_mem (h := hk'))
          have := hin k hk' hs
          refine ⟨fun q' hq' => ?_, by simpa [srcMoves, movesPerm] using this⟩
          have e1 : ((runSrc ws (CExpr.cap (S := R₀.signature) q) o).getD k letDflt).1.1 = o := by
            simp only [runSrc, getD_capSrc o _ hk]; split_ifs <;> rfl
          rw [e1] at hq'
          have e2 := leaf_unique hq' (hsub.leaves (o, CExpr.cap q) (by simp [leavesFrom]))
          simp only [CExpr.cap.injEq] at e2
          rw [e2]
          exact h0)
      refine ⟨hc, fun k hk _ => ?_⟩
      exact absurd hk (by simp [outLettersC])
  | .table l s t', ρ, vb, tb, o, σ, hsub, _, _, hP, _, _, hL, hσ, hlen, hr, ho, htl, hin => by
      have hinT : ∀ k (hk : k < ((portWordAt ws s).map X.letterOf).length),
          sm (((portWordAt ws s).map X.letterOf)[k]) = false →
          NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y (o, k) (σ.pos k) := by
        intro k hk hsm
        have := hin k hk hsm
        have hk' : k < (portWordAt ws s).length := by simpa using hk
        simpa [runSrc, lettersAt, srcMoves, movesPerm, List.getD_eq_getElem?_getD, hk'] using this
      have hc : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ
          (.table l s t') ((y.drop vb).take (nVars (CExpr.table (S := R₀.signature) l s t')))
          ((t.drop tb).take (nTurns X ws letterCup (.table l s t'))) σ := hL.1 σ hσ hinT
          (fun p hp => hO _ _ (hsub.turns _ (by simp only [turnLetters, List.mem_map]; exact ⟨p, hp, rfl⟩))
            (fun q' hq' => absurd (leaf_unique hq' (hsub.leaves (o, CExpr.table l s t') (by simp [leavesFrom]))) (by simp)))
          (fun j hj hpass hlt hsmc => by
            have h0 := hinT _ hlt hsmc
            have hst : StepJoins ws passes c₀ (.cross o j) (o, tableCont ws s (portWordAt ws s).length j)
                (o, (portWordAt ws s).length + j) :=
              ⟨l, s, t', hsub.leaves _ (by simp [leavesFrom]), hj, hpass, rfl, rfl⟩
            have h2 := namedAt_step h0 hst
            simpa [stepPerm, stepMoves, movesPerm] using h2)
      refine ⟨hc, fun k hk hsm => ?_⟩
      have hH : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ
          (.table l s t') vb tb y t σ := ⟨hσ, hlen, hr, ho, htl, hc⟩
      have LF := leafFacts_table ρ l s t' hP vb tb y t σ hH
      have hk' : k < (portWordAt ws t').length := by simpa [outLettersC] using hk
      have e : ((runTgt ws (CExpr.table (S := R₀.signature) l s t') o).getD k letDflt).1 =
          (o, (portWordAt ws s).length + k) := by
        simp [runTgt, List.getD_eq_getElem?_getD, hk']
      rw [e]
      rcases hL.2 k hk hsm with ⟨hpass, hsmc⟩ | ⟨p, hp, rfl⟩
      · obtain ⟨hlt, hpos⟩ := LF.1 k hk' hpass
        rw [hpos]
        have h0 := hinT _ (by simpa using hlt) (hsmc (by simpa using hlt))
        have hst : StepJoins ws passes c₀ (.cross o k) (o, tableCont ws s (portWordAt ws s).length k)
            (o, (portWordAt ws s).length + k) :=
          ⟨l, s, t', hsub.leaves _ (by simp [leavesFrom]), hk', hpass, rfl, rfl⟩
        have h2 := namedAt_step h0 hst
        simpa [stepPerm, stepMoves, movesPerm] using h2
      · obtain ⟨_, hpos⟩ := LF.2 p hp
        rw [hpos]
        refine hO _ _ (hsub.turns _ ?_)
          (fun q' hq' => absurd (leaf_unique hq' (hsub.leaves (o, CExpr.table l s t') (by simp [leavesFrom]))) (by simp))
        simp only [turnLetters, List.mem_map]
        exact ⟨p, hp, rfl⟩
  | .comp f g, ρ, vb, tb, o, σ, hsub, htyp, hV, hP, hOR, hSB, hL, hσ, hlen, hr, ho, htl, hin => by
      obtain ⟨htf, htg, hfg⟩ := htyp
      by_cases hrd : (occReadNode carries f g || occReadLeg carries f g) = true
      · refine ⟨by simp only [LiftedLetters.StrandCompatibleCL, hrd, ↓reduceIte], fun k hk hsm => ?_⟩
        rcases Bool.or_eq_true_iff.mp hrd with h1 | h2
        · obtain ⟨kk, ls, rfl, rfl, -⟩ := eq_of_occReadNode h1
          exact out_named_occSel couponLettersL kk ls ρ vb tb o σ hsub hfg hσ hlen hr k hk
        · obtain ⟨kk, ls, w, rfl, rfl, -⟩ := eq_of_occReadLeg h2
          exact out_named_occLeg couponLettersL kk ls w ρ vb tb o σ hsub hfg hσ
            (hSB.2.2 kk ls w rfl rfl) hlen hr k hk hsm
      have hrd' : (occReadNode carries f g || occReadLeg carries f g) = false := by simpa using hrd
      have hx : selAfterOcc f g = false := by
        cases hx : selAfterOcc f g
        · rfl
        · exact absurd (occRead_of_selAfterOcc hcar hx) hrd
      have hORfg : CExpr.OccReadS carries f ∧ CExpr.OccReadS carries g := by
        rcases hOR with h | h
        · exact absurd h hrd
        · exact h
      have hnv := nVars_comp f g
      have hnt := nTurns_comp X ws letterCup f g
      obtain ⟨⟨hlf, hrf, hof⟩, ⟨hlg, hrg, hog⟩⟩ :=
        flowHyps_split_vars (occVal := occVal) f g (.comp f g) rfl vb y hlen hr ho
      have htlf : tb + nTurns X ws letterCup f ≤ t.length := by rw [hnt] at htl; omega
      have htlg : tb + nTurns X ws letterCup f + nTurns X ws letterCup g ≤ t.length := by rw [hnt] at htl; omega
      obtain ⟨hcf, houtf⟩ := compat_of_named couponLettersL hcar hU hO hSel f ρ vb tb o σ (subAt_comp_left hsub) htf
        hV.1 hP.1 hORfg.1 hSB.1 hL.1 hσ hlf hrf hof htlf hin
      have hHf : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ f vb tb y t
          σ := ⟨hσ, hlf, hrf, hof, htlf, hcf⟩
      have Vf := flowValL_of_hyps couponLettersL y t f ρ vb tb σ htf hV.1 hHf
      have hletf := Vf.1.trans hfg
      obtain ⟨i', hpair, hmov⟩ := subAt_band hsub
      have hing : ∀ k (hk : k < (inLettersC X ws g).length), sm ((inLettersC X ws g)[k]) = false →
          NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y
            ((runSrc ws g (o + leafCount f)).getD k letDflt).1
            (movesPerm (srcMoves T code act inProgram outP X ws ρ g (vb + nVars f) y k)
              ((flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f vb tb y t σ).pos k)) := by
        intro k hk hsm
        have hkf : k < (outLettersC X ws f).length := by rw [hfg]; exact hk
        have hsmf : sm ((outLettersC X ws f)[k]) = false := by
          have : (outLettersC X ws f)[k] = (inLettersC X ws g)[k] := by simp only [hfg]
          rw [this]; exact hsm
        have h0 := houtf k hkf hsmf
        have hkt : k < (runTgt ws f o).length := by rw [length_runTgt_out X ws f o]; exact hkf
        have hks : k < (runSrc ws g (o + leafCount f)).length := by
          rw [length_runSrc, ← length_inLettersC X ws g]; exact hk
        have hst : StepJoins ws passes c₀ (.band i' k) ((runTgt ws f o).getD k letDflt).1
            ((runSrc ws g (o + leafCount f)).getD k letDflt).1 :=
          ⟨_, _, hpair, by simp [List.getD_eq_getElem?_getD, hkt], by simp [List.getD_eq_getElem?_getD, hks]⟩
        have h2 := namedAt_step h0 hst
        have e : stepPerm T code act inProgram outP X ws ρ₀ c₀ y (.band i' k) true =
            movesPerm (srcMoves T code act inProgram outP X ws ρ g (vb + nVars f) y k) := by
          simp only [stepPerm, ite_true, stepMoves, hmov]
        rw [e] at h2
        exact h2
      obtain ⟨hcg, houtg⟩ := compat_of_named couponLettersL hcar hU hO hSel g ρ (vb + nVars f)
        (tb + nTurns X ws letterCup f) (o + leafCount f) _ (subAt_comp_right hx hsub) htg hV.2 hP.2 hORfg.2 hSB.2.1
        hL.2 hletf hlg hrg hog htlg hing
      refine ⟨?_, fun k hk hsm => ?_⟩
      · have et : ((t.drop tb).take (nTurns X ws letterCup (.comp f g))).take
            (nTurns X ws letterCup f) = (t.drop tb).take (nTurns X ws letterCup f) := by rw [hnt, take_loc]
        have et2 : ((t.drop tb).take (nTurns X ws letterCup (.comp f g))).drop
            (nTurns X ws letterCup f) = (t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) := by
          rw [hnt, drop_loc]
        simp only [LiftedLetters.StrandCompatibleCL, hrd', Bool.false_eq_true, ite_false]
        rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, et, et2]
        exact ⟨hcf, hcg⟩
      · rw [flowAt_comp]
        exact houtg k hk hsm
  | .tensor f g, ρ, vb, tb, o, σ, hsub, htyp, hV, hP, hOR, hSB, hL, hσ, hlen, hr, ho, htl, hin => by
      have hnv := nVars_tensor f g
      have hnt := nTurns_tensor X ws letterCup f g
      have hn : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
      obtain ⟨⟨hlf, hrf, hof⟩, ⟨hlg, hrg, hog⟩⟩ :=
        flowHyps_split_vars (occVal := occVal) f g (.tensor f g) rfl vb y hlen hr ho
      have htlf : tb + nTurns X ws letterCup f ≤ t.length := by rw [hnt] at htl; omega
      have htlg : tb + nTurns X ws letterCup f + nTurns X ws letterCup g ≤ t.length := by rw [hnt] at htl; omega
      have hlt : TSel.letters σ = inLettersC X ws f ++ inLettersC X ws g := hσ
      have e1 : TSel.letters (σ.take (inLen ws f)) = inLettersC X ws f := by
        rw [TSel.letters_take, hlt, ← hn, List.take_left' rfl]
      have hσf : TSel.letters (T.moveSel R₀.readerCount hreaders
          (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))) = inLettersC X ws f := by
        rw [T.letters_moveSel R₀.readerCount hreaders, e1]
      have hσg : TSel.letters (σ.drop (inLen ws f)) = inLettersC X ws g := by
        rw [TSel.letters_drop, hlt, ← hn, List.drop_left' rfl]
      have hlfs := length_runSrc (R := R₀) ws f o
      have hinf : ∀ k (hk : k < (inLettersC X ws f).length), sm ((inLettersC X ws f)[k]) = false →
          NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y ((runSrc ws f o).getD k letDflt).1
            (movesPerm (srcMoves T code act inProgram outP X ws (permLift (outP g) ρ) f vb y k)
              ((T.moveSel R₀.readerCount hreaders
                (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
                (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))).pos k)) := by
        intro k hk hsm
        have hk1 : k < inLen ws f := by rw [← hn]; exact hk
        have hkt : k < (inLettersC X ws (CExpr.tensor (S := R₀.signature) f g)).length := by
          simp only [inLettersC, List.length_append]; omega
        have hsmt : sm ((inLettersC X ws (CExpr.tensor (S := R₀.signature) f g))[k]) = false := by
          have : (inLettersC X ws (CExpr.tensor (S := R₀.signature) f g))[k] = (inLettersC X ws f)[k] := by
            simp only [inLettersC]; rw [List.getElem_append_left hk]
          rw [this]; exact hsm
        have h0 := hin k hkt hsmt
        have hg : (runSrc ws (.tensor f g) o).getD k letDflt = (runSrc ws f o).getD k letDflt := by
          simp only [runSrc, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by omega)]
        rw [hg, movesPerm_srcMoves_tensor T code act inProgram outP X ws ρ f g vb y k hk1, Equiv.Perm.mul_apply] at h0
        rw [pos_moveSel_armMove ρ f g vb y σ e1 k hk1]
        exact h0
      have hing : ∀ k (hk : k < (inLettersC X ws g).length), sm ((inLettersC X ws g)[k]) = false →
          NamedAt T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y
            ((runSrc ws g (o + leafCount f)).getD k letDflt).1
            (movesPerm (srcMoves T code act inProgram outP X ws ρ g (vb + nVars f) y k) (TSel.pos (σ.drop (inLen ws f)) k)) := by
        intro k hk hsm
        have hkt : inLen ws f + k < (inLettersC X ws (CExpr.tensor (S := R₀.signature) f g)).length := by
          simp only [inLettersC, List.length_append]; omega
        have hsmt : sm ((inLettersC X ws (CExpr.tensor (S := R₀.signature) f g))[inLen ws f + k]) = false := by
          have : (inLettersC X ws (CExpr.tensor (S := R₀.signature) f g))[inLen ws f + k] =
              (inLettersC X ws g)[k] := by
            simp only [inLettersC]; rw [List.getElem_append_right (by omega)]; congr 1; omega
          rw [this]; exact hsm
        have h0 := hin (inLen ws f + k) hkt hsmt
        have hg : (runSrc ws (.tensor f g) o).getD (inLen ws f + k) letDflt =
            (runSrc ws g (o + leafCount f)).getD k letDflt := by
          simp only [runSrc, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega), hlfs, Nat.add_sub_cancel_left]
        have hp : TSel.pos (σ.drop (inLen ws f)) k = σ.pos (inLen ws f + k) := by
          rw [← posOf_eq_pos, SymPlGH.Evaluation.Odd.Record.posOf_drop', posOf_eq_pos]
        have hs : srcMoves T code act inProgram outP X ws ρ (.tensor f g) vb y (inLen ws f + k) =
            srcMoves T code act inProgram outP X ws ρ g (vb + nVars f) y k := by
          simp only [srcMoves, show ¬ (inLen ws f + k < inLen ws f) by omega, ite_false, Nat.add_sub_cancel_left]
        rw [hg, hs] at h0
        rw [hp]
        exact h0
      obtain ⟨hcf, houtf⟩ := compat_of_named couponLettersL hcar hU hO hSel f (permLift (outP g) ρ) vb tb o _
        (subAt_tensor_left hsub) htyp.1 hV.1 hP.1 hOR.1 hSB.1 hL.1 hσf hlf hrf hof htlf hinf
      obtain ⟨hcg, houtg⟩ := compat_of_named couponLettersL hcar hU hO hSel g ρ (vb + nVars f)
        (tb + nTurns X ws letterCup f) (o + leafCount f) _ (subAt_tensor_right hsub) htyp.2 hV.2 hP.2 hOR.2 hSB.2
        hL.2 hσg hlg hrg hog htlg hing
      refine ⟨?_, fun k hk hsm => ?_⟩
      · have et : ((t.drop tb).take (nTurns X ws letterCup (.tensor f g))).take
            (nTurns X ws letterCup f) = (t.drop tb).take (nTurns X ws letterCup f) := by rw [hnt, take_loc]
        have et2 : ((t.drop tb).take (nTurns X ws letterCup (.tensor f g))).drop
            (nTurns X ws letterCup f) = (t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) := by
          rw [hnt, drop_loc]
        simp only [LiftedLetters.StrandCompatibleCL]
        rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, et, et2]
        exact ⟨hcf, hcg⟩
      · have hHf : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal
            (permLift (outP g) ρ) f vb tb y t _ := ⟨hσf, hlf, hrf, hof, htlf, hcf⟩
        have Vf := flowValL_of_hyps couponLettersL y t f _ vb tb _ htyp.1 hV.1 hHf
        have hlenf : (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF (permLift (outP g) ρ) f vb tb
            y t (T.moveSel R₀.readerCount hreaders
              (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
              (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f)))).length =
            (outLettersC X ws f).length := by
          have := congrArg List.length Vf.1
          simpa [TSel.letters] using this
        have hlft := length_runTgt_out X ws f o
        rw [flowAt_tensor, pos_append_of _ _ hlenf k]
        by_cases h1 : k < (outLettersC X ws f).length
        · rw [if_pos h1]
          have hsmf : sm ((outLettersC X ws f)[k]) = false := by
            have : (outLettersC X ws (CExpr.tensor (S := R₀.signature) f g))[k] = (outLettersC X ws f)[k] := by
              simp only [outLettersC]; rw [List.getElem_append_left h1]
            rw [← this]; exact hsm
          have hg : (runTgt ws (.tensor f g) o).getD k letDflt = (runTgt ws f o).getD k letDflt := by
            simp only [runTgt, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by omega)]
          rw [hg]
          exact houtf k h1 hsmf
        · rw [if_neg h1]
          have hk' : k < (outLettersC X ws f).length + (outLettersC X ws g).length := by
            simpa [outLettersC] using hk
          have hk2 : k - (outLettersC X ws f).length < (outLettersC X ws g).length := by omega
          have hsmg : sm ((outLettersC X ws g)[k - (outLettersC X ws f).length]) = false := by
            have : (outLettersC X ws (CExpr.tensor (S := R₀.signature) f g))[k] =
                (outLettersC X ws g)[k - (outLettersC X ws f).length] := by
              simp only [outLettersC]; rw [List.getElem_append_right (by omega)]
            rw [← this]; exact hsm
          have hg : (runTgt ws (.tensor f g) o).getD k letDflt =
              (runTgt ws g (o + leafCount f)).getD (k - (outLettersC X ws f).length) letDflt := by
            simp only [runTgt, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by omega), hlft]
          rw [hg]
          exact houtg _ hk2 hsmg

end Main

section Agree

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {sm : Fin R₀.letters → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d}
  {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature}
  {ws : WordProgram} {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {c₀ : CExpr R₀.signature} {ρ₀ : H} {y : List (Fin d)}

/-- **A text variable is read at one letter.** -/
theorem varLetters_letter_eq {n : ℕ} {S : CouponSignature n} :
    ∀ (c : CExpr S) (vb o : ℕ) (x x' : ℕ × ℕ) (v : ℕ), (x, v) ∈ varLetters c vb o → (x', v) ∈ varLetters c vb o →
      x = x'
  | .comp f g, vb, o, x, x', v, h, h' => by
      simp only [varLetters, List.mem_append] at h h'
      rcases h with h | h <;> rcases h' with h' | h'
      · exact varLetters_letter_eq f vb o x x' v h h'
      · have := varLetters_bound f vb o x v h; have := varLetters_bound g _ _ x' v h'; omega
      · have := varLetters_bound f vb o x' v h'; have := varLetters_bound g _ _ x v h; omega
      · exact varLetters_letter_eq g _ _ x x' v h h'
  | .tensor f g, vb, o, x, x', v, h, h' => by
      simp only [varLetters, List.mem_append] at h h'
      rcases h with h | h <;> rcases h' with h' | h'
      · exact varLetters_letter_eq f vb o x x' v h h'
      · have := varLetters_bound f vb o x v h; have := varLetters_bound g _ _ x' v h'; omega
      · have := varLetters_bound f vb o x' v h'; have := varLetters_bound g _ _ x v h; omega
      · exact varLetters_letter_eq g _ _ x x' v h h'
  | .read _, vb, o, x, x', v, h, h' => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h h'
      rw [h.1, h'.1]
  | .select ls, vb, o, x, x', v, h, h' => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h h'
      obtain ⟨j, hj, rfl, e⟩ := h
      obtain ⟨j', hj', rfl, e'⟩ := h'
      have : j = j' := by omega
      rw [this]
  | .occ _, _, _, _, _, _, h, _ => by simp [varLetters] at h
  | .identity _, _, _, _, _, _, h, _ => by simp [varLetters] at h
  | .cup _, _, _, _, _, _, h, _ => by simp [varLetters] at h
  | .cap _, _, _, _, _, _, h, _ => by simp [varLetters] at h
  | .table _ _ _, _, _, _, _, _, h, _ => by simp [varLetters] at h

/-- **The gate gives one name to a letter**: when every reader carries the name of its run (`ReadersNamedS`) along
chains from the starts (`ReaderChainsOKS`), two readers joined by a chain have one start, and two chains from the
letter of a start to one letter move positions alike, any two names of one letter agree. -/
theorem namesAgree_of_readersNamed (W : ℕ → ℕ × List (Option FlowStep × Bool))
    (hW : ReaderChainsOKS sm X ws letterCup passes tabTurns c₀ W)
    (hg : ReadersNamedS T code act inProgram outP X ws ρ₀ c₀ W y)
    (hst : ∀ x x' v v' p, (x, v) ∈ varLetters c₀ 0 0 → (x', v') ∈ varLetters c₀ 0 0 →
      LetterChainS sm X ws letterCup passes tabTurns c₀ x p x' → (W v).1 = (W v').1)
    (hpi : ∀ v xs x p q, (∃ x', (x', v) ∈ varLetters c₀ 0 0) → (xs, (W v).1) ∈ varLetters c₀ 0 0 →
      LetterChainS sm X ws letterCup passes tabTurns c₀ xs p x →
      LetterChainS sm X ws letterCup passes tabTurns c₀ xs q x →
      chainTransportS T code act inProgram outP X ws ρ₀ c₀ y p = chainTransportS T code act inProgram outP X ws ρ₀ c₀ y q) :
    NamesAgree T sm code act inProgram outP X ws letterCup passes tabTurns c₀ ρ₀ y := by
  rintro x v v' ⟨x₀, v₀, p, h0, hp, rfl⟩ ⟨x₁, v₁, q, h1, hq, rfl⟩
  have hv₀ : ∃ x', (x', v₀) ∈ varLetters c₀ 0 0 := ⟨x₀, h0⟩
  have hv₁ : ∃ x', (x', v₁) ∈ varLetters c₀ 0 0 := ⟨x₁, h1⟩
  obtain ⟨a₀, b₀, ha₀, hc₀, hb₀⟩ := hW v₀ hv₀
  obtain ⟨a₁, b₁, ha₁, hc₁, hb₁⟩ := hW v₁ hv₁
  have eb₀ := varLetters_letter_eq c₀ 0 0 _ _ v₀ hb₀ h0
  have eb₁ := varLetters_letter_eq c₀ 0 0 _ _ v₁ hb₁ h1
  subst eb₀ eb₁
  have hs : (W v₀).1 = (W v₁).1 :=
    hst _ _ v₀ v₁ (p ++ revStepsS q) hb₀ hb₁
      (letterChainS_append sm X ws letterCup passes tabTurns c₀ p _ _ x _ hp
        (letterChainS_rev X ws sm letterCup tabTurns q _ _ hq))
  rw [hs] at ha₀
  have ea := varLetters_letter_eq c₀ 0 0 _ _ _ ha₀ ha₁
  subst ea
  have c0 := letterChainS_append sm X ws letterCup passes tabTurns c₀ _ _ _ _ x hc₀ hp
  have c1 := letterChainS_append sm X ws letterCup passes tabTurns c₀ _ _ _ _ x hc₁ hq
  have e := hpi v₁ _ x _ _ hv₁ ha₁ c0 c1
  rw [hg v₀ hv₀, hg v₁ hv₁, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← chainTransportS_append,
    ← chainTransportS_append, e, hs]

end Agree

section Root

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool} {isStrip : ℕ → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {sm : Fin R₀.letters → Bool}

/-- **The gate of the carried positions gives a compatible reading** (Lemmas 14.46 and
14.47): for a closed compressed expression typed by letters, whose tables have their values and pass their
letters, whose occurrences are read at their outputs (none carries positions), blind to the summed letters, whose free
selections read at most one letter, with the hypotheses of the tests of its leaves, at a text tuple in range and a turn
tuple of the right length whose slots are names of the letters carrying them, when every reader carries the name of
its run along chains from one start per class of chains, and chains from a start move positions alike, the turn tuple
is compatible with the text tuple at the lift `ρ`. -/
theorem compatible_of_readersNamed (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hcar : ∀ k, carries k = false) (c : CExpr R₀.signature) (htyp : LetTyped X ws c)
    (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c) (hOR : CExpr.OccReadS carries c)
    (hSB : CExpr.SumBlindC X ws carries isStrip sm c) (hin : inLettersC X ws c = []) (ρ : H) (y t : List (Fin d))
    (hy : ReadsRange c y) (ht : t.length = (wordCoords ws X (turnCoords X letterCup ws) c).length)
    (hSel : ∀ o ls, (o, CExpr.select ls) ∈ freeSelects c 0 → ls.length ≤ 1)
    (hL : LeafHypsC T sm code act inProgram outP X ws letterCup passes tabTurns tabC c ρ y t c ρ 0 0)
    (hO : TurnsNamed T sm code act inProgram outP X ws letterCup passes tabTurns c ρ y t)
    (W : ℕ → ℕ × List (Option FlowStep × Bool)) (hW : ReaderChainsOKS sm X ws letterCup passes tabTurns c W)
    (hg : ReadersNamedS T code act inProgram outP X ws ρ c W y)
    (hst : ∀ x x' v v' p, (x, v) ∈ varLetters c 0 0 → (x', v') ∈ varLetters c 0 0 →
      LetterChainS sm X ws letterCup passes tabTurns c x p x' → (W v).1 = (W v').1)
    (hpi : ∀ v xs x p q, (∃ x', (x', v) ∈ varLetters c 0 0) → (xs, (W v).1) ∈ varLetters c 0 0 →
      LetterChainS sm X ws letterCup passes tabTurns c xs p x →
      LetterChainS sm X ws letterCup passes tabTurns c xs q x →
      chainTransportS T code act inProgram outP X ws ρ c y p = chainTransportS T code act inProgram outP X ws ρ c y q) :
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [] := by
  have ht' : t.length = nTurns X ws letterCup c := ht
  have hU := namesAgree_of_readersNamed W hW hg hst hpi
  let occVal : ℕ → Fin d := fun i => y.getD i (code 1)
  have hyl : (y.drop 0).take (nVars c) = y := by rw [List.drop_zero, ← hy.1, List.take_length]
  have htl : (t.drop 0).take (nTurns X ws letterCup c) = t := by
    rw [List.drop_zero, ← ht', List.take_length]
  have hr0 : ∀ i a, (CExpr.varKinds c)[i]? = some (some a) → slotVal y (0 + i) < R₀.readerCount a := by
    intro i a hi
    have := hy.2 i a hi
    simpa [slotVal] using this
  have ho0 : ∀ i, (CExpr.varKinds c)[i]? = some none → y[0 + i]? = some (occVal (0 + i)) := by
    intro i hi
    have hil : i < y.length := by
      rw [hy.1]
      exact (List.getElem?_eq_some_iff.mp hi).1
    simp only [Nat.zero_add, occVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
  obtain ⟨h, -⟩ := compat_of_named (occVal := occVal) (tabOrig := tabOrig) (tabSteps := tabSteps)
    (isStrip := isStrip) couponLettersL hcar hU hO hSel c ρ 0 0 0 [] subAt_root htyp hV hP hOR hSB hL
    (by rw [hin]; rfl) (by rw [hy.1]; omega) hr0 ho0 (by rw [ht']; omega)
    (fun k hk => by rw [hin] at hk; exact absurd hk (by simp))
  rwa [hyl, htl] at h

end Root

section Bound

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {sm : Fin R₀.letters → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d}
  {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature}
  {ws : WordProgram} {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- A bijection of the naturals keeping the numbers below `N` below `N`, and its inverse. -/
theorem perm_inv_lt {N : ℕ} (f : Equiv.Perm ℕ) (hf : ∀ n < N, f n < N) : ∀ n < N, f⁻¹ n < N := by
  let g : Fin N → Fin N := fun m => ⟨f m, hf m m.isLt⟩
  have hg : Function.Injective g := fun a b h => Fin.ext (f.injective (congrArg Fin.val h))
  have hs := Finite.injective_iff_surjective.mp hg
  intro n hn
  obtain ⟨m, hm⟩ := hs ⟨n, hn⟩
  have : f m = n := congrArg Fin.val hm
  rw [← this, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  exact m.isLt

theorem movesPerm_lt (hrT : ∀ a, RT.readerCount a ≤ d) :
    ∀ (ms : List (RT.Perms × Option (Fin RT.letters))) (v : ℕ), v < d → movesPerm ms v < d
  | [], v, hv => hv
  | m :: ms, v, hv => by
      simp only [movesPerm, Equiv.Perm.mul_apply]
      refine movesPerm_lt hrT ms _ ?_
      rcases m with ⟨h, _ | a⟩
      · exact hv
      · show RT.moveAt h a v < d
        unfold RecordDatum.moveAt
        split_ifs with hn
        · exact lt_of_lt_of_le (Fin.isLt _) (hrT a)
        · exact hv

/-- **A move along a chain keeps the numbers below the bound of the readers** of the typed letters. -/
theorem chainTransportS_lt (hrT : ∀ a, RT.readerCount a ≤ d) (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) :
    ∀ (s : List (Option FlowStep × Bool)) (v : ℕ), v < d →
      chainTransportS T code act inProgram outP X ws ρ c y s v < d
  | [], v, hv => hv
  | (none, _) :: rest, v, hv => chainTransportS_lt hrT ρ c y rest v hv
  | (some st, dir) :: rest, v, hv => by
      simp only [chainTransportS, Equiv.Perm.mul_apply]
      refine chainTransportS_lt hrT ρ c y rest _ ?_
      unfold stepPerm
      split_ifs
      · exact movesPerm_lt hrT _ v hv
      · exact perm_inv_lt _ (movesPerm_lt hrT _) v hv

/-- **The turn slots of the flow of chains are names of the letters carrying them**: when the turn tuple is the flow
`flowTurnsS Ch y` of a family of chains, every letter read unsummed carrying a turn coordinate `k` carries it within
the turn coordinates, and is reached from the start of `Ch k` by a chain moving as `Ch k` does. -/
theorem turnsNamed_of_flowTurnsS (hrT : ∀ a, RT.readerCount a ≤ d) (ρ : H) (c : CExpr R₀.signature)
    (Ch : ℕ → ℕ × List (Option FlowStep × Bool)) (y t : List (Fin d))
    (ht : t = flowTurnsS T code act inProgram outP X ws letterCup ρ c Ch y)
    (hk : ∀ x k, (x, k) ∈ turnLetters X ws letterCup tabTurns c 0 0 → CarrierAt X ws letterCup c x →
      k < nTurns X ws letterCup c)
    (hCh : ∀ x k, (x, k) ∈ turnLetters X ws letterCup tabTurns c 0 0 → CarrierAt X ws letterCup c x →
      ∃ x₀ s, (x₀, (Ch k).1) ∈ varLetters c 0 0 ∧ LetterChainS sm X ws letterCup passes tabTurns c x₀ s x ∧
        chainTransportS T code act inProgram outP X ws ρ c y s = chainTransportS T code act inProgram outP X ws ρ c y (Ch k).2) :
    TurnsNamed T sm code act inProgram outP X ws letterCup passes tabTurns c ρ y t := by
  intro x k hx hu
  have hkn := hk x k hx hu
  obtain ⟨x₀, s, h0, hs, he⟩ := hCh x k hx hu
  refine ⟨x₀, (Ch k).1, s, h0, hs, ?_⟩
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact (code 1).elim0
  have hlt : chainTransportS T code act inProgram outP X ws ρ c y (Ch k).2 (slotVal y (Ch k).1) < d := by
    refine chainTransportS_lt hrT ρ c y _ _ ?_
    unfold slotVal
    cases h : y[(Ch k).1]? with
    | none => simpa using hd
    | some a => simpa using a.isLt
  rw [he, ht]
  have e : slotVal (flowTurnsS T code act inProgram outP X ws letterCup ρ c Ch y) k =
      chainTransportS T code act inProgram outP X ws ρ c y (Ch k).2 (slotVal y (Ch k).1) % d := by
    simp only [flowTurnsS, hd, ↓reduceDIte]
    unfold slotVal
    rw [List.getElem?_map, List.getElem?_range hkn]
    rfl
  rw [e]
  exact Nat.mod_eq_of_lt hlt

end Bound

end SymPlGH.Paper.Section14Record
