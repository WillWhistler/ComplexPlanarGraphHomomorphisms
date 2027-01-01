module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexPlaces

/-!
# The halves of the cups at the gaps of the cleared tree (Theorem 14.10, Lemma 14.23)

The atoms with stacks of the cleared tree have every cup at its gap, with the near sides of its stack on both halves
(`PCupped`, `RTree.pcupped_midP`). So in its contour with the atoms of its tokens, a first half of a cup ends an item
followed by the gap and an item that starts with the second half (`hubTok_cupA`), and a second half of a cup starts an
item after an item ending with the first half and the gap (`hubTok_cupB`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **Atoms with stacks with every cup at its gap**, both halves with the same stack. -/
inductive PCupped : List PAtom → Prop
  | nil : PCupped []
  | old (it : RItem) (inv : Bool) (A : List PAtom) : PCupped A → PCupped (.old it inv :: A)
  | corner (c : ℕ) (A : List PAtom) : PCupped A → PCupped (.corner c :: A)
  | gapNone (A : List PAtom) : PCupped A → PCupped (.gapM none :: A)
  | cup (P : ℕ) (S : List CAtom) (A : List PAtom) : PCupped A →
      PCupped (.cupA P S :: .gapM (some P) :: .cupB P S :: A)

theorem PCupped.append : ∀ {A B : List PAtom}, PCupped A → PCupped B → PCupped (A ++ B)
  | _, _, .nil, h => h
  | _, _, .old it inv A h₁, h => .old it inv _ (h₁.append h)
  | _, _, .corner c A h₁, h => .corner c _ (h₁.append h)
  | _, _, .gapNone A h₁, h => .gapNone _ (h₁.append h)
  | _, _, .cup P S A h₁, h => .cup P S _ (h₁.append h)

mutual
theorem RTree.pcupped_midP : ∀ (S : List CAtom) (acc : Option ℕ) (t : RTree) (s : BState),
    PCupped (t.midP S acc s)
  | _, _, .equality .nil, _ => .nil
  | S, acc, .equality (.cons t rest), s => by rw [RTree.midP]; exact RForest.pcupped_midP S acc (.cons t rest) s
  | S, acc, .crossing key p inv c, s => by
    rw [RTree.midP]
    exact .old _ _ _ ((RTree.pcupped_midP _ _ c _).append (.old _ _ _ .nil))
  | _, _, .readout _ _ _ _, _ => .old _ _ _ .nil
  | _, _, .corner _, _ => .corner _ _ .nil

theorem RForest.pcupped_midP : ∀ (S : List CAtom) (acc : Option ℕ) (cs : RForest) (s : BState),
    PCupped (cs.midP S acc s)
  | _, _, .nil, _ => .nil
  | S, acc, .cons t .nil, s => by rw [RForest.midP]; exact RTree.pcupped_midP S acc t s
  | S, acc, .cons t (.cons t' rest), s => by
    rw [RForest.midP]
    refine ((RTree.pcupped_midP S acc t s).append ?_).append (RForest.pcupped_midP S acc _ _)
    cases acc with
    | none => exact .gapNone _ .nil
    | some P => exact .cup P S _ .nil
end

/-- **After a first half of a cup come the gap and the second half.** -/
theorem PCupped.after_cupA {L : List PAtom} (h : PCupped L) : ∀ (U V : List PAtom) (P : ℕ) (S : List CAtom),
    L = U ++ PAtom.cupA P S :: V → ∃ V', V = PAtom.gapM (some P) :: PAtom.cupB P S :: V' := by
  induction h with
  | nil => intro U V P S e; cases U <;> simp at e
  | old it inv A _ ih =>
    intro U V P S e
    rcases U with _ | ⟨u, U⟩
    · simp at e
    · simp only [List.cons_append, List.cons.injEq] at e; exact ih U V P S e.2
  | corner c A _ ih =>
    intro U V P S e
    rcases U with _ | ⟨u, U⟩
    · simp at e
    · simp only [List.cons_append, List.cons.injEq] at e; exact ih U V P S e.2
  | gapNone A _ ih =>
    intro U V P S e
    rcases U with _ | ⟨u, U⟩
    · simp at e
    · simp only [List.cons_append, List.cons.injEq] at e; exact ih U V P S e.2
  | cup P' S' A _ ih =>
    intro U V P S e
    rcases U with _ | ⟨u₁, _ | ⟨u₂, _ | ⟨u₃, U⟩⟩⟩
    · simp only [List.nil_append, List.cons.injEq, PAtom.cupA.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      exact ⟨A, rfl⟩
    · simp at e
    · simp at e
    · simp only [List.cons_append, List.cons.injEq] at e; exact ih U V P S e.2.2.2

/-- **Before a second half of a cup come the first half and the gap.** -/
theorem PCupped.before_cupB {L : List PAtom} (h : PCupped L) : ∀ (U V : List PAtom) (P : ℕ) (S : List CAtom),
    L = U ++ PAtom.cupB P S :: V → ∃ U', U = U' ++ [PAtom.cupA P S, PAtom.gapM (some P)] := by
  induction h with
  | nil => intro U V P S e; cases U <;> simp at e
  | old it inv A _ ih =>
    intro U V P S e
    rcases U with _ | ⟨u, U⟩
    · simp at e
    · simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨U', rfl⟩ := ih U V P S e.2
      exact ⟨u :: U', by simp⟩
  | corner c A _ ih =>
    intro U V P S e
    rcases U with _ | ⟨u, U⟩
    · simp at e
    · simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨U', rfl⟩ := ih U V P S e.2
      exact ⟨u :: U', by simp⟩
  | gapNone A _ ih =>
    intro U V P S e
    rcases U with _ | ⟨u, U⟩
    · simp at e
    · simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨U', rfl⟩ := ih U V P S e.2
      exact ⟨u :: U', by simp⟩
  | cup P' S' A _ ih =>
    intro U V P S e
    rcases U with _ | ⟨u₁, _ | ⟨u₂, _ | ⟨u₃, U⟩⟩⟩
    · simp at e
    · simp at e
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, PAtom.cupB.injEq] at e
      obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, -⟩ := e
      exact ⟨[], rfl⟩
    · simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨U', rfl⟩ := ih U V P S e.2.2.2
      exact ⟨u₁ :: u₂ :: u₃ :: U', by simp⟩

/-- **The shape of a token of a contour with atoms**: a gap, a corner, or an item with letter atoms, at least one. -/
def TokForm (tk : CTok × List PAtom) : Prop :=
  (∃ g, tk = (CTok.gap g, [PAtom.gapM g])) ∨ (∃ c, tk = (CTok.corner c, [PAtom.corner c])) ∨
    ∃ it, tk.1 = CTok.item it ∧ tk.2 ≠ [] ∧ ∀ a ∈ tk.2, a.erase.IsLetter

theorem gapM_not_letter {g : Option ℕ} : ¬ (PAtom.gapM g).erase.IsLetter := by simp [PAtom.erase, CAtom.IsLetter]

/-- **A first half of a cup in a contour of tokens** ends an item, followed by the gap and an item starting with the
second half. -/
theorem toks_cupA {T : List (CTok × List PAtom)} (hT : ∀ tk ∈ T, TokForm tk) (hc : PCupped (T.flatMap Prod.snd))
    {pre post : List (CTok × List PAtom)} {itA : RItem} {X Y : List PAtom} {P : ℕ} {S : List CAtom}
    (e : T = pre ++ (CTok.item itA, X ++ PAtom.cupA P S :: Y) :: post) :
    Y = [] ∧ ∃ itB B post', post = (CTok.gap (some P), [PAtom.gapM (some P)]) ::
      (CTok.item itB, PAtom.cupB P S :: B) :: post' := by
  have hfl : T.flatMap Prod.snd = (pre.flatMap Prod.snd ++ X) ++ PAtom.cupA P S :: (Y ++ post.flatMap Prod.snd) := by
    rw [e]; simp
  obtain ⟨V', hV⟩ := hc.after_cupA _ _ P S hfl
  have hletA : ∀ a ∈ X ++ PAtom.cupA P S :: Y, a.erase.IsLetter := by
    rcases hT (CTok.item itA, X ++ PAtom.cupA P S :: Y) (by rw [e]; simp) with ⟨g, h⟩ | ⟨c, h⟩ | ⟨it, -, -, h⟩
    · simp at h
    · simp at h
    · exact h
  have hY : Y = [] := by
    rcases Y with _ | ⟨y, Y⟩
    · rfl
    · simp only [List.cons_append, List.cons.injEq] at hV
      exact absurd (hletA y (by simp)) (hV.1 ▸ gapM_not_letter)
  subst hY
  refine ⟨rfl, ?_⟩
  simp only [List.nil_append] at hV
  have hpost : ∀ tk ∈ post, TokForm tk := fun tk h => hT tk (by rw [e]; simp [h])
  rcases post with _ | ⟨t₂, post₂⟩
  · simp at hV
  · rcases hpost t₂ List.mem_cons_self with ⟨g, rfl⟩ | ⟨c, rfl⟩ | ⟨it, h₁, hne, hl⟩
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, PAtom.gapM.injEq] at hV
      obtain ⟨rfl, hV⟩ := hV
      have hpost₂ : ∀ tk ∈ post₂, TokForm tk := fun tk h => hpost tk (List.mem_cons_of_mem _ h)
      rcases post₂ with _ | ⟨t₃, post₃⟩
      · simp at hV
      · rcases hpost₂ t₃ List.mem_cons_self with ⟨g', rfl⟩ | ⟨c', rfl⟩ | ⟨it', h₁', hne', hl'⟩
        · simp at hV
        · simp at hV
        · obtain ⟨t, C⟩ := t₃
          simp only at h₁'; subst h₁'
          rcases C with _ | ⟨c₀, C⟩
          · exact absurd rfl hne'
          · simp only [List.flatMap_cons, List.cons_append, List.cons.injEq] at hV
            obtain ⟨rfl, -⟩ := hV
            exact ⟨it', C, post₃, rfl⟩
    · simp at hV
    · obtain ⟨t, C⟩ := t₂
      rcases C with _ | ⟨c₀, C⟩
      · exact absurd rfl hne
      · simp only [List.flatMap_cons, List.cons_append, List.cons.injEq] at hV
        exact absurd (hl c₀ (by simp)) (hV.1 ▸ gapM_not_letter)

theorem eq_nil_or_snoc {α : Type} (l : List α) : l = [] ∨ ∃ L b, l = L ++ [b] := by
  rcases List.eq_nil_or_concat l with h | ⟨L, b, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨L, b, by simpa using h⟩

theorem snoc_inj {α : Type} {L M : List α} {a b : α} (h : L ++ [a] = M ++ [b]) : L = M ∧ a = b := by
  obtain ⟨h₁, h₂⟩ := List.append_inj' h rfl
  exact ⟨h₁, by simpa using h₂⟩

/-- **A second half of a cup in a contour of tokens** starts an item, after an item ending with the first half and the
gap. -/
theorem toks_cupB {T : List (CTok × List PAtom)} (hT : ∀ tk ∈ T, TokForm tk) (hc : PCupped (T.flatMap Prod.snd))
    {pre post : List (CTok × List PAtom)} {itB : RItem} {X Y : List PAtom} {P : ℕ} {S : List CAtom}
    (e : T = pre ++ (CTok.item itB, X ++ PAtom.cupB P S :: Y) :: post) :
    X = [] ∧ ∃ itA A pre', pre = pre' ++ [(CTok.item itA, A ++ [PAtom.cupA P S]),
      (CTok.gap (some P), [PAtom.gapM (some P)])] := by
  have hfl : T.flatMap Prod.snd = (pre.flatMap Prod.snd ++ X) ++ PAtom.cupB P S :: (Y ++ post.flatMap Prod.snd) := by
    rw [e]; simp
  obtain ⟨U', hU⟩ := hc.before_cupB _ _ P S hfl
  have hletB : ∀ a ∈ X ++ PAtom.cupB P S :: Y, a.erase.IsLetter := by
    rcases hT (CTok.item itB, X ++ PAtom.cupB P S :: Y) (by rw [e]; simp) with ⟨g, h⟩ | ⟨c, h⟩ | ⟨it, -, -, h⟩
    · simp at h
    · simp at h
    · exact h
  have hU' : pre.flatMap Prod.snd ++ X = (U' ++ [PAtom.cupA P S]) ++ [PAtom.gapM (some P)] := by
    rw [hU]; simp
  have hX : X = [] := by
    rcases eq_nil_or_snoc X with h | ⟨X', x, rfl⟩
    · exact h
    · rw [← List.append_assoc] at hU'
      obtain ⟨-, rfl⟩ := snoc_inj hU'
      exact absurd (hletB (PAtom.gapM (some P)) (by simp)) gapM_not_letter
  subst hX
  refine ⟨rfl, ?_⟩
  rw [List.append_nil] at hU'
  have hpre : ∀ tk ∈ pre, TokForm tk := fun tk h => hT tk (by rw [e]; simp [h])
  rcases eq_nil_or_snoc pre with h | ⟨pre₁, t, rfl⟩
  · subst h; simp at hU'
  · have hpre₁ : ∀ tk ∈ pre₁, TokForm tk := fun tk h => hpre tk (by simp [h])
    rcases hpre t (by simp) with ⟨g, rfl⟩ | ⟨c, rfl⟩ | ⟨it, h₁, hne, hl⟩
    · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hU'
      obtain ⟨hU'', hg⟩ := snoc_inj hU'
      cases hg
      rcases eq_nil_or_snoc pre₁ with h | ⟨pre₂, t', rfl⟩
      · subst h; simp at hU''
      · rcases hpre₁ t' (by simp) with ⟨g', rfl⟩ | ⟨c', rfl⟩ | ⟨it', h₁', hne', hl'⟩
        · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hU''
          obtain ⟨-, h⟩ := snoc_inj hU''; cases h
        · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hU''
          obtain ⟨-, h⟩ := snoc_inj hU''; cases h
        · obtain ⟨t₀, C⟩ := t'
          simp only at h₁'; subst h₁'
          rcases eq_nil_or_snoc C with hC | ⟨C', c₀, rfl⟩
          · exact absurd hC hne'
          · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              ← List.append_assoc] at hU''
            obtain ⟨-, rfl⟩ := snoc_inj hU''
            exact ⟨it', C', pre₂, by simp⟩
    · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hU'
      obtain ⟨-, h⟩ := snoc_inj hU'; cases h
    · obtain ⟨t₀, C⟩ := t
      rcases eq_nil_or_snoc C with hC | ⟨C', c₀, rfl⟩
      · exact absurd hC hne
      · simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          ← List.append_assoc] at hU'
        obtain ⟨-, rfl⟩ := snoc_inj hU'
        exact absurd (hl (PAtom.gapM (some P)) (by simp)) gapM_not_letter

/-- **An entry of a list spelled by parts** lies in one part. -/
theorem flatMap_occ {α β : Type} (g : α → List β) : ∀ (L : List α) (P Q : List β) (t : β),
    L.flatMap g = P ++ t :: Q → ∃ Lp q Ls a b, L = Lp ++ q :: Ls ∧ g q = a ++ t :: b ∧
      P = Lp.flatMap g ++ a ∧ Q = b ++ Ls.flatMap g
  | [], P, Q, t, h => by cases P <;> simp at h
  | q :: L, P, Q, t, h => by
    rw [List.flatMap_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', rfl, h₂⟩ | ⟨c', h₁, h₂⟩
    · obtain ⟨Lp, q', Ls, a, b, rfl, hq, rfl, rfl⟩ := flatMap_occ g L a' Q t h₂
      exact ⟨q :: Lp, q', Ls, a, b, rfl, hq, by simp, rfl⟩
    · rcases c' with _ | ⟨c, c'⟩
      · simp only [List.append_nil] at h₁
        simp only [List.nil_append] at h₂
        rcases L with _ | ⟨q₂, L⟩
        · simp at h₂
        · obtain ⟨Lp, q', Ls, a, b, e, hq, hP, hQ⟩ := flatMap_occ g (q₂ :: L) [] Q t (by simpa using h₂.symm)
          exact ⟨q :: Lp, q', Ls, a, b, by simp [e], hq, by simp [hP, h₁], hQ⟩
      · simp only [List.cons_append, List.cons.injEq] at h₂
        obtain ⟨rfl, rfl⟩ := h₂
        exact ⟨[], q, L, P, c', rfl, h₁, by simp, rfl⟩

section Hub

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
  {ws : WordProgram} (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

theorem hubTok_form : ∀ tk ∈ r.hubTok x, TokForm tk := by
  intro tk htk
  rcases hubTok_shape hs hS hd htk with h | h | ⟨it, h₁, h₂, h₃, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨it, h₁, h₂, h₃⟩)

theorem hubTok_pcupped : PCupped ((r.hubTok x).flatMap Prod.snd) := by
  rw [hubTok_atoms hs hS hd]; exact RTree.pcupped_midP _ _ _ _

omit hs hS hd in
/-- **A token of a slot carrying a half of a cup** stands in the sector of the cleared tree that the slot reads. -/
theorem slotTok_cup_piece {n : ℕ} {q : (ℕ × ℕ) × List RItem} {a b : List (CTok × List PAtom)}
    {tk : CTok × List PAtom} (hq : r.slotTok x n q = a ++ tk :: b) (hcup : ∀ it inv, tk.2 ≠ [PAtom.old it inv]) :
    ∃ j before after sp, (r.hubSecTok x).getD j [] = sp ++ tk :: b ∧ (∃ a₀, a = a₀ ++ sp) ∧
      r.hubTok x = before ++ (sp ++ tk :: b) ++ after ∧ (∀ c ∈ after.head?, c.1.isCornerB = true) ∧
      (before = [] ∨ ∃ b' m, before = b' ++ [m] ∧ m.1.isCornerB = true) ∧
      ∀ c ∈ sp ++ tk :: b, c.1.isCornerB = false := by
  have hold : ∀ L : List RItem, tk ∉ L.map (fun it => (CTok.item it, [PAtom.old it (invR r.rtrees it.key)])) := by
    intro L hm
    obtain ⟨it, -, rfl⟩ := List.mem_map.mp hm
    exact hcup it _ rfl
  unfold Record.slotTok at hq
  simp only [Record.hubSecTok] at hq ⊢
  split at hq
  · rename_i j _
    rcases List.append_eq_append_iff.mp hq with ⟨a', rfl, h₂⟩ | ⟨c', h₁, h₂⟩
    · have hj : j < (splitBy (fun tk : CTok × List PAtom => tk.1.isCornerB) (r.hubTok x)).length := by
        by_contra hc
        rw [List.getD_eq_default _ _ (by omega)] at h₂; simp at h₂
      obtain ⟨before, after, h₁, h₂', h₃, -, h₅⟩ := splitBy_piece _ (r.hubTok x) j hj
      rw [h₂] at h₁ h₂'
      exact ⟨j, before, after, a', h₂, ⟨_, rfl⟩, h₁, h₃, h₅, h₂'⟩
    · rcases c' with _ | ⟨c₀, c'⟩
      · simp only [List.append_nil] at h₁
        simp only [List.nil_append] at h₂
        have hj : j < (splitBy (fun tk : CTok × List PAtom => tk.1.isCornerB) (r.hubTok x)).length := by
          by_contra hc
          rw [List.getD_eq_default _ _ (by omega)] at h₂; simp at h₂
        obtain ⟨before, after, e₁, e₂, e₃, -, e₅⟩ := splitBy_piece _ (r.hubTok x) j hj
        rw [← h₂] at e₁ e₂
        exact ⟨j, before, after, [], by rw [← h₂]; rfl, ⟨a, by simp⟩, by simpa using e₁, e₃, e₅, by simpa using e₂⟩
      · simp only [List.cons_append, List.cons.injEq] at h₂
        obtain ⟨rfl, -⟩ := h₂
        exact absurd (by rw [h₁]; simp) (hold _)
  · exact absurd (by rw [hq]; simp) (hold _)

/-- **A first half of a cup in a face** ends an item token followed by the gap and an item token starting with the
second half, in the face and in the cleared tree. -/
theorem faceTok_cupA {n : ℕ} {f : List ℕ × List (List RItem) × ℕ} {preF postF : List (CTok × List PAtom)}
    {itA : RItem} {X Y : List PAtom} {P : ℕ} {S : List CAtom}
    (e : r.faceTok x n f = preF ++ (CTok.item itA, X ++ PAtom.cupA P S :: Y) :: postF) :
    Y = [] ∧ ∃ itB B postF' pre post,
      postF = (CTok.gap (some P), [PAtom.gapM (some P)]) :: (CTok.item itB, PAtom.cupB P S :: B) :: postF' ∧
      r.hubTok x = pre ++ (CTok.item itA, X ++ [PAtom.cupA P S]) :: (CTok.gap (some P), [PAtom.gapM (some P)]) ::
        (CTok.item itB, PAtom.cupB P S :: B) :: post := by
  unfold Record.faceTok at e
  obtain ⟨Lp, q, Ls, a, b, -, hq, -, hpost⟩ := flatMap_occ _ _ _ _ _ e
  have hcup : ∀ it inv, (CTok.item itA, X ++ PAtom.cupA P S :: Y).2 ≠ [PAtom.old it inv] := by
    intro it inv h; rcases X with _ | ⟨x₀, X⟩ <;> simp at h
  obtain ⟨j, before, after, sp, -, -, hhub, hafter, -, hfree⟩ := slotTok_cup_piece hq hcup
  have e' : r.hubTok x = (before ++ sp) ++ (CTok.item itA, X ++ PAtom.cupA P S :: Y) :: (b ++ after) := by
    rw [hhub]; simp
  obtain ⟨rfl, itB, B, post', hba⟩ := toks_cupA (hubTok_form hs hS hd) (hubTok_pcupped hs hS hd) e'
  rcases b with _ | ⟨z₁, _ | ⟨z₂, b⟩⟩
  · simp only [List.nil_append] at hba
    have := hafter (CTok.gap (some P), [PAtom.gapM (some P)]) (by rw [hba]; simp); simp [CTok.isCornerB] at this
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hba
    obtain ⟨rfl, hba⟩ := hba
    have := hafter (CTok.item itB, PAtom.cupB P S :: B) (by rw [hba]; simp); simp [CTok.isCornerB] at this
  · simp only [List.cons_append, List.cons.injEq] at hba
    obtain ⟨rfl, rfl, hba⟩ := hba
    refine ⟨rfl, itB, B, b ++ Ls.flatMap (r.slotTok x n), before ++ sp, b ++ after, by rw [hpost]; simp, ?_⟩
    rw [hhub]; simp

/-- **A second half of a cup in a face** starts an item token after an item token ending with the first half and the
gap, in the face and in the cleared tree. -/
theorem faceTok_cupB {n : ℕ} {f : List ℕ × List (List RItem) × ℕ} {preF postF : List (CTok × List PAtom)}
    {itB : RItem} {X Y : List PAtom} {P : ℕ} {S : List CAtom}
    (e : r.faceTok x n f = preF ++ (CTok.item itB, X ++ PAtom.cupB P S :: Y) :: postF) :
    X = [] ∧ ∃ itA A preF' pre post,
      preF = preF' ++ [(CTok.item itA, A ++ [PAtom.cupA P S]), (CTok.gap (some P), [PAtom.gapM (some P)])] ∧
      r.hubTok x = pre ++ (CTok.item itA, A ++ [PAtom.cupA P S]) :: (CTok.gap (some P), [PAtom.gapM (some P)]) ::
        (CTok.item itB, PAtom.cupB P S :: Y) :: post := by
  unfold Record.faceTok at e
  obtain ⟨Lp, q, Ls, a, b, -, hq, hpre, -⟩ := flatMap_occ _ _ _ _ _ e
  have hcup : ∀ it inv, (CTok.item itB, X ++ PAtom.cupB P S :: Y).2 ≠ [PAtom.old it inv] := by
    intro it inv h; rcases X with _ | ⟨x₀, X⟩ <;> simp at h
  obtain ⟨j, before, after, sp, -, ⟨a₀, ha⟩, hhub, -, hbefore, -⟩ := slotTok_cup_piece hq hcup
  have e' : r.hubTok x = (before ++ sp) ++ (CTok.item itB, X ++ PAtom.cupB P S :: Y) :: (b ++ after) := by
    rw [hhub]; simp
  obtain ⟨rfl, itA, A, pre', hbs⟩ := toks_cupB (hubTok_form hs hS hd) (hubTok_pcupped hs hS hd) e'
  rcases eq_nil_or_snoc sp with rfl | ⟨sp₁, z, rfl⟩
  · simp only [List.append_nil] at hbs
    rcases hbefore with h | ⟨b', m, h, hm⟩
    · rw [h] at hbs; simp at hbs
    · rw [h, show pre' ++ [(CTok.item itA, A ++ [PAtom.cupA P S]), (CTok.gap (some P), [PAtom.gapM (some P)])] =
        (pre' ++ [(CTok.item itA, A ++ [PAtom.cupA P S])]) ++ [(CTok.gap (some P), [PAtom.gapM (some P)])] by simp]
        at hbs
      obtain ⟨-, hmm⟩ := snoc_inj hbs
      rw [hmm] at hm
      simp [CTok.isCornerB] at hm
  · rw [← List.append_assoc, show pre' ++ [(CTok.item itA, A ++ [PAtom.cupA P S]), (CTok.gap (some P), [PAtom.gapM (some P)])] =
        (pre' ++ [(CTok.item itA, A ++ [PAtom.cupA P S])]) ++ [(CTok.gap (some P), [PAtom.gapM (some P)])] by simp]
      at hbs
    obtain ⟨hbs₁, hz⟩ := snoc_inj hbs
    subst hz
    rcases eq_nil_or_snoc sp₁ with rfl | ⟨sp₂, z', rfl⟩
    · simp only [List.append_nil] at hbs₁
      rcases hbefore with h | ⟨b', m, h, hm⟩
      · rw [h] at hbs₁; simp at hbs₁
      · rw [h] at hbs₁
        obtain ⟨-, hmm⟩ := snoc_inj hbs₁
        rw [hmm] at hm
        simp [CTok.isCornerB] at hm
    · rw [← List.append_assoc] at hbs₁
      obtain ⟨-, hz'⟩ := snoc_inj hbs₁
      subst hz'
      refine ⟨rfl, itA, A, Lp.flatMap (r.slotTok x n) ++ a₀ ++ sp₂, before ++ sp₂, b ++ after, ?_, ?_⟩
      · rw [hpre, ha]; simp
      · rw [hhub]; simp

end Hub

end SymPlGH.Paper.Section14Record
