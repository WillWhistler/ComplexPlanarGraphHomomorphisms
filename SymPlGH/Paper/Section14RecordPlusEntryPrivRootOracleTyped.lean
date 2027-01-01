module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootOracleStarts

/-!
# The values of the oracle table of the evaluation expression typed at the lifts (Section 14.10, Step
'decorations'; Lemma 14.37)

A term is typed at the lifts of its letters (`TypedSelL`) when every reference in it, at the letter position where it
stands (`selRefs`), has its port typed by the lift there times the twist of its member (`typedSelL_of_selRefs`). Every
reference of the value of the oracle table of the evaluation expression at a word node has the offset of the node as
its member (`refsMember_privTurnAt`), and refers to the leaf of its own of the node at the transport table, to a segment
of a read cup or read cap (`segNode`), to the decoration node of a strip (`cb off`) or to a letter of the copy of a leaf
(`copyLetter`) (`refsNode_privTurnAt`). So the oracle table of the evaluation expression, its members shifted past the
decorations (`renameMembers (· + M)`), is typed at the lifts of the turn coordinates (`typedRefsL_privTurns`, the hypothesis `htyped` of `turnsAtValues_routeOracleExt`) as soon as every
such port is typed by the lift at its position times the twist of the member of its word node (`PrivTurnsTyped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Refs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram)

/-- **The references of a term at their letter positions**: the node, the member, the orientation and the number of
letters before the reference, counted from `k`. -/
def selRefs : DecoSel R₀ ℕ → ℕ → List (ℕ × ℕ × Bool × ℕ)
  | .lit _, _ => []
  | .ref j m b, k => [(j, m, b, k)]
  | .cat x y, k => selRefs x k ++ selRefs y (k + (decoSelLetters lo P x).length)
  | .dupRef _ _ _ _, _ => []

/-- **A term is typed at the lifts of its letters when every reference has its port typed at its position.** -/
theorem typedSelL_of_selRefs (ls : List H) :
    ∀ (σ : DecoSel R₀ ℕ) (k : ℕ), (∀ r ∈ selRefs lo P σ k,
      TypesPort T lo st tw P (r.1, r.2.2.1) ((ls.drop r.2.2.2).headD 1 * tw r.2.1)) →
      TypedSelL T lo st tw P σ (ls.drop k)
  | .lit _, _, _ => trivial
  | .ref j m b, k, h => h (j, m, b, k) (by simp [selRefs])
  | .cat x y, k, h => by
      refine ⟨typedSelL_of_selRefs ls x k fun r hr => h r (List.mem_append_left _ hr), ?_⟩
      have hy := typedSelL_of_selRefs ls y (k + (decoSelLetters lo P x).length)
        fun r hr => h r (List.mem_append_right _ hr)
      rw [List.drop_drop]
      first
        | exact hy
        | (rw [Nat.add_comm]; exact hy)
  | .dupRef _ _ _ _, _, _ => trivial

/-- **Every reference of a term has the member `m` and a node satisfying `p`.** -/
def RefsAre (m : ℕ) (p : ℕ → Prop) : DecoSel R₀ ℕ → Prop
  | .lit _ => True
  | .ref j m' _ => m' = m ∧ p j
  | .cat x y => RefsAre m p x ∧ RefsAre m p y
  | .dupRef _ _ _ _ => True

variable {lo P}

theorem refsAre_selRefs {m : ℕ} {p : ℕ → Prop} : ∀ (σ : DecoSel R₀ ℕ) (k : ℕ), RefsAre m p σ →
    ∀ r ∈ selRefs lo P σ k, r.2.1 = m ∧ p r.1
  | .lit _, _, _, r, hr => by simp [selRefs] at hr
  | .ref j m' b, k, h, r, hr => by
      simp only [selRefs, List.mem_singleton] at hr
      subst hr
      exact h
  | .cat x y, k, h, r, hr => by
      simp only [selRefs, List.mem_append] at hr
      rcases hr with hr | hr
      · exact refsAre_selRefs x k h.1 r hr
      · exact refsAre_selRefs y _ h.2 r hr
  | .dupRef _ _ _ _, _, _, r, hr => by simp [selRefs] at hr

theorem refsAre_catAll {m : ℕ} {p : ℕ → Prop} : ∀ xs : List (DecoSel R₀ ℕ), (∀ x ∈ xs, RefsAre m p x) →
    RefsAre m p (DecoSel.catAll xs)
  | [], _ => trivial
  | x :: xs, h => ⟨h x List.mem_cons_self, refsAre_catAll xs fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem refsAre_map {m : ℕ} {p : ℕ → Prop} (f : ℕ → ℕ) : ∀ σ : DecoSel R₀ ℕ, RefsAre m p σ →
    RefsAre (f m) p (σ.map f)
  | .lit _, _ => trivial
  | .ref _ _ _, h => ⟨by rw [h.1], h.2⟩
  | .cat x y, h => ⟨refsAre_map f x h.1, refsAre_map f y h.2⟩
  | .dupRef _ _ _ _, _ => trivial

theorem lookup_map_snd_members {β γ : Type} (g : β → γ) : ∀ (l : List (ℕ × β)) (k : ℕ),
    (l.map fun t => (t.1, g t.2)).lookup k = (l.lookup k).map g
  | [], _ => rfl
  | p :: l, k => by
      by_cases hk : k = p.1
      · simp [List.lookup, hk]
      · have h1 : (k == p.1) = false := beq_false_of_ne hk
        simp only [List.map_cons, List.lookup, h1]
        exact lookup_map_snd_members g l k

end Refs

/-! ## The references of the oracle table of the evaluation expression -/

section Priv

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram) (rail : Letter → Bool) (trL : ℕ)
  (slL dlL : ℕ → Bool) (cb : ℕ → ℕ)

/-- **The nodes the value of the oracle table refers to at a word node at the offset `off`**: the leaf of its own of
the node, a segment of a read cup or read cap, the decoration node of a strip, a letter of the copy of a leaf. -/
def PrivRefNode (base off : ℕ) (j : ℕ) : Prop :=
  j = base + off ∨ (∃ q, j = segNode ws base off q) ∨ j = cb off ∨ ∃ k, j = copyLetter (cb off) k

/-- **Every reference of the value of the oracle table at a word node has the offset of the node as its member and
refers to one of its nodes** (`PrivRefNode`). -/
theorem refsAre_privTurnAt (base off : ℕ) (J : CExpr R₀.signature) :
    RefsAre off (PrivRefNode ws cb base off) (privTurnAt (R₀ := R₀) ws rail trL slL dlL cb base off J) := by
  have hseg : ∀ (q : ℕ × Bool) (b : Bool),
      RefsAre off (PrivRefNode ws cb base off) (cupSegs (R := R₀) [(segNode ws base off q, b, off)]) := by
    intro q b
    refine refsAre_catAll _ fun x hx => ?_
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨rfl, Or.inr (Or.inl ⟨q, rfl⟩)⟩
  cases J with
  | cup q => exact hseg q q.2
  | cap q =>
      simp only [privTurnAt]
      split_ifs
      · trivial
      · exact hseg q (!q.2)
  | table l s t =>
      simp only [privTurnAt]
      split_ifs
      · exact ⟨rfl, Or.inl rfl⟩
      · unfold stripSelN
        split_ifs
        · exact ⟨trivial, ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩, trivial⟩
        · exact ⟨⟨⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩, trivial⟩, ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩, trivial⟩
      · refine refsAre_catAll _ fun x hx => ?_
        simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
        obtain ⟨k, -, hx⟩ := hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))⟩
      · trivial
  | _ => trivial

variable {RT : RecordDatum L} {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT R₀.letters H)
  (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)

/-- **The ports of the oracle table of the evaluation expression, its members shifted by `M`, are typed by the lifts
and the members** (the condition on the twists `tw` of the members): at every word node `e` of `c`, every reference
`(j, e.1 + M, b)` of the value of the oracle table at `e` with its member shifted by `M`, standing after `k` letters,
has its port `(j, b)` typed by the lift of the turn coordinate at position `k` of the node times the twist of the
member `e.1 + M`. -/
def PrivTurnsTyped (M base : ℕ) (lifts : List (List H)) (c : CExpr R₀.signature) : Prop :=
  ∀ e ∈ wordNodesFrom c 0 0, ∀ (j : ℕ) (b : Bool) (k : ℕ),
    (j, e.1 + M, b, k) ∈ selRefs lo P ((privTurnAt (R₀ := R₀) ws rail trL slL dlL cb base e.1 e.2.2).map (· + M)) 0 →
    TypesPort T lo st tw P (j, b) (((lifts.getD e.1 []).drop k).headD 1 * tw (e.1 + M))

/-- **The oracle table of the evaluation expression, its members shifted by `M`, is typed at the lifts of the turn
coordinates** when its ports are typed by the lifts and the members (`PrivTurnsTyped`). -/
theorem typedRefsL_privTurns (M base : ℕ) (lifts : List (List H)) (c : CExpr R₀.signature)
    (h : PrivTurnsTyped ws rail trL slL dlL cb T lo st tw P M base lifts c) :
    TypedRefsL T lo st tw P (renameMembers (· + M) (privTurns (R₀ := R₀) ws rail trL slL dlL cb base c)) lifts c := by
  intro off hoff σ hσ
  have hmem : off ∈ (wordNodesFrom c 0 0).map Prod.fst := by
    rw [offsets_wordNodesFrom]; simp; omega
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
  unfold renameMembers at hσ
  rw [lookup_map_snd_members, lookup_privTurns ws rail trL slL dlL cb base c he, Option.map_some, Option.some.injEq] at hσ
  subst hσ
  have := typedSelL_of_selRefs T lo st tw P (lifts.getD e.1 [])
    ((privTurnAt ws rail trL slL dlL cb base e.1 e.2.2).map (· + M)) 0 (fun r hr => by
      have hm := (refsAre_selRefs _ 0 (refsAre_map (· + M) _
        (refsAre_privTurnAt ws rail trL slL dlL cb base e.1 e.2.2)) r hr).1
      obtain ⟨j, m, b, k⟩ := r
      simp only at hm
      subst hm
      exact h e he j b k hr)
  simpa using this

end Priv

end SymPlGH.Paper.Section14Record
