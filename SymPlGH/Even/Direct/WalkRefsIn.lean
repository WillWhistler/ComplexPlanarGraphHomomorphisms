module

public import SymPlGH.Even.Direct.Elim.ElimMergeTyping
public import SymPlGH.Even.Direct.LiftSelRelift
public import SymPlGH.Even.Direct.LiftSelTypedP
public import SymPlGH.Evaluation.Odd.Record.Row.RowFold

/-!
# The nodes read by the selections of the walk

Lemmas 14.34 and 14.37 (every segment references a ribbon interval of the program; the input of a node is
cut from the output of the nodes before it) and Lemma 14.36, at the typed datum of Lemma 13.25.

A property of selections kept by the cuts, the concatenation and the moves of a representation of the selected words
(`SelClosed`) is kept by the output of every node at a right lift when the handle of the leaves keeps it
(`outOL_good`), and so holds at the input selection of every node reached from a root where it holds at the root
(`RowVisitsAt.good`).

The property of interest is that a term reads only nodes of a set closed under the nodes a node reads (`NodeReads`).
A prefix or a suffix of a reference along one path reads only the node and the nodes it reads (`refsIn_refTake`,
`refsIn_refDrop`), so the cuts of a term keep the property (`refsIn_take`, `refsIn_drop`). On the typed program a
typed copy of a node reads the typed copies of the nodes the node reads, or the empty node `0`
(`typedDecoProgram_reads`); dropping the references to empty nodes then leaves references to typed copies of nodes of
the set (`refsIn_pruneSel_typed`). The move of a term keeps its addresses and the retyping replaces the copy of a node
by another copy of the same node (`refsIn_moveTyped`, `refsIn_retypeRef`). So the terms of the relifting algebra
reading typed copies of nodes of a set closed under the nodes they read form a closed property
(`selClosed_reliftTD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

section WalkGood

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}

/-- **A property of selections kept by the operations of a representation**: the cuts, the concatenation and the
moves. -/
structure SelClosed (AL : LiftSelAlg n readers R.Perms H mv) (G : AL.Sel → Prop) : Prop where
  take : ∀ k σ, G σ → G (AL.take k σ)
  drop : ∀ k σ, G σ → G (AL.drop k σ)
  cat : ∀ σ τ, G σ → G τ → G (AL.cat σ τ)
  move : ∀ g l σ, G σ → G (AL.move g l σ)

/-- **The output of a node keeps a closed property** when the handle of the leaves keeps it. -/
theorem outOL_good (AL : LiftSelAlg n readers R.Perms H mv) (HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel)
    (G : AL.Sel → Prop) (hG : SelClosed AL G)
    (hH : ∀ c y off ρ σ, IsLeafC c → G σ → G (HoutL c y off ρ σ)) :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : AL.Sel), G σ →
      G (outOL code act inProgram outP ws AL HoutL c y off ρ σ)
  | .comp f g, _, _, _, _, h => outOL_good AL HoutL G hG hH g _ _ _ _ (outOL_good AL HoutL G hG hH f _ _ _ _ h)
  | .tensor f g, _, _, _, _, h =>
      hG.cat _ _ (outOL_good AL HoutL G hG hH f _ _ _ _ (hG.move _ _ _ (hG.take _ _ h)))
        (outOL_good AL HoutL G hG hH g _ _ _ _ (hG.drop _ _ h))
  | .table l s t, y, off, ρ, σ, h => hH (.table l s t) y off ρ σ trivial h
  | .identity w, y, off, ρ, σ, h => hH (.identity w) y off ρ σ trivial h
  | .cup w, y, off, ρ, σ, h => hH (.cup w) y off ρ σ trivial h
  | .cap w, y, off, ρ, σ, h => hH (.cap w) y off ρ σ trivial h
  | .occ k, y, off, ρ, σ, h => hH (.occ k) y off ρ σ trivial h
  | .read a, y, off, ρ, σ, h => hH (.read a) y off ρ σ trivial h
  | .select ls, y, off, ρ, σ, h => hH (.select ls) y off ρ σ trivial h

variable {Z : Type} (AL : Z → LiftSelAlg n readers R.Perms H mv)
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

variable {code act inProgram outP ws AL HoutL carries island} in
/-- **A closed property kept by the handle of the leaves holds at the input selection of every node reached from a
root** where it holds at the root. -/
theorem RowVisitsAt.good (G : (z : Z) → (AL z).Sel → Prop) (hG : ∀ z, SelClosed (AL z) (G z))
    (hH : ∀ z c y off ρ σ, IsLeafC c → G z σ → G z (HoutL z c y off ρ σ))
    {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d} {q : ℕ}
    (h : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q) (h₀ : ∀ z, G z (v₀.σ z)) :
    ∀ z, G z (v.σ z) := by
  induction h with
  | root => exact h₀
  | compL _ _ _ ih => exact ih
  | compR _ _ _ ih =>
      intro z
      exact outOL_good code act inProgram outP ws (AL z) (HoutL z) (G z) (hG z) (hH z) _ _ _ _ _
        ((hG z).move _ _ _ (ih z))
  | tensorL _ _ ih =>
      intro z
      exact (hG z).move _ _ _ ((hG z).take _ _ (ih z))
  | tensorR _ _ ih =>
      intro z
      exact (hG z).drop _ _ (ih z)

end WalkGood

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)

/-! ## The nodes read along one path -/

section Paths

/-- **The node `c` is read by the node `a`**: as a part of a concatenation, under a dual or under a decoration. -/
def NodeReads (Q : DecoProgram) (a c : ℕ) : Prop :=
  (∃ r, Q.node a = .cat c r) ∨ (∃ l, Q.node a = .cat l c) ∨ Q.node a = .dual c ∨ ∃ h, Q.node a = .deco h c

variable {L : ExactFieldPresentation} {R : RecordDatum L} (P : DecoProgram) (D : DecoReading R) (Sx : ℕ → Prop)
  (hS : ∀ a c, Sx a → c < a → NodeReads P a c → Sx c)

include hS in
/-- **A prefix of a node along one path reads only the node and nodes it reads**, within a set closed under the nodes
read. -/
theorem refsIn_refTake :
    ∀ (i : ℕ) (g : R.Perms) (b : Bool) (k : ℕ), Sx i → RefsIn Sx (DecoSel.refTake P D i g b k) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro g b k hi
  rw [DecoSel.refTake]
  by_cases hle : P.len i ≤ k
  · simp only [hle, ↓reduceIte]
    exact hi
  simp only [hle, ↓reduceIte]
  have hc : ∀ c, c < i → NodeReads P i c → Sx c := fun c h1 h2 => hS i c hi h1 h2
  generalize hn : P.node i = nd
  cases nd with
  | empty => trivial
  | letter _ => trivial
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          have hL := hc l hl (Or.inl ⟨r, hn⟩)
          have hR := hc r hr (Or.inr (Or.inl ⟨l, hn⟩))
          cases b with
          | true =>
              simp only [↓reduceIte]
              split_ifs
              · exact ih l hl _ _ _ hL
              · exact ⟨hL, ih r hr _ _ _ hR⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              split_ifs
              · exact ih r hr _ _ _ hR
              · exact ⟨hR, ih l hl _ _ _ hL⟩
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl _ _ _ (hc l hl (Or.inl ⟨r, hn⟩))
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr _ _ _ (hc r hr (Or.inr (Or.inl ⟨l, hn⟩)))
        · simp only [hl, hr, ↓reduceDIte]
          trivial
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj _ _ _ (hc j hj (Or.inr (Or.inr (Or.inl hn))))
      · simp only [hj, ↓reduceDIte]
        trivial
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj _ _ _ (hc j hj (Or.inr (Or.inr (Or.inr ⟨h, hn⟩))))
      · simp only [hj, ↓reduceDIte]
        trivial

include hS in
/-- **A suffix of a node along one path reads only the node and nodes it reads**, within a set closed under the nodes
read. -/
theorem refsIn_refDrop :
    ∀ (i : ℕ) (g : R.Perms) (b : Bool) (k : ℕ), Sx i → RefsIn Sx (DecoSel.refDrop P D i g b k) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro g b k hi
  rw [DecoSel.refDrop]
  by_cases h0 : k = 0
  · simp only [h0, ↓reduceIte]
    exact hi
  simp only [h0, ↓reduceIte]
  by_cases hle : P.len i ≤ k
  · simp only [hle, ↓reduceIte]
    trivial
  simp only [hle, ↓reduceIte]
  have hc : ∀ c, c < i → NodeReads P i c → Sx c := fun c h1 h2 => hS i c hi h1 h2
  generalize hn : P.node i = nd
  cases nd with
  | empty => trivial
  | letter _ => trivial
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          have hL := hc l hl (Or.inl ⟨r, hn⟩)
          have hR := hc r hr (Or.inr (Or.inl ⟨l, hn⟩))
          cases b with
          | true =>
              simp only [↓reduceIte]
              split_ifs
              · exact ih r hr _ _ _ hR
              · exact ⟨ih l hl _ _ _ hL, hR⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              split_ifs
              · exact ih l hl _ _ _ hL
              · exact ⟨ih r hr _ _ _ hR, hL⟩
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl _ _ _ (hc l hl (Or.inl ⟨r, hn⟩))
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr _ _ _ (hc r hr (Or.inr (Or.inl ⟨l, hn⟩)))
        · simp only [hl, hr, ↓reduceDIte]
          trivial
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj _ _ _ (hc j hj (Or.inr (Or.inr (Or.inl hn))))
      · simp only [hj, ↓reduceDIte]
        trivial
  | deco h j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj _ _ _ (hc j hj (Or.inr (Or.inr (Or.inr ⟨h, hn⟩))))
      · simp only [hj, ↓reduceDIte]
        trivial

include hS in
/-- **A prefix of a term without duplications reads only nodes of a set closed under the nodes read** when the term
does. -/
theorem refsIn_take : ∀ (k : ℕ) (σ : DecoSel R R.Perms), NoDupRef σ → RefsIn Sx σ →
    RefsIn Sx (DecoSel.take P D k σ)
  | _, .lit _, _, _ => trivial
  | k, .ref i g b, _, h => refsIn_refTake P D Sx hS i g b k h
  | k, .cat x y, hn, h => by
      unfold DecoSel.take
      split_ifs
      · exact refsIn_take k x hn.1 h.1
      · exact ⟨h.1, refsIn_take _ y hn.2 h.2⟩
  | _, .dupRef _ _ _ _, hn, _ => hn.elim

include hS in
/-- **A suffix of a term without duplications reads only nodes of a set closed under the nodes read** when the term
does. -/
theorem refsIn_drop : ∀ (k : ℕ) (σ : DecoSel R R.Perms), NoDupRef σ → RefsIn Sx σ →
    RefsIn Sx (DecoSel.drop P D k σ)
  | _, .lit _, _, _ => trivial
  | k, .ref i g b, _, h => refsIn_refDrop P D Sx hS i g b k h
  | k, .cat x y, hn, h => by
      unfold DecoSel.drop
      split_ifs
      · exact refsIn_drop _ y hn.2 h.2
      · exact ⟨refsIn_drop k x hn.1 h.1, h.2⟩
  | _, .dupRef _ _ _ _, hn, _ => hn.elim

end Paths

section Mono

variable {L : ExactFieldPresentation} {R : RecordDatum L} {M : Type}

/-- A term reading nodes of a set reads nodes of every larger set. -/
theorem refsIn_of_imp {rd rd' : ℕ → Prop} (h : ∀ j, rd j → rd' j) :
    ∀ {σ : DecoSel R M}, RefsIn rd σ → RefsIn rd' σ
  | .lit _, _ => trivial
  | .ref j _ _, hj => h j hj
  | .cat _ _, hx => ⟨refsIn_of_imp h hx.1, refsIn_of_imp h hx.2⟩
  | .dupRef _ _ _ _, _ => trivial

/-- **Every reference of a term reading nodes of a set refers to a node of the set.** -/
theorem refsIn_mem_refs {rd : ℕ → Prop} : ∀ {σ : DecoSel R M}, RefsIn rd σ → ∀ r ∈ σ.refs, rd r.1
  | .lit _, _, _, hr => by simp [DecoSel.refs] at hr
  | .ref j _ _, hj, r, hr => by
      simp only [DecoSel.refs, List.mem_singleton] at hr
      subst hr
      exact hj
  | .cat _ _, hx, r, hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact refsIn_mem_refs hx.1 r hr
      · exact refsIn_mem_refs hx.2 r hr
  | .dupRef _ _ _ _, _, _, hr => by simp [DecoSel.refs] at hr

end Mono

section Annotated

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT n H} {un : Fin RT.letters → Fin n} {tab : List (H × H)}

/-- **Terms with equal annotated tokens have equal references.** -/
theorem refs_eq_of_encTyped {σ σ' : DecoSel RT RT.Perms} (h : encTyped T un tab σ = encTyped T un tab σ') :
    σ.refs = σ'.refs := by
  have ht : σ.tokens = σ'.tokens := by
    have e := congrArg (List.map Prod.fst) h
    simpa [encTyped, List.map_map, Function.comp_def, annTok] using e
  rw [← EvenProg.refsT_tokens σ, ← EvenProg.refsT_tokens σ', ht]

end Annotated

/-! ## The typed copies of the nodes read -/

section Typed

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (lo : Letter → Fin n) (tl : Letter → H → Letter)

/-- The node of a nonzero address of the typed program is the typed copy of the node of the address at its lift. -/
theorem node_typedDecoProgram_of_ne {P : DecoProgram} {a : ℕ} (ha : a ≠ 0)
    (hlt : a < (typedDecoProgram T lo tl P).length) :
    (typedDecoProgram T lo tl P).node a =
      typedDecoNode T lo tl P (addrNode H a) (liftOfIdx ((a - 1) % Fintype.card H)) := by
  unfold DecoProgram.node
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [typedDecoProgram, List.getElem_ofFn, ha, ↓reduceIte]
  rfl

/-- **A typed copy of a node reads typed copies of the nodes the node reads**, or the empty node `0`. -/
theorem typedDecoProgram_reads {P : DecoProgram} {a c : ℕ} (ha : a ≠ 0)
    (hc : NodeReads (typedDecoProgram T lo tl P) a c) :
    c = 0 ∨ (addrNode H c < addrNode H a ∧ NodeReads P (addrNode H a) (addrNode H c)) := by
  by_cases hlt : a < (typedDecoProgram T lo tl P).length
  swap
  · have he : (typedDecoProgram T lo tl P).node a = .empty := by
      unfold DecoProgram.node
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      rfl
    simp [NodeReads, he] at hc
  rw [NodeReads, node_typedDecoProgram_of_ne T lo tl ha hlt] at hc
  have hdiv : ∀ (j : ℕ) (l : H), addrNode H (typedAddr j l) = j := fun j l => typedAddr_div j l
  unfold typedDecoNode at hc
  generalize hn : P.node (addrNode H a) = nd at hc
  cases nd with
  | empty =>
      dsimp only at hc
      rcases hc with ⟨_, hr⟩ | ⟨_, hr⟩ | hr | ⟨_, hr⟩ <;> cases hr
  | letter _ =>
      dsimp only at hc
      rcases hc with ⟨_, hr⟩ | ⟨_, hr⟩ | hr | ⟨_, hr⟩ <;> cases hr
  | cat j k =>
      dsimp only at hc
      rcases hc with ⟨_, hr⟩ | ⟨_, hr⟩ | hr | ⟨_, hr⟩
      · obtain ⟨rfl, -⟩ := DecoNode.cat.inj hr
        split_ifs with hj
        · exact Or.inr ⟨by rw [hdiv]; exact hj, by rw [hdiv]; exact Or.inl ⟨k, hn⟩⟩
        · exact Or.inl rfl
      · obtain ⟨-, rfl⟩ := DecoNode.cat.inj hr
        split_ifs with hk
        · exact Or.inr ⟨by rw [hdiv]; exact hk, by rw [hdiv]; exact Or.inr (Or.inl ⟨j, hn⟩)⟩
        · exact Or.inl rfl
      · cases hr
      · cases hr
  | dual j =>
      dsimp only at hc
      rcases hc with ⟨_, hr⟩ | ⟨_, hr⟩ | hr | ⟨_, hr⟩
      · cases hr
      · cases hr
      · obtain rfl := DecoNode.dual.inj hr
        split_ifs with hj
        · exact Or.inr ⟨by rw [hdiv]; exact hj, by rw [hdiv]; exact Or.inr (Or.inr (Or.inl hn))⟩
        · exact Or.inl rfl
      · cases hr
  | deco h j =>
      dsimp only at hc
      rcases hc with ⟨_, hr⟩ | ⟨_, hr⟩ | hr | ⟨_, hr⟩
      · cases hr
      · cases hr
      · cases hr
      · obtain ⟨-, rfl⟩ := DecoNode.deco.inj hr
        split_ifs with hj
        · exact Or.inr ⟨by rw [hdiv]; exact hj, by rw [hdiv]; exact Or.inr (Or.inr (Or.inr ⟨h, hn⟩))⟩
        · exact Or.inl rfl

variable (H) in
/-- **A typed address of a node of a set**: a nonzero address whose node is in the set. -/
def TypedNodeIn (N : ℕ → Prop) (a : ℕ) : Prop := a ≠ 0 ∧ N (addrNode H a)

variable (N : ℕ → Prop) (P : DecoProgram) (hN : ∀ a c, N a → c < a → NodeReads P a c → N c)

include hN in
/-- **The typed addresses of the nodes of a set closed under the nodes read, with the empty node, are closed under the
nodes read in the typed program.** -/
theorem typedNodeIn_closed : ∀ a c, (a = 0 ∨ TypedNodeIn H N a) → c < a →
    NodeReads (typedDecoProgram T lo tl P) a c → (c = 0 ∨ TypedNodeIn H N c) := by
  intro a c ha _ hc
  rcases ha with rfl | ⟨ha, hNa⟩
  · simp [NodeReads, node_typedDecoProgram_zero] at hc
  rcases typedDecoProgram_reads T lo tl ha hc with h | ⟨hlt, hr⟩
  · exact Or.inl h
  · by_cases h0 : c = 0
    · exact Or.inl h0
    · exact Or.inr ⟨h0, hN _ _ hNa hlt hr⟩

/-- **Dropping the references to empty nodes leaves references to typed addresses of the nodes of the set.** -/
theorem refsIn_pruneSel_typed : ∀ σ : DecoSel RT RT.Perms, RefsIn (fun c => c = 0 ∨ TypedNodeIn H N c) σ →
    RefsIn (TypedNodeIn H N) (pruneSel (typedDecoProgram T lo tl P) σ)
  | .lit _, _ => trivial
  | .ref a m b, h => by
      unfold pruneSel
      split_ifs with h0
      · trivial
      · rcases h with rfl | h
        · exact absurd (by rw [DecoProgram.len, word_typedDecoProgram_zero]; rfl) h0
        · exact h
  | .cat x y, h => ⟨refsIn_pruneSel_typed x h.1, refsIn_pruneSel_typed y h.2⟩
  | .dupRef _ _ _ _, _ => trivial

end Typed

/-! ## The moves and the retyping -/

section Moves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (lo : Letter → Fin R₀.letters)
  (P : DecoProgram)

/-- **A moved term reads the nodes of the term.** -/
theorem refsIn_moveTyped (Sx : ℕ → Prop) (g : RT.Perms) :
    ∀ (l : H) (σ : DecoSel RT RT.Perms), RefsIn Sx σ →
      RefsIn Sx (moveTyped T readers hreaders un hun act PT DT g l σ)
  | _, .lit _, _ => trivial
  | _, .ref _ _ _, h => h
  | l, .cat x y, h => ⟨refsIn_moveTyped Sx g l x h.1, refsIn_moveTyped Sx g _ y h.2⟩
  | _, .dupRef _ _ _ _, _ => trivial

end Moves

/-! ## The relifting algebra -/

section Relift

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (P : DecoProgram) (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms) (κ : ℕ → H)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  (N : ℕ → Prop) (hN : ∀ a c, N a → c < a → NodeReads P a c → N c)

end Relift

end SymPlGH.Record.Direct
