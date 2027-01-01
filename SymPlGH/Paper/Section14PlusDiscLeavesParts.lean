module

public import SymPlGH.Paper.Section14PlusTextDiscLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitLegs
public import SymPlGH.Paper.Section14RecordZstarGateFixedLegs

/-!
# The variable leaves of the parts of the discs (Lemma 14.36, with Lemma 14.43)

The variable leaves of a composite of parts written out (`flatten`) are those of its parts, in their order: the
identities, the cups of the kinds, the crossings of colour wires and the pairings have none. So the cups placed in a
front (`Disc.insertCups`), the wraps by the duals of items (`wrapItems`) and by the blocks of a string
(`crossWraps`) keep the variable leaves of a disc, and the discs and legs of two constructions (C1) side by side have
those of the first, then those of the second.

A local tensor with its legs at the node `i` and counter `j`, whose words are those of `Record.legWords`, is keyed by
its keys (`keyed_occAt`), and so are the discs of the detached trees (`keyed_detachedDisc`), their local tensors
numbered as `RTree.localWords` numbers them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

/-! ## The variable leaves of an expression -/

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- **The variable leaves of an expression are as many as its variables.** -/
theorem length_plusVarLeaves : ∀ c : CExpr S, (plusVarLeaves c).length = plusVarCount c
  | .occ _ => rfl
  | .read _ => rfl
  | .select ls => by simp [plusVarLeaves, plusVarCount]
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f g => by simp [plusVarLeaves, plusVarCount, length_plusVarLeaves f, length_plusVarLeaves g]
  | .tensor f g => by simp [plusVarLeaves, plusVarCount, length_plusVarLeaves f, length_plusVarLeaves g]

theorem plusVarLeaves_eq_nil {c : CExpr S} (h : plusVarCount c = 0) : plusVarLeaves c = [] :=
  List.eq_nil_of_length_eq_zero ((length_plusVarLeaves c).trans h)

/-- **A reader leaf is a variable leaf.** -/
theorem read_mem_plusVarLeaves : ∀ (c : CExpr S) (o o' : ℕ) (a : Fin n),
    (o', CExpr.read a) ∈ leavesFrom c o → CExpr.read a ∈ plusVarLeaves c
  | .comp f g, o, o', a, h => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (read_mem_plusVarLeaves f _ _ _ h)
      · exact List.mem_append_right _ (read_mem_plusVarLeaves g _ _ _ h)
  | .tensor f g, o, o', a, h => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (read_mem_plusVarLeaves f _ _ _ h)
      · exact List.mem_append_right _ (read_mem_plusVarLeaves g _ _ _ h)
  | .read b, o, o', a, h => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, h⟩ := h
      cases h
      exact List.mem_singleton_self _
  | .occ _, _, _, _, h | .select _, _, _, _, h | .table _ _ _, _, _, _, h | .identity _, _, _, _, h
  | .cup _, _, _, _, h | .cap _, _, _, _, h => by simp [leavesFrom] at h

/-- **Every letter of a selection leaf is a variable leaf**, as a selection of that one letter. -/
theorem select_mem_plusVarLeaves : ∀ (c : CExpr S) (o o' : ℕ) (ls : List (Fin n)),
    (o', CExpr.select ls) ∈ leavesFrom c o → ∀ a ∈ ls, CExpr.select [a] ∈ plusVarLeaves c
  | .comp f g, o, o', ls, h, a, ha => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (select_mem_plusVarLeaves f _ _ _ h a ha)
      · exact List.mem_append_right _ (select_mem_plusVarLeaves g _ _ _ h a ha)
  | .tensor f g, o, o', ls, h, a, ha => by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (select_mem_plusVarLeaves f _ _ _ h a ha)
      · exact List.mem_append_right _ (select_mem_plusVarLeaves g _ _ _ h a ha)
  | .select ls', o, o', ls, h, a, ha => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, h⟩ := h
      cases h
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
  | .occ _, _, _, _, h, _, _ | .read _, _, _, _, h, _, _ | .table _ _ _, _, _, _, h, _, _
  | .identity _, _, _, _, h, _, _ | .cup _, _, _, _, h, _, _ | .cap _, _, _, _, h, _, _ => by simp [leavesFrom] at h

end Generic

/-! ## Lists of keys against lists of leaves -/

section Lists

variable {α β : Type} {R : α → β → Prop}

theorem forall₂_rel_getElem? : ∀ {ks : List α} {xs : List β}, List.Forall₂ R ks xs →
    ∀ (m : ℕ) (k : α) (x : β), ks[m]? = some k → xs[m]? = some x → R k x
  | _, _, .nil, m, _, _, h, _ => by simp at h
  | _, _, .cons hr hrest, 0, _, _, hk, hx => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hx
      subst hk hx; exact hr
  | _, _, .cons _ hrest, m + 1, _, _, hk, hx => by
      simp only [List.getElem?_cons_succ] at hk hx
      exact forall₂_rel_getElem? hrest m _ _ hk hx

theorem forall₂_of_rel_getElem? : ∀ (ks : List α) (xs : List β), ks.length = xs.length →
    (∀ (m : ℕ) (k : α) (x : β), ks[m]? = some k → xs[m]? = some x → R k x) → List.Forall₂ R ks xs
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | k :: ks, x :: xs, h, hR => .cons (hR 0 k x rfl rfl)
      (forall₂_of_rel_getElem? ks xs (by simpa using h) fun m k' x' hk hx => hR (m + 1) k' x' hk hx)

theorem forall₂_range_map (f : ℕ → α) : ∀ (xs : List β), (∀ t, ∀ x ∈ xs, R (f t) x) →
    List.Forall₂ R ((List.range xs.length).map f) xs
  | [], _ => by simp
  | x :: xs, h => by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      exact .cons (h 0 x List.mem_cons_self)
        (forall₂_range_map (f ∘ Nat.succ) xs fun t y hy => h (t + 1) y (List.mem_cons_of_mem _ hy))

end Lists

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem keyed_iff_forall₂ (c : CExpr P.R.signature) (ks : List PlusVarKey) :
    Keyed Cat K r leg c ks ↔ List.Forall₂ (KeyLeaf Cat K r leg) ks (plusVarLeaves c) :=
  ⟨fun h => forall₂_of_rel_getElem? ks _ h.1.symm h.2, fun h => ⟨h.length_eq.symm, forall₂_rel_getElem? h⟩⟩

/-! ## The variable leaves of a composite of parts -/

section Terms

variable (ws : WordProgram)

/-- **The variable leaves of a composite of parts written out.** -/
abbrev plusTermLeaves (t : Term Letter (Section14Composite.Piece P)) : List (CExpr P.R.signature) :=
  plusVarLeaves (flatten Cat ws t)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊𝐝" => plusKinds Cat ws

theorem termLeaves_ident (w : Word) :
    (plusTermLeaves Cat ws (.ident w : Term Letter (Section14Composite.Piece P))) = [] :=
  plusVarLeaves_eq_nil (plusVarCount_idPorts Cat ws _)

theorem termLeaves_cup (X : Word) :
    (plusTermLeaves Cat ws (.atom ((𝐊𝐝).cup X) : Term Letter (Section14Composite.Piece P))) = [] :=
  plusVarLeaves_eq_nil (plusVarCount_cupPorts Cat ws _)

theorem termLeaves_comp (f g : Term Letter (Section14Composite.Piece P)) :
    plusTermLeaves Cat ws (.comp f g) = plusTermLeaves Cat ws f ++ plusTermLeaves Cat ws g := rfl

theorem termLeaves_tensor (f g : Term Letter (Section14Composite.Piece P)) :
    plusTermLeaves Cat ws (.tensor f g) = plusTermLeaves Cat ws f ++ plusTermLeaves Cat ws g := rfl

@[simp] theorem termLeaves_cup_expr (X : Word) : plusVarLeaves ((𝐊𝐝).cup X).expr = [] :=
  plusVarLeaves_eq_nil (plusVarCount_cupPorts Cat ws _)

@[simp] theorem termLeaves_atom (a : Section14Composite.Piece P) :
    plusTermLeaves Cat ws (.atom a) = plusVarLeaves a.expr := rfl

mutual
/-- **A cup placed in a front keeps the variable leaves of a disc.** -/
theorem termLeaves_insertCup : ∀ (Δ : Disc Letter (Section14Composite.Piece P)) (n : ℕ) (X : Word),
    (plusTermLeaves Cat ws (Disc.term (𝐊𝐝) (Δ.insertCup (𝐊𝐝) n X))) = plusTermLeaves Cat ws (Disc.term (𝐊𝐝) Δ)
  | .local p lam b, n, X => by
      unfold Disc.insertCup
      split_ifs
      · cases lam <;> simp [Disc.term, Body.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_cup]
      · cases lam <;> simp [Disc.term, Body.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_cup]
      · cases lam <;> simp [Disc.term, termLeaves_comp, termLeaves_body_insertCup b n X]
  | .wrap p Y chi d, n, X => by
      unfold Disc.insertCup
      split_ifs
      · simp [Disc.term, Body.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_cup]
      · simp [Disc.term, Body.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_cup]
      · simp [Disc.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_cup,
        termLeaves_insertCup d (n - Y.length) X]
  | .bend Y, n, X => by
      unfold Disc.insertCup
      split_ifs <;> simp [Disc.term, Body.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_cup]
  | .pairing d L Y R pp, n, X => by
      unfold Disc.insertCup
      split_ifs
      · simp [Disc.term, Body.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_cup]
      · simp [Disc.term, Body.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_cup]
      · simp [Disc.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_insertCup d n X]
      · simp [Disc.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident,
        termLeaves_insertCup d (n + 2 * Y.length) X]
  | .bendFront q d Y, n, X => by
      unfold Disc.insertCup
      split_ifs
      · simp [Disc.term, Body.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_cup]
      · simp [Disc.term, Body.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_cup]
      · simp [Disc.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_cup,
        termLeaves_insertCup d n X]

/-- **A cup placed in the front of a construction (C1) keeps its variable leaves.** -/
theorem termLeaves_body_insertCup : ∀ (b : Body Letter (Section14Composite.Piece P)) (n : ℕ) (X : Word),
    (plusTermLeaves Cat ws (Body.term (𝐊𝐝) (b.insertCup (𝐊𝐝) n X))) = plusTermLeaves Cat ws (Body.term (𝐊𝐝) b)
  | .nil, n, X => by simp [Body.insertCup, Body.term, Disc.term, termLeaves_tensor, termLeaves_ident, termLeaves_cup]
  | .disc d rest, n, X => by
      unfold Body.insertCup
      split_ifs
      · simp [Body.term, termLeaves_tensor, termLeaves_insertCup d n X]
      · simp [Body.term, termLeaves_tensor, termLeaves_body_insertCup rest _ X]
  | .leg w rest, n, X => by
      unfold Body.insertCup
      split_ifs
      · simp [Body.term, Disc.term, termLeaves_tensor, termLeaves_ident, termLeaves_cup]
      · simp [Body.term, termLeaves_tensor, termLeaves_ident, termLeaves_body_insertCup rest _ X]
end

/-- **The cups of the blocks of a string placed in a front keep the variable leaves of a disc.** -/
theorem termLeaves_insertCups : ∀ (Xs : List Word) (Δ : Disc Letter (Section14Composite.Piece P)) (n : ℕ),
    (plusTermLeaves Cat ws (Disc.term (𝐊𝐝) (Δ.insertCups (𝐊𝐝) n Xs))) = plusTermLeaves Cat ws (Disc.term (𝐊𝐝) Δ)
  | [], Δ, n => rfl
  | X :: Xs, Δ, n => by
      rw [Disc.insertCups, termLeaves_insertCups Xs, termLeaves_insertCup]

/-- **The wraps by the duals of items keep the variable leaves of a disc.** -/
theorem termLeaves_wrapItems : ∀ (items : List Item) (Δ : Disc Letter (Section14Composite.Piece P)),
    (plusTermLeaves Cat ws (Disc.term (𝐊𝐝) (wrapItems Cat ws Δ items))) = plusTermLeaves Cat ws (Disc.term (𝐊𝐝) Δ)
  | [], Δ => rfl
  | it :: rest, Δ => by
      rw [wrapItems, termLeaves_wrapItems rest]
      simp [Disc.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_cup]

/-- **The discs and legs of two constructions (C1) side by side**: the variable leaves of the first, then those of the
second. -/
theorem termLeaves_bodyAppend : ∀ (ba bb : Body Letter (Section14Composite.Piece P)),
    plusTermLeaves Cat ws (Body.term (𝐊𝐝) (ba.append bb)) =
      plusTermLeaves Cat ws (Body.term (𝐊𝐝) ba) ++ plusTermLeaves Cat ws (Body.term (𝐊𝐝) bb)
  | .nil, bb => by simp [Body.append, Body.term, termLeaves_ident]
  | .disc d rest, bb => by simp [Body.append, Body.term, termLeaves_tensor, termLeaves_bodyAppend rest bb]
  | .leg w rest, bb => by simp [Body.append, Body.term, termLeaves_tensor, termLeaves_ident,
    termLeaves_bodyAppend rest bb]

theorem termLeaves_chiTerm (s : Bool) (ps : List (ℕ × Bool)) : (plusTermLeaves Cat ws (chiTerm Cat ws s ps)) = [] := by
  have h1 : plusVarLeaves (Section14Composite.crossPiece Cat ws s ps).expr = [] :=
    plusVarLeaves_eq_nil (plusVarCount_crossRight Cat ws s false ps)
  have h2 : plusVarLeaves (crossDualPiece Cat ws s ps).expr = [] := plusVarLeaves_eq_nil (by
    simp [crossDualPiece, crossDualExpr, plusVarCount, plusVarCount_idPorts, plusVarCount_crossLeft])
  simp [chiTerm, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_atom, h1, h2]

/-- **The wraps by the blocks of a string keep the variable leaves of a disc.** -/
theorem termLeaves_crossWraps (s : Bool) : ∀ (rs : List (ℕ × Bool)) (D : Disc Letter (Section14Composite.Piece P)),
    (plusTermLeaves Cat ws (Disc.term (𝐊𝐝) (crossWraps Cat ws s rs D))) = plusTermLeaves Cat ws (Disc.term (𝐊𝐝) D)
  | [], D => rfl
  | r :: rs, D => by
      have : crossWraps Cat ws s (r :: rs) D =
          crossWrap Cat ws s [(Cat.flatAddr ws r.1, r.2)] (crossWraps Cat ws s rs D) :=
        rfl
      rw [this, ← termLeaves_crossWraps s rs D]
      simp [crossWrap, Disc.term, termLeaves_comp, termLeaves_tensor, termLeaves_ident, termLeaves_cup,
        termLeaves_chiTerm]

end Terms

/-! ## Local tensors with their legs -/

section Legs

variable {Cat K r leg}

/-- **The legs of a word of a local tensor with its words are keyed by their keys.** -/
theorem keyed_readsAt {i j : ℕ} {u v : Word} (hw : Record.legWords Cat K r i j = some (u, v)) :
    ∀ (w : Word) (offset : ℕ), (∀ m a, w[m]? = some a → (u ++ v)[offset + m]? = some a) →
      List.Forall₂ (KeyLeaf Cat K r leg) (legKeysAt leg i j offset w)
        (plusVarLeaves (Cat.readsAt r.program (leg i j) offset w))
  | [], offset, _ => by simp [legKeysAt, PlusCatalogue.readsAt, plusVarLeaves]
  | a :: rest, offset, h => by
      simp only [legKeysAt, PlusCatalogue.readsAt, plusVarLeaves]
      have ha : (u ++ v)[offset]? = some a := by simpa using h 0 a rfl
      refine List.rel_append ?_ (keyed_readsAt hw rest (offset + 1) fun m b hb => by
        have := h (m + 1) b (by simpa using hb)
        rwa [show offset + (m + 1) = offset + 1 + m by omega] at this)
      rw [← length_plusVarLeaves]
      exact forall₂_range_map _ _ fun t x hx => ⟨u, v, a, hw, ha, hx⟩

/-- **A local tensor with its legs and the words of `Record.legWords` is keyed by its keys.** -/
theorem keyed_wrapOcc {i j : ℕ} {u v : Word} (hw : Record.legWords Cat K r i j = some (u, v))
    (k : Fin P.R.signature.coupons) :
    List.Forall₂ (KeyLeaf Cat K r leg) (occKeys leg i j u v)
      (plusVarLeaves (Cat.wrapOcc r.program (leg i j) k u v)) := by
  simp only [occKeys, PlusCatalogue.wrapOcc, plusVarLeaves]
  rw [List.append_assoc]
  refine List.rel_append ?_
    (List.rel_append (.cons (show KeyLeaf Cat K r leg (.occ i j) (.occ k) from ⟨k, rfl⟩) .nil) ?_)
  · exact keyed_readsAt hw u 0 fun m a h => by
      rw [Nat.zero_add, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  · exact keyed_readsAt hw v u.length fun m a h => by
      rw [List.getElem?_append_right (by omega), show u.length + m - u.length = m by omega]; exact h

theorem keyed_occAt {i j : ℕ} {u v : Word} (hw : Record.legWords Cat K r i j = some (u, v))
    {k : Option (Fin P.R.signature.coupons)} {x : CExpr P.R.signature}
    (h : Cat.occAt r.program leg i j k u v = some x) :
    List.Forall₂ (KeyLeaf Cat K r leg) (occKeys leg i j u v) (plusVarLeaves x) := by
  unfold PlusCatalogue.occAt at h
  obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact keyed_wrapOcc hw k

end Legs

end SymPlGH.Paper.Section14Record
