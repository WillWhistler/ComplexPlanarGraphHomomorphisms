module

public import SymPlGH.Even.Direct.Cut.CutOrigins
public import SymPlGH.Even.Direct.Cut.CutOriginsSpec
public import SymPlGH.Even.Direct.Cut.CutGraphInit
public import SymPlGH.Even.Direct.Cut.CutGraphRun
public import SymPlGH.Even.Direct.Route.RouteTDKappaP

/-!
# The word nodes of the compiled expression at the keys of the tracking elimination

Lemmas 14.22, 14.23, 14.36 and 14.37.

The word nodes of an expression are its tables, identities, cups and caps, in the order of the evaluator
(`WordNodeAt`); a condition at every word node by place is a condition at every word node read at a right lift
(`wordNodesFit_of_wordNodeAt`). The tracking elimination keeps, at every word node of the expression of a node, the
origin of its key (`NodeKeys`, `WordKeys`): a word node of a vertex keeps the key it has there, with the origin
`.word v k`; a rotation adds its cup and its cap, with the origins `.rotCup` and `.rotCap`; the cap of a ribbon has the
origin `.ribCap`; every identity it adds has no key. The steps of the elimination keep this (`wordKeys_elimStepKt`),
so every word node of the compiled expression sits at a key as its origin says (`nodeKeys_finalKt`), and the ports of
the origins are ports of the state (`originPorts_finalKt`): a rotation turns the first port of a row, a cap closes two
ports of the rows.

The word nodes of an owner are those of its compiled recipe, the readers of its strand starts being identities
(`wordNodeAt_withReads`); the word node at a place of a compiled recipe lies in one of its leaves, and every table of
entries keyed in the ranges of the word nodes of the subrecipes has there the entry of the leaf
(`leaf_of_wordNodeAt`). So a table of the compiled expression with a key sits at a table coupon of list `1` of an
owner, whose pieces and segments are those of the coupon (`tableKey_finalKt`); a cap of the compiled expression is the
cap of a word of an owner, with no key exactly on a word of rail letters, or the cap of a rotation or of a ribbon
(`capKey_finalKt`); a cup is the cup of a word of an owner, with its key, or the cup of a rotation (`cupKey_finalKt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The word node at a place -/

section Nodes

variable {n : ℕ} {S : CouponSignature n}

/-- **The word node at a place of an expression** (Lemma 14.34): `J` is the table, identity, cup or cap at the place
`off` among the word nodes of the expression, in the order of the evaluator (`wordCount`). -/
def WordNodeAt : CExpr S → ℕ → CExpr S → Prop
  | .table l s t, off, J => off = 0 ∧ J = .table l s t
  | .identity q, off, J => off = 0 ∧ J = .identity q
  | .cup q, off, J => off = 0 ∧ J = .cup q
  | .cap q, off, J => off = 0 ∧ J = .cap q
  | .comp f g, off, J => WordNodeAt f off J ∨ (wordCount f ≤ off ∧ WordNodeAt g (off - wordCount f) J)
  | .tensor f g, off, J => WordNodeAt f off J ∨ (wordCount f ≤ off ∧ WordNodeAt g (off - wordCount f) J)
  | .occ _, _, _ => False
  | .read _, _, _ => False
  | .select _, _, _ => False

/-- A word node lies before the number of word nodes. -/
theorem wordNodeAt_lt : ∀ (c : CExpr S) (off : ℕ) (J : CExpr S), WordNodeAt c off J → off < wordCount c
  | .table _ _ _, _, _, h => by rw [h.1]; simp [wordCount]
  | .identity _, _, _, h => by rw [h.1]; simp [wordCount]
  | .cup _, _, _, h => by rw [h.1]; simp [wordCount]
  | .cap _, _, _, h => by rw [h.1]; simp [wordCount]
  | .comp f g, off, J, h => by
      simp only [wordCount]
      rcases h with h | ⟨h1, h2⟩
      · have := wordNodeAt_lt f off J h; omega
      · have := wordNodeAt_lt g _ J h2; omega
  | .tensor f g, off, J, h => by
      simp only [wordCount]
      rcases h with h | ⟨h1, h2⟩
      · have := wordNodeAt_lt f off J h; omega
      · have := wordNodeAt_lt g _ J h2; omega
  | .occ _, _, _, h => h.elim
  | .read _, _, _, h => h.elim
  | .select _, _, _, h => h.elim

/-- **An expression whose word nodes are identities.** -/
def IdNodes (c : CExpr S) : Prop := ∀ off J, WordNodeAt c off J → ∃ w, J = .identity w

/-- A composite of expressions with identity word nodes has identity word nodes. -/
theorem IdNodes.comp {f g : CExpr S} (hf : IdNodes f) (hg : IdNodes g) : IdNodes (.comp f g) := by
  intro off J h
  rcases h with h | ⟨-, h⟩
  · exact hf _ _ h
  · exact hg _ _ h

/-- A tensor of expressions with identity word nodes has identity word nodes. -/
theorem IdNodes.tensor {f g : CExpr S} (hf : IdNodes f) (hg : IdNodes g) : IdNodes (.tensor f g) := by
  intro off J h
  rcases h with h | ⟨-, h⟩
  · exact hf _ _ h
  · exact hg _ _ h

/-- An identity has identity word nodes. -/
theorem idNodes_identity (w : ℕ × Bool) : IdNodes (.identity w : CExpr S) := fun _ _ h => ⟨w, h.2⟩

/-- An occurrence has identity word nodes. -/
theorem idNodes_occ (k : Fin S.coupons) : IdNodes (.occ k : CExpr S) := fun _ _ h => h.elim

/-- A read has identity word nodes. -/
theorem idNodes_read (a : Fin n) : IdNodes (.read a : CExpr S) := fun _ _ h => h.elim

/-- A selection has identity word nodes. -/
theorem idNodes_select (ls : List (Fin n)) : IdNodes (.select ls : CExpr S) := fun _ _ h => h.elim

/-- An identity row has identity word nodes. -/
theorem idNodes_idRow (e0 : ℕ) (addr : ℕ → ℕ) : ∀ row : List (ℕ × Bool), IdNodes (idRow (S := S) e0 addr row)
  | [] => idNodes_identity _
  | _ :: row => .tensor (idNodes_identity _) (idNodes_idRow e0 addr row)

/-- A read piece has identity word nodes. -/
theorem idNodes_readPiece (a : Fin n) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) : IdNodes (readPiece (S := S) a u) :=
  .tensor (idNodes_identity _) (.tensor (.comp (idNodes_identity _) (idNodes_read _)) (idNodes_identity _))

/-- A read layer over a piece with identity word nodes has identity word nodes. -/
theorem idNodes_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) {piece : CExpr S} (hp : IdNodes piece) :
    ∀ row : List (ℕ × Bool), IdNodes (readLayer e0 addr q0 piece row)
  | [] => idNodes_identity _
  | q :: row => .tensor (by split; exacts [hp, idNodes_identity _]) (idNodes_readLayer e0 addr q0 hp row)

/-- A cut layer has identity word nodes. -/
theorem idNodes_cutLayer (a : Fin n) (A : ℕ) (t : ℕ × ℕ × ℕ) : IdNodes (cutLayer (S := S) a A t) :=
  .tensor (idNodes_identity _) (idNodes_readPiece _ _)

/-- An occurrence expression has identity word nodes. -/
theorem idNodes_occExpr (k : Fin S.coupons) : IdNodes (occExpr k : CExpr S) :=
  .comp (idNodes_select _) (.comp (idNodes_occ _) (idNodes_select _))

/-- A decoder expression has identity word nodes. -/
theorem idNodes_decoderExpr (k : Fin S.coupons) (r : ℕ) : IdNodes (decoderExpr k r : CExpr S) :=
  .comp (idNodes_select _) (.comp (idNodes_occ _) (.tensor (idNodes_select _) (idNodes_identity _)))

/-- A tensor of expressions with identity word nodes has identity word nodes. -/
theorem idNodes_tensorList : ∀ (cs : List (CExpr S)), (∀ c ∈ cs, IdNodes c) → ∀ r, tensorList cs = some r → IdNodes r
  | [], _, r, h => by simp [tensorList] at h
  | [c], hc, r, h => by
      simp only [tensorList, Option.some.injEq] at h
      exact h ▸ hc c List.mem_cons_self
  | c :: c' :: cs, hc, r, h => by
      change (tensorList (c' :: cs)).map (CExpr.tensor c) = some r at h
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
      exact .tensor (hc c List.mem_cons_self)
        (idNodes_tensorList (c' :: cs) (fun x hx => hc x (List.mem_cons_of_mem _ hx)) r' hr')

/-- Fresh pieces have identity word nodes. -/
theorem idNodes_zipWith_freshPiece (rl : Letter → Fin n) (ws : WordProgram) :
    ∀ (bs : List Bool) (xs : List ℕ), ∀ c ∈ List.zipWith (freshPiece (S := S) rl ws) bs xs, IdNodes c
  | [], _, c, hc => by simp at hc
  | _ :: _, [], c, hc => by simp at hc
  | b :: bs, x :: xs, c, hc => by
      rw [List.zipWith_cons_cons] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · cases b
        · exact idNodes_identity _
        · exact .comp (idNodes_identity _) (idNodes_read _)
      · exact idNodes_zipWith_freshPiece rl ws bs xs c hc

/-- A fresh read has identity word nodes. -/
theorem idNodes_freshReadOf {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} {r : CExpr S}
    (h : freshReadOf NT ws l s t = some r) : IdNodes r := by
  unfold freshReadOf at h
  split_ifs at h
  exact idNodes_tensorList _ (idNodes_zipWith_freshPiece _ ws _ _) r h

/-- An input read has identity word nodes. -/
theorem idNodes_inReadOf {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ} {ri : CExpr S}
    (h : inReadOf NT ws l s t = some ri) : IdNodes ri := by
  unfold inReadOf at h
  split at h
  · exact absurd h (by simp)
  · split_ifs at h
    exact idNodes_tensorList _ (idNodes_zipWith_freshPiece _ ws _ _) ri h

/-- **The word nodes of a node with the readers of its strand starts** are those of the node and identities. -/
theorem wordNodeAt_withReads (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S) (off : ℕ) (J : CExpr S),
      WordNodeAt (withReads letter endOf e0 addr row pieces c) off J → WordNodeAt c off J ∨ ∃ w, J = .identity w
  | [], _, _, _, h => Or.inl h
  | st :: rest, c, off, J, h => by
      have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
        simp only [withReads, List.foldl_cons]
      rw [hW] at h
      rcases wordNodeAt_withReads letter endOf e0 addr row rest _ off J h with h | h
      · split_ifs at h
        · rcases h with h | ⟨-, h⟩
          · exact Or.inl h
          · exact Or.inr (idNodes_readLayer e0 addr _ (idNodes_readPiece _ _) row _ _ h)
        · exact Or.inl h
      · exact Or.inr h

/-- **The word nodes of the expression of a coupon of a recipe**: at a table of list `1` its table, after the word nodes
of the readers of its read inputs; identities otherwise. -/
theorem wordNodeAt_couponExpr {NT : NodeTables S} {ws : WordProgram} {l s t off : ℕ} {J : CExpr S}
    (h : WordNodeAt (couponExpr NT ws l s t) off J) :
    (∃ w, J = .identity w) ∨
      (NT.listOne l = true ∧ J = .table l (s, false) (t, false) ∧ off = inWords NT ws l s t) := by
  have htab : ∀ o, WordNodeAt (tableExpr NT ws l s t) o J →
      (∃ w, J = .identity w) ∨ (J = .table l (s, false) (t, false) ∧ o = 0) := by
    intro o ho
    unfold tableExpr at ho
    split at ho
    · rcases ho with ⟨h0, rfl⟩ | ⟨-, ho⟩
      · exact Or.inr ⟨rfl, h0⟩
      · exact Or.inl (idNodes_freshReadOf ‹_› _ _ ho)
    · exact Or.inr ⟨ho.2, ho.1⟩
  unfold couponExpr at h
  by_cases hl : NT.listOne l = true
  · rw [ite_eq_left hl] at h
    cases hri : inReadOf NT ws l s t with
    | none =>
        rw [hri] at h
        rcases htab off h with h | ⟨rfl, ho⟩
        · exact Or.inl h
        · exact Or.inr ⟨hl, rfl, by rw [ho, inWords_of_none hri]⟩
    | some ri =>
        rw [hri] at h
        rcases h with h | ⟨hle, h⟩
        · exact Or.inl (idNodes_inReadOf hri _ _ h)
        · rcases htab _ h with h | ⟨rfl, ho⟩
          · exact Or.inl h
          · refine Or.inr ⟨hl, rfl, ?_⟩
            have hw : inWords NT ws l s t = wordCount ri := by simp [inWords, hri]
            rw [hw]
            omega
  · rw [ite_eq_right hl] at h
    left
    split at h
    · split at h
      · exact idNodes_decoderExpr _ _ _ _ h
      · exact idNodes_occExpr _ _ _ h
    · exact ⟨_, h.2⟩

/-- **The word nodes of a compiled cap**: the identities of the read layers of its cuts, then the cap. -/
theorem wordNodeAt_cutCap (letter : ℕ × Bool → Fin n) (A : ℕ) :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (off : ℕ) (J : CExpr S), WordNodeAt (cutCap letter A ts) off J →
      (∃ w, J = .identity w) ∨ (J = .cap (A, false) ∧ off = 4 * ts.length)
  | [], off, J, h => Or.inr ⟨h.2, by rw [h.1]; rfl⟩
  | t :: ts, off, J, h => by
      rcases h with h | ⟨hle, h⟩
      · exact Or.inl (idNodes_cutLayer _ _ _ _ _ h)
      · have hw : wordCount (cutLayer (S := S) (letter (t.2.1, false)) A t) = 4 := by
          simp [cutLayer, readPiece, wordCount]
        rw [hw] at hle h
        rcases wordNodeAt_cutCap letter A ts _ J h with h | ⟨rfl, ho⟩
        · exact Or.inl h
        · refine Or.inr ⟨rfl, ?_⟩
          simp only [List.length_cons]
          omega

end Nodes

/-! ## Conditions at the word nodes read at a right lift -/

section Fit

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A condition at every word node by place gives the condition at every word node read at a right lift**, the word
nodes in their order. -/
theorem wordNodesFit_of_wordNodeAt (Q : CExpr R₀.signature → ℕ → Prop) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (off₀ : ℕ), (∀ off J, WordNodeAt c off J → Q J (off₀ + off)) →
      WordNodesFit T X ws (fun _ J off => Q J off) ρ c off₀
  | .comp f g, ρ, off₀, h =>
      ⟨wordNodesFit_of_wordNodeAt Q f ρ off₀ fun off J hJ => h off J (Or.inl hJ),
        wordNodesFit_of_wordNodeAt Q g ρ _ fun off J hJ => by
          have := h (off + wordCount f) J (Or.inr ⟨Nat.le_add_left _ _, by rwa [Nat.add_sub_cancel]⟩)
          rwa [← nWord_eq_wordCount, Nat.add_comm off (nWord f), ← Nat.add_assoc] at this⟩
  | .tensor f g, ρ, off₀, h =>
      ⟨wordNodesFit_of_wordNodeAt Q f _ off₀ fun off J hJ => h off J (Or.inl hJ),
        wordNodesFit_of_wordNodeAt Q g ρ _ fun off J hJ => by
          have := h (off + wordCount f) J (Or.inr ⟨Nat.le_add_left _ _, by rwa [Nat.add_sub_cancel]⟩)
          rwa [← nWord_eq_wordCount, Nat.add_comm off (nWord f), ← Nat.add_assoc] at this⟩
  | .table l s t, _, off₀, h => by
      have h0 := h 0 (.table l s t) ⟨rfl, rfl⟩
      rw [Nat.add_zero] at h0
      exact h0
  | .identity q, _, off₀, h => by
      have h0 := h 0 (.identity q) ⟨rfl, rfl⟩
      rw [Nat.add_zero] at h0
      exact h0
  | .cup q, _, off₀, h => by
      have h0 := h 0 (.cup q) ⟨rfl, rfl⟩
      rw [Nat.add_zero] at h0
      exact h0
  | .cap q, _, off₀, h => by
      have h0 := h 0 (.cap q) ⟨rfl, rfl⟩
      rw [Nat.add_zero] at h0
      exact h0
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial

end Fit

/-! ## The keys at the word nodes along the elimination -/

section Keys

variable {L : ExactFieldPresentation} {R : RecordDatum L} (ex : ℕ → CExpr R.signature) (kv : ℕ → List ℕ) (N : ℕ)
  (addr : ℕ → ℕ)

/-- **The keys at a word node of a tracked node** (Lemma 14.34): a word node `k` of a vertex `v < N`
of expression `ex v`
has the key with the origin `.word v k` exactly when `k` is a key of the vertex (`kv v`); the cup and the cap of a
rotation of a port have the origins `.rotCup` and `.rotCap` of the port, the cap of a ribbon the origin `.ribCap` of its
two ports; an identity added by the elimination has no key. -/
def NodeKeys (keys : List (ℕ × KeyOrigin)) (off : ℕ) (J : CExpr R.signature) : Prop :=
  (∃ v k, v < N ∧ WordNodeAt (ex v) k J ∧ ∀ o, (off, o) ∈ keys ↔ o = .word v k ∧ k ∈ kv v) ∨
  (∃ q P, J = .cup ((portAt addr q).1, !(portAt addr q).2) ∧ ∀ o, (off, o) ∈ keys ↔ o = .rotCup q P) ∨
  (∃ q P, J = .cap (portAt addr q) ∧ ∀ o, (off, o) ∈ keys ↔ o = .rotCap q P) ∨
  (∃ q P₀ P₁, J = .cap (portAt addr q) ∧ ∀ o, (off, o) ∈ keys ↔ o = .ribCap (q.1, !q.2) P₀ q P₁) ∨
  (∃ w, J = .identity w ∧ ∀ o, (off, o) ∉ keys)

/-- **The keys of a tracked node sit at its word nodes as their origins say.** -/
def WordKeys (x : NodeKt R) : Prop := ∀ off J, WordNodeAt x.1 off J → NodeKeys ex kv N addr x.2.2.1 off J

variable {ex kv N addr} {NT : NodeTables R.signature}

/-- The same origins at another place give the same keys there. -/
theorem NodeKeys.of_iff {keys keys' : List (ℕ × KeyOrigin)} {off off' : ℕ} {J : CExpr R.signature}
    (h : NodeKeys ex kv N addr keys off J) (hk : ∀ o, (off', o) ∈ keys' ↔ (off, o) ∈ keys) :
    NodeKeys ex kv N addr keys' off' J := by
  rcases h with ⟨v, k, hv, hJ, hi⟩ | ⟨q, P, hJ, hi⟩ | ⟨q, P, hJ, hi⟩ | ⟨q, P₀, P₁, hJ, hi⟩ | ⟨w, hJ, hno⟩
  · exact Or.inl ⟨v, k, hv, hJ, fun o => (hk o).trans (hi o)⟩
  · exact Or.inr (Or.inl ⟨q, P, hJ, fun o => (hk o).trans (hi o)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨q, P, hJ, fun o => (hk o).trans (hi o)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, P₀, P₁, hJ, fun o => (hk o).trans (hi o)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w, hJ, fun o ho => hno o ((hk o).mp ho)⟩)))

/-- The origins placed after `m` variables at another place give the keys there. -/
theorem NodeKeys.shift {keys keys' : List (ℕ × KeyOrigin)} {off off' : ℕ} {J : CExpr R.signature} (m : ℕ)
    (h : NodeKeys ex kv N addr keys off J)
    (hk : ∀ o, (off', o) ∈ keys' ↔ ∃ o₀, (off, o₀) ∈ keys ∧ o = o₀.shift m) :
    NodeKeys ex kv N addr keys' off' J := by
  rcases h with ⟨v, k, hv, hJ, hi⟩ | ⟨q, P, hJ, hi⟩ | ⟨q, P, hJ, hi⟩ | ⟨q, P₀, P₁, hJ, hi⟩ | ⟨w, hJ, hno⟩
  · refine Or.inl ⟨v, k, hv, hJ, fun o => ?_⟩
    rw [hk o]
    constructor
    · rintro ⟨o₀, h₀, rfl⟩
      obtain ⟨rfl, hk'⟩ := (hi o₀).mp h₀
      exact ⟨rfl, hk'⟩
    · rintro ⟨rfl, hk'⟩
      exact ⟨.word v k, (hi _).mpr ⟨rfl, hk'⟩, rfl⟩
  · refine Or.inr (Or.inl ⟨q, AccTerm.shift m P, hJ, fun o => ?_⟩)
    rw [hk o]
    constructor
    · rintro ⟨o₀, h₀, rfl⟩
      rw [(hi o₀).mp h₀]
      rfl
    · rintro rfl
      exact ⟨.rotCup q P, (hi _).mpr rfl, rfl⟩
  · refine Or.inr (Or.inr (Or.inl ⟨q, AccTerm.shift m P, hJ, fun o => ?_⟩))
    rw [hk o]
    constructor
    · rintro ⟨o₀, h₀, rfl⟩
      rw [(hi o₀).mp h₀]
      rfl
    · rintro rfl
      exact ⟨.rotCap q P, (hi _).mpr rfl, rfl⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨q, AccTerm.shift m P₀, AccTerm.shift m P₁, hJ, fun o => ?_⟩)))
    rw [hk o]
    constructor
    · rintro ⟨o₀, h₀, rfl⟩
      rw [(hi o₀).mp h₀]
      rfl
    · rintro rfl
      exact ⟨.ribCap (q.1, !q.2) P₀ q P₁, (hi _).mpr rfl, rfl⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨w, hJ, fun o ho => ?_⟩)))
    obtain ⟨o₀, h₀, -⟩ := (hk o).mp ho
    exact hno o₀ h₀

/-- An identity without key has the keys of an identity. -/
theorem nodeKeys_identity {keys : List (ℕ × KeyOrigin)} {off : ℕ} {w : ℕ × Bool} (h : ∀ o, (off, o) ∉ keys) :
    NodeKeys ex kv N addr keys off (.identity w) :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨w, rfl, h⟩)))

variable (e0 : ℕ)

/-- The word nodes of a rotated expression: the cup of the rotation, the word nodes of the expression moved by two, the
cap of the rotation, and identities around them. -/
theorem wordNodeAt_rotNode {q : ℕ × Bool} {row : List (ℕ × Bool)} {c : CExpr R.signature} {off : ℕ}
    {J : CExpr R.signature} (h : WordNodeAt (rotNode e0 addr q row c) off J) :
    (off = 0 ∧ J = .cup ((portAt addr q).1, !(portAt addr q).2)) ∨ (2 ≤ off ∧ WordNodeAt c (off - 2) J) ∨
      (off = wordCount c + 3 ∧ J = .cap (portAt addr q)) ∨
      ((∃ w, J = .identity w) ∧ (off = 1 ∨ wordCount c + 2 = off ∨ wordCount c + 4 ≤ off)) := by
  simp only [rotNode, rotateExpr, WordNodeAt, wordCount] at h
  rcases h with ((⟨h0, rfl⟩ | ⟨h1, (⟨h2, rfl⟩ | ⟨h3, h⟩) | ⟨h4, h5, rfl⟩⟩) |
    ⟨h6, (⟨h7, rfl⟩ | ⟨h8, h⟩) | ⟨h9, h10, rfl⟩⟩)
  · exact Or.inl ⟨h0, rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨⟨_, rfl⟩, Or.inl (by omega)⟩))
  · exact Or.inr (Or.inl ⟨by omega, by rw [show off - 2 = off - 1 - 1 by omega]; exact h⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨⟨_, rfl⟩, Or.inr (Or.inl (by omega))⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))
  · obtain ⟨w, rfl⟩ := idNodes_idRow e0 addr row _ _ h
    exact Or.inr (Or.inr (Or.inr ⟨⟨w, rfl⟩, Or.inr (Or.inr (by omega))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨⟨_, rfl⟩, Or.inr (Or.inr (by omega))⟩))

/-- **A rotation keeps the keys at the word nodes**, the cup and the cap of the rotation with their origins. -/
theorem wordKeys_rotNodeKt (q : ℕ × Bool) (row : List (ℕ × Bool)) {x : NodeKt R} (hk : KeysOK x)
    (h : WordKeys ex kv N addr x) : WordKeys ex kv N addr (rotNodeKt e0 addr q row x) := by
  intro off J hJ
  have hW : wordCount (CExpr.comp (.cup ((portAt addr q).1, !(portAt addr q).2))
      (.tensor (.tensor (.identity ((portAt addr q).1, !(portAt addr q).2)) x.1) (.identity (portAt addr q)))) =
      wordCount x.1 + 3 := by
    simp only [wordCount]
    omega
  have hmem : ∀ o, (off, o) ∈ (rotNodeKt e0 addr q row x).2.2.1 ↔
      (off = 0 ∧ o = .rotCup q (AccTerm.mul (.inv (rootTerm x.1 0)) (x.2.1.headD .one))) ∨
        (2 ≤ off ∧ (off - 2, o) ∈ x.2.2.1) ∨ (off = wordCount x.1 + 3 ∧ o = .rotCap q (x.2.1.headD .one)) := by
    intro o
    simp only [rotNodeKt, hW, List.mem_append, List.mem_singleton, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ((⟨rfl, rfl⟩ | ⟨t, ht, h1, rfl⟩) | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
        rw [show off - 2 = t.1 by omega]
        exact ht
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨h2, ht⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨(off - 2, o), ht, by omega, rfl⟩)
      · exact Or.inr ⟨rfl, rfl⟩
  have hlt := hk.1
  rcases wordNodeAt_rotNode e0 hJ with ⟨rfl, rfl⟩ | ⟨h2, hJ'⟩ | ⟨rfl, rfl⟩ | ⟨⟨w, rfl⟩, hoff⟩
  · refine Or.inr (Or.inl ⟨q, AccTerm.mul (.inv (rootTerm x.1 0)) (x.2.1.headD .one), rfl, fun o => ?_⟩)
    rw [hmem o]
    constructor
    · rintro (⟨-, rfl⟩ | ⟨h2, -⟩ | ⟨h3, -⟩)
      · rfl
      · omega
      · omega
    · rintro rfl
      exact Or.inl ⟨rfl, rfl⟩
  · have hl := wordNodeAt_lt _ _ _ hJ'
    refine NodeKeys.of_iff (h _ _ hJ') fun o => ?_
    rw [hmem o]
    constructor
    · rintro (⟨h0, -⟩ | ⟨-, ht⟩ | ⟨h3, -⟩)
      · omega
      · exact ht
      · omega
    · intro ht
      exact Or.inr (Or.inl ⟨h2, ht⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨q, x.2.1.headD .one, rfl, fun o => ?_⟩))
    rw [hmem o]
    constructor
    · rintro (⟨h0, -⟩ | ⟨-, ht⟩ | ⟨-, rfl⟩)
      · omega
      · have := hlt _ ht
        simp only at this
        omega
      · rfl
    · rintro rfl
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · refine nodeKeys_identity fun o ho => ?_
    rcases (hmem o).mp ho with ⟨h0, -⟩ | ⟨h2, ht⟩ | ⟨h3, -⟩
    · omega
    · have := hlt _ ht
      simp only at this
      omega
    · omega

/-- **A cap of two ports keeps the keys at the word nodes**, the cap with the origin of the ribbon. -/
theorem wordKeys_capNodeKt (Dd : ReplayDeco) (p : MacroState) (p' : ℕ × Bool) (row : List (ℕ × Bool))
    {x : NodeKt R} (hk : KeysOK x) (h : WordKeys ex kv N addr x) :
    WordKeys ex kv N addr (capNodeKt NT Dd p e0 addr p' row x) := by
  intro off J hJ
  have hmem : ∀ o, (off, o) ∈ (capNodeKt NT Dd p e0 addr p' row x).2.2.1 ↔ (off, o) ∈ x.2.2.1 ∨
      (off = wordCount x.1 ∧ o = .ribCap (p'.1, !p'.2) (x.2.1.headD .one) p' ((x.2.1.drop 1).headD .one)) := by
    intro o
    simp only [capNodeKt, List.mem_append, List.mem_singleton, Prod.mk.injEq]
  have hlt := hk.1
  simp only [capNodeKt, capNode, WordNodeAt, wordCount] at hJ
  rcases hJ with hJ | ⟨hle, (⟨h0, rfl⟩ | ⟨h1, hJ⟩)⟩
  · have hl := wordNodeAt_lt _ _ _ hJ
    refine NodeKeys.of_iff (h _ _ hJ) fun o => ?_
    rw [hmem o]
    constructor
    · rintro (ht | ⟨h0, -⟩)
      · exact ht
      · omega
    · exact Or.inl
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨p', x.2.1.headD .one, (x.2.1.drop 1).headD .one, rfl, fun o => ?_⟩)))
    rw [hmem o]
    constructor
    · rintro (ht | ⟨-, rfl⟩)
      · have := hlt _ ht
        simp only at this
        omega
      · rfl
    · rintro rfl
      exact Or.inr ⟨by omega, rfl⟩
  · obtain ⟨w, rfl⟩ := idNodes_idRow e0 addr row _ _ hJ
    refine nodeKeys_identity fun o ho => ?_
    rcases (hmem o).mp ho with ht | ⟨h0, -⟩
    · have := hlt _ ht
      simp only at this
      omega
    · omega

/-- **The tensor product keeps the keys at the word nodes**, those of the second node placed after the first. -/
theorem wordKeys_tensorKt {x y : NodeKt R} (hkx : KeysOK x) (hx : WordKeys ex kv N addr x)
    (hy : WordKeys ex kv N addr y) : WordKeys ex kv N addr (tensorKt x y) := by
  intro off J hJ
  have hmem : ∀ o, (off, o) ∈ (tensorKt x y).2.2.1 ↔ (off, o) ∈ x.2.2.1 ∨
      ∃ o₀, wordCount x.1 ≤ off ∧ (off - wordCount x.1, o₀) ∈ y.2.2.1 ∧
        o = o₀.shift (CExpr.varKinds x.1).length := by
    intro o
    simp only [tensorKt, List.mem_append, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro (ht | ⟨t, ht, h1, rfl⟩)
      · exact Or.inl ht
      · refine Or.inr ⟨t.2, by omega, ?_, rfl⟩
        rw [show off - wordCount x.1 = t.1 by omega]
        exact ht
    · rintro (ht | ⟨o₀, hle, ht, rfl⟩)
      · exact Or.inl ht
      · exact Or.inr ⟨(off - wordCount x.1, o₀), ht, by omega, rfl⟩
  rcases hJ with hJ | ⟨hle, hJ⟩
  · have hl := wordNodeAt_lt _ _ _ hJ
    refine NodeKeys.of_iff (hx _ _ hJ) fun o => ?_
    rw [hmem o]
    constructor
    · rintro (ht | ⟨-, hle, -, -⟩)
      · exact ht
      · omega
    · exact Or.inl
  · refine NodeKeys.shift (CExpr.varKinds x.1).length (hy _ _ hJ) fun o => ?_
    rw [hmem o]
    constructor
    · rintro (ht | ⟨o₀, -, ht, rfl⟩)
      · have := hkx.1 _ ht
        simp only at this
        omega
      · exact ⟨o₀, ht, rfl⟩
    · rintro ⟨o₀, ht, rfl⟩
      exact Or.inr ⟨o₀, hle, ht, rfl⟩

/-- Iterated rotation keeps the keys admissible and the word nodes at their keys. -/
theorem wordKeys_rotKKt : ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeKt R), KeysOK s.2 → WordKeys ex kv N addr s.2 →
    KeysOK (rotKKt e0 addr k s).2 ∧ WordKeys ex kv N addr (rotKKt e0 addr k s).2
  | 0, _, hk, h => ⟨hk, h⟩
  | _ + 1, ([], _), hk, h => ⟨hk, h⟩
  | k + 1, (q :: row, _), hk, h =>
      wordKeys_rotKKt k _ (keysOK_rotNodeKt e0 addr q row hk) (wordKeys_rotNodeKt e0 q row hk h)

/-- Fusing two nodes keeps the keys admissible and the word nodes at their keys. -/
theorem wordKeys_fuseNodesKt (Dd : ReplayDeco) (p : MacroState) (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeKt R}
    (hkx : KeysOK x.2) (hx : WordKeys ex kv N addr x.2) (hky : KeysOK y.2) (hy : WordKeys ex kv N addr y.2) :
    KeysOK (fuseNodesKt NT Dd p e0 addr e b x y).2 ∧ WordKeys ex kv N addr (fuseNodesKt NT Dd p e0 addr e b x y).2 := by
  obtain ⟨hkx', hx'⟩ := wordKeys_rotKKt e0 (x.1.idxOf (e, b) + 1) x hkx hx
  obtain ⟨hky', hy'⟩ := wordKeys_rotKKt e0 (y.1.idxOf (e, !b)) y hky hy
  obtain ⟨hkt, ht⟩ := wordKeys_rotKKt e0 ((rotKKt e0 addr (x.1.idxOf (e, b) + 1) x).1.length - 1)
    ((rotKKt e0 addr (x.1.idxOf (e, b) + 1) x).1 ++ (rotKKt e0 addr (y.1.idxOf (e, !b)) y).1,
      tensorKt (rotKKt e0 addr (x.1.idxOf (e, b) + 1) x).2 (rotKKt e0 addr (y.1.idxOf (e, !b)) y).2)
    (keysOK_tensorKt hkx' hky') (wordKeys_tensorKt hkx' hx' hy')
  exact ⟨keysOK_capNodeKt e0 addr NT Dd p _ _ hkt, wordKeys_capNodeKt e0 Dd p _ _ hkt ht⟩

/-- Capping a loop keeps the keys admissible and the word nodes at their keys. -/
theorem wordKeys_capLoopKt (Dd : ReplayDeco) (p : MacroState) (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeKt R}
    (hkx : KeysOK x.2) (hx : WordKeys ex kv N addr x.2) :
    KeysOK (capLoopKt NT Dd p e0 addr e b x).2 ∧ WordKeys ex kv N addr (capLoopKt NT Dd p e0 addr e b x).2 := by
  obtain ⟨hkx', hx'⟩ := wordKeys_rotKKt e0 (x.1.idxOf (e, b)) x hkx hx
  exact ⟨keysOK_capNodeKt e0 addr NT Dd p _ _ hkx', wordKeys_capNodeKt e0 Dd p _ _ hkx' hx'⟩

/-- A tracking elimination step keeps the keys admissible and the word nodes at their keys. -/
theorem wordKeys_elimStepKt (Dd : ReplayDeco) (p : MacroState) (nodes : List (List (ℕ × Bool) × NodeKt R))
    (h : ∀ n ∈ nodes, KeysOK n.2 ∧ WordKeys ex kv N addr n.2) :
    ∀ n ∈ elimStepKt NT Dd p e0 addr nodes, KeysOK n.2 ∧ WordKeys ex kv N addr n.2 := by
  unfold elimStepKt
  rcases hf : fuseSplit nodes with _ | ⟨q, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨q, x, rest⟩
    · exact h
    · obtain ⟨perm, -, -⟩ := capSplit_spec hc
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · have hx := h x (perm.symm.subset List.mem_cons_self)
        exact wordKeys_capLoopKt e0 Dd p _ _ hx.1 hx.2
      · exact h n (perm.symm.subset (List.mem_cons_of_mem _ hn))
  · obtain ⟨perm, -, -⟩ := fuseSplit_spec hf
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · have hx := h x (perm.symm.subset List.mem_cons_self)
      have hy := h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
      exact wordKeys_fuseNodesKt e0 Dd p _ _ hx.1 hx.2 hy.1 hy.2
    · exact h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))

/-- The tracking elimination keeps the keys admissible and the word nodes at their keys. -/
theorem wordKeys_eliminateKt (Dd : ReplayDeco) (p : MacroState) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeKt R)), (∀ n ∈ nodes, KeysOK n.2 ∧ WordKeys ex kv N addr n.2) →
      ∀ n ∈ eliminateKt NT Dd p e0 addr k nodes, KeysOK n.2 ∧ WordKeys ex kv N addr n.2
  | 0, _, h => h
  | k + 1, nodes, h => wordKeys_eliminateKt Dd p k _ (wordKeys_elimStepKt e0 Dd p nodes h)

/-- Closing the nodes keeps the keys admissible and the word nodes at their keys. -/
theorem wordKeys_closeNodesKt : ∀ nodes : List (List (ℕ × Bool) × NodeKt R),
    (∀ n ∈ nodes, KeysOK n.2 ∧ WordKeys ex kv N addr n.2) →
      KeysOK (closeNodesKt e0 nodes) ∧ WordKeys ex kv N addr (closeNodesKt e0 nodes)
  | [], _ => ⟨⟨fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩, fun off J hJ =>
      by obtain ⟨-, rfl⟩ := hJ; exact nodeKeys_identity fun _ h => absurd h List.not_mem_nil⟩
  | x :: rest, h => by
      have hx := h x List.mem_cons_self
      have hr := wordKeys_closeNodesKt rest fun n hn => h n (List.mem_cons_of_mem _ hn)
      exact ⟨keysOK_tensorKt hx.1 hr.1, wordKeys_tensorKt hx.1 hx.2 hr.2⟩

end Keys

/-! ## The word nodes of the leaves of a compiled recipe -/

section Leaves

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))

/-- **A table of entries built along the recipes** (as `passTurns`, `passReadSegs`, `passPieces`): the entries of a
composite or a tensor product are those of its first arm, then those of its second arm after the word nodes of the
first, each arm at some state, and the keys of every subrecipe lie in the range of its word nodes. -/
structure RecipeKeyed {β σ : Type} (F : Recipe → ℕ → σ → List (ℕ × β)) : Prop where
  comp : ∀ f g o s, ∃ s₁ s₂, F (.comp f g) o s = F f o s₁ ++ F g (o + wordCount (recipeC NT ws ra cutsAt f)) s₂
  tensor : ∀ f g o s, ∃ s₁ s₂, F (.tensor f g) o s = F f o s₁ ++ F g (o + wordCount (recipeC NT ws ra cutsAt f)) s₂
  keys : ∀ r' o s, ∀ x ∈ F r' o s, o ≤ x.1 ∧ x.1 < o + wordCount (recipeC NT ws ra cutsAt r')

/-- A list keyed at or after a place has no value before it. -/
theorem lookup_eq_none_of_le_keys {β : Type} {ts : List (ℕ × β)} {o j : ℕ} (h : ∀ t ∈ ts, o ≤ t.1) (hj : j < o) :
    ts.lookup j = none := by
  simp only [List.lookup_eq_none_iff, bne_iff_ne, ne_eq]
  intro t ht e
  have := h t ht
  omega

/-- **The word node at a place of a compiled recipe lies in one of its leaves**, and every table of entries built
along the recipes has at that place the entry of the leaf. -/
theorem leaf_of_wordNodeAt : ∀ (r' : Recipe) (k : ℕ) (J : CExpr R.signature),
    WordNodeAt (recipeC NT ws ra cutsAt r') k J →
      ∃ e o', e ∈ leavesOf r' ∧ o' ≤ k ∧ WordNodeAt (recipeC NT ws ra cutsAt e) (k - o') J ∧
        ∀ {β σ : Type} (F : Recipe → ℕ → σ → List (ℕ × β)), RecipeKeyed NT ws ra cutsAt F → ∀ o s, ∃ s',
          (F r' o s).lookup (o + k) = (F e (o + o') s').lookup (o + k)
  | .comp f g, k, J, h => by
      rcases h with h | ⟨hle, h⟩
      · obtain ⟨e, o', he, hle', hJ, hF⟩ := leaf_of_wordNodeAt f k J h
        have hk : k < wordCount (recipeC NT ws ra cutsAt f) := wordNodeAt_lt _ _ _ h
        refine ⟨e, o', List.mem_append_left _ he, hle', hJ, fun F hK o s => ?_⟩
        obtain ⟨s₁, s₂, hc⟩ := hK.comp f g o s
        obtain ⟨s', hs'⟩ := hF F hK o s₁
        refine ⟨s', ?_⟩
        rw [hc, List.lookup_append, lookup_eq_none_of_le_keys (fun t ht => (hK.keys g _ s₂ t ht).1) (by omega),
          Option.or_none, hs']
      · obtain ⟨e, o', he, hle', hJ, hF⟩ := leaf_of_wordNodeAt g (k - wordCount (recipeC NT ws ra cutsAt f)) J h
        have hle0 : wordCount (recipeC NT ws ra cutsAt f) ≤ k := hle
        refine ⟨e, wordCount (recipeC NT ws ra cutsAt f) + o', List.mem_append_right _ he, by omega,
          by rwa [Nat.sub_add_eq], fun F hK o s => ?_⟩
        obtain ⟨s₁, s₂, hc⟩ := hK.comp f g o s
        obtain ⟨s', hs'⟩ := hF F hK (o + wordCount (recipeC NT ws ra cutsAt f)) s₂
        refine ⟨s', ?_⟩
        have e1 : o + wordCount (recipeC NT ws ra cutsAt f) + (k - wordCount (recipeC NT ws ra cutsAt f)) =
            o + k := by omega
        have e2 : o + wordCount (recipeC NT ws ra cutsAt f) + o' =
            o + (wordCount (recipeC NT ws ra cutsAt f) + o') := by omega
        rw [e1, e2] at hs'
        rw [hc, List.lookup_append, lookup_none_of_keys (fun t ht => (hK.keys f o s₁ t ht).2) (by omega),
          Option.none_or, hs']
  | .tensor f g, k, J, h => by
      rcases h with h | ⟨hle, h⟩
      · obtain ⟨e, o', he, hle', hJ, hF⟩ := leaf_of_wordNodeAt f k J h
        have hk : k < wordCount (recipeC NT ws ra cutsAt f) := wordNodeAt_lt _ _ _ h
        refine ⟨e, o', List.mem_append_left _ he, hle', hJ, fun F hK o s => ?_⟩
        obtain ⟨s₁, s₂, hc⟩ := hK.tensor f g o s
        obtain ⟨s', hs'⟩ := hF F hK o s₁
        refine ⟨s', ?_⟩
        rw [hc, List.lookup_append, lookup_eq_none_of_le_keys (fun t ht => (hK.keys g _ s₂ t ht).1) (by omega),
          Option.or_none, hs']
      · obtain ⟨e, o', he, hle', hJ, hF⟩ := leaf_of_wordNodeAt g (k - wordCount (recipeC NT ws ra cutsAt f)) J h
        have hle0 : wordCount (recipeC NT ws ra cutsAt f) ≤ k := hle
        refine ⟨e, wordCount (recipeC NT ws ra cutsAt f) + o', List.mem_append_right _ he, by omega,
          by rwa [Nat.sub_add_eq], fun F hK o s => ?_⟩
        obtain ⟨s₁, s₂, hc⟩ := hK.tensor f g o s
        obtain ⟨s', hs'⟩ := hF F hK (o + wordCount (recipeC NT ws ra cutsAt f)) s₂
        refine ⟨s', ?_⟩
        have e1 : o + wordCount (recipeC NT ws ra cutsAt f) + (k - wordCount (recipeC NT ws ra cutsAt f)) =
            o + k := by omega
        have e2 : o + wordCount (recipeC NT ws ra cutsAt f) + o' =
            o + (wordCount (recipeC NT ws ra cutsAt f) + o') := by omega
        rw [e1, e2] at hs'
        rw [hc, List.lookup_append, lookup_none_of_keys (fun t ht => (hK.keys f o s₁ t ht).2) (by omega),
          Option.none_or, hs']
  | .coupon l s t, k, J, h => ⟨.coupon l s t, 0, List.mem_singleton_self _, Nat.zero_le _,
      by rw [Nat.sub_zero]; exact h, fun _ _ o s => ⟨s, by rw [Nat.add_zero]⟩⟩
  | .identity w, k, J, h => ⟨.identity w, 0, List.mem_singleton_self _, Nat.zero_le _,
      by rw [Nat.sub_zero]; exact h, fun _ _ o s => ⟨s, by rw [Nat.add_zero]⟩⟩
  | .cup w, k, J, h => ⟨.cup w, 0, List.mem_singleton_self _, Nat.zero_le _,
      by rw [Nat.sub_zero]; exact h, fun _ _ o s => ⟨s, by rw [Nat.add_zero]⟩⟩
  | .cap w, k, J, h => ⟨.cap w, 0, List.mem_singleton_self _, Nat.zero_le _,
      by rw [Nat.sub_zero]; exact h, fun _ _ o s => ⟨s, by rw [Nat.add_zero]⟩⟩

/-- The leaves of a recipe are no composites and no tensor products. -/
theorem ne_comp_of_mem_leavesOf : ∀ {r' e : Recipe}, e ∈ leavesOf r' → ∀ f g, e ≠ .comp f g ∧ e ≠ .tensor f g
  | .comp _ _, _, h => by
      rcases List.mem_append.mp h with h | h
      · exact ne_comp_of_mem_leavesOf h
      · exact ne_comp_of_mem_leavesOf h
  | .tensor _ _, _, h => by
      rcases List.mem_append.mp h with h | h
      · exact ne_comp_of_mem_leavesOf h
      · exact ne_comp_of_mem_leavesOf h
  | .coupon _ _ _, _, h => by
      rw [List.mem_singleton.mp h]
      exact fun _ _ => ⟨Expr.noConfusion, Expr.noConfusion⟩
  | .identity _, _, h => by
      rw [List.mem_singleton.mp h]
      exact fun _ _ => ⟨Expr.noConfusion, Expr.noConfusion⟩
  | .cup _, _, h => by
      rw [List.mem_singleton.mp h]
      exact fun _ _ => ⟨Expr.noConfusion, Expr.noConfusion⟩
  | .cap _, _, h => by
      rw [List.mem_singleton.mp h]
      exact fun _ _ => ⟨Expr.noConfusion, Expr.noConfusion⟩

/-- **The word nodes of a leaf of a compiled recipe** (Lemma 14.34): the table of a coupon of list
`1`, after the readers
of its read inputs; the cup of a word; the cap of a word, after the read layers of its cuts; identities otherwise. -/
theorem wordNodeAt_leaf {e : Recipe} (he : ∀ f g, e ≠ .comp f g ∧ e ≠ .tensor f g) {k : ℕ} {J : CExpr R.signature}
    (h : WordNodeAt (recipeC NT ws ra cutsAt e) k J) :
    (∃ w, J = .identity w) ∨
      (∃ l s t, e = .coupon l s t ∧ NT.listOne l = true ∧ J = .table l (ra s, false) (ra t, false) ∧
        k = inWords NT ws l (ra s) (ra t)) ∨
      (∃ w, e = .cup w ∧ J = .cup (ra w, false) ∧ k = 0) ∨
      (∃ w, e = .cap w ∧ J = .cap (ra w, false) ∧ k = 4 * (cutsAt w).length) := by
  cases e with
  | coupon l s t =>
      rcases wordNodeAt_couponExpr (NT := NT) (ws := ws) (l := l) (s := ra s) (t := ra t) h with h | ⟨hl, rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨l, s, t, rfl, hl, rfl, rfl⟩)
  | identity w => exact Or.inl ⟨_, h.2⟩
  | cup w => exact Or.inr (Or.inr (Or.inl ⟨w, rfl, h.2, h.1⟩))
  | cap w =>
      rcases wordNodeAt_cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd) k J h with h | ⟨rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr ⟨w, rfl, rfl, by rw [List.length_map]⟩))
  | comp f g => exact absurd rfl (he f g).1
  | tensor f g => exact absurd rfl (he f g).2

/-- **The oracle values of a recipe are built along the recipes.** -/
theorem recipeKeyed_passTurns (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
    (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool) :
    RecipeKeyed NT ws ra cutsAt (fun r' o (s : ℕ × List AccTerm) =>
      passTurns NT ws ra cutsAt segs cw cv tabV rail r' o s.1 s.2) where
  comp f _ o s := ⟨s, (s.1 + nVars (recipeC NT ws ra cutsAt f), memOut NT ws ra cutsAt segs cw cv f o s.1 s.2), rfl⟩
  tensor f g _ s := ⟨(s.1, armIn NT ws ra cutsAt segs f g s.1 s.2),
    (s.1 + nVars (recipeC NT ws ra cutsAt f), s.2.drop (f.segSrc segs ra).length), rfl⟩
  keys r' o s := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail r' o s.1 s.2

/-- A key of a list is a key with a value. -/
theorem mem_map_fst_iff_lookup {β : Type} {ts : List (ℕ × β)} {k : ℕ} :
    k ∈ ts.map Prod.fst ↔ ∃ b, ts.lookup k = some b := by
  constructor
  · intro h
    cases hl : ts.lookup k with
    | none =>
        exfalso
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        have := List.lookup_eq_none_iff.mp hl t ht
        simp at this
    | some b => exact ⟨b, rfl⟩
  · rintro ⟨b, hb⟩
    exact List.mem_map.mpr ⟨(k, b), mem_of_lookup_eq hb, rfl⟩

/-- **The cap of a word has a key in the oracle values of a recipe exactly off a word of rail
letters** (Lemmas 14.22 and 14.36:
the genuine cap of a word of rails reads no slot), at the place of the cap of its leaf. -/
theorem key_passTurns_cap (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
    (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
    {r : Recipe} {w k o' : ℕ}
    (hF : ∀ {β σ : Type} (F : Recipe → ℕ → σ → List (ℕ × β)), RecipeKeyed NT ws ra cutsAt F → ∀ o s, ∃ s',
      (F r o s).lookup (o + k) = (F (.cap w) (o + o') s').lookup (o + k))
    (hko : k = o' + 4 * (cutsAt w).length) :
    k ∈ (passTurns NT ws ra cutsAt segs cw cv tabV rail r 0 0 []).map Prod.fst ↔
      railWord rail (portWordAt ws (ra w, false)) = false := by
  obtain ⟨u, hu⟩ := hF _ (recipeKeyed_passTurns NT ws ra cutsAt segs cw cv tabV rail) 0 (0, [])
  simp only [Nat.zero_add] at hu
  rw [mem_map_fst_iff_lookup, hu, hko]
  simp only [passTurns]
  split_ifs with hrw
  · simp [hrw]
  · simp [List.lookup, hrw]

/-- **The cup of a word has a key in the oracle values of a recipe**, at the place of the cup of its leaf. -/
theorem key_passTurns_cup (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
    (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
    {r : Recipe} {w k o' : ℕ}
    (hF : ∀ {β σ : Type} (F : Recipe → ℕ → σ → List (ℕ × β)), RecipeKeyed NT ws ra cutsAt F → ∀ o s, ∃ s',
      (F r o s).lookup (o + k) = (F (.cup w) (o + o') s').lookup (o + k))
    (hko : k = o') : k ∈ (passTurns NT ws ra cutsAt segs cw cv tabV rail r 0 0 []).map Prod.fst := by
  obtain ⟨u, hu⟩ := hF _ (recipeKeyed_passTurns NT ws ra cutsAt segs cw cv tabV rail) 0 (0, [])
  simp only [Nat.zero_add] at hu
  rw [mem_map_fst_iff_lookup, hu, hko]
  simp [passTurns]

end Leaves

/-! ## The ports of the origins of the keys -/

section Ports

variable {L : ExactFieldPresentation} {R : RecordDatum L} (pv : ℕ × Bool → Prop) (e0 : ℕ) (addr : ℕ → ℕ)
  {NT : NodeTables R.signature}

/-- **The ports of an origin of a key satisfy `pv`**: the port of a rotation, the two ports of the cap of a ribbon. -/
def OriginPorts : KeyOrigin → Prop
  | .word _ _ => True
  | .rotCup q _ => pv q
  | .rotCap q _ => pv q
  | .ribCap q₀ _ q₁ _ => pv q₀ ∧ pv q₁

/-- **The ports of a tracked node satisfy `pv`**: the ports of its row and the ports of the origins of its keys. -/
def RowPorts (n : List (ℕ × Bool) × NodeKt R) : Prop :=
  (∀ q ∈ n.1, pv q) ∧ ∀ t ∈ n.2.2.2.1, OriginPorts pv t.2

/-- Shifting a key origin does not change whether its ports are admissible. -/
theorem originPorts_shift (m : ℕ) : ∀ o : KeyOrigin, OriginPorts pv (o.shift m) ↔ OriginPorts pv o
  | .word _ _ => Iff.rfl
  | .rotCup _ _ => Iff.rfl
  | .rotCap _ _ => Iff.rfl
  | .ribCap _ _ _ _ => Iff.rfl

/-- **The rotations of a node rotate it at the ports of its row.** -/
theorem rowPorts_rotKKt : ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeKt R), RowPorts pv s →
    RowPorts pv (rotKKt e0 addr k s)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (q :: row, x), h => by
      rw [rotKKt]
      refine rowPorts_rotKKt k _ ⟨fun q' hq' => ?_, fun t ht => ?_⟩
      · rcases List.mem_append.mp hq' with hq' | hq'
        · exact h.1 q' (List.mem_cons_of_mem _ hq')
        · rw [List.mem_singleton.mp hq']
          exact h.1 q List.mem_cons_self
      · simp only [rotNodeKt, List.mem_append, List.mem_singleton, List.mem_map] at ht
        rcases ht with (rfl | ⟨t', ht', rfl⟩) | rfl
        · exact h.1 q List.mem_cons_self
        · exact h.2 t' ht'
        · exact h.1 q List.mem_cons_self

/-- The tensor of nodes with admissible row ports has admissible row ports. -/
theorem rowPorts_tensorKt {x y : List (ℕ × Bool) × NodeKt R} (hx : RowPorts pv x) (hy : RowPorts pv y) :
    RowPorts pv (x.1 ++ y.1, tensorKt x.2 y.2) := by
  refine ⟨fun q hq => ?_, fun t ht => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact hx.1 q hq
    · exact hy.1 q hq
  · simp only [tensorKt, List.mem_append, List.mem_map] at ht
    rcases ht with ht | ⟨t', ht', rfl⟩
    · exact hx.2 t ht
    · exact (originPorts_shift pv _ t'.2).mpr (hy.2 t' ht')

/-- Capping a node with admissible ports keeps the row ports admissible. -/
theorem rowPorts_capNodeKt (Dd : ReplayDeco) (p : MacroState) (p' : ℕ × Bool) (row : List (ℕ × Bool))
    {n : List (ℕ × Bool) × NodeKt R} (h : RowPorts pv n) (hrow : ∀ q ∈ row, pv q) (h₀ : pv (p'.1, !p'.2))
    (h₁ : pv p') : RowPorts pv (row, capNodeKt NT Dd p e0 addr p' row n.2) := by
  refine ⟨hrow, fun t ht => ?_⟩
  simp only [capNodeKt, List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · exact h.2 t ht
  · exact ⟨h₀, h₁⟩

/-- Fusing two nodes with admissible ports keeps the row ports admissible. -/
theorem rowPorts_fuseNodesKt (Dd : ReplayDeco) (p : MacroState) (e : ℕ) (b : Bool)
    {x y : List (ℕ × Bool) × NodeKt R} (hx : RowPorts pv x) (hy : RowPorts pv y) (hb : pv (e, b))
    (hb' : pv (e, !b)) : RowPorts pv (fuseNodesKt NT Dd p e0 addr e b x y) := by
  have ht := rowPorts_rotKKt pv e0 addr ((rotKKt e0 addr (x.1.idxOf (e, b) + 1) x).1.length - 1) _
    (rowPorts_tensorKt pv (rowPorts_rotKKt pv e0 addr (x.1.idxOf (e, b) + 1) x hx)
      (rowPorts_rotKKt pv e0 addr (y.1.idxOf (e, !b)) y hy))
  exact rowPorts_capNodeKt pv e0 addr Dd p (e, !b) _ ht (fun q hq => ht.1 q (List.mem_of_mem_drop hq))
    (by simpa using hb) hb'

/-- Capping a loop with admissible ports keeps the row ports admissible. -/
theorem rowPorts_capLoopKt (Dd : ReplayDeco) (p : MacroState) (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeKt R}
    (hx : RowPorts pv x) (hb : pv (e, b)) (hb' : pv (e, !b)) : RowPorts pv (capLoopKt NT Dd p e0 addr e b x) := by
  have ht := rowPorts_rotKKt pv e0 addr (x.1.idxOf (e, b)) x hx
  exact rowPorts_capNodeKt pv e0 addr Dd p (e, !b) _ ht (fun q hq => ht.1 q (List.mem_of_mem_drop hq))
    (by simpa using hb) hb'

/-- A tracking elimination step keeps the row ports admissible. -/
theorem rowPorts_elimStepKt (Dd : ReplayDeco) (p : MacroState) (nodes : List (List (ℕ × Bool) × NodeKt R))
    (h : ∀ n ∈ nodes, RowPorts pv n) : ∀ n ∈ elimStepKt NT Dd p e0 addr nodes, RowPorts pv n := by
  unfold elimStepKt
  rcases hf : fuseSplit nodes with _ | ⟨q, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨q, x, rest⟩
    · exact h
    · obtain ⟨perm, hq, hadj⟩ := capSplit_spec hc
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · have hx := h x (perm.symm.subset List.mem_cons_self)
        obtain ⟨rest', hr⟩ := rotate_of_adjacentIn hq hadj
        have hm : mate q ∈ x.1 := by
          have h' : mate q ∈ x.1.rotate (x.1.idxOf q) := by
            rw [hr]
            exact List.mem_cons_of_mem _ List.mem_cons_self
          exact List.mem_rotate.mp h'
        exact rowPorts_capLoopKt pv e0 addr Dd p q.1 q.2 hx (hx.1 q hq) (hx.1 _ hm)
      · exact h n (perm.symm.subset (List.mem_cons_of_mem _ hn))
  · obtain ⟨perm, hq, hm⟩ := fuseSplit_spec hf
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · have hx := h x (perm.symm.subset List.mem_cons_self)
      have hy := h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
      exact rowPorts_fuseNodesKt pv e0 addr Dd p q.1 q.2 hx hy (hx.1 q hq) (hy.1 _ hm)
    · exact h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))

/-- The tracking elimination keeps the row ports admissible. -/
theorem rowPorts_eliminateKt (Dd : ReplayDeco) (p : MacroState) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeKt R)), (∀ n ∈ nodes, RowPorts pv n) →
      ∀ n ∈ eliminateKt NT Dd p e0 addr k nodes, RowPorts pv n
  | 0, _, h => h
  | k + 1, nodes, h => rowPorts_eliminateKt Dd p k _ (rowPorts_elimStepKt pv e0 addr Dd p nodes h)

/-- The origins of the closed nodes have admissible ports. -/
theorem originPorts_closeNodesKt : ∀ nodes : List (List (ℕ × Bool) × NodeKt R), (∀ n ∈ nodes, RowPorts pv n) →
    ∀ t ∈ (closeNodesKt e0 nodes).2.2.1, OriginPorts pv t.2
  | [], _ => fun _ h => absurd h List.not_mem_nil
  | x :: rest, h => by
      intro t ht
      simp only [closeNodesKt, tensorKt, List.mem_append, List.mem_map] at ht
      rcases ht with ht | ⟨t', ht', rfl⟩
      · exact (h x List.mem_cons_self).2 t ht
      · exact (originPorts_shift pv _ t'.2).mpr
          (originPorts_closeNodesKt rest (fun n hn => h n (List.mem_cons_of_mem _ hn)) t' ht')

end Ports

/-! ## The keys at the word nodes of the compiled expression -/

section Final

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState)

/-- **The tracked nodes of a state carry the keys at their word nodes**, each vertex at its own word nodes. -/
theorem wordKeys_trackNodes :
    ∀ n ∈ trackNodes X NT T Dd hpos transportLabel coreOf rail p, KeysOK n.2 ∧
      WordKeys (fun v => nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (vertexAt p v))
        (fun v => (decoTurnsOf X NT Dd hpos transportLabel coreOf rail p (vertexAt p v)).map Prod.fst)
        p.1.2.2.length (Dd.addrOf p) n.2 := by
  intro n hn
  simp only [trackNodes, List.mem_map, List.mem_range] at hn
  obtain ⟨v, hv, rfl⟩ := hn
  refine ⟨keysOK_kNodeOf X NT T Dd hpos transportLabel coreOf rail p v (vertexAt p v), fun k J hJ => ?_⟩
  refine Or.inl ⟨v, k, hv, hJ, fun o => ?_⟩
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, rfl, rfl⟩
    exact ⟨rfl, t, ht, rfl⟩
  · rintro ⟨rfl, t, ht, rfl⟩
    exact ⟨t, ht, rfl, rfl⟩

/-- **The tracking elimination of a state carries the keys at its word nodes** and one key per word node. -/
theorem wordKeys_finalKt :
    KeysOK (finalKt X NT T Dd hpos transportLabel coreOf rail p) ∧
      WordKeys (fun v => nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (vertexAt p v))
        (fun v => (decoTurnsOf X NT Dd hpos transportLabel coreOf rail p (vertexAt p v)).map Prod.fst)
        p.1.2.2.length (Dd.addrOf p) (finalKt X NT T Dd hpos transportLabel coreOf rail p) :=
  wordKeys_closeNodesKt (Dd.progOf p).length _
    (wordKeys_eliminateKt (Dd.progOf p).length Dd p _ _
      (wordKeys_trackNodes X NT T Dd hpos transportLabel coreOf rail p))

/-- **Every word node of the compiled expression sits at a key as its origin says**
(Lemmas 14.23 and 14.37): a word node
`k` of a vertex `v` at the key `.word v k` exactly when `k` is a key of the oracle values of the vertex; the cup and the
cap of a rotation, the cap of a ribbon at the keys of their origins; an identity added by the elimination at no key. -/
theorem nodeKeys_finalKt {off : ℕ} {J : CExpr R.signature}
    (hJ : WordNodeAt (finalKt X NT T Dd hpos transportLabel coreOf rail p).1 off J) :
    NodeKeys (fun v => nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (vertexAt p v))
      (fun v => (decoTurnsOf X NT Dd hpos transportLabel coreOf rail p (vertexAt p v)).map Prod.fst)
      p.1.2.2.length (Dd.addrOf p) (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1 off J :=
  (wordKeys_finalKt X NT T Dd hpos transportLabel coreOf rail p).2 off J hJ

/-- **The word nodes of an owner are those of its compiled recipe**, and identities (the readers of its strand
starts). -/
theorem wordNodeAt_owner {v : ℕ} {r : Recipe} (hr : (vertexAt p v).1 = .inr r) {k : ℕ} {J : CExpr R.signature}
    (h : WordNodeAt (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (vertexAt p v)) k J) :
    WordNodeAt (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r) k J ∨ ∃ w, J = .identity w := by
  unfold nodeExprReadsC at h
  rcases wordNodeAt_withReads _ _ _ _ _ _ _ _ _ h with h | h
  · left
    have he : nodeExprC NT T p.1.1 (compressWords Dd.progOf Dd.addrOf p) (Dd.addrOf p) (Dd.raOf p)
        (decoCapOf NT Dd p) (vertexAt p v) = recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r := by
      simp only [nodeExprC, hr]
      rfl
    rwa [he] at h
  · exact Or.inr h

/-- **A coupon vertex not of list `1` has identities as word nodes**: its occurrence and the readers of its strand
starts. -/
theorem idNodes_couponVertex {v l : ℕ} (hl : (vertexAt p v).1 = .inl l) (hL : NT.listOne l = false) :
    IdNodes (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (vertexAt p v)) := by
  intro k J h
  unfold nodeExprReadsC at h
  rcases wordNodeAt_withReads _ _ _ _ _ _ _ _ _ h with h | h
  · simp only [nodeExprC, hl, nodeExpr, hL, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · exact idNodes_occExpr _ _ _ h
    · exact ⟨_, h.2⟩
  · exact h

/-- **The segments of the word nodes of an owner recipe are built along the recipes.** -/
theorem recipeKeyed_passReadSegs (vi : ℕ) (r : Recipe) :
    RecipeKeyed NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (fun r' o (_ : Unit) =>
      passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r r' o) where
  comp _ _ _ s := ⟨s, s, rfl⟩
  tensor _ _ _ s := ⟨s, s, rfl⟩
  keys r' o _ := passReadSegs_keys r' o

/-- **The pieces of the word nodes of an owner recipe are built along the recipes**, at the keys of its segments. -/
theorem recipeKeyed_passPieces :
    RecipeKeyed NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (fun r' o (_ : Unit) =>
      passPieces X NT Dd hpos transportLabel coreOf rail p r' o) where
  comp _ _ _ s := ⟨s, s, rfl⟩
  tensor _ _ _ s := ⟨s, s, rfl⟩
  keys r' o _ x hx := by
    have hc := congrArg (List.map Prod.fst) (passPieces_counts X NT Dd hpos transportLabel coreOf rail p 0 r' r' o)
    simp only [List.map_map, Function.comp_def] at hc
    have hx' : x.1 ∈ (passPieces X NT Dd hpos transportLabel coreOf rail p r' o).map fun y => y.1 :=
      List.mem_map_of_mem hx
    rw [hc] at hx'
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hx'
    rw [← hxy]
    exact passReadSegs_keys r' o y hy

omit [Field K] [StarRing K] in
/-- Adding one number to two numbers keeps their equality test. -/
theorem add_beq_add_left_cancel (o x y : ℕ) : (o + x == o + y) = (x == y) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  omega

/-- The pieces of a coupon read at its key do not depend on its offset. -/
theorem lookup_passPieces_coupon (l s t o x : ℕ) :
    (passPieces X NT Dd hpos transportLabel coreOf rail p (.coupon l s t) o).lookup (o + x) =
      (passPieces X NT Dd hpos transportLabel coreOf rail p (.coupon l s t) 0).lookup x := by
  simp only [passPieces]
  split_ifs
  · simp [List.lookup, add_beq_add_left_cancel]
  · split
    · simp [List.lookup, add_beq_add_left_cancel]
    · simp [List.lookup, add_beq_add_left_cancel]
    · cases X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false)) (portWordAt (Dd.words p) (Dd.raOf p t, false))
      · rfl
      · simp [List.lookup, add_beq_add_left_cancel]
  · rfl

/-- The segments of a coupon read at its key do not depend on its offset. -/
theorem lookup_passReadSegs_coupon (vi : ℕ) (r : Recipe) (l s t o x : ℕ) :
    (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r (.coupon l s t) o).lookup (o + x) =
      (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r (.coupon l s t) 0).lookup x := by
  simp only [passReadSegs]
  split_ifs
  · simp [List.lookup, add_beq_add_left_cancel]
  · split
    · simp [List.lookup, add_beq_add_left_cancel]
    · simp [List.lookup, add_beq_add_left_cancel]
    · cases X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false)) (portWordAt (Dd.words p) (Dd.raOf p t, false))
      · rfl
      · simp [List.lookup, add_beq_add_left_cancel]
  · rfl

/-- The pieces of a cap read at its key do not depend on its offset. -/
theorem lookup_passPieces_cap (w o x : ℕ) :
    (passPieces X NT Dd hpos transportLabel coreOf rail p (.cap w) o).lookup (o + x) =
      (passPieces X NT Dd hpos transportLabel coreOf rail p (.cap w) 0).lookup x := by
  simp only [passPieces]
  split_ifs
  · rfl
  · simp [List.lookup, add_beq_add_left_cancel]

/-- The segments of a cap read at its key do not depend on its offset. -/
theorem lookup_passReadSegs_cap (vi : ℕ) (r : Recipe) (w o x : ℕ) :
    (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r (.cap w) o).lookup (o + x) =
      (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r (.cap w) 0).lookup x := by
  simp only [passReadSegs]
  split_ifs
  · rfl
  · simp [List.lookup, add_beq_add_left_cancel]

omit [Field K] [StarRing K] in
/-- Adding a number to a number keeps its test against zero. -/
theorem add_beq_self_left (o x : ℕ) : (o + x == o) = (x == 0) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  omega

/-- The pieces of a cup read at its key do not depend on its offset. -/
theorem lookup_passPieces_cup (w o x : ℕ) :
    (passPieces X NT Dd hpos transportLabel coreOf rail p (.cup w) o).lookup (o + x) =
      (passPieces X NT Dd hpos transportLabel coreOf rail p (.cup w) 0).lookup x := by
  simp [passPieces, List.lookup, add_beq_self_left]

/-- The segments of a cup read at its key do not depend on its offset. -/
theorem lookup_passReadSegs_cup (vi : ℕ) (r : Recipe) (w o x : ℕ) :
    (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r (.cup w) o).lookup (o + x) =
      (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r (.cup w) 0).lookup x := by
  simp [passReadSegs, List.lookup, add_beq_self_left]

omit [Field K] [StarRing K] in
/-- A key with one origin has it as its value. -/
theorem lookup_eq_some_of_iff {β : Type} {ts : List (ℕ × β)} {off : ℕ} {o : β} (h : ∀ o', (off, o') ∈ ts ↔ o' = o) :
    ts.lookup off = some o := by
  cases hl : ts.lookup off with
  | none =>
      exfalso
      have := List.lookup_eq_none_iff.mp hl _ ((h o).mpr rfl)
      simp at this
  | some o' => rw [(h o').mp (mem_of_lookup_eq hl)]

omit [Field K] [StarRing K] in
/-- A key with no origin has no value. -/
theorem lookup_eq_none_of_forall {β : Type} {ts : List (ℕ × β)} {off : ℕ} (h : ∀ o', (off, o') ∉ ts) :
    ts.lookup off = none := by
  cases hl : ts.lookup off with
  | none => rfl
  | some o' => exact absurd (mem_of_lookup_eq hl) (h o')

/-- **A port of a node of a state is at a place of the state.** -/
theorem exists_portVertex_of_mem {v : ℕ} (hv : v < p.1.2.2.length) {q : ℕ × Bool} (hq : q ∈ (vertexAt p v).2) :
    ∃ vk, portVertex p q = some vk := by
  obtain ⟨k, hk, rfl⟩ := exists_port_index p hq
  have hmem : (v, k) ∈ (List.range p.1.2.2.length).flatMap fun v' =>
      ((List.range (vertexAt p v').2.length).filter fun k' => decide (portOf p v' k' = portOf p v k)).map
        fun k' => (v', k') :=
    List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv,
      List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hk, decide_eq_true rfl⟩, rfl⟩⟩
  unfold portVertex
  cases hl : ((List.range p.1.2.2.length).flatMap fun v' =>
      ((List.range (vertexAt p v').2.length).filter fun k' => decide (portOf p v' k' = portOf p v k)).map
        fun k' => (v', k')).head? with
  | none => exact absurd (List.head?_eq_none_iff.mp hl ▸ hmem) List.not_mem_nil
  | some vk => exact ⟨vk, rfl⟩

/-- **The ports of the origins of the keys of the tracking elimination are ports of the state** (Lemma 14.34): the rows
of the nodes are ports of the vertices, a rotation turns the first port of a row, and a cap closes two ports of the
rows. -/
theorem originPorts_finalKt : ∀ t ∈ (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1,
    OriginPorts (fun q => ∃ vk, portVertex p q = some vk) t.2 :=
  originPorts_closeNodesKt _ (Dd.progOf p).length _
    (rowPorts_eliminateKt _ (Dd.progOf p).length (Dd.addrOf p) Dd p _ _ fun n hn => by
      simp only [trackNodes, List.mem_map, List.mem_range] at hn
      obtain ⟨v, hv, rfl⟩ := hn
      refine ⟨fun q hq => exists_portVertex_of_mem p hv hq, fun t ht => ?_⟩
      simp only [List.mem_map] at ht
      obtain ⟨t', -, rfl⟩ := ht
      trivial)

/-- **A table of the compiled expression with a key sits at a table coupon of list `1` of an owner**
(Lemmas 14.22 and 14.23): the origin of its key is a word node of the owner, and the pieces and the
segments read there are those of
the coupon. -/
theorem tableKey_finalKt {off l : ℕ} {s t : ℕ × Bool}
    (hJ : WordNodeAt (finalKt X NT T Dd hpos transportLabel coreOf rail p).1 off (.table l s t)) {o : KeyOrigin}
    (ho : (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off = some o) :
    ∃ v r s' t', (vertexAt p v).1 = .inr r ∧ Expr.coupon l s' t' ∈ leavesOf r ∧ NT.listOne l = true ∧
      s = (Dd.raOf p s', false) ∧ t = (Dd.raOf p t', false) ∧ (∃ k, o = .word v k) ∧
      originPieces X NT Dd hpos transportLabel coreOf rail p o =
        numberPieces 0 (((passPieces X NT Dd hpos transportLabel coreOf rail p (.coupon l s' t') 0).lookup
          (inWords NT (Dd.words p) l (Dd.raOf p s') (Dd.raOf p t'))).getD []) ∧
      originSegs X NT Dd hpos transportLabel coreOf rail p o =
        ((passReadSegs X NT Dd hpos transportLabel coreOf rail p v r (.coupon l s' t') 0).lookup
          (inWords NT (Dd.words p) l (Dd.raOf p s') (Dd.raOf p t'))).getD [] := by
  have hmem := mem_of_lookup_eq ho
  rcases nodeKeys_finalKt X NT T Dd hpos transportLabel coreOf rail p hJ with
    ⟨v, k, hv, hJk, hi⟩ | ⟨q, P, hJ', -⟩ | ⟨q, P, hJ', -⟩ | ⟨q, P₀, P₁, hJ', -⟩ | ⟨w, hJ', -⟩
  · obtain ⟨rfl, hk⟩ := (hi o).mp hmem
    cases hvt : (vertexAt p v).1 with
    | inl c => simp [decoTurnsOf, nodeTurnsOf, hvt] at hk
    | inr r =>
        rcases wordNodeAt_owner X NT T Dd p hvt hJk with hJr | ⟨w, hw⟩
        · obtain ⟨e, o', he, hle, hJe, hF⟩ :=
            leaf_of_wordNodeAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r k _ hJr
          rcases wordNodeAt_leaf NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (ne_comp_of_mem_leavesOf he) hJe with
            ⟨w, hw⟩ | ⟨l', s', t', rfl, hl, hJt, hk'⟩ | ⟨w, -, hw, -⟩ | ⟨w, -, hw, -⟩
          · cases hw
          · cases hJt
            have hko : k = o' + inWords NT (Dd.words p) l (Dd.raOf p s') (Dd.raOf p t') := by omega
            obtain ⟨u, hu⟩ := hF _ (recipeKeyed_passPieces X NT Dd hpos transportLabel coreOf rail p) 0 ()
            obtain ⟨u', hu'⟩ := hF _ (recipeKeyed_passReadSegs X NT Dd hpos transportLabel coreOf rail p v r) 0 ()
            simp only [Nat.zero_add] at hu hu'
            refine ⟨v, r, s', t', hvt, he, hl, rfl, rfl, ⟨k, rfl⟩, ?_, ?_⟩
            · simp only [originPieces, hvt]
              rw [hu, hko, lookup_passPieces_coupon]
            · simp only [originSegs, hvt]
              rw [hu', hko, lookup_passReadSegs_coupon]
          · cases hw
          · cases hw
        · cases hw
  · cases hJ'
  · cases hJ'
  · cases hJ'
  · cases hJ'

/-- **A cap of the compiled expression is the cap of a word of an owner, or the cap of a rotation or of a ribbon**
(Lemmas 14.22, 14.23 and 14.36), when the coupon vertices are not of list `1`: the cap of a word of
an owner has its key at
its word node exactly off a word of rail letters, with the pieces and the segments of the cap there; the cap of a
rotation and the cap of a ribbon have the keys of their origins. -/
theorem capKey_finalKt (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false) {off : ℕ} {q : ℕ × Bool}
    (hJ : WordNodeAt (finalKt X NT T Dd hpos transportLabel coreOf rail p).1 off (.cap q)) :
    (∃ v r w, (vertexAt p v).1 = .inr r ∧ Expr.cap w ∈ leavesOf r ∧ q = (Dd.raOf p w, false) ∧
      ((railWord rail (portWordAt (Dd.words p) q) = true ∧
          (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off = none) ∨
        (railWord rail (portWordAt (Dd.words p) q) = false ∧ ∃ k,
          (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off = some (.word v k) ∧
          originPieces X NT Dd hpos transportLabel coreOf rail p (.word v k) =
            numberPieces 0 (((passPieces X NT Dd hpos transportLabel coreOf rail p (.cap w) 0).lookup
              (4 * (Dd.cutsAt p w).length)).getD []) ∧
          originSegs X NT Dd hpos transportLabel coreOf rail p (.word v k) =
            ((passReadSegs X NT Dd hpos transportLabel coreOf rail p v r (.cap w) 0).lookup
              (4 * (Dd.cutsAt p w).length)).getD []))) ∨
    (∃ q' P, q = portAt (Dd.addrOf p) q' ∧ (∃ vk, portVertex p q' = some vk) ∧
      (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off = some (.rotCap q' P)) ∨
    (∃ q' P₀ P₁, q = portAt (Dd.addrOf p) q' ∧ (∃ vk, portVertex p (q'.1, !q'.2) = some vk) ∧
      (∃ vk, portVertex p q' = some vk) ∧
      (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off =
        some (.ribCap (q'.1, !q'.2) P₀ q' P₁)) := by
  rcases nodeKeys_finalKt X NT T Dd hpos transportLabel coreOf rail p hJ with
    ⟨v, k, hv, hJk, hi⟩ | ⟨q', P, hJ', -⟩ | ⟨q', P, hJ', hi⟩ | ⟨q', P₀, P₁, hJ', hi⟩ | ⟨w, hJ', -⟩
  · left
    cases hvt : (vertexAt p v).1 with
    | inl c =>
        obtain ⟨w, hw⟩ := idNodes_couponVertex X NT T Dd p hvt (hcoupon _ (vertexAt_mem p hv) c hvt) _ _ hJk
        cases hw
    | inr r =>
        rcases wordNodeAt_owner X NT T Dd p hvt hJk with hJr | ⟨w, hw⟩
        · obtain ⟨e, o', he, hle, hJe, hF⟩ :=
            leaf_of_wordNodeAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r k _ hJr
          rcases wordNodeAt_leaf NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (ne_comp_of_mem_leavesOf he) hJe with
            ⟨w, hw⟩ | ⟨l', s', t', -, -, hw, -⟩ | ⟨w, -, hw, -⟩ | ⟨w, rfl, hJc, hk'⟩
          · cases hw
          · cases hw
          · cases hw
          · cases hJc
            have hko : k = o' + 4 * (Dd.cutsAt p w).length := by omega
            have hkv : k ∈ (decoTurnsOf X NT Dd hpos transportLabel coreOf rail p (vertexAt p v)).map Prod.fst ↔
                railWord rail (portWordAt (Dd.words p) (Dd.raOf p w, false)) = false := by
              simp only [decoTurnsOf, nodeTurnsOf, hvt]
              exact key_passTurns_cap NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) _ _ _ _ rail hF hko
            refine ⟨v, r, w, hvt, he, rfl, ?_⟩
            cases hrw : railWord rail (portWordAt (Dd.words p) (Dd.raOf p w, false))
            · obtain ⟨u, hu⟩ := hF _ (recipeKeyed_passPieces X NT Dd hpos transportLabel coreOf rail p) 0 ()
              obtain ⟨u', hu'⟩ := hF _ (recipeKeyed_passReadSegs X NT Dd hpos transportLabel coreOf rail p v r) 0 ()
              simp only [Nat.zero_add] at hu hu'
              refine Or.inr ⟨rfl, k, lookup_eq_some_of_iff fun o => (hi o).trans
                ⟨fun h => h.1, fun h => ⟨h, hkv.mpr hrw⟩⟩, ?_, ?_⟩
              · simp only [originPieces, hvt]
                rw [hu, hko, lookup_passPieces_cap]
              · simp only [originSegs, hvt]
                rw [hu', hko, lookup_passReadSegs_cap]
            · refine Or.inl ⟨rfl, lookup_eq_none_of_forall fun o ho => ?_⟩
              have h2 := ((hi o).mp ho).2
              rw [hkv, hrw] at h2
              cases h2
        · cases hw
  · cases hJ'
  · have hp := originPorts_finalKt X NT T Dd hpos transportLabel coreOf rail p _ ((hi _).mpr rfl)
    exact Or.inr (Or.inl ⟨q', P, CExpr.cap.inj hJ', hp, lookup_eq_some_of_iff hi⟩)
  · have hp := originPorts_finalKt X NT T Dd hpos transportLabel coreOf rail p _ ((hi _).mpr rfl)
    exact Or.inr (Or.inr ⟨q', P₀, P₁, CExpr.cap.inj hJ', hp.1, hp.2, lookup_eq_some_of_iff hi⟩)
  · cases hJ'

/-- **A cup of the compiled expression is the cup of a word of an owner or the cup of a rotation** (Lemma 14.34), when
the coupon vertices are not of list `1`: the cup of a word of an owner has its key at its word node, with the pieces and
the segments of the cup there; the cup of a rotation has the key of its origin. -/
theorem cupKey_finalKt (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false) {off : ℕ} {q : ℕ × Bool}
    (hJ : WordNodeAt (finalKt X NT T Dd hpos transportLabel coreOf rail p).1 off (.cup q)) :
    (∃ v r w, (vertexAt p v).1 = .inr r ∧ Expr.cup w ∈ leavesOf r ∧ q = (Dd.raOf p w, false) ∧ ∃ k,
      (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off = some (.word v k) ∧
      originPieces X NT Dd hpos transportLabel coreOf rail p (.word v k) =
        numberPieces 0 (((passPieces X NT Dd hpos transportLabel coreOf rail p (.cup w) 0).lookup 0).getD []) ∧
      originSegs X NT Dd hpos transportLabel coreOf rail p (.word v k) =
        ((passReadSegs X NT Dd hpos transportLabel coreOf rail p v r (.cup w) 0).lookup 0).getD []) ∨
    (∃ q' P, q = ((portAt (Dd.addrOf p) q').1, !(portAt (Dd.addrOf p) q').2) ∧ (∃ vk, portVertex p q' = some vk) ∧
      (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off = some (.rotCup q' P)) := by
  rcases nodeKeys_finalKt X NT T Dd hpos transportLabel coreOf rail p hJ with
    ⟨v, k, hv, hJk, hi⟩ | ⟨q', P, hJ', hi⟩ | ⟨q', P, hJ', -⟩ | ⟨q', P₀, P₁, hJ', -⟩ | ⟨w, hJ', -⟩
  · left
    cases hvt : (vertexAt p v).1 with
    | inl c =>
        obtain ⟨w, hw⟩ := idNodes_couponVertex X NT T Dd p hvt (hcoupon _ (vertexAt_mem p hv) c hvt) _ _ hJk
        cases hw
    | inr r =>
        rcases wordNodeAt_owner X NT T Dd p hvt hJk with hJr | ⟨w, hw⟩
        · obtain ⟨e, o', he, hle, hJe, hF⟩ :=
            leaf_of_wordNodeAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r k _ hJr
          rcases wordNodeAt_leaf NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (ne_comp_of_mem_leavesOf he) hJe with
            ⟨w, hw⟩ | ⟨l', s', t', -, -, hw, -⟩ | ⟨w, rfl, hJc, hk'⟩ | ⟨w, -, hw, -⟩
          · cases hw
          · cases hw
          · cases hJc
            have hko : k = o' := by omega
            have hkv : k ∈ (decoTurnsOf X NT Dd hpos transportLabel coreOf rail p (vertexAt p v)).map Prod.fst := by
              simp only [decoTurnsOf, nodeTurnsOf, hvt]
              exact key_passTurns_cup NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) _ _ _ _ rail hF hko
            obtain ⟨u, hu⟩ := hF _ (recipeKeyed_passPieces X NT Dd hpos transportLabel coreOf rail p) 0 ()
            obtain ⟨u', hu'⟩ := hF _ (recipeKeyed_passReadSegs X NT Dd hpos transportLabel coreOf rail p v r) 0 ()
            simp only [Nat.zero_add] at hu hu'
            refine ⟨v, r, w, hvt, he, rfl, k, lookup_eq_some_of_iff fun o => (hi o).trans
              ⟨fun h => h.1, fun h => ⟨h, hkv⟩⟩, ?_, ?_⟩
            · simp only [originPieces, hvt]
              have h0 := lookup_passPieces_cup X NT Dd hpos transportLabel coreOf rail p w o' 0
              rw [Nat.add_zero] at h0
              rw [hu, hko, h0]
            · simp only [originSegs, hvt]
              have h0 := lookup_passReadSegs_cup X NT Dd hpos transportLabel coreOf rail p v r w o' 0
              rw [Nat.add_zero] at h0
              rw [hu', hko, h0]
          · cases hw
        · cases hw
  · have hp := originPorts_finalKt X NT T Dd hpos transportLabel coreOf rail p _ ((hi _).mpr rfl)
    exact Or.inr ⟨q', P, CExpr.cup.inj hJ', hp, lookup_eq_some_of_iff hi⟩
  · cases hJ'
  · cases hJ'
  · cases hJ'

end Final

end CutGraph

end SymPlGH.Record.Direct
