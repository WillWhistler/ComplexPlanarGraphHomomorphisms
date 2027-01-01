module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalWords
public import SymPlGH.Even.Direct.RecordIdentify

/-!
# The ledger evaluator on compressed expressions

Section 12 (a handle of a decorated word is computed with memoisation by node,
orientation, finite gate data and the accumulated member of `G`), Lemma 14.37 (along a
reused word each result is stored by word node, orientation, finite local data and accumulated
permutation, and at a filled coefficient its own occurrence is kept).

The evaluator runs on the compressed expression (`CExpr`), on the tuple of labels of its variables
(`y`, in the order of `CExpr.varKinds`) and on the tuple of its turn slots (`t`: the labels of its word nodes
at the coordinates `wp`, in the order of the word nodes, `wordCoords`); both tuples are consumed
positionally, so equal word nodes are read at their own slots. Selected words are kept in a representation `SelAlg` with
the operations of the output selection (concatenation, cut at a length, the move by a slot
permutation, explicit words). The word nodes (tables of list `1`, identities, cups and caps of words)
are read through handles `H` (rows) and `Hout` (output selected words) at their own turn slots. The
occurrences, the readers
and the reader layers are read through the leaves of the evaluator on labelled expressions. An occurrence
that does not carry positions is read at its output by its reader layer (`.comp (.occ k) (.select ls)`,
Lemma 14.34) as one leaf (`leafC`), at the consistent labelling of its expansion whose selected labels are
the tuple; every other occurrence carries positions (`CExpr.OccRead`). A decoder is read at its output with readers at
the positions of `Z` only, its leg on a rail passing as an identity (`occReadLeg`,
Lemmas 14.36 and 14.37); the expansions
whose rails are summed letters allow it (`CExpr.OccReadS`), and so do the cores read as blocks (`CExpr.OccReadOI`).

* `topC`, `outC`, `evalC`: the top label, the output selected word and the entry of a node;
* `topC_spec`, `outC_spec`, `evalC_spec`: at a consistent labelling of the expansion whose selected
  labels are `y` and whose labels at the word coordinates are `t`, they are the top label, the output selected word
  and a representation of the full row of the expansion;
* `evalC_record`: the root step at the reading's column reads the record of the expansion.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion readsOn readsSlots portWordAt Forced OExpr)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-- **A representation of selected words** with the operations of the output selection: explicit
words, the cut at a length, concatenation and the move by a slot permutation (Lemma 14.37). -/
structure SelAlg (R : RecordDatum L) where
  Sel : Type
  den : Sel → SelWord R
  lit : SelWord R → Sel
  den_lit : ∀ s, den (lit s) = s
  take : ℕ → Sel → Sel
  den_take : ∀ n σ, den (take n σ) = (den σ).take n
  drop : ℕ → Sel → Sel
  den_drop : ∀ n σ, den (drop n σ) = (den σ).drop n
  cat : Sel → Sel → Sel
  den_cat : ∀ σ τ, den (cat σ τ) = den σ ++ den τ
  move : R.Perms → Sel → Sel
  den_move : ∀ h σ, den (move h σ) = SelWord.move h (den σ)

/-- The explicit representation: a selected word stands for itself. -/
def SelAlg.explicit (R : RecordDatum L) : SelAlg R where
  Sel := SelWord R
  den := id
  lit := id
  den_lit _ := rfl
  take := List.take
  den_take _ _ := rfl
  drop := List.drop
  den_drop _ _ := rfl
  cat := (· ++ ·)
  den_cat _ _ := rfl
  move := SelWord.move
  den_move _ _ := rfl

section Shape

variable {n : ℕ} {S : CouponSignature n}

/-- The word nodes of a compressed expression: tables of list `1`, identities, cups and caps. -/
def IsWordNode : CExpr S → Prop
  | .table _ _ _ => True
  | .identity _ => True
  | .cup _ => True
  | .cap _ => True
  | _ => False

/-- The number of variables of a compressed expression. -/
abbrev nVars (c : CExpr S) : ℕ := (CExpr.varKinds c).length

/-- **The length of the input word** of the expansion of a compressed expression. -/
def inLen (ws : SymPlGH.Record.Direct.WordProgram) : CExpr S → ℕ
  | .occ k => (S.input k).length
  | .read _ => 1
  | .table _ s _ => (portWordAt ws s).length
  | .identity w => (portWordAt ws w).length
  | .cup _ => 0
  | .cap w => (portWordAt ws w).length + (portWordAt ws w).length
  | .select ls => ls.length
  | .comp f _ => inLen ws f
  | .tensor f g => inLen ws f + inLen ws g

/-- The input length of a compressed expression is the length of the input word of its expansion. -/
theorem inLen_spec (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → E.1.length = inLen ws c
  | .occ k, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .read a, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .table l s t, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      simp [inLen]
  | .identity w, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [inLen]
  | .cup w, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      rfl
  | .cap w, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      simp [inLen, SymPlGH.NativeOwner.WordNode.dualWord]
  | .select ls, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .comp f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at h with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := inLen_spec X ws f hf
        exact this
      · exact absurd h (by simp)
  | .tensor f g, E, ps, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.length_append, inLen]
        rw [inLen_spec X ws f hf, inLen_spec X ws g hg]
      · exact absurd h (by simp)

end Shape

/-! ## Turn slots and the labels fixed at the word nodes -/

section WordLabels

variable {n : ℕ} {S : CouponSignature n} (ws : SymPlGH.Record.Direct.WordProgram) (X : CompressedExpansion S)

/-- **The number of turn slots of a node**: the labels of its word nodes read from the tuple of turn
slots (`wp` gives the coordinates of those of a word node), in the order of the word nodes. -/
def turnLen (wp : CExpr S → List ℕ) : CExpr S → ℕ
  | .comp f g => turnLen wp f + turnLen wp g
  | .tensor f g => turnLen wp f + turnLen wp g
  | .table l s t => (wp (.table l s t)).length
  | .identity q => (wp (.identity q)).length
  | .cup q => (wp (.cup q)).length
  | .cap q => (wp (.cap q)).length
  | _ => 0

/-- The arity of the expansion of a compressed expression (`0` when it has none). -/
def arityC (c : CExpr S) : ℕ := ((CExpr.expandVars X ws c).map fun p => Expr.arity p.1.2.2).getD 0

/-- **The coordinates of the labels fixed at the word nodes** (the readers of the genuine cups and caps, at
the positions of their strands, Lemmas 14.34 and 14.37): those of every word node (`wp`), shifted into the
labels of the expansion as `CExpr.expandVars` shifts the variables. -/
def wordCoords (wp : CExpr S → List ℕ) : CExpr S → List ℕ
  | .comp f g => (wordCoords wp f).map (· + 1) ++ (wordCoords wp g).map (· + (1 + arityC ws X f))
  | .tensor f g => (wordCoords wp f).map (· + 1) ++ (wordCoords wp g).map (· + (1 + arityC ws X f))
  | .table l s t => wp (.table l s t)
  | .identity q => wp (.identity q)
  | .cup q => wp (.cup q)
  | .cap q => wp (.cap q)
  | _ => []

variable {X} {wp : CExpr S → List ℕ}

/-- The number of the coordinates fixed at the word nodes is the number of turn slots. -/
theorem length_wordCoords : ∀ c : CExpr S, (wordCoords ws X wp c).length = turnLen wp c
  | .comp f g => by
      simp only [wordCoords, turnLen, List.length_append, List.length_map, length_wordCoords f, length_wordCoords g]
  | .tensor f g => by
      simp only [wordCoords, turnLen, List.length_append, List.length_map, length_wordCoords f, length_wordCoords g]
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .occ _ => rfl
  | .read _ => rfl
  | .select _ => rfl

/-- The arity of a compressed expression is the arity of its expansion. -/
theorem arityC_eq {c : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (E, ps)) : arityC ws X c = Expr.arity E.2.2 := by
  simp [arityC, h]

/-- The coordinates of the labels fixed at the word nodes are labels of the expansion. -/
theorem wordCoords_lt
    (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wordCoords ws X wp c, p < Expr.arity E.2.2
  | .occ _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | .read _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | .select _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | .table l s t, _, _, hE => hwb (.table l s t) trivial hE
  | .identity q, _, _, hE => hwb (.identity q) trivial hE
  | .cup q, _, _, hE => hwb (.cup q) trivial hE
  | .cap q, _, _, hE => hwb (.cap q) trivial hE
  | .comp f g, E, ps, hE => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        intro p hp
        simp only [Expr.arity, SymPlGH.Record.Direct.arity_castSource]
        simp only [wordCoords, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · have := wordCoords_lt hwb f hf x hx
          dsimp only at this
          omega
        · have := wordCoords_lt hwb g hg x hx
          rw [arityC_eq ws hf]
          dsimp only at this ⊢
          omega
      · exact absurd hE (by simp)
  | .tensor f g, E, ps, hE => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        intro p hp
        simp only [Expr.arity]
        simp only [wordCoords, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · have := wordCoords_lt hwb f hf x hx
          dsimp only at this
          omega
        · have := wordCoords_lt hwb g hg x hx
          rw [arityC_eq ws hf]
          dsimp only at this ⊢
          omega
      · exact absurd hE (by simp)

end WordLabels

/-! ## Labels -/

section Labels

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d)
  (hr : ∀ a, readers a ≤ d)

/-- The selected labels of a labelled expression are the tuple `y` at the coordinates `ps`: an expression over any
signature, labelled in any group with any reader counts (at the lifts of the letters, the labels of the typed datum
and the reader counts of the typed letters). -/
def Agrees {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) (ps : List ℕ) (y : List (Fin d)) :
    Prop :=
  List.Forall₂ (fun p t => (Expr.encode code hr e ℓ)[p]? = some t) ps y

/-- `Forall₂.imp` with membership on the left. -/
theorem forall₂_imp_of_mem_left {α β : Type} {P Q : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (H : ∀ a b, a ∈ l₁ → P a b → Q a b) (h : List.Forall₂ P l₁ l₂) : List.Forall₂ Q l₁ l₂ := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
      exact List.Forall₂.cons (H _ _ List.mem_cons_self hab)
        (ih fun a b ha => H a b (List.mem_cons_of_mem _ ha))

/-- The selected labels of the two arms of a composite or a tensor product. -/
theorem forall₂_split {A B : List (Fin d)} {k : Fin d} {pf pg : List ℕ} {y : List (Fin d)}
    (bf : ∀ p ∈ pf, p < A.length)
    (h : List.Forall₂ (fun p t => (k :: (A ++ B))[p]? = some t)
      (pf.map (· + 1) ++ pg.map (· + (1 + A.length))) y) :
    List.Forall₂ (fun p t => A[p]? = some t) pf (y.take pf.length) ∧
      List.Forall₂ (fun p t => B[p]? = some t) pg (y.drop pf.length) := by
  have h1 := List.forall₂_take pf.length h
  have h2 := List.forall₂_drop pf.length h
  rw [List.take_left' (by simp)] at h1
  rw [List.drop_left' (by simp)] at h2
  rw [List.forall₂_map_left_iff] at h1 h2
  refine ⟨?_, ?_⟩
  · refine forall₂_imp_of_mem_left ?_ h1
    intro p t hp hpt
    rwa [SymPlGH.Record.Direct.getElem?_cons_append_left _ _ _ (bf p hp)] at hpt
  · refine h2.imp fun p t hpt => ?_
    rwa [SymPlGH.Record.Direct.getElem?_cons_append_right] at hpt

/-- The selected labels of the two arms of a composite or a tensor product of expansions. -/
theorem agrees_arms {u v u' v' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'} {ℓf : Expr.Labels G readers e}
    {ℓg : Expr.Labels G readers e'} {k : G} {pf pg : List ℕ} {y : List (Fin d)} (bf : ∀ p ∈ pf, p < Expr.arity e)
    (hy : List.Forall₂ (fun p t => (code k :: (Expr.encode code hr e ℓf ++ Expr.encode code hr e' ℓg))[p]? = some t)
      (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity e))) y) :
    Agrees code hr e ℓf pf (y.take pf.length) ∧ Agrees code hr e' ℓg pg (y.drop pf.length) := by
  rw [← Expr.length_encode code hr e ℓf] at hy
  exact forall₂_split (fun p hp => by rw [Expr.length_encode]; exact bf p hp) hy

end Labels

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- **The labels of a layer of readers** at the tuple of their slots. -/
def readsLabels : (ls : List (Fin R.letters)) → List (Fin d) →
    Option (Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls))
  | [], _ => some (1 : R.Perms)
  | a :: w, t :: y =>
      if ht : t.val < R.readerCount a then
        (readsLabels w y).map fun ℓw =>
          (show Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) (a :: w)) from
            ((1 : R.Perms), ((1 : R.Perms), ⟨t.val, ht⟩), ℓw))
      else none
  | _ :: _, [] => none

/-- At consistent labels whose slots are the tuple, the labels of a layer of readers are read from
the tuple. -/
theorem readsLabels_eq : ∀ (ls : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls)) (y : List (Fin d)),
    R.ConsistentNode laws (readsOn ls) ℓ → Agrees code hr (readsOn ls) ℓ (readsSlots ls) y →
      readsLabels ls y = some ℓ
  | [], ℓ, y, hc, _ => by
      have : ℓ = (1 : R.Perms) := hc
      exact congrArg some this.symm
  | a :: w, ℓ, y, hc, hy => by
      have hc' : R.ConsistentNode laws (Expr.tensor (Expr.read a) (readsOn (S := R.signature) w)) ℓ := hc
      obtain ⟨h1, h2, _⟩ := hc'
      have ht := SymPlGH.Record.Direct.readsOn_topLabel (a :: w) ℓ hc
      unfold Agrees at hy
      change List.Forall₂ _ (2 :: (readsSlots w).map (· + 3)) y at hy
      rcases hy with _ | ⟨hp, hrest⟩
      rename_i t y'
      have e2 : t = Expr.readerLetter hr ℓ.2.1.2 := by
        simp [SymPlGH.Record.Direct.encode_readsOn_cons] at hp
        exact hp.symm
      have hrest' : Agrees code hr (readsOn w) ℓ.2.2 (readsSlots w) y' := by
        rw [List.forall₂_map_left_iff] at hrest
        refine hrest.imp fun p s hps => ?_
        simpa [SymPlGH.Record.Direct.encode_readsOn_cons] using hps
      have IH := readsLabels_eq w ℓ.2.2 y' h2 hrest'
      have hlt : t.val < R.readerCount a := by
        rw [e2]; exact ℓ.2.1.2.isLt
      simp only [readsLabels, hlt, ↓reduceDIte, IH]
      have hx : ℓ.1 = 1 := ht
      have h1x : ℓ.2.1.1 = 1 := h1
      have hv : t.val = (ℓ.2.1.2 : ℕ) := by rw [e2]; rfl
      exact congrArg some (Prod.ext hx.symm (Prod.ext (Prod.ext h1x.symm (Fin.ext hv)) rfl))

/-- **On forced expressions every consistent top label is `1`.** -/
theorem topLabel_forced : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e), Forced R laws e → R.ConsistentNode laws e ℓ →
      R.topLabel e ℓ = 1
  | _, _, .coupon _, _, hF, hc => hc hF
  | _, _, .id _, _, _, hc => hc
  | _, _, .read _, _, hF, _ => hF.elim
  | _, _, .comp f g, ℓ, hF, hc => by
      change ℓ.1 = 1
      rw [hc.2.2, topLabel_forced g ℓ.2.2 hF.2 hc.2.1, topLabel_forced f ℓ.2.1 hF.1 hc.1, mul_one]
  | _, _, .tensor f g, ℓ, hF, hc => by
      change ℓ.1 = 1
      rw [hc.2.2, topLabel_forced g ℓ.2.2 hF.2 hc.2.1, topLabel_forced f ℓ.2.1 hF.1 hc.1, mul_one]

/-! ## Reader layers and occurrences read at their output -/

section Reads

variable {n : ℕ} {S : CouponSignature n}

/-- The selected nodes are invariant under casting the source. -/
theorem selNodes_castSource (carries : Fin S.coupons → Bool) {u u' v : List (Fin n)} (h : u = u')
    (e : OExpr S u v) :
    Expr.SelNodes carries (SymPlGH.Record.Direct.castSource h e) ↔ Expr.SelNodes carries e := by
  subst h; rfl

/-- A reader layer has the selected nodes. -/
theorem selNodes_of_isReads (carries : Fin S.coupons → Bool) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.IsReads e → Expr.SelNodes carries e
  | _, _, .coupon _, h => h.elim
  | _, _, .comp _ _, h => h.elim
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .tensor f g, h => ⟨selNodes_of_isReads carries f h.1, selNodes_of_isReads carries g h.2⟩

/-- **An occurrence read at its output**: the first arm an occurrence that does not carry positions, the
second its reader layer. -/
def occReadNode (carries : Fin S.coupons → Bool) : CExpr S → CExpr S → Bool
  | .occ k, .select _ => !carries k
  | _, _ => false

/-- An occurrence read at a node has the form of an occurrence composed with a read. -/
theorem eq_of_occReadNode {carries : Fin S.coupons → Bool} {f g : CExpr S} (h : occReadNode carries f g = true) :
    ∃ k ls, f = .occ k ∧ g = .select ls ∧ carries k = false := by
  unfold occReadNode at h
  split at h
  · rename_i k ls
    exact ⟨k, ls, rfl, rfl, by simpa using h⟩
  · exact absurd h (by simp)

/-- **Every occurrence carries positions or is read at its output** (Lemma 14.34). -/
def CExpr.OccRead (carries : Fin S.coupons → Bool) : CExpr S → Prop
  | .occ k => carries k = true
  | .comp f g => occReadNode carries f g = true ∨ (CExpr.OccRead carries f ∧ CExpr.OccRead carries g)
  | .tensor f g => CExpr.OccRead carries f ∧ CExpr.OccRead carries g
  | _ => True

/-- **A decoder read at its output** (Lemmas 14.36 and 14.37): the first arm an occurrence that does
not carry positions, the
second the reader layer of its output word but the leg beside the identity of the leg, on a rail. -/
def occReadLeg (carries : Fin S.coupons → Bool) : CExpr S → CExpr S → Bool
  | .occ k, .tensor (.select _) (.identity _) => !carries k
  | _, _ => false

/-- An occurrence read at a leg has the form of an occurrence composed with a read. -/
theorem eq_of_occReadLeg {carries : Fin S.coupons → Bool} {f g : CExpr S} (h : occReadLeg carries f g = true) :
    ∃ k ls w, f = .occ k ∧ g = .tensor (.select ls) (.identity w) ∧ carries k = false := by
  unfold occReadLeg at h
  split at h
  · rename_i k ls w
    exact ⟨k, ls, w, rfl, rfl, by simpa using h⟩
  · exact absurd h (by simp)

/-- A tensor product whose first factor is not a reader layer is not the output of a decoder. -/
theorem occReadLeg_tensor {carries : Fin S.coupons → Bool} (f g h : CExpr S) (hg : ∀ ls, g ≠ .select ls) :
    occReadLeg carries f (.tensor g h) = false := by
  cases f <;> try rfl
  cases g <;> first | rfl | exact absurd rfl (hg _)

/-- **Every occurrence carries positions or is read at its output, a decoder beside the identity of its leg**
(Lemmas 14.34, 14.36 and 14.37), for the expansions whose rails are summed letters. -/
def CExpr.OccReadS (carries : Fin S.coupons → Bool) : CExpr S → Prop
  | .occ k => carries k = true
  | .comp f g => (occReadNode carries f g || occReadLeg carries f g) = true ∨
      (CExpr.OccReadS carries f ∧ CExpr.OccReadS carries g)
  | .tensor f g => CExpr.OccReadS carries f ∧ CExpr.OccReadS carries g
  | _ => True

/-- **The occurrences of an expression read by blocks at the nodes of the test `island`**: outside these nodes every
occurrence carries positions or is read at its output (`CExpr.OccRead`); inside them the decoders may be read beside
the identities of their legs (`CExpr.OccReadS`). -/
def CExpr.OccReadOI (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) : CExpr S → Prop
  | .occ k => carries k = true
  | .comp f g => (island (.comp f g) = true ∧ CExpr.OccReadS carries (.comp f g)) ∨
      occReadNode carries f g = true ∨ (CExpr.OccReadOI carries island f ∧ CExpr.OccReadOI carries island g)
  | .tensor f g => CExpr.OccReadOI carries island f ∧ CExpr.OccReadOI carries island g
  | _ => True
/-- An occurrence read outside islands gives a strict occurrence read. -/
theorem CExpr.occReadS_of_occReadOI {carries : Fin S.coupons → Bool} {island : CExpr S → Bool} :
    ∀ {c : CExpr S}, CExpr.OccReadOI carries island c → CExpr.OccReadS carries c
  | .occ _, h => h
  | .read _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .select _, _ => trivial
  | .comp _ _, h => by
      rcases h with h | h | h
      · exact h.2
      · exact Or.inl (by simp [h])
      · exact Or.inr ⟨occReadS_of_occReadOI h.1, occReadS_of_occReadOI h.2⟩
  | .tensor _ _, h => ⟨occReadS_of_occReadOI h.1, occReadS_of_occReadOI h.2⟩


end Reads

section KeepsC

variable {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- Keeping the selection is invariant under casting the source. -/
theorem keepsSel_castSource {u u' v : List (Fin R.letters)} (h : u = u') (e : OExpr R.signature u v) :
    KeepsSel laws couponOut (SymPlGH.Record.Direct.castSource h e) ↔ KeepsSel laws couponOut e := by
  subst h; rfl

/-- A reader layer keeps the selected parts. -/
theorem keepsSel_of_isReads
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {u v : List (Fin R.letters)} (e : Expr R.signature u v) (h : Expr.IsReads e) : KeepsSel laws couponOut e :=
  fun ℓ su hu hc => selAll_reads couponLetters e h ℓ hc su hu _

end KeepsC

/-! ## The evaluator -/

variable (ws : SymPlGH.Record.Direct.WordProgram)

/-- **The top label of a node** read from the tuple of its variables. -/
def topC : CExpr R.signature → List (Fin d) → R.Perms
  | .occ _, y => ((y.head?).bind (Expr.decodePerm code)).getD 1
  | .comp f g, y => topC g (y.drop (nVars f)) * topC f (y.take (nVars f))
  | .tensor f g, y => topC f (y.take (nVars f)) * topC g (y.drop (nVars f))
  | _, _ => 1

variable (wp : CExpr R.signature → List ℕ)

variable (A : SelAlg R) (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (Hout : CExpr R.signature → List (Fin d) → A.Sel → A.Sel)

/-- **The output selected word of a node** from the tuple of its variables, the tuple of its turn slots
and its input selected word (Lemma 14.37): the explicit word at an occurrence, a reader and a reader layer,
the handle at a word node (at its turn slots). -/
def outC : CExpr R.signature → List (Fin d) → List (Fin d) → A.Sel → A.Sel
  | .occ k, y, _, σ => A.lit (couponOut k (topC code (.occ k) y) (A.den σ))
  | .read a, y, _, _ =>
      match y.head? with
      | some t => if ht : t.val < R.readerCount a then A.lit [⟨a, ⟨t.val, ht⟩⟩] else A.lit []
      | none => A.lit []
  | .select ls, y, _, σ =>
      match readsLabels ls y with
      | some ℓ => A.lit (outSel couponOut (readsOn ls) ℓ (A.den σ))
      | none => A.lit []
  | .comp f g, y, t, σ =>
      outC g (y.drop (nVars f)) (t.drop (turnLen wp f)) (outC f (y.take (nVars f)) (t.take (turnLen wp f)) σ)
  | .tensor f g, y, t, σ =>
      A.cat (outC f (y.take (nVars f)) (t.take (turnLen wp f))
          (A.move (topC code g (y.drop (nVars f))) (A.take (inLen ws f) σ)))
        (outC g (y.drop (nVars f)) (t.drop (turnLen wp f)) (A.drop (inLen ws f) σ))
  | c, _, t, σ => Hout c t σ

variable (T : EvenTables M hsize Λ val)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (H : CExpr R.signature → List (Fin d) → R.Perms → A.Sel → Fin M.blocks → T.Entry)
  (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)

open Classical in
/-- **A node read as one leaf**: the leaf of its expansion at the consistent labelling whose selected
labels are the tuple. -/
def leafC (c : CExpr R.signature) (y : List (Fin d)) (h : R.Perms) (σ : A.Sel) (col : Fin M.blocks) : T.Entry :=
  match CExpr.expandVars X ws c with
  | some (⟨_, _, E⟩, ps) =>
      if hex : ∃ ℓ : Expr.Labels R.Perms R.readerCount E, R.ConsistentNode laws E ℓ ∧ Agrees code hr E ℓ ps y then
        leaf E hex.choose h (A.den σ) col
      else none
  | none => none

variable {X carries}


/-! ## Correctness -/

/-- **The top label of a node** at a consistent labelling whose selected labels are the tuple. -/
theorem topC_spec (forced : X.ForcedLists R laws) :
    ∀ (c : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (y : List (Fin d)),
        R.ConsistentNode laws E.2.2 ℓ → Agrees code hr E.2.2 ℓ ps y → topC code c y = R.topLabel E.2.2 ℓ
  | .occ k, E, ps, hE, ℓ, y, _, hy => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      unfold Agrees at hy
      rcases hy with _ | ⟨hp, hrest⟩
      rcases hrest
      simp only [Expr.encode, List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      simp only [topC, List.head?_cons, Option.bind_some, Expr.decodePerm_code, Option.getD_some]
      rfl
  | .read a, E, ps, hE, ℓ, y, hc, _ => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact (show ℓ.1 = 1 from hc).symm
  | .table l s t, E, ps, hE, ℓ, y, hc, _ => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, rfl⟩ := hE
      exact (SymPlGH.Record.Direct.forcedR_topLabel e (forced.table _ _ _ e he) ℓ hc).symm
  | .identity w, E, ps, hE, ℓ, y, hc, _ => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact (show ℓ = 1 from hc).symm
  | .cup w, E, ps, hE, ℓ, y, hc, _ => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, rfl⟩ := hE
      exact (SymPlGH.Record.Direct.forcedR_topLabel e (forced.cup _ e he) ℓ hc).symm
  | .cap w, E, ps, hE, ℓ, y, hc, _ => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, rfl⟩ := hE
      exact (SymPlGH.Record.Direct.forcedR_topLabel e (forced.cap _ e he) ℓ hc).symm
  | .select ls, E, ps, hE, ℓ, y, hc, _ => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact (SymPlGH.Record.Direct.readsOn_topLabel ls ℓ hc).symm
  | .comp f g, E, ps, hE, ℓ, y, hc, hy => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE with hv
        subst hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨hyf, hyg⟩ := agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hy
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        change topC code g (y.drop (nVars f)) * topC code f (y.take (nVars f)) = ℓ.1
        rw [hc.2.2, nf, topC_spec forced g hg ℓ.2.2 _ hc.2.1 hyg, topC_spec forced f hf ℓ.2.1 _ hc.1 hyf]
        rfl
      · exact absurd hE (by simp)
  | .tensor f g, E, ps, hE, ℓ, y, hc, hy => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨hyf, hyg⟩ := agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hy
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        change topC code f (y.take (nVars f)) * topC code g (y.drop (nVars f)) = ℓ.1
        rw [hc.2.2, nf, topC_spec forced g hg ℓ.2.2 _ hc.2.1 hyg, topC_spec forced f hf ℓ.2.1 _ hc.1 hyf]
      · exact absurd hE (by simp)

variable {wp}

variable {A couponOut Hout}

variable {T leaf H}

/-- The entry of a node read as one leaf is the leaf at the labelling, when that is the only consistent
labelling agreeing with the tuple. -/
theorem leafC_eq (c : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (E, ps)) (y : List (Fin d)) (ℓ : Expr.Labels R.Perms R.readerCount E.2.2)
    (hc : R.ConsistentNode laws E.2.2 ℓ) (hy : Agrees code hr E.2.2 ℓ ps y)
    (huniq : ∀ ℓ', R.ConsistentNode laws E.2.2 ℓ' → Agrees code hr E.2.2 ℓ' ps y → ℓ' = ℓ)
    (h : R.Perms) (σ : A.Sel) (col : Fin M.blocks) :
    leafC code hr ws A T leaf X c y h σ col = leaf E.2.2 ℓ h (A.den σ) col := by
  obtain ⟨u, v, e⟩ := E
  unfold leafC
  rw [hE]
  have hex : ∃ ℓ' : Expr.Labels R.Perms R.readerCount e, R.ConsistentNode laws e ℓ' ∧ Agrees code hr e ℓ' ps y :=
    ⟨ℓ, hc, hy⟩
  simp only [hex, ↓reduceDIte]
  rw [huniq _ hex.choose_spec.1 hex.choose_spec.2]


end SymPlGH.Evaluation.Odd.Record
