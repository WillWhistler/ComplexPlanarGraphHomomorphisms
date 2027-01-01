module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagKeptCtx
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagKeptRoot
public import SymPlGH.Paper.Section14RecordPlusRunsR1
public import SymPlGH.Paper.Section14RecordPlusDecoRunChainRoots

/-!
# The tags of the leaves of an expression (Section 14.10; proof of Lemma 14.23)

The tags of the tokens of an expression restrict to its leaves (`leafTagsOf`: the tags at the leaf tokens, one per
leaf). A leaf of the first filling of a context with tags whose tag names a special node lies in a hole of the
context, with the same tag among the leaves of the hole (`CtxTags.leaf_hole`). The tokens of the pieces that an
expansion writes for itself carry no marker (`noMark_tokens_of_allPlain`), and the expansion of a special node `i`
with two choices of the leaves at the legs agrees leaf by leaf except at the legs of the node `i`
(`nodePlus_legRelAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## The tags of the leaves -/

section LeafTags

/-- **The tags of the leaves**: the entries of `A` at the leaf tokens of `T`. -/
def leafTagsOf {α : Type} (T : List CToken) (A : List α) : List α :=
  ((T.zip A).filter fun x => isLeafTok x.1).map Prod.snd

/-- The positions of the leaf tokens of a list of tokens. -/
def leafIdx (T : List CToken) : List ℕ := leafTagsOf T (List.range T.length)

theorem leafTagsOf_nil_left {α : Type} (A : List α) : leafTagsOf ([] : List CToken) A = [] := by
  simp [leafTagsOf]

theorem leafTagsOf_cons {α : Type} (t : CToken) (T : List CToken) (a : α) (A : List α) :
    leafTagsOf (t :: T) (a :: A) = if isLeafTok t then a :: leafTagsOf T A else leafTagsOf T A := by
  unfold leafTagsOf
  rw [List.zip_cons_cons, List.filter_cons]
  split <;> simp

theorem leafTagsOf_append {α : Type} {T₁ T₂ : List CToken} {A₁ A₂ : List α} (h : T₁.length = A₁.length) :
    leafTagsOf (T₁ ++ T₂) (A₁ ++ A₂) = leafTagsOf T₁ A₁ ++ leafTagsOf T₂ A₂ := by
  unfold leafTagsOf
  rw [List.zip_append h, List.filter_append, List.map_append]

theorem length_leafTagsOf {α : Type} : ∀ {T : List CToken} {A : List α}, T.length = A.length →
    (leafTagsOf T A).length = (T.filter isLeafTok).length
  | [], [], _ => by simp [leafTagsOf]
  | t :: T, a :: A, h => by
      rw [leafTagsOf_cons, List.filter_cons]
      have := length_leafTagsOf (T := T) (A := A) (by simpa using h)
      split <;> simp [this]

theorem leafTagsOf_map {α β : Type} (f : α → β) : ∀ (T : List CToken) (A : List α),
    leafTagsOf T (A.map f) = (leafTagsOf T A).map f
  | [], A => by simp [leafTagsOf]
  | _ :: _, [] => by simp [leafTagsOf]
  | t :: T, a :: A => by
      rw [List.map_cons, leafTagsOf_cons, leafTagsOf_cons, leafTagsOf_map f T A]
      split <;> simp

theorem leafTagsOf_sublist {α : Type} : ∀ (T : List CToken) (A : List α), (leafTagsOf T A).Sublist A
  | [], A => by simp [leafTagsOf]
  | _ :: _, [] => by simp [leafTagsOf]
  | t :: T, a :: A => by
      rw [leafTagsOf_cons]
      split
      · exact (leafTagsOf_sublist T A).cons₂ a
      · exact (leafTagsOf_sublist T A).cons a

theorem mapIdx_const_eq_map_range {α β : Type} (f : ℕ → β) (T : List α) :
    T.mapIdx (fun j _ => f j) = (List.range T.length).map f := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp

/-- The tags of the leaves of a list of tokens tagged by positions. -/
theorem leafTagsOf_mapIdx {β : Type} (f : ℕ → β) (T : List CToken) :
    leafTagsOf T (T.mapIdx fun j _ => f j) = (leafIdx T).map f := by
  rw [mapIdx_const_eq_map_range, leafTagsOf_map]
  rfl

theorem nodup_leafIdx (T : List CToken) : (leafIdx T).Nodup :=
  (leafTagsOf_sublist T _).nodup List.nodup_range

/-- **The leaves of a list of tokens tagged by positions in one node have distinct tags.** -/
theorem leafTagsOf_tagTok_inj (i : ℕ) (T : List CToken) {q q' : ℕ} {τ : CToken}
    (h : (leafTagsOf T (T.mapIdx fun j _ => tagTok i 0 j))[q]? = some τ)
    (h' : (leafTagsOf T (T.mapIdx fun j _ => tagTok i 0 j))[q']? = some τ) : q = q' := by
  rw [leafTagsOf_mapIdx, List.getElem?_map] at h h'
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨m', hm', he⟩ := Option.map_eq_some_iff.mp h'
  have hmm : m' = m := by simpa [tagTok] using he
  subst hmm
  have hq : q < (leafIdx T).length := (List.getElem?_eq_some_iff.mp hm).1
  exact (List.getElem?_inj hq (nodup_leafIdx T)).mp (hm.trans hm'.symm)

theorem isLeafTok_compTok : isLeafTok compTok = false := by decide

theorem isLeafTok_tensTok : isLeafTok tensTok = false := by decide

theorem leafTagsOf_single_compTok {α : Type} (a : α) : leafTagsOf [compTok] [a] = [] := by
  simp [isLeafTok_compTok, leafTagsOf]

theorem leafTagsOf_single_tensTok {α : Type} (a : α) : leafTagsOf [tensTok] [a] = [] := by
  simp [isLeafTok_tensTok, leafTagsOf]

theorem length_leafTagsOf_tokens {n : ℕ} {S : CouponSignature n} {c : CExpr S} {A : List CToken}
    (h : A.length = c.tokens.length) : (leafTagsOf c.tokens A).length = leafCount c := by
  rw [length_leafTagsOf h.symm, length_filter_leaf]

end LeafTags

/-! ## The leaves of a context with tags -/

section CtxLeaves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {spec : ℕ → Bool} {Site : CExpr R₀.signature → List CToken → CExpr R₀.signature → List CToken → Prop}

/-- **A leaf of the first filling of a context with tags whose tag names a special node lies in a hole**, with the
same tag among the leaves of the hole. -/
theorem CtxTags.leaf_hole {K : SiteCtx R₀.signature} {A A' : List CToken} (h : CtxTags spec Site K A A') :
    ∀ {vb vb' : ℕ} {ρ : H} {o o' p : ℕ} {τ : CToken}, (leafTagsOf K.fillL.tokens A)[p]? = some τ →
      spec τ.1 = true →
      ∃ (e e' : CExpr R₀.signature) (B B' : List CToken) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
        CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE' ∧ Site e B e' B' ∧ B.length = e.tokens.length ∧
        oE ≤ o + p ∧ o + p < oE + leafCount e ∧ (leafTagsOf e.tokens B)[o + p - oE]? = some τ := by
  induction h with
  | @leaf c A₀ hl hs =>
      intro vb vb' ρ o o' p τ hp hτ
      have hmem : τ ∈ A₀ := (leafTagsOf_sublist _ _).subset (List.mem_of_getElem? hp)
      rw [hs τ hmem] at hτ
      cases hτ
  | @hole d d' A₀ A₀' hs h1 h2 =>
      intro vb vb' ρ o o' p τ hp hτ
      simp only [SiteCtx.fillL] at hp
      have hlt : p < (leafTagsOf d.tokens A₀).length := (List.getElem?_eq_some_iff.mp hp).1
      rw [length_leafTagsOf_tokens h1] at hlt
      refine ⟨d, d', A₀, A₀', vb, vb', ρ, o, o', .here, hs, h1, by omega, by omega, ?_⟩
      simpa using hp
  | @comp f g Af Ag Af' Ag' τ₀ τ₀' hf hg ihf ihg =>
      intro vb vb' ρ o o' p τ hp hτ
      simp only [SiteCtx.fillL, CExpr.tokens] at hp
      rw [leafTagsOf_append (by simp [hf.length.1, hg.length.1]), leafTagsOf_append hf.length.1.symm,
        leafTagsOf_single_compTok, List.append_nil] at hp
      have hlf := length_leafTagsOf_tokens hf.length.1
      by_cases hpf : p < (leafTagsOf f.fillL.tokens Af).length
      · rw [List.getElem?_append_left hpf] at hp
        obtain ⟨e, e', B, B', vbE, vbE', ρE, oE, oE', hH, hS, hB, h1, h2, h3⟩ :=
          ihf (vb := vb) (vb' := vb') (ρ := ρ) (o := o) (o' := o') hp hτ
        exact ⟨e, e', B, B', vbE, vbE', ρE, oE, oE', .compL hH, hS, hB, h1, h2, h3⟩
      · rw [List.getElem?_append_right (by omega)] at hp
        obtain ⟨e, e', B, B', vbE, vbE', ρE, oE, oE', hH, hS, hB, h1, h2, h3⟩ :=
          ihg (vb := vb + nVars f.fillL) (vb' := vb' + nVars f.fillR) (ρ := ρ) (o := o + leafCount f.fillL)
            (o' := o' + leafCount f.fillR) hp hτ
        have he : o + leafCount f.fillL + (p - (leafTagsOf f.fillL.tokens Af).length) = o + p := by omega
        rw [he] at h1 h2 h3
        exact ⟨e, e', B, B', vbE, vbE', ρE, oE, oE', .compR hH, hS, hB, h1, h2, h3⟩
  | @tensor f g Af Ag Af' Ag' τ₀ τ₀' hf hg ihf ihg =>
      intro vb vb' ρ o o' p τ hp hτ
      simp only [SiteCtx.fillL, CExpr.tokens] at hp
      rw [leafTagsOf_append (by simp [hf.length.1, hg.length.1]), leafTagsOf_append hf.length.1.symm,
        leafTagsOf_single_tensTok, List.append_nil] at hp
      have hlf := length_leafTagsOf_tokens hf.length.1
      by_cases hpf : p < (leafTagsOf f.fillL.tokens Af).length
      · rw [List.getElem?_append_left hpf] at hp
        obtain ⟨e, e', B, B', vbE, vbE', ρE, oE, oE', hH, hS, hB, h1, h2, h3⟩ :=
          ihf (vb := vb) (vb' := vb') (ρ := permLift (outPC T X ws g.fillL) ρ) (o := o) (o' := o') hp hτ
        exact ⟨e, e', B, B', vbE, vbE', ρE, oE, oE', .tensorL hH, hS, hB, h1, h2, h3⟩
      · rw [List.getElem?_append_right (by omega)] at hp
        obtain ⟨e, e', B, B', vbE, vbE', ρE, oE, oE', hH, hS, hB, h1, h2, h3⟩ :=
          ihg (vb := vb + nVars f.fillL) (vb' := vb' + nVars f.fillR) (ρ := ρ) (o := o + leafCount f.fillL)
            (o' := o' + leafCount f.fillR) hp hτ
        have he : o + leafCount f.fillL + (p - (leafTagsOf f.fillL.tokens Af).length) = o + p := by omega
        rw [he] at h1 h2 h3
        exact ⟨e, e', B, B', vbE, vbE', ρE, oE, oE', .tensorR hH, hS, hB, h1, h2, h3⟩

end CtxLeaves

/-! ## Markers among tokens -/

section Marks

variable {n : ℕ} {S : CouponSignature n}

/-- **A list of tokens with no marker**: no crossing token of a dualized port with itself. -/
def NoMark (Ts : List CToken) : Prop := ∀ (l : ℕ) (α : ℕ × Bool), (2, l, α, α) ∈ Ts → α.2 = false

theorem noMark_nil : NoMark [] := fun _ _ h => by simp at h

theorem noMark_append {T₁ T₂ : List CToken} (h₁ : NoMark T₁) (h₂ : NoMark T₂) : NoMark (T₁ ++ T₂) :=
  fun l α h => (List.mem_append.mp h).elim (h₁ l α) (h₂ l α)

theorem noMark_cons {t : CToken} {Ts : List CToken} (ht : t.1 ≠ 2) (h : NoMark Ts) : NoMark (t :: Ts) :=
  fun l α hm => by
    rcases List.mem_cons.mp hm with he | hm
    · exact absurd (by rw [← he]) ht
    · exact h l α hm

/-- **The tokens of a piece that the expansion writes for itself carry no marker.** -/
theorem noMark_tokens_of_allPlain : ∀ {c : CExpr S}, AllPlain c → NoMark c.tokens
  | .comp f g, h => by
      simp only [CExpr.tokens]
      exact noMark_append (noMark_append (noMark_tokens_of_allPlain h.1) (noMark_tokens_of_allPlain h.2))
        (noMark_cons (by decide) noMark_nil)
  | .tensor f g, h => by
      simp only [CExpr.tokens]
      exact noMark_append (noMark_append (noMark_tokens_of_allPlain h.1) (noMark_tokens_of_allPlain h.2))
        (noMark_cons (by decide) noMark_nil)
  | .table l s t, h => fun l' α hm => by
      simp only [CExpr.tokens, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨-, -, rfl, -⟩ := hm
      exact h
  | .occ k, _ => noMark_cons (by simp) noMark_nil
  | .read a, _ => noMark_cons (by simp) noMark_nil
  | .identity w, _ => noMark_cons (by simp) noMark_nil
  | .cup w, _ => noMark_cons (by simp) noMark_nil
  | .cap w, _ => noMark_cons (by simp) noMark_nil
  | .select ls, _ => by
      simp only [CExpr.tokens]
      refine noMark_cons (by decide) fun l α hm => ?_
      obtain ⟨a, -, ha⟩ := List.mem_map.mp hm
      simp [CExpr.letterTok] at ha

/-- An expression related to itself with no pair of related leaves is written by the expansion for itself. -/
theorem allPlain_of_legRel_self {R : CExpr S → CExpr S → Prop} (hR : ∀ c, ¬ R c c) :
    ∀ {c d : CExpr S}, LegRel R c d → c = d → AllPlain c
  | _, _, .plain (c := c) h, _ => by
      cases c <;> first | exact h | (simp [PlainLeaf] at h)
  | _, _, .leg (c := c) h, he => by subst he; exact absurd h (hR c)
  | _, _, .comp hf hg, he => by
      simp only [CExpr.comp.injEq] at he
      exact ⟨allPlain_of_legRel_self hR hf he.1, allPlain_of_legRel_self hR hg he.2⟩
  | _, _, .tensor hf hg, he => by
      simp only [CExpr.tensor.injEq] at he
      exact ⟨allPlain_of_legRel_self hR hf he.1, allPlain_of_legRel_self hR hg he.2⟩

/-- The leaves of an expression are leaves. -/
theorem isLeaf_of_mem_leavesFrom : ∀ (c : CExpr S) (o : ℕ) {x : ℕ × CExpr S}, x ∈ leavesFrom c o → IsLeaf x.2
  | .comp f g, o, x, h => by
      simp only [leavesFrom, List.mem_append] at h
      exact h.elim (isLeaf_of_mem_leavesFrom f o) (isLeaf_of_mem_leavesFrom g _)
  | .tensor f g, o, x, h => by
      simp only [leavesFrom, List.mem_append] at h
      exact h.elim (isLeaf_of_mem_leavesFrom f o) (isLeaf_of_mem_leavesFrom g _)
  | .occ _, o, x, h => by simp [leavesFrom] at h; subst h; trivial
  | .read _, o, x, h => by simp [leavesFrom] at h; subst h; trivial
  | .table _ _ _, o, x, h => by simp [leavesFrom] at h; subst h; trivial
  | .identity _, o, x, h => by simp [leavesFrom] at h; subst h; trivial
  | .cup _, o, x, h => by simp [leavesFrom] at h; subst h; trivial
  | .cap _, o, x, h => by simp [leavesFrom] at h; subst h; trivial
  | .select _, o, x, h => by simp [leavesFrom] at h; subst h; trivial

/-- **The leaf `p` of an expression and the leaf token `p`.** -/
theorem getElem?_leavesFrom_map (c : CExpr S) (p : ℕ) :
    ((leavesFrom c 0)[p]?).map (fun e => (e.1, nodeTok e.2)) = ((c.tokens.filter isLeafTok)[p]?).map fun t => (p, t) := by
  have h := congrArg (fun l => l[p]?) (leavesFrom_tokens c 0)
  simp only [List.getElem?_map, List.getElem?_mapIdx, Nat.zero_add] at h
  exact h

theorem getElem?_leavesFrom_of_mem {c : CExpr S} {p : ℕ} {x : CExpr S} (h : (p, x) ∈ leavesFrom c 0) :
    (leavesFrom c 0)[p]? = some (p, x) := by
  obtain ⟨m, hm, he⟩ := List.getElem_of_mem h
  have h1 := getElem?_leavesFrom_map c m
  rw [List.getElem?_eq_getElem hm, he] at h1
  simp only [Option.map_some] at h1
  have hmp : m = p := by
    cases hq : (c.tokens.filter isLeafTok)[m]? <;> rw [hq] at h1 <;> simp at h1
    exact h1.1.symm
  subst hmp
  rw [List.getElem?_eq_getElem hm, he]

/-- The leaf token of a leaf `table`. -/
theorem eq_table_of_nodeTok {c : CExpr S} (hc : IsLeaf c) {l : ℕ} {α β : ℕ × Bool}
    (h : nodeTok c = (2, l, α, β)) : c = .table l α β := by
  cases c <;> simp_all [nodeTok, CExpr.tokens, IsLeaf]

end Marks

/-! ## The expansion of a special node, leg by leg -/

section LegAt

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
variable {leg₁ leg₂ : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}

/-- The legs of the node `i` in the two choices, side by side. -/
def LegPairAt (leg₁ leg₂ : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (c d : CExpr P.R.signature) : Prop :=
  ∃ j o a, c = leg₁ i j o a ∧ d = leg₂ i j o a

theorem occAt_legRelAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    Option.Rel (LegRel (LegPairAt leg₁ leg₂ i)) (Cat.occAt ws leg₁ i j k u v) (Cat.occAt ws leg₂ i j k u v) := by
  unfold PlusCatalogue.occAt
  refine orel_eq_map k fun k => ?_
  unfold PlusCatalogue.wrapOcc
  have h : ∀ o a, LegPairAt leg₁ leg₂ i (leg₁ i j o a) (leg₂ i j o a) := fun o a => ⟨j, o, a, rfl, rfl⟩
  exact .comp (readsAt_legRel Cat ws h 0 u) (.comp (.plain trivial) (readsAt_legRel Cat ws h u.length v))

theorem readoutMap_legRelAt (i : ℕ) (s : Bool) (k : ℕ) : ∀ (d p j : ℕ),
    Option.Rel (LegRel (LegPairAt leg₁ leg₂ i)) (Cat.readoutMap ws leg₁ i s k d p j)
      (Cat.readoutMap ws leg₂ i s k d p j)
  | 0, _, j => occAt_legRelAt Cat ws i j _ _ _
  | d + 1, p, j => by
      simp only [PlusCatalogue.readoutMap]
      refine orel_eq_bind _ fun xz => orel_map (readoutMap_legRelAt i s k d xz.2 j) fun a b h => ?_
      legrel

mutual
theorem treeMap_legRelAt (i : ℕ) (s : Bool) : ∀ (t : RTree) (j : ℕ),
    Option.Rel (TreeRel (LegPairAt leg₁ leg₂ i)) (Cat.treeMap ws leg₁ i s t j) (Cat.treeMap ws leg₂ i s t j)
  | .equality cs, j => by
      simp only [PlusCatalogue.treeMap]
      exact forestMap_legRelAt i s cs j
  | .crossing _ p inv c, j => by
      simp only [PlusCatalogue.treeMap]
      refine orel_map (treeMap_legRelAt i s c j) fun a b h => ⟨?_, h.2⟩
      have h1 := h.1
      cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> legrel
  | .readout _ k p d, j => by
      simp only [PlusCatalogue.treeMap]
      exact orel_map (readoutMap_legRelAt Cat ws i s k d p j) fun a b h => ⟨h, rfl⟩
  | .corner _, _ => by
      simp only [PlusCatalogue.treeMap]
      exact .none

theorem forestMap_legRelAt (i : ℕ) (s : Bool) : ∀ (cs : RForest) (j : ℕ),
    Option.Rel (TreeRel (LegPairAt leg₁ leg₂ i)) (Cat.forestMap ws leg₁ i s cs j) (Cat.forestMap ws leg₂ i s cs j)
  | .nil, _ => by
      simp only [PlusCatalogue.forestMap]
      exact .none
  | .cons t .nil, j => by
      simp only [PlusCatalogue.forestMap]
      exact treeMap_legRelAt i s t j
  | .cons t (.cons t' rest), j => by
      simp only [PlusCatalogue.forestMap]
      refine orel_bind (occAt_legRelAt Cat ws i j _ _ _) fun dup dup' hd =>
        orel_bind (treeMap_legRelAt i s t (j + 1)) fun tj tj' ht => ?_
      rw [← ht.2]
      exact orel_map (forestMap_legRelAt i s (.cons t' rest) tj.2) fun a b h => ⟨.comp hd (.tensor h.1 ht.1), h.2⟩
end

variable (K : RecordKit)

/-- **The expansion of a special node `i` with two choices of the leaves at the legs agrees leaf by leaf except at
the legs of the node `i`.** -/
theorem nodePlus_legRelAt (legs : ℕ → Option (List Item × List Item)) (env₁ env₂ : ℕ → Option (CExpr P.R.signature))
    (i : ℕ) (e : ENode)
    (he : (∃ t w, e = .detached t w) ∨ (∃ t s g, e = .fixed t s g) ∨ (∃ t s g, e = .fixedMap t s g)) :
    Option.Rel (LegRel (LegPairAt leg₁ leg₂ i)) (Cat.nodePlus ws leg₁ K legs env₁ i e)
      (Cat.nodePlus ws leg₂ K legs env₂ i e) := by
  rcases he with ⟨t, w, rfl⟩ | ⟨t, s, g, rfl⟩ | ⟨t, s, g, rfl⟩
  · simp only [PlusCatalogue.nodePlus]
    cases hL : (K.detached t ws w).src with
    | nil => simp only [hL]; exact .none
    | cons m L =>
    cases L with
    | cons m' L => simp only [hL]; exact .none
    | nil =>
      simp only [hL]
      refine orel_bind (occAt_legRelAt Cat ws i 0 _ _ _) fun incl incl' hi =>
        orel_bind (occAt_legRelAt Cat ws i 1 _ _ _) fun one one' ho =>
          orel_bind (treeMap_legRelAt Cat ws i _ t 2) fun tm tm' ht => ?_
      rw [← ht.2]
      refine orel_bind (occAt_legRelAt Cat ws i tm.2 _ _ _) fun two two' htw => orel_eq_map _ fun l => ?_
      have h1 := ht.1
      legrel
  · exact occAt_legRelAt Cat ws i 0 _ _ _
  · exact occAt_legRelAt Cat ws i 0 _ _ _

end LegAt

end SymPlGH.Paper.Section14Record
