module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingRootFacts

/-!
# No local tensor of `D⁺` read at once along the match (Section 14.10; proof of Lemma 14.23)

A local tensor read at its output (`occReadNode`, `occReadLeg`) has an occurrence as its first arm. In `D⁺` every
occurrence lies in the expansion of a detached tree or of a fixed tensor: the literal tokens of the template of every
other node carry no occurrence (`litAt_nodeTemplate_ne`). Along the match of `D⁺` with its evaluation expression from
their roots, the tokens and the tags of a reached pair stand in those of the roots (`tokens_reachT`); an occurrence
related with its tags to the evaluation is equal to it with a tag naming an ordinary node (`tsited_occ`), since no
site is a single occurrence (`nodePlus_spec_comp`). So no reached composite is a local tensor read at once
(`occRead_plus_eval`), at the closed record at the end of the run at the record kit too (`occRead_plus_eval_outcome`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## The tokens without an occurrence -/

/-- **A list of tokens with no occurrence.** -/
def NoOccToks (ts : List CToken) : Prop := ∀ t ∈ ts, t.1 ≠ 0

theorem noOccToks_append {a b : List CToken} (ha : NoOccToks a) (hb : NoOccToks b) : NoOccToks (a ++ b) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact ha t h
  · exact hb t h

theorem noOccToks_cons {t : CToken} {a : List CToken} (ht : t.1 ≠ 0) (ha : NoOccToks a) : NoOccToks (t :: a) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact ht
  · exact ha x h

theorem noOccToks_nil : NoOccToks [] := fun _ h => absurd h List.not_mem_nil

theorem noOccToks_append_iff {a b : List CToken} : NoOccToks (a ++ b) ↔ NoOccToks a ∧ NoOccToks b := by
  simp [NoOccToks, or_imp, forall_and]

theorem noOccToks_cons_iff {t : CToken} {a : List CToken} : NoOccToks (t :: a) ↔ t.1 ≠ 0 ∧ NoOccToks a := by
  simp [NoOccToks]

section Plus

variable {P : PlusData}

/-- **An expression with no leaf has no occurrence among its tokens.** -/
theorem noOccToks_of_leaves : ∀ c : CExpr P.R.signature, P.leaves c = 0 → NoOccToks c.tokens
  | .comp f g, h => by
      simp only [PlusData.leaves_comp] at h
      exact noOccToks_append (noOccToks_append (noOccToks_of_leaves f (by omega)) (noOccToks_of_leaves g (by omega)))
        (noOccToks_cons (by simp) noOccToks_nil)
  | .tensor f g, h => by
      simp only [PlusData.leaves_tensor] at h
      exact noOccToks_append (noOccToks_append (noOccToks_of_leaves f (by omega)) (noOccToks_of_leaves g (by omega)))
        (noOccToks_cons (by simp) noOccToks_nil)
  | .occ k, h => by simp at h
  | .read _, _ => noOccToks_cons (by simp) noOccToks_nil
  | .table _ _ _, _ => noOccToks_cons (by simp) noOccToks_nil
  | .identity _, _ => noOccToks_cons (by simp) noOccToks_nil
  | .cup _, _ => noOccToks_cons (by simp) noOccToks_nil
  | .cap _, _ => noOccToks_cons (by simp) noOccToks_nil
  | .select ls, _ => by
      refine noOccToks_cons (by simp) ?_
      intro t ht
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
      simp

variable (Cat : PlusCatalogue P) (ws : WordProgram)

theorem noOccToks_idPortsT (ps : List (ℕ × Bool)) : NoOccToks (idPortsT (Cat.emptyAddr ws) ps) := by
  rw [← tokens_idPorts Cat ws ps]
  exact noOccToks_of_leaves _ (PlusCatalogue.leaves_idPorts Cat ws ps)

theorem noOccToks_cupPortsT (ps : List (ℕ × Bool)) : NoOccToks (cupPortsT (Cat.emptyAddr ws) ps) := by
  rw [← tokens_cupPorts Cat ws ps]
  exact noOccToks_of_leaves _ (PlusCatalogue.leaves_cupPorts Cat ws ps)

theorem noOccToks_capPortsT (ps : List (ℕ × Bool)) : NoOccToks (capPortsT (Cat.emptyAddr ws) ps) := by
  rw [← tokens_capPorts Cat ws ps]
  exact noOccToks_of_leaves _ (PlusCatalogue.leaves_capPorts Cat ws ps)

theorem noOccToks_sideSeg (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item) (t : ℕ) (L : List CToken)
    (h : Cat.sideSeg ws D ok wires tgtWires t = .inl L) : NoOccToks L := by
  rcases sideSeg_cases Cat ws D ok wires tgtWires t (.identity (0, false)) with e | ⟨e, -⟩
  · rw [e] at h
    cases h
    refine noOccToks_of_leaves _ (Nat.le_zero.mp ?_)
    exact (Cat.counts_sideE ws D ok wires tgtWires (.identity (0, false))).1
  · rw [e] at h
    cases h

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (legs : ℕ → Option (List Item × List Item))

theorem leaves_nodePlus_transport (i p w : ℕ) (inv : Bool) (x : CExpr P.R.signature)
    (h : Cat.nodePlus ws leg K legs (fun _ => none) i (.transport p w inv) = some x) : P.leaves x = 0 := by
  simp only [PlusCatalogue.nodePlus] at h
  split at h
  · split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> simp
  · split_ifs at h
    · simp only [Option.some.injEq] at h
      subst h
      simp
  · cases h

/-- A literal token of a template stands in a literal segment of it. -/
theorem mem_of_litAt {tm : Option (List Seg)} {s j : ℕ} {t : CToken} (h : litAt tm s j = some t) :
    ∃ segs L, tm = some segs ∧ (Sum.inl L : Seg) ∈ segs ∧ t ∈ L := by
  unfold litAt at h
  cases tm with
  | none => simp at h
  | some segs =>
      simp only [Option.bind_some] at h
      split at h
      · rename_i L hL
        exact ⟨segs, L, rfl, List.mem_of_getElem? hL, List.mem_of_getElem? h⟩
      · simp at h

/-- **The literal tokens of the template of a node other than a detached tree and a fixed tensor carry no
occurrence.** -/
theorem litAt_nodeTemplate_ne (i : ℕ) (e : ENode) (he : ENode.Ordinary e) {s j : ℕ} {t : CToken}
    (h : litAt (Cat.nodeTemplate ws leg K legs i e) s j = some t) : t.1 ≠ 0 := by
  obtain ⟨segs, L, hs, hL, ht⟩ := mem_of_litAt h
  suffices hN : NoOccToks L from hN t ht
  have hid := noOccToks_idPortsT Cat ws
  have hcu := noOccToks_cupPortsT Cat ws
  have hca := noOccToks_capPortsT Cat ws
  have hsd := noOccToks_sideSeg Cat ws
  cases e with
  | fixed _ _ _ => exact he.elim
  | fixedMap _ _ _ => exact he.elim
  | detached _ _ => exact he.elim
  | transport p w inv =>
      simp only [PlusCatalogue.nodeTemplate, Option.map_eq_some_iff] at hs
      obtain ⟨x, hx, rfl⟩ := hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq] at hL
      subst hL
      exact noOccToks_of_leaves _ (leaves_nodePlus_transport Cat ws leg K legs i p w inv x hx)
  | juxt a b =>
      simp only [PlusCatalogue.nodeTemplate, Option.some.injEq] at hs
      subst hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq, false_or] at hL
      subst hL
      simp [noOccToks_append_iff, noOccToks_cons_iff, noOccToks_nil, hid, hcu, hca]
  | mtensor a b =>
      simp only [PlusCatalogue.nodeTemplate, Option.some.injEq] at hs
      subst hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq, false_or] at hL
      subst hL
      simp [noOccToks_append_iff, noOccToks_cons_iff, noOccToks_nil, hid, hcu, hca]
  | apply m a =>
      simp only [PlusCatalogue.nodeTemplate, Option.some.injEq] at hs
      subst hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq, false_or] at hL
      subst hL
      simp [noOccToks_append_iff, noOccToks_cons_iff, noOccToks_nil, hid, hcu, hca]
  | mcomp a b =>
      simp only [PlusCatalogue.nodeTemplate, Option.some.injEq] at hs
      subst hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq, false_or] at hL
      subst hL
      simp [noOccToks_append_iff, noOccToks_cons_iff, noOccToks_nil, hid, hcu, hca]
  | scalar c a =>
      simp only [PlusCatalogue.nodeTemplate, Option.some.injEq] at hs
      subst hs
      simp at hL
  | cup p =>
      simp only [PlusCatalogue.nodeTemplate, PlusCatalogue.nodePlus, Option.map_some, Option.some.injEq] at hs
      subst hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq, false_or] at hL
      subst hL
      simp [NoOccToks, CExpr.tokens]
  | ident p =>
      simp only [PlusCatalogue.nodeTemplate, PlusCatalogue.nodePlus, Option.map_some, Option.some.injEq] at hs
      subst hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq, false_or] at hL
      subst hL
      simp [NoOccToks, CExpr.tokens]
  | placeCup p a n =>
      simp only [PlusCatalogue.nodeTemplate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨la, -, c, -, rfl⟩ := hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq, false_or] at hL
      subst hL
      simp [noOccToks_append_iff, noOccToks_cons_iff, noOccToks_nil, hid, hcu, hca]
  | close a n p =>
      simp only [PlusCatalogue.nodeTemplate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨la, -, c, -, d, -, rfl⟩ := hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq, false_or] at hL
      subst hL
      simp [noOccToks_append_iff, noOccToks_cons_iff, noOccToks_nil, hid, hcu, hca]
  | rotate a n =>
      simp only [PlusCatalogue.nodeTemplate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨la, -, c, -, rfl⟩ := hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq, false_or] at hL
      rcases hL with hL | hL <;> subst hL <;> simp [noOccToks_append_iff, noOccToks_cons_iff, noOccToks_nil, hid, hcu, hca]
  | bend a n =>
      simp only [PlusCatalogue.nodeTemplate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨la, -, c, -, rfl⟩ := hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq, false_or] at hL
      rcases hL with hL | hL <;> subst hL <;> simp [noOccToks_append_iff, noOccToks_cons_iff, noOccToks_nil, hid, hcu, hca]
  | rotMap tR tL j' k =>
      simp only [PlusCatalogue.nodeTemplate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
      obtain ⟨lR, -, lL, -, lJ, -, cJ, -, cR, -, cL, -, cLt, -, cRt, -, rfl⟩ := hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with h | h | h | h | h | h | h
      all_goals first
        | exact hsd _ _ _ _ _ L h.symm
        | (simp at h; done)
        | (simp only [Sum.inl.injEq] at h; subst h; simp [noOccToks_append_iff, noOccToks_cons_iff, noOccToks_nil, hid, hcu, hca])

/-- **The expansion of a detached tree or a fixed tensor is a composite.** -/
theorem nodePlus_spec_comp (i : ℕ) (e : ENode) (he : ¬ ENode.Ordinary e) (env : ℕ → Option (CExpr P.R.signature))
    {c : CExpr P.R.signature} (h : Cat.nodePlus ws leg K legs env i e = some c) : ∃ f g, c = .comp f g := by
  cases e with
  | fixed t s g =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff,
        PlusCatalogue.wrapOcc] at h
      obtain ⟨k, -, rfl⟩ := h
      exact ⟨_, _, rfl⟩
  | fixedMap t s g =>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff,
        PlusCatalogue.wrapOcc] at h
      obtain ⟨k, -, rfl⟩ := h
      exact ⟨_, _, rfl⟩
  | detached t w =>
      simp only [PlusCatalogue.nodePlus] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨_, -, _, -, _, -, _, -, _, -, rfl⟩ := h
        exact ⟨_, _, rfl⟩
      · cases h
  | _ => exact (he trivial).elim

end Plus

/-! ## Along the reach -/

section Reach

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y t : List (Fin d)} {spec : ℕ → Bool} {Site : CExpr R₀.signature → CExpr R₀.signature → Prop}

/-- **The tokens and the tags of a reached pair stand in those of the roots**, at one offset. -/
theorem tokens_reachT {c₀ c₀' : CExpr R₀.signature} {G G' : List CToken} {ρ₀ : H} {σ₀ : TSel R₀.readerCount}
    {c c' : CExpr R₀.signature} {A A' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
    {σ : TSel R₀.readerCount}
    (h : PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
      c A c' A' vb vb' tb tb' ob ob' lo lo' ρ σ) :
    ∃ off rest restT, c₀.tokens.drop off = c.tokens ++ rest ∧ G.drop off = A ++ restT := by
  induction h with
  | root => exact ⟨0, [], [], by simp, by simp⟩
  | @compL f g f' g' Af Ag Af' Ag' τ τ' _ _ _ _ _ _ _ _ _ _ _ hf hg ih =>
      obtain ⟨off, rest, restT, h1, h2⟩ := ih
      refine ⟨off, g.tokens ++ [compTok] ++ rest, Ag ++ [τ] ++ restT, ?_, ?_⟩
      · rw [h1]; simp [CExpr.tokens]
      · rw [h2]; simp
  | @compR f g f' g' Af Ag Af' Ag' τ τ' _ _ _ _ _ _ _ _ _ _ _ hf hg ih =>
      obtain ⟨off, rest, restT, h1, h2⟩ := ih
      refine ⟨off + f.tokens.length, [compTok] ++ rest, [τ] ++ restT, ?_, ?_⟩
      · rw [← List.drop_drop, h1]; simp [CExpr.tokens]
      · rw [← List.drop_drop, h2, ← hf.length.1]; simp
  | @tensorL f g f' g' Af Ag Af' Ag' τ τ' _ _ _ _ _ _ _ _ _ _ _ hf hg ih =>
      obtain ⟨off, rest, restT, h1, h2⟩ := ih
      refine ⟨off, g.tokens ++ [tensTok] ++ rest, Ag ++ [τ] ++ restT, ?_, ?_⟩
      · rw [h1]; simp [CExpr.tokens]
      · rw [h2]; simp
  | @tensorR f g f' g' Af Ag Af' Ag' τ τ' _ _ _ _ _ _ _ _ _ _ _ hf hg ih =>
      obtain ⟨off, rest, restT, h1, h2⟩ := ih
      refine ⟨off + f.tokens.length, [tensTok] ++ rest, [τ] ++ restT, ?_, ?_⟩
      · rw [← List.drop_drop, h1]; simp [CExpr.tokens]
      · rw [← List.drop_drop, h2, ← hf.length.1]; simp

/-- **An occurrence related with its tags is a site, or equal with a tag naming an ordinary node.** -/
theorem tsited_occ {k : Fin R₀.signature.coupons} {f' : CExpr R₀.signature} {A A' : List CToken}
    (h : TSited spec Site (.occ k) A f' A') : Site (.occ k) f' ∨ ∃ τ, A = [τ] ∧ spec τ.1 = false := by
  cases h with
  | refl h1 h2 =>
      match A, h1 with
      | [τ], _ => exact Or.inr ⟨τ, rfl, h2 τ (List.mem_singleton_self τ)⟩
  | site hs _ _ => exact Or.inl hs

end Reach

/-! ## At a record -/

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)
variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = P.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin P.R.signature.coupons → RT.Perms → TSel P.R.readerCount → TSel P.R.readerCount}
  {X X' : CompressedExpansion P.R.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr P.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr P.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel P.R.readerCount → TSel P.R.readerCount}
  {y t : List (Fin d)}

/-- **The literal tokens of the template of an ordinary node of `D⁺` carry no occurrence.** -/
theorem litAt_pubTm_ne (r : Record) {k s j : ℕ} {a : CToken} (hk : Record.specNode r k = false)
    (h : litAt (Record.pubTm Cat K r k (r.exprs.getD k (.cup 0))) s j = some a) : a.1 ≠ 0 := by
  refine litAt_nodeTemplate_ne Cat r.program _ K (r.exprLegs K) k _ ?_ h
  unfold Record.specNode at hk
  revert hk
  cases r.exprs.getD k (.cup 0) <;> simp [ENode.Ordinary]

/-- **No reached composite of `D⁺` and the evaluation expression is a local tensor read at once** (the hypothesis
`hocc` of `flowMatch_plus_eval`), where `D⁺` exists at the root. -/
theorem occRead_plus_eval (r : Record)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (carries : Fin P.R.signature.coupons → Bool) {ρ₀ : H} {σ₀ : TSel P.R.readerCount}
    {f g f' g' : CExpr P.R.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
    {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel P.R.readerCount}
    (h : PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r)
      (Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r)
      (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
      (Record.privTags Cat Ev K starts r) ρ₀ σ₀
      (.comp f g) (Af ++ Ag ++ [τ]) (.comp f' g') (Af' ++ Ag' ++ [τ']) vb vb' tb tb' ob ob' lo lo' ρ σ)
    (hf : TSited (Record.specNode r) (Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r)
      f Af f' Af') :
    (occReadNode carries f g || occReadLeg carries f g) = false := by
  by_contra hne
  have hocc : ∃ k, f = .occ k := by
    cases hn : occReadNode carries f g
    · rw [hn, Bool.false_or] at hne
      obtain ⟨k, -, -, rfl, -, -⟩ := eq_of_occReadLeg (by simpa using hne)
      exact ⟨k, rfl⟩
    · obtain ⟨k, -, rfl, -, -⟩ := eq_of_occReadNode hn
      exact ⟨k, rfl⟩
  obtain ⟨k, rfl⟩ := hocc
  rcases tsited_occ hf with hS | ⟨a, rfl, ha⟩
  · obtain ⟨i, hi, hp, -⟩ := hS
    obtain ⟨_, _, hc⟩ := nodePlus_spec_comp Cat r.program _ K (r.exprLegs K) i _
      (by
        unfold Record.specNode at hi
        revert hi
        cases r.exprs.getD i (.cup 0) <;> simp [ENode.Ordinary])
      _ hp
    cases hc
  · obtain ⟨off, rest, restT, h1, h2⟩ := tokens_reachT h
    have hT := (pubTags_tagOK Cat K r hsQ).1
    have hp : (Record.pubTags Cat K r)[off]? = some a := by
      have := congrArg (fun l => l[0]?) h2
      simpa using this
    obtain ⟨k', s, j, rfl, hlit⟩ := hT.2 off _ hp
    have htok : (Record.plusD Cat K r).tokens[off]? = some (0, k.val, (0, false), (0, false)) := by
      have := congrArg (fun l => l[0]?) h1
      simpa [CExpr.tokens] using this
    rw [htok] at hlit
    exact litAt_pubTm_ne Cat K r ha hlit.symm rfl

/-- **No site of a record has a bare table as its evaluation** (the hypothesis `hSiteT` of `flowMatch_plus_eval`, for
every class of labels): the evaluation of a detached tree is a tensor product, that of a fixed tensor a composite. -/
theorem specSite_not_table (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (Lt : ℕ → Prop)
    (e e' : CExpr P.R.signature) (l : ℕ) (s t : ℕ × Bool) (hS : Record.SpecSite Cat leg K Ev r e e')
    (he : e' = .table l s t) : Lt l := by
  exfalso
  obtain ⟨i, hi, -, hq⟩ := hS
  subst he
  rcases spec_cases (r := r) rfl hi with ⟨tr, w, hx⟩ | ⟨tr, s', g, hx⟩ | ⟨tr, s', g, hx⟩ <;> rw [hx] at hq
  · obtain ⟨_, _, hc⟩ := evalIsland_tensor Cat Ev K leg r hq
    cases hc
  · simp only [evalNode, evalFixed, Option.map_eq_some_iff] at hq
    obtain ⟨_, -, hc⟩ := hq
    cases hc
  · simp only [evalNode, evalFixed, Option.map_eq_some_iff] at hq
    obtain ⟨_, -, hc⟩ := hq
    cases hc

end Record

/-! ## At the closed record of the run at the record kit -/

section Kit

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)

/-- **At the closed record at the end of the run no reached composite of `D⁺` and the evaluation expression is a local
tensor read at once** at the record kit (the hypothesis `hocc` of `flowMatch_plus_eval`), for every expansion, program,
table output and carrying of the flows. -/
theorem occRead_plus_eval_outcome (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) (starts : ℕ → ℕ → ℕ → Bool)
    {RT : RecordDatum (𝐐).L} {H : Type} [Group H]
    {T : LiftedLetters RT (𝐐).R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = (𝐐).R.readerCount a}
    {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
    {couponOutL : H → Fin (𝐐).R.signature.coupons → RT.Perms → TSel (𝐐).R.readerCount → TSel (𝐐).R.readerCount}
    (carries : Fin (𝐐).R.signature.coupons → Bool)
    {X₁ X₂ : CompressedExpansion (𝐐).R.signature} {ws ws' : WordProgram}
    {letterCup : ∀ a : Letter, OExpr (𝐐).R.signature [] [X₁.letterOf a, X₁.letterOf (dualLetter a)]}
    {letterCup' : ∀ a : Letter, OExpr (𝐐).R.signature [] [X₂.letterOf a, X₂.letterOf (dualLetter a)]}
    {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel (𝐐).R.readerCount → TSel (𝐐).R.readerCount}
    {y t : List (Fin d)} {ρ₀ : H} {σ₀ : TSel (𝐐).R.readerCount}
    {f g f' g' : CExpr (𝐐).R.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
    {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel (𝐐).R.readerCount}
    (hr : PairReachT T hreaders code act couponOutL X₁ X₂ ws ws' letterCup letterCup' tabF y t (Record.specNode r)
      (Record.SpecSite 𝐂 (𝐂.stdLegS r.program (Record.fwdOut 𝐂 (recordKit X r') r) starts) (recordKit X r') 𝐄 r)
      (Record.plusD 𝐂 (recordKit X r') r) (Record.pubTags 𝐂 (recordKit X r') r)
      (Record.evalWith 𝐂 𝐄 (recordKit X r') starts r).2 (Record.privTags 𝐂 𝐄 (recordKit X r') starts r) ρ₀ σ₀
      (.comp f g) (Af ++ Ag ++ [τ]) (.comp f' g') (Af' ++ Ag' ++ [τ']) vb vb' tb tb' ob ob' lo lo' ρ σ)
    (hf : TSited (Record.specNode r)
      (Record.SpecSite 𝐂 (𝐂.stdLegS r.program (Record.fwdOut 𝐂 (recordKit X r') r) starts) (recordKit X r') 𝐄 r)
      f Af f' Af') :
    (occReadNode carries f g || occReadLeg carries f g) = false :=
  occRead_plus_eval 𝐂 𝐄 (recordKit X r') starts r (plusRoot_outcome X r' h hp hcl) carries hr hf

end Kit

end SymPlGH.Paper.Section14Record
