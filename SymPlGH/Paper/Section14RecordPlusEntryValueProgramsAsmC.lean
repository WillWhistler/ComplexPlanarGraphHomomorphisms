module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsValsC

/-!
# The lists of the values of the decorations and of the members from the tuples (Section 14.10, Lemma 14.47;
Lemma 14.37)

The values of the decorations of `D⁺` (`Record.decoVals`) are `decoValC` at every address of the program of the
expansion (`decoVals_eq`; the decorated program has as many nodes, `length_plusDecoProgram`), and the members of the
word nodes (`Record.memberVals`) are `memberValC` at the leaves with their regions whose tokens are word nodes, with the
tuples of the chains from the starts read off the tokens (`extraWalkT`; `memberVals_eq`). The number of variables and
of composites are counts over the tokens (`nVars_eq_tokVars`, `nComps_eq_count`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CoreProg (wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Counts

variable {n : ℕ} {S : CouponSignature n}

/-- The number of variables of an expression is the number of its variable tokens. -/
theorem nVars_eq_tokVars : ∀ c : CExpr S, nVars c = (c.tokens.map tokVars).sum
  | .comp f g => by simp [nVars_comp, CExpr.tokens, nVars_eq_tokVars f, nVars_eq_tokVars g, tokVars]
  | .tensor f g => by simp [nVars_tensor, CExpr.tokens, nVars_eq_tokVars f, nVars_eq_tokVars g, tokVars]
  | .select ls => by
      simp only [CExpr.tokens, List.map_cons, List.sum_cons, List.map_map]
      simp [nVars, CExpr.varKinds, tokVars, Function.comp_def, CExpr.letterTok]
  | .occ _ | .read _ => by simp [nVars, CExpr.varKinds, CExpr.tokens, tokVars]
  | .table _ _ _ | .identity _ | .cup _ | .cap _ => by simp [nVars, CExpr.varKinds, CExpr.tokens, tokVars]

/-- The number of composites of an expression is the number of its composite tokens. -/
theorem nComps_eq_count : ∀ c : CExpr S, nComps c = (c.tokens.filter fun t => decide (t.1 = 8)).length
  | .comp f g => by simp [nComps, CExpr.tokens, nComps_eq_count f, nComps_eq_count g, List.filter_append]; omega
  | .tensor f g => by simp [nComps, CExpr.tokens, nComps_eq_count f, nComps_eq_count g, List.filter_append]
  | .select ls => by simp [nComps, CExpr.tokens, List.filter_map, Function.comp_def, CExpr.letterTok]
  | .occ _ | .read _ | .table _ _ _ | .identity _ | .cup _ | .cap _ => by simp [nComps, CExpr.tokens]

/-- Whether a leaf is a word node. -/
def isWordLeaf : CExpr S → Bool
  | .table _ _ _ | .identity _ | .cup _ | .cap _ => true
  | _ => false

/-- Whether the tokens of a leaf are those of a word node. -/
def isWordToks (ts : List CToken) : Bool :=
  let t := (ts.headD noTokV).1
  decide (t = 2) || decide (t = 3) || decide (t = 4) || decide (t = 5)

theorem isWordToks_tokens : ∀ c : CExpr S, (∀ f g, c ≠ .comp f g) → (∀ f g, c ≠ .tensor f g) →
    isWordToks c.tokens = isWordLeaf c
  | .occ _, _, _ | .read _, _, _ | .select _, _, _ | .table _ _ _, _, _ | .identity _, _, _ | .cup _, _, _
  | .cap _, _, _ => by simp [isWordToks, isWordLeaf, CExpr.tokens]
  | .comp f g, h, _ => absurd rfl (h f g)
  | .tensor f g, _, h => absurd rfl (h f g)

/-- **The word nodes are the leaves that are word nodes**, numbered in order. -/
theorem wordNodesFrom_eq_filter : ∀ (c : CExpr S) (off o : ℕ),
    wordNodesFrom c off o = ((leavesFrom c o).filter fun e => isWordLeaf e.2).mapIdx fun k e => (off + k, e.1, e.2)
  | .comp f g, off, o => by
      simp only [wordNodesFrom, leavesFrom, List.filter_append, List.mapIdx_append, wordNodesFrom_eq_filter f off o,
        wordNodesFrom_eq_filter g (off + nWord f) (o + leafCount f)]
      congr 1
      have hl : ((leavesFrom f o).filter fun e => isWordLeaf e.2).length = nWord f := by
        have := congrArg List.length (wordNodesFrom_eq_filter f off o)
        rw [List.length_mapIdx] at this
        rw [← this, ← List.length_map (f := Prod.fst), offsets_wordNodesFrom, List.length_range']
      simp only [hl]
      congr 1
      funext k e
      congr 1
      omega
  | .tensor f g, off, o => by
      simp only [wordNodesFrom, leavesFrom, List.filter_append, List.mapIdx_append, wordNodesFrom_eq_filter f off o,
        wordNodesFrom_eq_filter g (off + nWord f) (o + leafCount f)]
      congr 1
      have hl : ((leavesFrom f o).filter fun e => isWordLeaf e.2).length = nWord f := by
        have := congrArg List.length (wordNodesFrom_eq_filter f off o)
        rw [List.length_mapIdx] at this
        rw [← this, ← List.length_map (f := Prod.fst), offsets_wordNodesFrom, List.length_range']
      simp only [hl]
      congr 1
      funext k e
      congr 1
      omega
  | .occ _, _, _ | .read _, _, _ | .select _, _, _ => by simp [wordNodesFrom, leavesFrom, isWordLeaf]
  | .table _ _ _, _, _ | .identity _, _, _ | .cup _, _, _ | .cap _, _, _ => by
      simp [wordNodesFrom, leavesFrom, isWordLeaf]

end Counts

/-! ## The lists at a record -/

section Lists

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) {RT : RecordDatum P.L} {G : Type}
  [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- **The chain from the start to the letter of the leaf of its own of a word node**, from its leaf and tokens. -/
def extraWalkT (r : Record) (o : ℕ) (ts : List CToken) : Option ((ℕ × ℕ) × List StartStep) :=
  let t := ts.headD noTokV
  if t.1 = 2 then Record.bankWalk Cat K r o ((wordLens (Record.tws Cat K r)).getD t.2.2.1.1 0)
  else (Record.letterWalk Cat K r (o, 0)).bind (Record.normStart Cat K r)

theorem extraWalkT_eq (r : Record) (off o : ℕ) (c : CExpr P.R.signature) (hc : ∀ f g, c ≠ .comp f g)
    (ht : ∀ f g, c ≠ .tensor f g) : extraWalkT Cat K r o c.tokens = Record.extraWalk Cat K r (off, o, c) := by
  unfold extraWalkT Record.extraWalk
  cases c with
  | table l s t => simp [CExpr.tokens, lenPortV]
  | occ _ | read _ | select _ | identity _ | cup _ | cap _ => simp [CExpr.tokens]
  | comp f g => exact absurd rfl (hc f g)
  | tensor f g => exact absurd rfl (ht f g)

theorem length_plusDecoProgram (r : Record) (hflat : Cat.flat r.program = flatD wl r.program) :
    (Record.plusDecoProgram Cat wl K r).length = (Record.tws Cat K r).length := by
  have h := congrArg List.length (eraseDecorated_recordPlusDeco Cat wl K r hflat)
  unfold eraseDecorated at h
  rw [List.length_mapIdx] at h
  exact h

/-- **The values of the decorations of `D⁺` from the tuples.** -/
theorem decoVals_eq (r : Record) (y : List (Fin d)) (hflat : Cat.flat r.program = flatD wl r.program) :
    Record.decoVals Cat wl K r TL hτ code y (Record.startValOf Cat K TL hτ code r y) =
      (List.range (Record.tws Cat K r).length).map (decoValC TL hτ (Record.valCtx Cat K TL hτ code r y)
        (Record.cctx Cat K r) (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program))
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1))
        (refTable Cat K TL hτ code r y (Cat.n0 r.program)) (fun Y => (Record.startSteps Cat K r Y).map StartStep.code)) := by
  unfold Record.decoVals
  rw [length_plusDecoProgram Cat wl K r hflat]
  apply List.map_congr_left
  intro h _
  exact (decoValC_eq Cat K TL hτ code r y h).symm

theorem not_binary_of_mem_leavesFrom' : ∀ (c : CExpr P.R.signature) (o : ℕ) {e : ℕ × CExpr P.R.signature},
    e ∈ leavesFrom c o → (∀ f g, e.2 ≠ .comp f g) ∧ (∀ f g, e.2 ≠ .tensor f g)
  | .comp f g, o, e, he | .tensor f g, o, e, he => by
      simp only [leavesFrom, List.mem_append] at he
      rcases he with h | h
      · exact not_binary_of_mem_leavesFrom' f _ h
      · exact not_binary_of_mem_leavesFrom' g _ h
  | .occ _, _, e, he | .read _, _, e, he | .select _, _, e, he | .table _ _ _, _, e, he | .identity _, _, e, he
  | .cup _, _, e, he | .cap _, _, e, he => by
      simp only [leavesFrom, List.mem_singleton] at he
      subst he
      exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

/-- The tuples of the chain from the start to the letter of the leaf of its own, from the leaf and its tokens. -/
abbrev extraCodesT (r : Record) (o : ℕ) (ts : List CToken) : List SSC :=
  (((extraWalkT Cat K r o ts).map Prod.snd).getD []).map StartStep.code

theorem mapIdx_map_ignore {α β γ : Type} (l : List α) (f : ℕ → α → β) (g : β → γ) (g' : α → γ)
    (h : ∀ k a, g (f k a) = g' a) : (l.mapIdx f).map g = l.map g' := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [h]

/-- **The members of the word nodes of `D⁺` from the tuples**, at the leaves with their regions. -/
theorem memberVals_eq (r : Record) (y : List (Fin d)) :
    Record.memberVals Cat K r TL hτ code y (Record.extraValOf Cat K TL hτ code r y) =
      ((Record.plusLeaves Cat K TL hτ code r y).filter fun le => isWordToks le.2.2.2.2).map fun le =>
        memberValC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
          (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program))
          (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1))
          (refTable Cat K TL hτ code r y (Cat.n0 r.program)) (extraCodesT Cat K r le.1 le.2.2.2.2) le.1 le.2.2.2.2 := by
  unfold Record.memberVals
  rw [wordNodesFrom_eq_filter]
  set F : ℕ × List CToken → VG := fun z => memberValC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
    (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program))
    (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1))
    (refTable Cat K TL hτ code r y (Cat.n0 r.program)) (extraCodesT Cat K r z.1 z.2) z.1 z.2 with hF
  have hR : (((Record.plusLeaves Cat K TL hτ code r y).filter fun le => isWordToks le.2.2.2.2).map fun le =>
      F (le.1, le.2.2.2.2)) = ((((Record.plusLeaves Cat K TL hτ code r y).map fun le => (le.1, le.2.2.2.2)).filter
        fun z => isWordToks z.2).map F) := by
    rw [List.filter_map, List.map_map]
    rfl
  rw [show (((Record.plusLeaves Cat K TL hτ code r y).filter fun le => isWordToks le.2.2.2.2).map fun le =>
    memberValC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
      (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program))
      (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1))
      (refTable Cat K TL hτ code r y (Cat.n0 r.program)) (extraCodesT Cat K r le.1 le.2.2.2.2) le.1 le.2.2.2.2) =
    (((Record.plusLeaves Cat K TL hτ code r y).filter fun le => isWordToks le.2.2.2.2).map fun le =>
      F (le.1, le.2.2.2.2)) from rfl, hR]
  have hm := map_emitT hτ code (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) y 1 0 0 none 1 0
    (Record.plusD Cat K r)
  have hm2 : (Record.plusLeaves Cat K TL hτ code r y).map (fun le => (le.1, le.2.2.2.2)) =
      (leavesFrom (Record.plusD Cat K r) 0).map fun e => (e.1, e.2.tokens) := by
    have := congrArg (List.map fun z : ℕ × List CToken × G => (z.1, z.2.1)) hm
    simp only [List.map_map] at this
    rw [leavesFrom_eq_leafInfo (outP := outPC TL P.X (Record.tws Cat K r)) (1 : G) (Record.plusD Cat K r) 0,
      List.map_map]
    exact this
  rw [hm2, List.filter_map, List.map_map]
  rw [mapIdx_map_ignore _ (fun k (e : ℕ × CExpr P.R.signature) => (0 + k, e.1, e.2))
    (Record.nodeMember Cat K r TL hτ code y (Record.extraValOf Cat K TL hτ code r y))
    (fun e => Record.nodeMember Cat K r TL hτ code y (Record.extraValOf Cat K TL hτ code r y) (0, e.1, e.2))
    (fun k e => rfl)]
  rw [List.filter_congr (fun e he => by
    obtain ⟨hc, ht⟩ := not_binary_of_mem_leavesFrom' (Record.plusD Cat K r) 0 he
    show isWordLeaf e.2 = isWordToks e.2.tokens
    rw [isWordToks_tokens e.2 hc ht])]
  · apply List.map_congr_left
    intro e he
    obtain ⟨hc, ht⟩ := not_binary_of_mem_leavesFrom' (Record.plusD Cat K r) 0 (List.mem_of_mem_filter he)
    simp only [Function.comp_apply, hF]
    rw [extraCodesT, extraWalkT_eq Cat K r 0 e.1 e.2 hc ht]
    exact (memberValC_eq Cat K TL hτ code r y (0, e.1, e.2) hc ht).symm

end Lists

end SymPlGH.Paper.Section14Record
