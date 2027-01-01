module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoRecord
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandCoords
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPos
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripValues
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoStripRefs

/-!
# The labelled copies of the island entries of the evaluation expression (Section 14.10, Lemma 14.47;
Lemma 14.37)

The leaf entries of the evaluation expression (`islandCores`) are its leaf table nodes, each with its target `Z`; its
strip entries (`Record.privStripCores`) read the cup of `D⁺` that they stand for by reference. The letter `k` of such an entry is the letter `k` of its target
(`islLetter`). At a leaf its start and the chain from it (`islWalk`) are found along the two bands of the decoder leaf
and across the leaf (`islLeafChain`); the copy labels its letter `k` by the variable of the start (`islLab`), and its
decoration has the value of the chain found (`Record.privIslVal`). A strip is one decoration node over the node of the port of its
cup in the decorated program of `D⁺` (`stripBlock`), so it reads the decorated letters of the turn slots of that cup
(`word_privP0C_strip`), under a decoration of the member factor (`Record.privStripMember`). The decorated program of
the evaluation expression with these copies and strip nodes (`Record.privP0C`) is the decorated program
`Record.privP0` followed by the copies of the leaves and then the strip nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## The island entries and their starts -/

section Generic

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (sm : Fin R₀.letters → Bool)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (pass : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Bool) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
  (trL : ℕ) (slL dlL : ℕ → Bool)

/-- **The word copied for an island entry**: the target of a leaf; a strip is read by reference and copies nothing. -/
def islWord (J : CExpr R₀.signature) : Option Word :=
  match J with
  | .table l _ t => if l = trL then none else if slL l = true then none
      else if dlL l = true then some (portWordAt ws t) else none
  | _ => none

/-- **A strip entry**, as a test: a table off the transport label with a strip label. -/
def islStripE (J : CExpr R₀.signature) : Bool :=
  match J with
  | .table l _ _ => l != trL && slL l
  | _ => false

/-- **The leaf entries of an expression**, with the words copied for them, by their offsets. -/
def islandCores (c : CExpr R₀.signature) : List (ℕ × Word) :=
  (wordNodesFrom c 0 0).filterMap fun e => (islWord ws trL slL dlL e.2.2).map fun W => (e.1, W)

/-- **The letter `k` of an island entry** at the leaf `o`: the letter `k` of its target. -/
def islLetter (o : ℕ) (J : CExpr R₀.signature) (k : ℕ) : ℕ × ℕ :=
  match J with
  | .table _ s _ => (o, (portWordAt ws s).length + k)
  | _ => (o, k)

/-- **The partner of a letter at the source of a composite**: the letter at the same place of the target of its first
arm, with the composite and the place. -/
def bandTlPartner (c : CExpr R₀.signature) (x : ℕ × ℕ) : Option ((ℕ × ℕ) × ℕ × ℕ) :=
  ((bandNbrs ws c 0 0 x).find? fun e => !e.2.2.2).map fun e => (e.1, e.2.1, e.2.2.1)

theorem bandTlPartner_sound {c : CExpr R₀.signature} {x y : ℕ × ℕ} {i k : ℕ}
    {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} (h : bandTlPartner ws c x = some (y, i, k)) :
    StepJoins ws passes c (.band i k) y x := by
  obtain ⟨e, he, hee⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨y', i', k', d⟩ := e
  simp only [Prod.mk.injEq] at hee
  obtain ⟨rfl, rfl, rfl⟩ := hee
  have hd : d = false := by simpa using List.find?_some he
  subst hd
  obtain ⟨-, Tl, Sr, hi, hd⟩ := bandNbrs_sound ws c 0 0 x y' i' k' false (List.mem_of_find?_eq_some he)
  rw [Nat.sub_zero] at hi
  exact ⟨Tl, Sr, hi, hd.1, hd.2⟩

/-- **The partner found is the band at the source place of the letter**, for a letter off the caps. -/
theorem bandTlPartner_eq {c : CExpr R₀.signature} {x y : ℕ × ℕ} {i k : ℕ}
    (hc : ∀ e ∈ leavesFrom c 0, e.1 = x.1 → ∀ w, e.2 ≠ .cap w) (h : (y, i, k, false) ∈ bandNbrs ws c 0 0 x) :
    bandTlPartner ws c x = some (y, i, k) := by
  unfold bandTlPartner
  cases hf : (bandNbrs ws c 0 0 x).find? (fun e => !e.2.2.2) with
  | none =>
      have := List.find?_eq_none.mp hf _ h
      simp at this
  | some e =>
      obtain ⟨y', i', k', d⟩ := e
      have hd : d = false := by simpa using List.find?_some hf
      subst hd
      obtain ⟨-, Tl, Sr, hi, hd⟩ := bandNbrs_sound ws c 0 0 x y' i' k' false (List.mem_of_find?_eq_some hf)
      obtain ⟨-, Tl₂, Sr₂, hi₂, hd₂⟩ := bandNbrs_sound ws c 0 0 x y i k false h
      rw [Nat.sub_zero] at hi hi₂
      obtain ⟨rfl, rfl⟩ := srcPlace_unique ws c 0 hc hi hi₂ hd.2 hd₂.2
      rw [hi] at hi₂
      simp only [Option.some.injEq, Prod.mk.injEq] at hi₂
      obtain ⟨rfl, rfl⟩ := hi₂
      rw [hd.1] at hd₂
      simp only [Option.some.injEq] at hd₂
      simp only [Option.map_some, hd₂.1]

/-- **The variable carried by a letter of a reader.** -/
def varAt (c : CExpr R₀.signature) (x : ℕ × ℕ) : Option ℕ :=
  ((varLetters c 0 0).find? fun p => p.1 == x).map Prod.snd

theorem varAt_sound {c : CExpr R₀.signature} {x : ℕ × ℕ} {v : ℕ} (h : varAt c x = some v) :
    (x, v) ∈ varLetters c 0 0 := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 : p.1 = x := by simpa using List.find?_some hp
  rw [← h1]
  exact List.mem_of_find?_eq_some hp

/-- **The chain of the letter `k` of a leaf** at the leaf `o` on the source `s`: from the letter of the reader of the
decoder, along the band to the letter of the identity of the target, along the band to the source letter of the leaf
that the letter continues, and across the leaf. -/
def islLeafChain (c : CExpr R₀.signature) (o : ℕ) (s : ℕ × Bool) (k : ℕ) :
    Option (ℕ × List (Option FlowStep × Bool)) :=
  (bandTlPartner ws c (o, tableCont ws s (portWordAt ws s).length k)).bind fun b₁ =>
    (bandTlPartner ws c b₁.1).bind fun b₂ =>
      (varAt c b₂.1).map fun v => (v, [(some (FlowStep.band b₂.2.1 b₂.2.2), true),
        (some (FlowStep.band b₁.2.1 b₁.2.2), true), (some (FlowStep.cross o k), true)])

/-- **The start of the letter `k` of a leaf and the chain from it**: the chain of the leaf (`islLeafChain`); none
off the leaves. -/
def islWalk (c : CExpr R₀.signature) (o : ℕ) (J : CExpr R₀.signature) (k : ℕ) :
    Option (ℕ × List (Option FlowStep × Bool)) :=
  match J with
  | .table l s _ => if slL l = false ∧ dlL l = true then islLeafChain ws c o s k else none
  | _ => none

/-- **An island entry with a strip label**, as a test. -/
def islStripB (J : CExpr R₀.signature) : Bool :=
  match J with
  | .table l _ _ => slL l
  | _ => false

/-- **The label of the letter `k` of the copy of an island entry**: at a strip the label `stripLab` of the strip, at a
leaf the variable of the start of the letter. -/
def islLab (stripLab : ℕ → ℕ → ℕ × ℕ) (c : CExpr R₀.signature) (off : ℕ) (k : ℕ) : ℕ × ℕ :=
  match (wordNodesFrom c 0 0).find? (fun e => e.1 == off) with
  | some e => if islStripB slL e.2.2 then stripLab off k
      else (((islWalk ws slL dlL c e.2.1 e.2.2 k).map Prod.fst).getD 0, 0)
  | none => (0, 0)

theorem islLab_eq (stripLab : ℕ → ℕ → ℕ × ℕ) (c : CExpr R₀.signature) {e : ℕ × ℕ × CExpr R₀.signature}
    (he : e ∈ wordNodesFrom c 0 0) (k : ℕ) :
    islLab ws slL dlL stripLab c e.1 k = if islStripB slL e.2.2 then stripLab e.1 k
      else (((islWalk ws slL dlL c e.2.1 e.2.2 k).map Prod.fst).getD 0, 0) := by
  unfold islLab
  have hnd : ((wordNodesFrom c 0 0).map Prod.fst).Nodup := by
    rw [offsets_wordNodesFrom]; exact List.nodup_range'
  cases hf : (wordNodesFrom c 0 0).find? (fun e' => e'.1 == e.1) with
  | none =>
      have := List.find?_eq_none.mp hf e he
      simp at this
  | some e' =>
      have hm := List.mem_of_find?_eq_some hf
      have h1 : e'.1 = e.1 := by simpa using List.find?_some hf
      have := List.inj_on_of_nodup_map hnd hm he h1
      rw [this]

/-- **What the walk of an island letter returns is a chain from its start to the letter** (Lemma 14.47). -/
theorem islWalk_sound {c : CExpr R₀.signature} {o : ℕ} {J : CExpr R₀.signature} {k : ℕ} {v : ℕ}
    {s : List (Option FlowStep × Bool)} (hJ : (o, J) ∈ leavesFrom c 0)
    (hk : ∀ l s' t, J = .table l s' t → slL l = false → dlL l = true →
      k < (portWordAt ws t).length ∧ pass l s' t k = true)
    (h : islWalk ws slL dlL c o J k = some (v, s)) :
    ∃ x₀, (x₀, v) ∈ varLetters c 0 0 ∧
      LetterChainS sm X ws letterCup (fun l s t j => pass l s t j = true) tabTurns c x₀ s (islLetter ws o J k) := by
  cases J with
  | table l s' t =>
      simp only [islWalk] at h
      split_ifs at h with hl
      · unfold islLeafChain at h
        obtain ⟨b₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v', hv, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨hkt, hp⟩ := hk l s' t rfl hl.1 hl.2
        refine ⟨b₂.1, varAt_sound hv, b₁.1, bandTlPartner_sound ws h₂, (o, tableCont ws s' (portWordAt ws s').length k),
          bandTlPartner_sound ws h₁, _, ⟨l, s', t, hJ, hkt, hp, rfl, rfl⟩, rfl⟩
  | _ => simp [islWalk] at h

end Generic


/-! ## The addresses of the letters of the copies -/

theorem findSome?_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ l : List α, (∀ a ∈ l, f a = g a) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | a :: l, h => by
      simp only [List.findSome?_cons, h a (by simp)]
      cases g a with
      | some b => rfl
      | none => exact findSome?_congr_mem l fun x hx => h x (by simp [hx])

theorem le_copyBase : ∀ (b : ℕ) (cs : List (ℕ × Word)) (x : ℕ), b ≤ copyBase b cs x
  | _, [], _ => le_rfl
  | b, (o', W') :: rest, x => by
      simp only [copyBase]
      split_ifs
      · exact le_rfl
      · have := le_copyBase (b + copyLen W'.length) rest x; omega

/-- **The letter `k` of the copy of the word at the offset `off` is found among the letters of the copies**, with its
offset and its place. -/
theorem findSome?_copyLetter {α : Type} (F : ℕ → ℕ → α) :
    ∀ (b : ℕ) (cs : List (ℕ × Word)), (cs.map Prod.fst).Nodup → ∀ {off : ℕ} {W : Word}, (off, W) ∈ cs →
      ∀ {k : ℕ}, k < W.length →
        (cs.findSome? fun cw => ((List.range cw.2.length).find? fun k' =>
            copyLetter (copyBase b cs cw.1) k' == copyLetter (copyBase b cs off) k).map (F cw.1)) = some (F off k)
  | _, [], _, _, _, h, _, _ => by simp at h
  | b, (o', W') :: rest, hnd, off, W, h, k, hk => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rw [List.findSome?_cons]
      by_cases ho : o' = off
      · subst ho
        have hW : W' = W := by
          rcases List.mem_cons.mp h with h | h
          · simp only [Prod.mk.injEq] at h; exact h.2.symm
          · exact absurd (List.mem_map.mpr ⟨_, h, rfl⟩) hnd.1
        subst hW
        have hf : (List.range W'.length).find? (fun k' =>
            copyLetter (copyBase b ((o', W') :: rest) o') k' == copyLetter (copyBase b ((o', W') :: rest) o') k) =
            some k := by
          rw [List.find?_eq_some_iff_getElem]
          refine ⟨by simp [copyLetter], k, by simpa using hk, by simp, fun j hj => ?_⟩
          simp [copyLetter]
          omega
        simp only [hf, Option.map_some]
      · have h' : (off, W) ∈ rest := by
          rcases List.mem_cons.mp h with h | h
          · simp only [Prod.mk.injEq] at h; exact absurd h.1.symm ho
          · exact h
        have hbo : copyBase b ((o', W') :: rest) off = copyBase (b + copyLen W'.length) rest off := by
          simp [copyBase, ho]
        have hnone : ((List.range W'.length).find? fun k' =>
            copyLetter (copyBase b ((o', W') :: rest) o') k' == copyLetter (copyBase b ((o', W') :: rest) off) k) =
            none := by
          rw [List.find?_eq_none]
          intro j hj
          have hj' := List.mem_range.mp hj
          have hge := le_copyBase (b + copyLen W'.length) rest off
          simp only [copyBase, if_neg ho, copyLetter, beq_iff_eq, ↓reduceIte]
          have hcl : 2 * W'.length ≤ copyLen W'.length := by unfold copyLen; split_ifs <;> omega
          omega
        rw [hnone, Option.map_none]
        simp only
        rw [findSome?_congr_mem rest (g := fun cw => ((List.range cw.2.length).find? fun k' =>
            copyLetter (copyBase (b + copyLen W'.length) rest cw.1) k' ==
              copyLetter (copyBase (b + copyLen W'.length) rest off) k).map (F cw.1)) fun cw hcw => by
          have hne : o' ≠ cw.1 := fun he => hnd.1 (he ▸ List.mem_map.mpr ⟨cw, hcw, rfl⟩)
          simp only [copyBase, if_neg hne, if_neg ho]]
        exact findSome?_copyLetter F (b + copyLen W'.length) rest hnd.2 h' hk


/-! ## The letters of the island entries follow their values -/

section Follow

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (sm : Fin R₀.letters → Bool)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (pass : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Bool) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
  (slL dlL : ℕ → Bool)

/-- **The letter `k` of an island entry is reached from its start along a chain following the value of the chain
found** (Lemma 14.47): when the walk of the letter returns the variable `v` and the chain `s`, some letter of a
reader of `v` is joined to the letter by a chain of letters with share steps whose transport follows the list of
`chainStepsVal s`, from a typed letter of the start; when the crossings pass equal letters and the share steps join
letters of one sort. -/
theorem islWalk_follows [RT.PrincipalReaders] (c : CExpr R₀.signature) (htyp : LetTyped X ws c)
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hcross : ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length →
      pass l s t j = true → tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        (portWordAt ws t)[j]? = (portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]?)
    (hshare : ∀ x x', ShareJoins sm X ws letterCup tabTurns c x x' → ∀ a,
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x a →
        ∃ a', LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x' a' ∧ RT.letterSort a' = RT.letterSort a)
    (y : List (Fin d)) {o : ℕ} {J : CExpr R₀.signature} {k v : ℕ} {s : List (Option FlowStep × Bool)}
    (hJ : (o, J) ∈ leavesFrom c 0)
    (hk : ∀ l s' t, J = .table l s' t → slL l = false → dlL l = true →
      k < (portWordAt ws t).length ∧ pass l s' t k = true)
    (h : islWalk ws slL dlL c o J k = some (v, s)) :
    ∃ (x₀ : ℕ × ℕ) (s' : List (Option FlowStep × Bool)) (a a' : Fin RT.letters), (x₀, v) ∈ varLetters c 0 0 ∧
      LetterChainS sm X ws letterCup (fun l s t j => pass l s t j = true) tabTurns c x₀ s' (islLetter ws o J k) ∧
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x₀ a ∧
      Follows (chainTransportS T code act (inPC T X ws) (outPC T X ws) X ws 1 c y s')
        (listHom hτ.act hτ.mul (chainStepsVal T hτ code X ws c y s)) a a' := by
  obtain ⟨x₀, hv, hch⟩ := islWalk_sound X ws sm letterCup pass tabTurns slL dlL hJ hk h
  obtain ⟨s', hs', a, a', ha, -, -, hf⟩ := pairChainS_steps hτ (sm := sm) (letterCup := letterCup)
    (tabTurns := tabTurns) (code := code) c htyp hσ hdualL hds hcross hshare y s x₀ _ hch
    (leafEntry_of_varLettersX T X ws c hv)
  exact ⟨x₀, s', a, a', hv, hs', ha, hf⟩

end Follow

/-! ## At a record -/

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (X : CompressedExpansion P.R.signature) (sm : Fin P.R.letters → Bool)
  (letterCup : ∀ a : Letter, OExpr P.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (pass : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Bool) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
  (slL dlL : ℕ → Bool)

/-- **The leaf entries of the evaluation expression of a record**, with the words copied for them. -/
abbrev Record.privCores (r : Record) : List (ℕ × Word) :=
  islandCores (Record.evalProgram Cat Ev K r) Cat.transLabel slL dlL (Record.evalWith Cat Ev K starts r).2

/-- **The port of the cup of a site**, `(0, false)` off the cups. -/
def sitePort : Option (ℕ × ℕ × CExpr P.R.signature) → ℕ × Bool
  | some (_, _, .cup q) => q
  | _ => (0, false)

/-- **The strip entries of the evaluation expression of a record**, by their offsets, with the ports of the cups of
`D⁺` that they stand for (`Record.privStripSite`). -/
abbrev Record.privStripCores (r : Record) : List (ℕ × (ℕ × Bool)) :=
  (wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0).filterMap fun e =>
    if islStripE Cat.transLabel slL e.2.2 then some (e.1, sitePort (Record.privStripSite Cat Ev K starts slL r e.1))
    else none

/-- **The labels of the copies of the island entries of the evaluation expression of a record.** -/
abbrev Record.privCopyLab (varOf : ℕ → ℕ) (r : Record) : ℕ → ℕ → ℕ × ℕ :=
  islLab (Record.evalProgram Cat Ev K r) slL dlL (Record.privStripLab Cat Ev wl K starts slL varOf r)
    (Record.evalWith Cat Ev K starts r).2

/-- The copies of the leaf entries of the evaluation expression, after the decorated program `Record.privP0`. -/
abbrev Record.privLeafCopies (varOf : ℕ → ℕ) (r : Record) : DecoProgram :=
  copiesFrom (Record.privCopyLab Cat Ev wl K starts slL dlL varOf r)
    (Record.privP0 Cat Ev wl K starts varOf r).length (Record.privCores Cat Ev K starts slL dlL r)

/-- The address of the first strip node: after the decorated program `Record.privP0` and the copies of the leaves. -/
abbrev Record.privStripBase (varOf : ℕ → ℕ) (r : Record) : ℕ :=
  (Record.privP0 Cat Ev wl K starts varOf r ++ Record.privLeafCopies Cat Ev wl K starts slL dlL varOf r).length

/-- **The decorated program of the evaluation expression with the copies of its leaf entries and its strip nodes**:
the decorated program `Record.privP0`, the copies of the leaves, then the strip nodes. -/
def Record.privP0C (varOf : ℕ → ℕ) (r : Record) : DecoProgram :=
  Record.privP0 Cat Ev wl K starts varOf r ++ Record.privLeafCopies Cat Ev wl K starts slL dlL varOf r ++
    stripsFrom (Record.privStripBase Cat Ev wl K starts slL dlL varOf r) (Record.privStripCores Cat Ev K starts slL r)

/-- **The address read by the island entry at the offset `off`**: the decoration node of a strip, the base of the copy
of a leaf. -/
def Record.privCopyBase (varOf : ℕ → ℕ) (r : Record) (off : ℕ) : ℕ :=
  if off ∈ (Record.privStripCores Cat Ev K starts slL r).map Prod.fst then
    stripAddr (Record.privStripBase Cat Ev wl K starts slL dlL varOf r) (Record.privStripCores Cat Ev K starts slL r) off
  else copyBase (Record.privP0 Cat Ev wl K starts varOf r).length (Record.privCores Cat Ev K starts slL dlL r) off

theorem privP0C_prefix (varOf : ℕ → ℕ) (r : Record) {h : ℕ}
    (hh : h < (Record.privP0 Cat Ev wl K starts varOf r).length) :
    (Record.privP0C Cat Ev wl K starts slL dlL varOf r).getD h .empty =
      (Record.privP0 Cat Ev wl K starts varOf r).getD h .empty := by
  unfold Record.privP0C
  rw [List.append_assoc, List.getD_append _ _ _ _ hh]

theorem sublist_filterMap_fst {α β γ : Type} (f : α × β → Option γ) :
    ∀ l : List (α × β), ((l.filterMap fun e => (f e).map fun W => (e.1, W)).map Prod.fst).Sublist (l.map Prod.fst)
  | [] => List.Sublist.slnil
  | a :: l => by
      simp only [List.filterMap_cons, List.map_cons]
      cases f a with
      | none => exact (sublist_filterMap_fst f l).cons a.1
      | some W => exact (sublist_filterMap_fst f l).cons_cons a.1

theorem nodup_islandCores (ws : WordProgram) (trL : ℕ) (c : CExpr P.R.signature) :
    ((islandCores ws trL slL dlL c).map Prod.fst).Nodup := by
  have hnd : ((wordNodesFrom c 0 0).map Prod.fst).Nodup := by
    rw [offsets_wordNodesFrom]; exact List.nodup_range'
  exact (sublist_filterMap_fst (fun e => islWord ws trL slL dlL e.2.2) _).nodup hnd

theorem nodup_privStripCores (r : Record) :
    ((Record.privStripCores Cat Ev K starts slL r).map Prod.fst).Nodup := by
  have hnd : ((wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0).map Prod.fst).Nodup := by
    rw [offsets_wordNodesFrom]; exact List.nodup_range'
  have hs : ∀ l : List (ℕ × ℕ × CExpr P.R.signature), ((l.filterMap fun e =>
      if islStripE Cat.transLabel slL e.2.2 then some (e.1, sitePort (Record.privStripSite Cat Ev K starts slL r e.1))
      else none).map Prod.fst).Sublist (l.map Prod.fst) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
        rw [List.filterMap_cons, List.map_cons]
        split_ifs
        · exact ih.cons_cons _
        · exact ih.cons _
  exact (hs _).nodup hnd

theorem map_fst_copyDL_range (lab : ℕ → ℕ × ℕ) (b : ℕ) (W : Word) :
    (List.range W.length).map (fun k => (copyDL lab b W k).1) = W := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp [copyDL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem mem_privCores (r : Record) {e : ℕ × ℕ × CExpr P.R.signature}
    (he : e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0) {W : Word}
    (hW : islWord (Record.evalProgram Cat Ev K r) Cat.transLabel slL dlL e.2.2 = some W) :
    (e.1, W) ∈ Record.privCores Cat Ev K starts slL dlL r := by
  unfold Record.privCores islandCores
  exact List.mem_filterMap.mpr ⟨e, he, by rw [hW]; rfl⟩

theorem mem_privStripCores (r : Record) {e : ℕ × ℕ × CExpr P.R.signature}
    (he : e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0) (hs : islStripE Cat.transLabel slL e.2.2 = true) :
    (e.1, sitePort (Record.privStripSite Cat Ev K starts slL r e.1)) ∈ Record.privStripCores Cat Ev K starts slL r :=
  List.mem_filterMap.mpr ⟨e, he, by rw [if_pos hs]⟩

/-- **A leaf entry is no strip entry.** -/
theorem not_mem_privStripCores (r : Record) {off : ℕ} {W : Word}
    (h : (off, W) ∈ Record.privCores Cat Ev K starts slL dlL r) :
    off ∉ (Record.privStripCores Cat Ev K starts slL r).map Prod.fst := by
  intro hs
  obtain ⟨e, he, hW⟩ := List.mem_filterMap.mp h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
  obtain ⟨e', he', hx'⟩ := List.mem_filterMap.mp hx
  obtain ⟨W', hW', hWe⟩ := Option.map_eq_some_iff.mp hW
  simp only [Prod.mk.injEq] at hWe
  split_ifs at hx' with hst
  simp only [Option.some.injEq] at hx'
  have hoff : e.1 = e'.1 := by rw [hWe.1, ← hx']
  have hee := eq_of_offset_wordNodes _ he he' hoff
  subst hee
  obtain ⟨o', k', J⟩ := e
  simp only at hW' hst
  cases J with
  | table l s t =>
      simp only [islStripE, Bool.and_eq_true, bne_iff_ne, ne_eq] at hst
      simp [islWord, hst.1, hst.2] at hW'
  | _ => simp [islStripE] at hst

theorem privCopyBase_leaf (varOf : ℕ → ℕ) (r : Record) {off : ℕ} {W : Word}
    (h : (off, W) ∈ Record.privCores Cat Ev K starts slL dlL r) :
    Record.privCopyBase Cat Ev wl K starts slL dlL varOf r off =
      copyBase (Record.privP0 Cat Ev wl K starts varOf r).length (Record.privCores Cat Ev K starts slL dlL r) off := by
  unfold Record.privCopyBase
  rw [if_neg (not_mem_privStripCores Cat Ev K starts slL dlL r h)]

/-- **The letter `k` of the copy of a leaf entry is read under its decoration** in the decorated program with the
copies. -/
theorem word_privP0C_letter (varOf : ℕ → ℕ) (r : Record) {off : ℕ} {W : Word}
    (h : (off, W) ∈ Record.privCores Cat Ev K starts slL dlL r) {k : ℕ} (hk : k < W.length) :
    (Record.privP0C Cat Ev wl K starts slL dlL varOf r).word
        (copyLetter (Record.privCopyBase Cat Ev wl K starts slL dlL varOf r off) k) =
      [copyDL (Record.privCopyLab Cat Ev wl K starts slL dlL varOf r off)
        (Record.privCopyBase Cat Ev wl K starts slL dlL varOf r off) W k] := by
  rw [privCopyBase_leaf Cat Ev wl K starts slL dlL varOf r h]
  exact word_copiesFrom_letter (Record.privCopyLab Cat Ev wl K starts slL dlL varOf r)
    (Record.privP0 Cat Ev wl K starts varOf r) _ _ (nodup_islandCores slL dlL _ _ _) h hk

theorem length_privPlusDeco_le (varOf : ℕ → ℕ) (r : Record) :
    (Record.privPlusDeco Cat wl K varOf r).length ≤ (Record.privP0 Cat Ev wl K starts varOf r).length := by
  unfold Record.privP0 privDecoProgram privDecoPrefix
  simp only [List.length_append]
  omega

/-- **A strip entry reads the decorated letters of the port of its cup in `D⁺` under its decoration**, at its
address, in the decorated program with the copies and the strip nodes. -/
theorem word_privP0C_strip (varOf : ℕ → ℕ) (r : Record) {e : ℕ × ℕ × CExpr P.R.signature}
    (he : e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0) (hs : islStripE Cat.transLabel slL e.2.2 = true)
    {hh o : ℕ} {q : ℕ × Bool} (hsite : Record.privStripSite Cat Ev K starts slL r e.1 = some (hh, o, .cup q))
    (hq : q.1 < (Record.plusDecoProgram Cat wl K r).length) :
    (Record.privP0C Cat Ev wl K starts slL dlL varOf r).word (Record.privCopyBase Cat Ev wl K starts slL dlL varOf r e.1) =
      stripRefWord ((Record.privPlusDeco Cat wl K varOf r).word q.1)
        (Record.privCopyBase Cat Ev wl K starts slL dlL varOf r e.1) q.2 := by
  have hm := mem_privStripCores Cat Ev K starts slL r he hs
  rw [hsite] at hm
  simp only [sitePort] at hm
  have hmem : e.1 ∈ (Record.privStripCores Cat Ev K starts slL r).map Prod.fst := List.mem_map.mpr ⟨_, hm, rfl⟩
  have hbase : Record.privCopyBase Cat Ev wl K starts slL dlL varOf r e.1 =
      stripAddr (Record.privStripBase Cat Ev wl K starts slL dlL varOf r) (Record.privStripCores Cat Ev K starts slL r)
        e.1 := by
    unfold Record.privCopyBase; rw [if_pos hmem]
  have hlenPd := length_privPlusDeco Cat wl K varOf r
  have hle := length_privPlusDeco_le Cat Ev wl K starts varOf r
  have hqP : q.1 < (Record.privP0 Cat Ev wl K starts varOf r ++
      Record.privLeafCopies Cat Ev wl K starts slL dlL varOf r).length := by
    rw [List.length_append]; omega
  have hw := word_stripsFrom (Record.privP0 Cat Ev wl K starts varOf r ++
    Record.privLeafCopies Cat Ev wl K starts slL dlL varOf r) [] _ (nodup_privStripCores Cat Ev K starts slL r) hm hqP
  rw [List.append_nil] at hw
  have hP0 : (Record.privP0 Cat Ev wl K starts varOf r).word q.1 = (Record.privPlusDeco Cat wl K varOf r).word q.1 := by
    unfold Record.privP0 privDecoProgram privDecoPrefix
    rw [List.append_assoc, DecoProgram.word_append _ _ (by omega)]
  have hpre : (Record.privP0 Cat Ev wl K starts varOf r ++
      Record.privLeafCopies Cat Ev wl K starts slL dlL varOf r).word q.1 =
      (Record.privPlusDeco Cat wl K varOf r).word q.1 := by
    rw [DecoProgram.word_append _ _ (by omega), hP0]
  rw [hbase]
  unfold Record.privP0C
  rw [hw, hpre]

theorem map_fst_stripRefWord (w : DecoWord) (top : ℕ) (dual : Bool) :
    (stripRefWord w top dual).map Prod.fst =
      if dual then WordNode.dualWord (w.map Prod.fst) else w.map Prod.fst := by
  unfold stripRefWord
  cases dual <;> simp [List.map_map, Function.comp_def, DecoLetter.decorate, DecoLetter.dual, WordNode.dualWord,
    List.map_reverse]

/-- **The island entries read their copies and their strip nodes** in the decorated program with the copies
(`IslNodes`), when every strip stands for a cup of `D⁺` on a port whose word is the word `Y` of the strip. -/
theorem islNodes_privP0C (varOf : ℕ → ℕ) (r : Record)
    (hY : ∀ e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ Cat.transLabel → slL l = true → ∃ hh o q, Record.privStripSite Cat Ev K starts slL r e.1 = some (hh, o, .cup q) ∧
        q.1 < (Record.plusDecoProgram Cat wl K r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram Cat wl K r)) q =
          stripWord (portWordAt (Record.evalProgram Cat Ev K r) t))
    {e : ℕ × ℕ × CExpr P.R.signature}
    (he : e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0) {l : ℕ} {s t : ℕ × Bool}
    (hJ : e.2.2 = .table l s t) (hl : l ≠ Cat.transLabel) :
    IslNodes (Record.evalProgram Cat Ev K r) slL dlL (Record.privCopyBase Cat Ev wl K starts slL dlL varOf r)
      (Record.privP0C Cat Ev wl K starts slL dlL varOf r) e.1 l t := by
  constructor
  · intro hs
    obtain ⟨hh, o, q, hsite, hq, hw⟩ := hY e he l s t hJ hl hs
    have hst : islStripE Cat.transLabel slL e.2.2 = true := by rw [hJ]; simp [islStripE, hl, hs]
    rw [word_privP0C_strip Cat Ev wl K starts slL dlL varOf r he hst hsite hq, map_fst_stripRefWord,
      word_privPlusDeco, List.map_map, ← hw]
    have hfst : (Prod.fst ∘ relabelLetterD fun p => (varOf p.1, p.2)) = (Prod.fst : DecoLetter → Letter) := rfl
    rw [hfst, word_eraseDecorated]
    unfold portWordAt
    rfl
  · intro hs hd k hk
    have hW : islWord (Record.evalProgram Cat Ev K r) Cat.transLabel slL dlL e.2.2 =
        some (portWordAt (Record.evalProgram Cat Ev K r) t) := by
      rw [hJ]; simp [islWord, hl, hs, hd]
    rw [word_privP0C_letter Cat Ev wl K starts slL dlL varOf r
      (mem_privCores Cat Ev K starts slL dlL r he hW) hk]
    rfl

end Record


/-! ## The values of the decorations of the copies -/

section Values

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (X : CompressedExpansion P.R.signature) (sm : Fin P.R.letters → Bool)
  (letterCup : ∀ a : Letter, OExpr P.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (pass : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Bool) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
  (slL dlL : ℕ → Bool)
  {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

/-- **The value of the decoration of the letter `k` of the copy of the island entry at the offset `off`**: the value
at a strip the value of the turn slot of the cup of `D⁺` that it stands for (`Record.privStripVal`), at a leaf the
value of the chain from its start to the letter (`islWalk`, `chainStepsVal`); `1` when there is none. -/
def Record.privIslVal (r : Record) (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    (off k : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  match (wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0).find? (fun e => e.1 == off) with
  | some e => if islStripB slL e.2.2 then Record.privStripVal Cat Ev wl K starts slL TL hτ code r y startVal off k
      else ((islWalk (Record.evalProgram Cat Ev K r) slL dlL
        (Record.evalWith Cat Ev K starts r).2 e.2.1 e.2.2 k).map fun w =>
          chainStepsVal TL hτ code X (Record.evalProgram Cat Ev K r) (Record.evalWith Cat Ev K starts r).2 y w.2).getD 1
  | none => 1

theorem privIslVal_eq (r : Record) (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    {e : ℕ × ℕ × CExpr P.R.signature} (he : e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0) (k : ℕ) :
    Record.privIslVal Cat Ev wl K starts X slL dlL TL hτ code r y startVal e.1 k =
      if islStripB slL e.2.2 then Record.privStripVal Cat Ev wl K starts slL TL hτ code r y startVal e.1 k
      else ((islWalk (Record.evalProgram Cat Ev K r) slL dlL
        (Record.evalWith Cat Ev K starts r).2 e.2.1 e.2.2 k).map fun w =>
          chainStepsVal TL hτ code X (Record.evalProgram Cat Ev K r) (Record.evalWith Cat Ev K starts r).2 y w.2).getD 1 := by
  unfold Record.privIslVal
  have hnd : ((wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0).map Prod.fst).Nodup := by
    rw [offsets_wordNodesFrom]; exact List.nodup_range'
  cases hf : (wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0).find? (fun e' => e'.1 == e.1) with
  | none =>
      have := List.find?_eq_none.mp hf e he
      simp at this
  | some e' =>
      have hm := List.mem_of_find?_eq_some hf
      have h1 : e'.1 = e.1 := by simpa using List.find?_some hf
      have := List.inj_on_of_nodup_map hnd hm he h1
      rw [this]

/-- **The values of the decorations of the copies and the strip nodes**, address by address: at the decoration node of
the strip at `off` its member factor `Record.privStripMember`, at the letter `k` of the copy of the leaf entry at `off`
its value `Record.privIslVal`; `1` elsewhere. -/
def Record.privCopyVal (varOf : ℕ → ℕ) (r : Record) (y : List (Fin d))
    (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) (h : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  match (Record.privStripCores Cat Ev K starts slL r).find? (fun cw =>
      stripAddr (Record.privStripBase Cat Ev wl K starts slL dlL varOf r) (Record.privStripCores Cat Ev K starts slL r)
        cw.1 == h) with
  | some cw => Record.privStripMember Cat Ev K starts slL TL hτ code r y cw.1
  | none =>
    ((Record.privCores Cat Ev K starts slL dlL r).findSome? fun cw =>
      ((List.range cw.2.length).find? fun k =>
          copyLetter (Record.privCopyBase Cat Ev wl K starts slL dlL varOf r cw.1) k == h).map fun k =>
        Record.privIslVal Cat Ev wl K starts X slL dlL TL hτ code r y startVal cw.1 k).getD 1

theorem copyBase_add_le (lab : ℕ → ℕ → ℕ × ℕ) (b : ℕ) (cs : List (ℕ × Word)) (hnd : (cs.map Prod.fst).Nodup)
    {off : ℕ} {W : Word} (h : (off, W) ∈ cs) : copyBase b cs off + copyLen W.length ≤ b + (copiesFrom lab b cs).length := by
  obtain ⟨A, R, hAR, hb⟩ := copies_split lab b cs off W h hnd
  rw [hAR]
  simp only [List.length_append, length_copyBlock]
  omega

theorem privCopyVal_copyLetter (varOf : ℕ → ℕ) (r : Record) (y : List (Fin d))
    (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) {off : ℕ} {W : Word}
    (h : (off, W) ∈ Record.privCores Cat Ev K starts slL dlL r) {k : ℕ} (hk : k < W.length) :
    Record.privCopyVal Cat Ev wl K starts X slL dlL TL hτ code varOf r y startVal
        (copyLetter (Record.privCopyBase Cat Ev wl K starts slL dlL varOf r off) k) =
      Record.privIslVal Cat Ev wl K starts X slL dlL TL hτ code r y startVal off k := by
  have hnone : (Record.privStripCores Cat Ev K starts slL r).find? (fun cw =>
      stripAddr (Record.privStripBase Cat Ev wl K starts slL dlL varOf r) (Record.privStripCores Cat Ev K starts slL r)
        cw.1 == copyLetter (Record.privCopyBase Cat Ev wl K starts slL dlL varOf r off) k) = none := by
    rw [List.find?_eq_none]
    intro cw _
    have h1 := le_stripAddr (Record.privStripBase Cat Ev wl K starts slL dlL varOf r)
      (Record.privStripCores Cat Ev K starts slL r) cw.1
    have h2 := copyBase_add_le (Record.privCopyLab Cat Ev wl K starts slL dlL varOf r)
      (Record.privP0 Cat Ev wl K starts varOf r).length _ (nodup_islandCores slL dlL _ _ _) h
    rw [privCopyBase_leaf Cat Ev wl K starts slL dlL varOf r h]
    have h3 : copyLetter (copyBase (Record.privP0 Cat Ev wl K starts varOf r).length
        (Record.privCores Cat Ev K starts slL dlL r) off) k <
        copyBase (Record.privP0 Cat Ev wl K starts varOf r).length (Record.privCores Cat Ev K starts slL dlL r) off +
          copyLen W.length := by
      unfold copyLetter copyLen; split_ifs <;> omega
    have h4 : Record.privStripBase Cat Ev wl K starts slL dlL varOf r =
        (Record.privP0 Cat Ev wl K starts varOf r).length +
          (copiesFrom (Record.privCopyLab Cat Ev wl K starts slL dlL varOf r)
            (Record.privP0 Cat Ev wl K starts varOf r).length (Record.privCores Cat Ev K starts slL dlL r)).length := by
      simp [Record.privStripBase, Record.privLeafCopies]
    simp only [Record.privStripBase, Record.privLeafCopies, Record.privCores, List.length_append] at h1 h2 h3 h4 ⊢
    simp only [beq_iff_eq]
    omega
  unfold Record.privCopyVal
  rw [hnone]
  simp only
  rw [findSome?_congr_mem _ (g := fun cw => ((List.range cw.2.length).find? fun k' =>
      copyLetter (copyBase (Record.privP0 Cat Ev wl K starts varOf r).length
        (Record.privCores Cat Ev K starts slL dlL r) cw.1) k' ==
        copyLetter (Record.privCopyBase Cat Ev wl K starts slL dlL varOf r off) k).map fun k =>
      Record.privIslVal Cat Ev wl K starts X slL dlL TL hτ code r y startVal cw.1 k) fun cw hcw => by
    obtain ⟨o', W'⟩ := cw
    rw [privCopyBase_leaf Cat Ev wl K starts slL dlL varOf r hcw]]
  rw [privCopyBase_leaf Cat Ev wl K starts slL dlL varOf r h]
  rw [findSome?_copyLetter (fun o k => Record.privIslVal Cat Ev wl K starts X slL dlL TL hτ
    code r y startVal o k) _ _ (nodup_islandCores slL dlL _ _ _) h hk]
  · rfl

/-- **The decoration node of a strip has its member factor as value.** -/
theorem privCopyVal_strip (varOf : ℕ → ℕ) (r : Record) (y : List (Fin d))
    (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) {off : ℕ}
    (h : off ∈ (Record.privStripCores Cat Ev K starts slL r).map Prod.fst) :
    Record.privCopyVal Cat Ev wl K starts X slL dlL TL hτ code varOf r y startVal
        (Record.privCopyBase Cat Ev wl K starts slL dlL varOf r off) =
      Record.privStripMember Cat Ev K starts slL TL hτ code r y off := by
  have hbase : Record.privCopyBase Cat Ev wl K starts slL dlL varOf r off =
      stripAddr (Record.privStripBase Cat Ev wl K starts slL dlL varOf r) (Record.privStripCores Cat Ev K starts slL r)
        off := by
    unfold Record.privCopyBase; rw [if_pos h]
  obtain ⟨cw₀, hcw₀, hcw₀1⟩ := List.mem_map.mp h
  unfold Record.privCopyVal
  rw [hbase]
  cases hf : (Record.privStripCores Cat Ev K starts slL r).find? (fun cw =>
      stripAddr (Record.privStripBase Cat Ev wl K starts slL dlL varOf r) (Record.privStripCores Cat Ev K starts slL r)
        cw.1 == stripAddr (Record.privStripBase Cat Ev wl K starts slL dlL varOf r)
          (Record.privStripCores Cat Ev K starts slL r) off) with
  | none =>
      have := List.find?_eq_none.mp hf cw₀ hcw₀
      simp [hcw₀1] at this
  | some cw =>
      simp only
      have hm := List.mem_of_find?_eq_some hf
      have he : stripAddr (Record.privStripBase Cat Ev wl K starts slL dlL varOf r)
          (Record.privStripCores Cat Ev K starts slL r) cw.1 =
          stripAddr (Record.privStripBase Cat Ev wl K starts slL dlL varOf r)
          (Record.privStripCores Cat Ev K starts slL r) off := by simpa using List.find?_some hf
      rw [stripAddr_inj _ _ (nodup_privStripCores Cat Ev K starts slL r) (List.mem_map.mpr ⟨cw, hm, rfl⟩) h he]

end Values

end SymPlGH.Paper.Section14Record
