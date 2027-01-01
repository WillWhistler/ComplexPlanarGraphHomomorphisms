module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripValues
public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurns
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShareSorts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveStrips
public import SymPlGH.Paper.Section14RecordZstarGateSound

/-!
# The far letters of a strip: the value of its cup and its carriers (Section 14.10, Lemma 14.47; Lemma 14.37)

* **The value** (`privStripVal_chain`): the letter `j` of the cup of `D⁺` that a strip stands for is joined to the
  reader of the start of its run by a chain of letters whose transport follows the value of the letter `j` of the copy
  of the strip (`Record.privStripVal`): the member of the occurrence of the node of the cup at the bend times the
  values of the decorations of the decorated letter of the slot (`namesAt_bend`).
* **The carriers** (`stripFar_carriers`): the turn coordinates of a strip table are carried by its far letters and
  their duals, two letters of the table for each. So every carrier of the coordinate of a far letter is the letter or
  shares the coordinate with it, both read unsummed when the letters of the strings of the strip are not summed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Value

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (slL : ℕ → Bool) (r : Record)
  {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)

/-- **The letter `j` of the cup of a strip follows the value of the letter `j` of its copy** (Lemma 14.47):
at a strip whose site in `D⁺` is a cup on a flattened node whose letters have their names, the letter `j` of the cup is
joined to the reader of the start of the decorated letter of its slot by a chain of letters whose transport follows
`Record.privStripVal`. -/
theorem privStripVal_chain [RT.PrincipalReaders] (hflat : Cat.flat r.program = flatD wl r.program)
    (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧ passes l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
    (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    {off hh o : ℕ} {q : ℕ × Bool} (hs : Record.privStripSite Cat Ev K starts slL r off = some (hh, o, .cup q))
    (he : (hh, o, CExpr.cup q) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) (hX : q.1 < Cat.n0 r.program)
    {C : Chain} (hC : Record.chainOfF Cat K r q.1 = some C) (hN : NamesAt Cat wl K r TL hτ code passes y startVal q.1)
    {j : ℕ} (hj : j < Record.flen Cat K r q.1) :
    ∃ x₀, (x₀, (Record.pubCupLetter Cat wl K r q j).2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r))
        P.X (Record.tws Cat K r) passes 1 (Record.plusD Cat K r) y x₀ (o, j)
        (listHom hτ.act hτ.mul (Record.privStripVal Cat Ev wl K starts slL TL hτ code r y startVal off j)) := by
  obtain ⟨x₀, hv, hch⟩ := namesAt_bend Cat wl K r TL hτ code passes htr hcov htyp hpass hσ hdualL hds hspec y
    startVal (Or.inl rfl) (mem_leavesFrom_of_wordNodes _ he) hX hC hN j hj
  have hlen := length_word_plusDeco Cat wl K r hflat q.1
  have hlet : Record.pubCupLetter Cat wl K r q j = ((Record.plusDecoProgram Cat wl K r).word q.1).getD
      (if q.2 then Record.flen Cat K r q.1 - 1 - j else j) dfltDecoLetter := by
    unfold Record.pubCupLetter
    rw [hlen]
    rfl
  unfold Record.privStripVal
  rw [hs]
  dsimp only
  rw [hlet]
  exact ⟨x₀, hv, hch⟩

end Value

section Carriers

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {sm : Fin R.letters → Bool}

theorem mem_privStripTurns {s t : ℕ × Bool} {p k : ℕ} (h : (p, k) ∈ privStripTurns ws s t) :
    p < ((portWordAt ws t).length - (portWordAt ws s).length) / 2 ∨
      (((portWordAt ws t).length - (portWordAt ws s).length) / 2 + (portWordAt ws s).length ≤ p ∧
        p < ((portWordAt ws t).length - (portWordAt ws s).length) / 2 + (portWordAt ws s).length +
          ((portWordAt ws t).length - (portWordAt ws s).length) / 2) := by
  unfold privStripTurns at h
  simp only [List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq] at h
  rcases h with ⟨a, ha, h1, -⟩ | ⟨a, ha, h1, -⟩ | ⟨a, ha, h1, -⟩ | ⟨a, ha, h1, -⟩ <;> omega

/-- **A letter of the target of a table read unsummed.** -/
theorem runLetterU_table {c : CExpr R.signature} {o l : ℕ} {s t : ℕ × Bool}
    (hleaf : (o, CExpr.table l s t) ∈ leavesFrom c 0) {p : ℕ} (hp : p < (portWordAt ws t).length)
    (hsm : sm (X.letterOf ((portWordAt ws t)[p]'hp)) = false) :
    RunLetterU sm X ws c (o, (portWordAt ws s).length + p) := by
  refine Or.inl ⟨_, hleaf, p, by simpa [outLettersC] using hp, ?_, ?_⟩
  · simp [runTgt, List.getD_eq_getElem?_getD, hp]
  · simpa [outLettersC] using hsm

/-- **The carriers of the coordinate of a far letter of a strip** (Lemma 14.47): when the turn coordinates are
numbered leaf by leaf at the carriers and the strip table carries the slots of `privStripTurns`, every carrier of the
coordinate of the far letter `j` is the letter or shares the coordinate with it, the letters of the strings of the
strip being read unsummed. -/
theorem stripFar_carriers {c : CExpr R.signature}
    (hTI : TurnsIn X ws letterCup tabTurns (CarrierAt X ws letterCup c) c 0 0) {o l : ℕ} {s t : ℕ × Bool}
    (hleaf : (o, CExpr.table l s t) ∈ leavesFrom c 0) (htab : tabTurns l s t = privStripTurns ws s t)
    (hsm : ∀ p (hp : p < (portWordAt ws t).length),
      (p < ((portWordAt ws t).length - (portWordAt ws s).length) / 2 ∨
        ((portWordAt ws t).length - (portWordAt ws s).length) / 2 + (portWordAt ws s).length ≤ p) →
      sm (X.letterOf ((portWordAt ws t)[p]'hp)) = false)
    {j : ℕ} (hj : j < ((portWordAt ws t).length - (portWordAt ws s).length) / 2) {m : ℕ}
    (hm : ((o, (portWordAt ws s).length + j), m) ∈ turnLetters X ws letterCup tabTurns c 0 0) :
    ∀ x', (x', m) ∈ turnLetters X ws letterCup tabTurns c 0 0 → CarrierAt X ws letterCup c x' →
      x' = (o, (portWordAt ws s).length + j) ∨
        ShareJoins sm X ws letterCup tabTurns c (o, (portWordAt ws s).length + j) x' := by
  intro x' hx' hcx'
  have hcx : CarrierAt X ws letterCup c (o, (portWordAt ws s).length + j) := by
    intro q hq
    cases leaf_unique hq hleaf
  rcases turnLetters_share c 0 0 hTI _ x' m hm hx' hcx hcx' with e | ⟨o', l', s', t', p, p', k, hm', hp, hp', hx, hx₂⟩
  · exact Or.inl e.symm
  · right
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, hx⟩ := hx
    have hu := leaf_unique hm' hleaf
    simp only [CExpr.table.injEq] at hu
    obtain ⟨rfl, rfl, rfl⟩ := hu
    rw [htab] at hp'
    have hb := mem_privStripTurns hp'
    have hlt : p' < (portWordAt ws t').length := by omega
    subst hx₂
    refine ⟨m, hm, hx', runLetterU_table hleaf (by omega) (hsm j (by omega) (Or.inl hj)),
      runLetterU_table hleaf hlt (hsm p' hlt (by omega))⟩

end Carriers

end SymPlGH.Paper.Section14Record
