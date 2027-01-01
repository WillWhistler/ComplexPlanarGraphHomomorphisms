module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurns
public import SymPlGH.Paper.Section14RecordPlusEntryValuesNamesD
public import SymPlGH.Paper.Section14RecordPlusEntryValuesStartChains
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpellTops
public import SymPlGH.Paper.Section14RecordPlusRunsChainFlatDSlots
public import SymPlGH.Paper.Section14RecordPlusRunsChainNormStarts
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansPasses
public import SymPlGH.Paper.Section14DecorationsRecordStarts

/-!
# The names of the flattened nodes of `D⁺` at a closed record (Section 14.10, Lemma 14.47; Lemma 14.47)

At a closed record of the run, with the invariants of the expansion `D⁺` under which its chains are its ribbons
(Lemma 14.40), every letter node of the flattened program whose letter is no colour letter has, at the first end of
its ribbon, a chain from the reader of the start of its run, labelled as the decorated program labels the letter,
whose transport follows the value of the chain found by the search (`Record.publicStart`). Hence the letters of every
flattened node with a ribbon that is not a letter node are joined to the readers of the starts of their runs along
their decorations (`Record.publicNamesAt`, `ν_X` of Lemma 14.47 along the ribbons).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {wl : ℕ → Word}

/-- **The letter node of a letter of a spelling** is the node of its start. -/
theorem Record.spellNode_eq {i : ℕ} {c : ℕ} {o : Bool} (hl : r.program.getD i .empty = .letter c o) {m : ℕ}
    (hm : m < (flatLetter wl (c, o)).length) :
    Record.spellNode wl r i ((flatLetter wl (c, o)).length - 1 - m) = flatBlockStart wl r.program i + 3 * m + 1 := by
  unfold Record.spellNode flatBlockStart
  rw [hl]
  simp only
  have : (flatLetter wl (c, o)).length - 1 - ((flatLetter wl (c, o)).length - 1 - m) = m := by omega
  rw [this]

variable {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

variable (Cat K) in
/-- **The value of the chain from the start of the ribbon of a letter node** to its first end, found by the search. -/
def Record.startValR (r : Record) (y : List (Fin d)) (ℓ : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  Record.startVal Cat K TL hτ code r y (Record.startSteps Cat K r ℓ)

/-- **The start of the ribbon of a letter node of `D⁺`** (Lemma 14.47, a leaf of the program: `ν_Y` consists of the
label at the start, moved by the chain): at a closed record, every flattened letter node whose letter is no colour
letter is joined to the reader of the start of its run, labelled as the decorated program labels it, by a chain of
letters whose transport follows the value of the chain found by the search. -/
theorem Record.publicStart [RT.PrincipalReaders] (hinj : Cat.LettersApart) (htr : Cat.TransColour)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
    (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r) (hR : Record.Ribbons Cat K r) {root : ℕ}
    (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflatT : Cat.FlatTops r.program)
    (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hlc : ∀ ℓ, ℓ < Cat.n0 r.program → ∀ c o, (Record.tws Cat K r).getD ℓ .empty = .letter c o →
      Cat.isColour (c, o) = false)
    (y : List (Fin d)) :
    ∀ ℓ, ℓ < Cat.n0 r.program → Record.isLetterNode Cat K r ℓ = true → ∀ C,
      Record.chainOfF Cat K r ℓ = some C → ∃ x₀,
        (x₀, ((Record.plusDecoProgram Cat wl K r).word ℓ |>.getD 0 dfltDecoLetter).2.1.1) ∈
          varLetters (Record.plusD Cat K r) 0 0 ∧
        PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r))
          P.X (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) y x₀
          (blockLetter (Record.tws Cat K r) ℓ C.2.1 0)
          (listHom hτ.act hτ.mul (Record.startValR Cat K TL hτ code r y ℓ)) := by
  intro ℓ hℓ hlet C hC
  have hlab : Record.LabelLeaf (Cat := Cat) (K := K) (r := r) ℓ := by
    unfold Record.isLetterNode at hlet
    split at hlet
    · rename_i c o hg
      exact ⟨c, o, hg, hlc ℓ hℓ c o hg⟩
    · cases hlet
  have haux := Record.startFound_of hinj htr hl hold hwt hcov hroot hwords (plusRunInvW_closed hc hinv).1 hc hinv
    hflatT hℓ hlab hC
  obtain ⟨x₀, hseed, hv, hch⟩ := Record.startSteps_spec hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv
    hflatT hf ha hℓ hlet hC haux
  have hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧
          plusPasses (Record.tws Cat K r) l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j) :=
    fun hX _ _ hB hB' _ h => crossStep_passes Cat K htr r hcov hX hB hB' h
  have hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C := fun X C hX hL => (Record.chainOfF_spec htr hcov hc hinv hflatT hX hL).1 C
  have hpc := pairChainOK_startChain Cat K r TL hτ code htr hcov (by omega) htyp hpass hσ hdualL hds hspec y
    (Record.startSteps Cat K r ℓ) x₀ _ hch (leafEntry_of_varLetters (Cat := Cat) (K := K) (r := r) (TL := TL) hv)
  -- the label of the letter node is the label of its start
  obtain ⟨i, hi, c, o, hgi, m, hm, rfl⟩ := Record.letterNode_spell hf hℓ hlet
  have hlab' := Record.plusDeco_spell_label (Cat := Cat) (K := K) (r := r) (wl := wl) hi hgi hm dfltDecoLetter
  have hsp := Record.spellNode_eq (r := r) hgi hm
  refine ⟨x₀, ?_, hpc⟩
  rw [hlab']
  unfold Record.plusLab
  rw [hsp, hseed]
  exact hv

/-- **The names of the flattened nodes of `D⁺`** (Lemma 14.47 along the ribbons, Lemma 14.47): at a closed
record, every flattened node with a ribbon that is not a letter node has every letter, at its reference occurrence,
joined to the reader of the start of its run by a chain of letters whose transport follows the product of the values
of the decorations on its path (`NamesAt`, with the values of the chains from the starts of the ribbons of the letter
nodes). -/
theorem Record.publicNamesAt [RT.PrincipalReaders] (hinj : Cat.LettersApart) (htr : Cat.TransColour)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
    (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r) (hR : Record.Ribbons Cat K r) {root : ℕ}
    (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflatT : Cat.FlatTops r.program)
    (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hlc : ∀ ℓ, ℓ < Cat.n0 r.program → ∀ c o, (Record.tws Cat K r).getD ℓ .empty = .letter c o →
      Cat.isColour (c, o) = false)
    (y : List (Fin d)) :
    ∀ X, X < Cat.n0 r.program → Record.isLetterNode Cat K r X = false → ∀ C, Record.chainOfF Cat K r X = some C →
      NamesAt Cat wl K r TL hτ code (plusPasses (Record.tws Cat K r)) y (Record.startValR Cat K TL hτ code r y) X := by
  have hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧
          plusPasses (Record.tws Cat K r) l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j) :=
    fun hX _ _ hB hB' _ h => crossStep_passes Cat K htr r hcov hX hB hB' h
  have hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C := fun X C hX hL => (Record.chainOfF_spec htr hcov hc hinv hflatT hX hL).1 C
  have hiff : ∀ X, X < Cat.n0 r.program → 0 < Record.flen Cat K r X →
      ((∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) ↔ (Record.chainOfF Cat K r X).isSome) :=
    fun X hX hL => (Record.chainOfF_spec htr hcov hc hinv hflatT hX hL).2
  exact namesAt_all Cat wl K r (hf r.program) TL hτ code (plusPasses (Record.tws Cat K r)) htr hcov htyp hpass hσ
    hdualL hds hspec hiff y (Record.startValR Cat K TL hτ code r y) (Record.flatSlots_of_plain hf ha)
    (Record.flatSlots_letter_deco hf)
    (Record.publicStart TL hτ code hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflatT hf ha htyp hσ
      hdualL hds hlc y)

end SymPlGH.Paper.Section14Record
