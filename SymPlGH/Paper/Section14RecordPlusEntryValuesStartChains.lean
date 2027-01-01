module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesRibbonsD
public import SymPlGH.Paper.Section14RecordPlusEntryValuesStart

/-!
# The value of a chain from the start of a run (Section 14.10, Lemmas 14.46 and 14.47;
Lemma 14.37)

A chain from the start of a run in `D⁺` (`Record.StartChainOK`) is made of steps of letters, ribbon edges and
passages through readers. Its value (`Record.startVal`: the values of its steps of letters, the values of the ribbons
at its ribbon edges, `1` at a reader) follows its transport (`pairChainOK_startChain`): the two ends of the chain are
joined by a chain of letters whose transport follows that value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

variable {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

/-- **A chain from the start of a run joins its ends with its value** (Lemmas 14.46 and
14.47): from a letter of `D⁺` with a typed letter, a chain of steps of letters, ribbon edges and passages
through readers is a chain of letters whose transport follows `Record.startVal` of its steps, when the chains of the
flattened nodes of positive length are their ribbons (`hspec`). -/
theorem pairChainOK_startChain [RT.PrincipalReaders] (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    (hn0 : 0 < Cat.n0 r.program) (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧
          plusPasses (Record.tws Cat K r) l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C) (y : List (Fin d)) :
    ∀ (steps : List StartStep) (x x' : ℕ × ℕ),
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x steps x' →
      (∃ a, LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x a) →
      PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) y x x'
        (listHom hτ.act hτ.mul (Record.startVal Cat K TL hτ code r y steps)) := by
  have hin : ∀ s, inPC TL P.X (Record.tws Cat K r) s = wordPerm TL.σ (inLettersC P.X (Record.tws Cat K r) s) :=
    fun _ => rfl
  have hout : ∀ s, outPC TL P.X (Record.tws Cat K r) s = wordPerm TL.σ (outLettersC P.X (Record.tws Cat K r) s) :=
    fun _ => rfl
  intro steps
  induction steps with
  | nil =>
      intro x x' h ha
      have e : x = x' := h
      subst e
      obtain ⟨a, ha⟩ := ha
      simpa [Record.startVal] using PairChainOK.refl code act (plusPasses (Record.tws Cat K r)) 1 _ y ha
  | cons st rest ih =>
      intro x x' h ha
      -- the first step, as a chain to the next letter
      have key : ∀ (z : ℕ × ℕ) (v : RT.Perms ⋊[actHom hτ.act hτ.mul] G),
          PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
            (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) y x z
            (listHom hτ.act hτ.mul v) →
          Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) z rest x' →
          PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
            (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) y x x'
            (listHom hτ.act hτ.mul (Record.startVal Cat K TL hτ code r y rest * v)) := by
        intro z v h1 hr
        have h1c := h1
        obtain ⟨-, -, -, a', -, ha', -, -⟩ := h1c
        have h2 := ih z x' hr ⟨a', ha'⟩
        have := h1.trans code act (plusPasses (Record.tws Cat K r)) hin hout hσ hdualL hds h2
        rw [map_mul]
        exact this
      cases st with
      | step st dir =>
          cases dir with
          | true =>
              obtain ⟨z, hz, hr⟩ := h
              have h1 := pairChainOK_steps Cat K TL hτ code htr r hcov hn0 htyp hσ hdualL hds y [(st, true)] x z
                ⟨z, hz, rfl⟩ ha
              have := key z _ h1 hr
              simpa [Record.startVal, Record.stepsVal] using this
          | false =>
              obtain ⟨z, hz, hr⟩ := h
              have h1 := pairChainOK_steps Cat K TL hτ code htr r hcov hn0 htyp hσ hdualL hds y [(st, false)] x z
                ⟨z, hz, rfl⟩ ha
              have := key z _ h1 hr
              simpa [Record.startVal, Record.stepsVal] using this
      | ribbon X p dir =>
          cases dir with
          | true =>
              obtain ⟨C, hX, hp, hC, rfl, hr⟩ := h
              have hrib := (blockChainOK_ribbon Cat K r TL hτ code (plusPasses (Record.tws Cat K r)) htr hcov htyp
                hpass hσ hdualL hds hspec y (Cat.n0 r.program - X) X le_rfl hX C hC).1 p hp
              have := key _ _ hrib hr
              simpa [Record.startVal] using this
          | false =>
              obtain ⟨C, hX, hp, hC, rfl, hr⟩ := h
              have hrib := ((blockChainOK_ribbon Cat K r TL hτ code (plusPasses (Record.tws Cat K r)) htr hcov htyp
                hpass hσ hdualL hds hspec y (Cat.n0 r.program - X) X le_rfl hX C hC).1 p hp).symm
              rw [← map_inv] at hrib
              have := key _ _ hrib hr
              simpa [Record.startVal] using this
      | read o =>
          obtain ⟨hl, rfl, hr⟩ := h
          have h1 := pairChainOK_readOne Cat K TL code (plusPasses (Record.tws Cat K r)) r y (o := o)
            (x := (o, 1)) (z := (o, 0)) ⟨hl, rfl, rfl⟩ (act := act)
          rw [← map_one (listHom hτ.act hτ.mul)] at h1
          have := key _ _ h1 hr
          simpa [Record.startVal] using this

end SymPlGH.Paper.Section14Record
