module

public import SymPlGH.Paper.Section14RecordPlusEntryExtraTurns
public import SymPlGH.Paper.Section14RecordPlusEntryLegNames

/-!
# The turn slots at the leaves of the legs read backwards of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.37)

The leaf of the leg `k` read backwards (`Record.bwdLegExtras`) is labelled by the start found by the search
(`Record.bwdLegWalk`) and carries no decorations. When the search succeeds and the member reading the leaf has the
value of the chain found (`Record.startVal` of `Record.bwdLegSteps`), the datum read at the leaf is reached from the
reader of the start by a chain of letters to the letter of the leg whose transport follows the value of the turn slot
(`bwdLegTurn_chain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)

variable {RT : RecordDatum P.L} [RT.PrincipalReaders] {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (tl : Letter → G → Letter)

omit [Fintype G] in
/-- **The word of the leaf of the leg `k` read backwards**, after any further nodes: the letter of the leg, labelled by
the start of its run, without decorations. -/
theorem word_bwdLegExtra (Pe : DecoProgram) {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length) :
    (Record.plusP0L Cat wl K r ++ Pe).word ((Record.plusP0R Cat wl K r).length + k) =
      [(Record.bwdLegWire Cat K r k, Record.bwdLegLab Cat K r k, [])] := by
  have hl : (Record.plusP0R Cat wl K r).length + k < (Record.plusP0L Cat wl K r).length := by
    have : (Record.plusP0L Cat wl K r).length =
        (Record.plusP0R Cat wl K r).length + (Record.bwdLegExtras Cat K r).length := by
      simp [Record.plusP0L]
    rw [this, length_bwdLegExtras]; omega
  refine word_letter_at _ _ (Record.bwdLegWire Cat K r k, Record.bwdLegLab Cat K r k) ?_
  rw [List.getElem?_append_left hl]
  exact plusP0L_getElem_bwdLeg Cat wl K r hk

/-- **Lemma 14.47 at the leaf of a leg read backwards** of `D⁺`: when the search of the start of the run of the
leg `k` succeeds and the member `a` reading the leaf of the leg has the value of the chain found, the datum read there
is that member with a typed letter labelled by the variable of a reader `x₀` (`Record.bwdLegLab`), joined to the letter
of the leg by a chain of letters whose transport follows the value of the turn slot. -/
theorem bwdLegTurn_chain (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hn0 : 0 < Cat.n0 r.program)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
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
      Record.ChainSpec Cat K r X C)
    (hmate : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) = (TL.σ (P.X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (P.X.letterOf x) * l) = dualLetter (tl x l))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a)
    (y : List (Fin d)) (N : ℕ) (leaf : ℕ → RT.Perms × G) (hleaf0 : leaf 0 = (1, 1)) (Pe : DecoProgram)
    {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length) (hwalk : (Record.bwdLegWalk Cat K r k).isSome)
    {a : ℕ} (haN : a ≤ N)
    (hleaf : (⟨(leaf a).1, (leaf a).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
      Record.startVal Cat K TL hτ code r y (Record.bwdLegSteps Cat K r k))
    (b : Bool) (ls : List G) (data : List (SymPlGH.Record.Direct.SlotDatum RT)) {m : ℕ}
    (hdm : data[m]? = (selDataL TL P.X.letterOf tl hreaders₀ (Record.plusP0L Cat wl K r ++ Pe)
      (.ref ((Record.plusP0R Cat wl K r).length + k) a b) ls)[0]?) :
    ∃ (t : DecoLetter) (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (a₀ a' : Fin RT.letters),
      data[m]? = some (.inl (a, t)) ∧ t.2.1 = Record.bwdLegLab Cat K r k ∧
      (x₀, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) x₀ s
        (Record.bwdLegLetter Cat K r k) ∧
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a₀ ∧
      Follows (chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s)
        (turnValue G τ (leafBase N) (Record.plusP0L Cat wl K r ++ Pe) data leaf m) a₀ a' := by
  have hw := word_bwdLegExtra Cat wl K r Pe hk
  have hlen : (Record.plusP0L Cat wl K r ++ Pe).len ((Record.plusP0R Cat wl K r).length + k) = 1 := by
    show ((Record.plusP0L Cat wl K r ++ Pe).word _).length = 1
    rw [hw]; rfl
  obtain ⟨t, ht, hlab, hdec⟩ := selDataL_ref_getElem TL P.X.letterOf tl hreaders₀ hmate hdual
    (Record.plusP0L Cat wl K r ++ Pe) ((Record.plusP0R Cat wl K r).length + k) a b ls (i := 0) (by rw [hlen]; omega)
  have hsingle := decoWordAt_single hw b
  rw [hsingle.1] at hlab
  rw [hsingle.2] at hdec
  have hdm' : data[m]? = some (.inl (a, t)) := hdm.trans ht
  -- the search of the start
  obtain ⟨⟨x₀, steps⟩, hW⟩ := Option.isSome_iff_exists.mp hwalk
  have hW' := hW
  unfold Record.bwdLegWalk at hW'
  obtain ⟨w, hL, hN⟩ := Option.bind_eq_some_iff.mp hW'
  have h1 := (Record.letterWalk_sound hL).2
  obtain ⟨hv, hch⟩ := Record.normStart_sound (w := w) h1 hN
  have hseed : Record.bwdLegSeed Cat K r k = some x₀ := by simp [Record.bwdLegSeed, hW]
  have hsteps : Record.bwdLegSteps Cat K r k = steps := by simp [Record.bwdLegSteps, hW]
  have hl1 : t.2.1.1 = Record.startLabel Cat K r x₀ := by rw [hlab]; simp [Record.bwdLegLab, hseed]
  rw [← hl1] at hv
  rw [hsteps] at hleaf
  obtain ⟨s, a₀, a', hs, ha, hf⟩ := startTurn_follows Cat K r TL hτ code htr hcov hn0 htyp hpass hσ hdualL hds hspec
    y N leaf hleaf0 (Record.plusP0L Cat wl K r ++ Pe) data hdm' haN hdec hv hch hleaf
  exact ⟨t, x₀, s, a₀, a', hdm', hlab, hv, hs, ha, hf⟩

end SymPlGH.Paper.Section14Record
