module

public import SymPlGH.Paper.Section14RecordPlusEntryLegValues
public import SymPlGH.Paper.Section14RecordPlusEntryExtraTurnsLegs

/-!
# The name printed at a leg read backwards is the name carried by its run (Section 14.10, Lemma 14.47;
Lemma 14.37)

The member of a leg read backwards refers to the leaf of the leg, whose value is the value of the chain from the start
of its run (`Record.startVal` of `Record.bwdLegSteps`). Its datum is reached from the reader of the start of the run
along a chain of letters whose transport follows its value (`bwdLegTurn_chain`), from a typed letter of the sort of the
start reader of the label; so the slot that the member prints is the slot of the start variable moved along that chain
(`bwdLeg_printed`, by `memberVal_eq_transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)
  {RT : RecordDatum P.L} [RT.PrincipalReaders] {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (tl : Letter → G → Letter)

/-- **The slot printed at a leg read backwards is the name carried by its run** (Lemma 14.47; Lemma 14.37):
at the datum `m` of the member of the leg `k`, whose leaf has the value of the chain from the start of its run, the
slot `u` printed by the member, the value of the datum at the slot of the start reader of its label, is the slot of
the start variable moved along a chain of letters from the reader of the start of the run to the letter of the leg. -/
theorem bwdLeg_printed (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hn0 : 0 < Cat.n0 r.program)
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
    {A' : ℕ} (hAN : A' ≤ N)
    (hleaf : (⟨(leaf A').1, (leaf A').2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
      Record.startVal Cat K TL hτ code r y (Record.bwdLegSteps Cat K r k))
    (b : Bool) (ls : List G) (data : List (SymPlGH.Record.Direct.SlotDatum RT)) {m : ℕ}
    (hdm : data[m]? = (selDataL TL P.X.letterOf tl hreaders₀ (Record.plusP0L Cat wl K r ++ Pe)
      (.ref ((Record.plusP0R Cat wl K r).length + k) A' b) ls)[0]?)
    {kind : ℕ → LabShape RT.letters} {ps : List ℕ} {sv : ℕ}
    (hkind : ∀ (t : DecoLetter) (a'' : ℕ) (x₀ : ℕ × ℕ) (a : Fin RT.letters), data[m]? = some (.inl (a'', t)) →
      (x₀, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 →
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a →
      sv = t.2.1.1 ∧ ∃ (xs : Fin RT.letters) (is : Fin (RT.readerCount xs)),
        kind (ps.getD sv 0) = .reader xs ∧ (y[sv]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs)
    (u : Fin d)
    (hval : ∃ (x : Fin RT.letters) (i : Fin (RT.readerCount x)), u.val = i.val ∧
      ∀ (xs : Fin RT.letters) (is : Fin (RT.readerCount xs)), kind (ps.getD sv 0) = .reader xs →
        (y[sv]?).map Fin.val = some is.val →
        (⟨RT.letterSort x, RT.readerSlot x i⟩ : Σ s, Fin (RT.slots s)) =
          turnValue G τ (leafBase N) (Record.plusP0L Cat wl K r ++ Pe) data leaf m
            ⟨RT.letterSort xs, RT.readerSlot xs is⟩) :
    ∃ (s : List (FlowStep × Bool)) (x₀ : ℕ × ℕ),
      (x₀, (Record.bwdLegLab Cat K r k).1) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) x₀ s
        (Record.bwdLegLetter Cat K r k) ∧
      u.val = chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s (slotVal y (Record.bwdLegLab Cat K r k).1) := by
  obtain ⟨t, x₀, s, a, a', hdt, hlab, hv, hch, hle, hf⟩ := bwdLegTurn_chain Cat wl K r TL hτ code tl htr hcov hn0
    htyp hpass hσ hdualL hds hspec hmate hdual hreaders₀ y N leaf hleaf0 Pe hk hwalk hAN hleaf b ls data hdm
  obtain ⟨hsv, xs, is, hkx, hy, hsa⟩ := hkind t _ x₀ a hdt hv hle
  obtain ⟨x, i, hu, hV⟩ := hval
  have hl : t.2.1.1 = (Record.bwdLegLab Cat K r k).1 := by rw [hlab]
  refine ⟨s, x₀, hl ▸ hv, hch, ?_⟩
  rw [← hl, ← hsv]
  exact memberVal_eq_transport hu (hV xs is hkx hy) hy hsa hf

end Plus

end SymPlGH.Paper.Section14Record
