module

public import SymPlGH.Paper.Section14DecorationsRecordNames
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansPasses

/-!
# Lemma 14.47 at the records of the run (Section 14.10)

`lemma_14_47_record`: at a closed record of the run, with the invariants of the expansion `D⁺` under which its chains
are its ribbons (Lemma 14.40) and the starts of the ribbons of its letter nodes are found, Lemma 14.47 holds for `D⁺`.
The data of the lemma are `Record.ribbonDiagram`; for every text tuple `y` the lists of the leaves are
`Record.leafVals y`, the names are compared by the chains of letters of `D⁺` (`Record.namesJ y`, `Record.namesSt y`),
and the conclusions of `lemma_14_47` read:

* the letters of every occurrence `x` of a node `X` are joined to the letters of its reference occurrence `x₀` by
  chains whose transports follow the list of the product `aOcc x`;
* at a leaf of the program whose letter is no colour letter (colour wires carry no labels) the reader of the start of
  its run carries the label and is joined to the letter at `x₀` with the list of `wLeaf`; the runs are arcs
  (`plusRunInvW_closed`), so the start exists (`Record.startFound_of`);
* at every slot of a node `X` (the two parts of a concatenation, the node of a dual) with child `X_i`, the reference
  occurrence of `X_i` is joined to the part of the reference occurrence of `X` with the list of `bSlot`;
* all these are products of the lists of the leaves in an order fixed by `D⁺`, obtained by the sequence
  `Record.ribbonDiagram.slp`, at most six times the size of the diagram, which does not depend on `y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {RT : RecordDatum P.L} {G : Type}
  [Group G] {TL : LiftedLetters RT P.R.letters G} {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} {hτ : SlotTwist TL A act P.R.readerCount hreaders τ} {d : ℕ}
  {code : RT.Perms ↪ Fin d}

/-- **Lemma 14.47 at `D⁺`.** -/
theorem lemma_14_47_record [hPR : RT.PrincipalReaders] {wl : ℕ → Word} (hinj : Cat.LettersApart)
    (htr : Cat.TransColour) (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hwt : Record.WellTyped K r) (hcov : r.Covered Cat K) (hroot : r.rootNode < r.exprs.length)
    (hwords : (nodeValue K r r.rootNode).src = [] ∧ (nodeValue K r r.rootNode).tgt = [])
    (hLW : Record.LeafWires Cat K r) (hLC : Record.LegWiresC Cat K r) (hR : Record.Ribbons Cat K r) {root : ℕ}
    (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)
    (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b) (y : List (Fin d)) :
    (Record.ribbonDiagram Cat K r).PathsWF ∧
    (Record.ribbonDiagram Cat K r).Names (Record.leafVals Cat K r TL hτ code y)
      (Record.namesJ Cat K r TL hτ code y) (Record.namesSt Cat K r TL hτ code y) ∧
    (∀ X x0, ((Record.ribbonDiagram Cat K r).path X).head? = some x0 → ∀ x ∈ (Record.ribbonDiagram Cat K r).path X,
      Record.namesJ Cat K r TL hτ code y X x0 x
        ((Record.ribbonDiagram Cat K r).aOcc (Record.leafVals Cat K r TL hτ code y) X x.1 x.2)) ∧
    (∀ X, (Record.ribbonDiagram Cat K r).progNode X = .leaf → ∀ x0,
      ((Record.ribbonDiagram Cat K r).path X).head? = some x0 →
      Record.namesSt Cat K r TL hτ code y X x0
        ((Record.ribbonDiagram Cat K r).wLeaf (Record.leafVals Cat K r TL hτ code y) X)) ∧
    (∀ X c ch, X < Cat.n0 r.program → (Record.ribbonDiagram Cat K r).slotChild X c = some ch →
      0 < Record.flen Cat K r ch → ∀ x0 xc, ((Record.ribbonDiagram Cat K r).path X).head? = some x0 →
      ((Record.ribbonDiagram Cat K r).path ch).head? = some xc →
      Record.namesJ Cat K r TL hτ code y ch xc (partOcc X c x0)
        ((Record.ribbonDiagram Cat K r).bSlot (Record.leafVals Cat K r TL hτ code y) X c ch)) := by
  have hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C := fun X C hX hL => (Record.chainOfF_spec htr hcov hc hinv hflat hX hL).1 C
  have hiff : ∀ X, X < Cat.n0 r.program → 0 < Record.flen Cat K r X →
      ((∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) ↔ (Record.chainOfF Cat K r X).isSome) :=
    fun X hX hL => (Record.chainOfF_spec htr hcov hc hinv hflat hX hL).2
  have hst : ∀ ℓ C, ℓ < Cat.n0 r.program → Record.isLetterNode Cat K r ℓ = true →
      Record.chainOfF Cat K r ℓ = some C →
      (∃ a, Record.AuxEnd Cat K r a ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2
        (blockLetter (Record.tws Cat K r) ℓ C.2.1 0) a) →
      ∃ x₀, (x₀, Record.startLabel Cat K r x₀) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
        Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x₀
          (Record.startSteps Cat K r ℓ) (blockLetter (Record.tws Cat K r) ℓ C.2.1 0) := by
    intro ℓ C hℓ hlet hC haux
    obtain ⟨x₀, -, h1, h2⟩ := Record.startSteps_spec hinj htr hl hold hwt hcov hroot hwords hLW hLC hR hc hinv hflat
      hf ha hℓ hlet hC haux
    exact ⟨x₀, h1, h2⟩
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
  have hfound : ∀ ℓ C, ℓ < Cat.n0 r.program → Record.LabelLeaf (Cat := Cat) (K := K) (r := r) ℓ →
      Record.chainOfF Cat K r ℓ = some C →
      ∃ a, Record.AuxEnd Cat K r a ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2
        (blockLetter (Record.tws Cat K r) ℓ C.2.1 0) a :=
    fun ℓ C hℓ hlab hC => Record.startFound_of hinj htr hl hold hwt hcov hroot hwords
      (plusRunInvW_closed hc hinv).1 hc hinv hflat hℓ hlab hC
  have hD := pathsWF_rd hspec hiff
  have hN := names_ribbonDiagram (y := y) (TL := TL) (hτ := hτ) (code := code) htr hcov htyp hpass hσ hdualL hds
    hspec hst hfound
  obtain ⟨-, h⟩ := lemma_14_47_core _ hD
  obtain ⟨h1, h2, h3, -⟩ := h _ _ _ hN
  refine ⟨hD, hN, h1, h2, fun X c ch hX hs hl x0 xc hx0 hxc => h3 X c ch (by rw [nNodes_rd]; exact hX) hs
    (by rw [len_rd ch (by have := RibbonDiagram.slotChild_lt hs; omega)]; exact hl) x0 xc hx0 hxc⟩

end SymPlGH.Paper.Decorations

