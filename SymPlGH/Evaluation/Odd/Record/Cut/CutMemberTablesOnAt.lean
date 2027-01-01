module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberEmptyGensAt
public import SymPlGH.Evaluation.Odd.Record.LetterSpanAt
public import SymPlGH.Evaluation.Odd.Record.JoinTreePrintAtoms
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail

/-!
# The tables of the cut members at an atom of the whole lifts

See Section 15.

At the family of the atoms of the whole lifts below a central idempotent (`RecordDatum.WholeLifts.atomFamily`), with
the phase action of the whole lifts and its opened action of moving wires, every member reads every piece and its cut
passes the ranges of the whole words (`RecordDatum.WholeLifts.passesOn_projWord`), so the assembly of the cut-member
tables applies at every atom (`PhaseWire.cutMemberTables_atomFamily`): with the letter elements of `letterElAt` for an
enumeration of the outgoing frames, their unit expansions, exchange tables and generator expansions
(`PhaseComp.exists_unitCoeffsAt`, `PhaseComp.exists_exchTablesAt`, `PhaseComp.exists_genTableAt`), a neutral comb
over a representation whose fold a program computes, and the physical comb with the cap of its fold.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum CombProg
open CombExt (pfx clsPfx)
open VerShared (opCoords classAverageOp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseWire

open RecordDatum.WholeLifts (AtomsBelow ClosedBelow AtomTransport atomFamily phaseAction phaseWire phaseAction_laws
  atomFamily_laws phaseWire_laws phaseWire_cutLaws_cut)

/-- **The tables of the cut members at an atom of the whole lifts** (Section 15): the charts being
those of the readers cut by the corner `c₀`, a central self-adjoint idempotent passing the readers, the atoms
below `c₀` read every piece and their cut passes the ranges of the whole words, the opened action of the whole lifts
satisfies its laws and the cut law over the family of the atoms, and the letter elements `letterElAt cnt enum` carry
their expansions; so `CutMemberTables` holds at every atom `i₀` for every list of coloured generators, given the action
laws at the atoms, a neutral comb over a representation whose fold a program computes, and the physical comb with the
cap of its fold. -/
theorem cutMemberTables_atomFamily {W : R.WholeLifts laws} {V : VerShared R laws}
    {rd₀ : R.PieceReaders V.base} {Ch : W.LocalCharts rd₀} {c₀ : R.Reg → L.K} (hW : W.Laws) (hsplit : W.Split)
    (hclose : ClosedBelow W rd₀ c₀) (ρ : ∀ i : AtomsBelow W c₀, W.AtomReading Ch.ty V.spin V.parity i.1)
    (hρ : ∀ i, (ρ i).Laws) (hC : Ch.Laws) (hrd : ∀ a, rd₀ a = ocut R c₀ (V.reader a)) (hR : W.ReaderLaws rd₀)
    (hrb : ∀ a, R.OBimod laws (V.reader a))
    (hri : ∀ a, ocomp laws (V.reader a) (V.reader a) = V.reader a) (hra : ∀ a, oadj laws (V.reader a) = V.reader a)
    (snake : R.Snake) (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀) (hc₀s : R.star c₀ = c₀)
    (hpass : ∀ a, ocut R c₀ (V.reader a) = rcut laws c₀ (V.reader a))
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd₀ a) ≠ 0 → W.reach rd₀ a e ≠ none)
    (hT : AtomTransport V Ch)
    (hAL : ∀ i, ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i).ActionLaws) {M : ℕ}
    (eι : AtomsBelow W c₀ ≃ Fin M) (i₀ : AtomsBelow W c₀) (P : PhaseRecipe R laws) {dc : ℕ}
    (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)
    (Rl : ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀).Realizes P
      (R.recordTreeEncodingV laws P pc hpc R.slotAct))
    (gens : List (((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀).ColouredGen V.Colour V.colourLetter))
    (bs : List (V.Colour → Bool)) (cnt : Fin V.pieces → ℕ)
    (enum : ∀ b, Fin (cnt b) ≃ WordIdx R.letterDim ((phaseAction V Ch c₀).nw [b]))
    {ρN : PhaseComp.ElemRep (phaseAction V Ch c₀)} {letCut : List (Fin V.pieces) → R.Reg → L.K}
    {StN : PhaseComp.ElemStaticR ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀) ρN (fun _ => True) V.Colour
      ((phaseAction V Ch c₀).letterElCountAt cnt)}
    {foldN : Program (List (ℕ × ℕ)) (List (CVal L)) (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
      (listBitEncoding (CVB L))}
    (hΛN : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → V.Colour)
      (Dn : ∀ k, ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀).NMor [] (pfx a k)),
      (∀ i j, cl i = cl j → a i = a j) →
      (∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k))) →
        PhaseComp.ElemLawsR (fun _ => True) letCut StN a cl Dn ((phaseAction V Ch c₀).letterElAt cnt enum))
    (hfoldN : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → V.Colour) (k : ℕ)
      (Dn : ∀ k, ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀).NMor [] (pfx a k)),
      PhaseComp.ElemLawsR (fun _ => True) letCut StN a cl Dn ((phaseAction V Ch c₀).letterElAt cnt enum) →
        foldN.run ((List.range (k + 1)).map fun i => ((a i).val, V.colourCode (cl i))) =
          [(PhaseComp.combTreeKR StN a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
            (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) ((phaseAction V Ch c₀).letterElCountAt cnt)
              V.pieces)])
    {Xs : (b : Fin V.pieces) → Fin ((phaseAction V Ch c₀).letterElCountAt cnt) →
      Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K}
    {Pi : (W' : List (Fin V.pieces)) → Fin V.pieces → Fin ((phaseAction V Ch c₀).letterElCountAt cnt) →
      Fin ((phaseAction V Ch c₀).letterElCountAt cnt) →
      Matrix (R.Reg × WordIdx R.letterDim (W'.map V.base)) (R.Reg × WordIdx R.letterDim (W'.map V.base)) L.K}
    {K : ℕ}
    (hKP : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → V.Colour) (k : ℕ) (labs : List (List (ℕ × ℕ))),
      labs.length ≤ 1 → ∀ Dn : ∀ k, ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀).NMor [] (pfx a k),
      ElemLaws (phaseWire V Ch c₀) (PhaseFamily.combStaticAt (phaseWire V Ch c₀)
        (atomFamily V Ch c₀ hW hsplit hclose ρ hρ)
        Xs Pi (phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass)
        (atomFamily_laws hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s hpass hreach hT)
        (phaseWire_laws hW hC) (phaseWire_cutLaws_cut hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s)
        (fun _ _ _ _ _ _ => trivial) hAL labs
        (k + 1) i₀ V.colourCode V.colourCode_injective) a cl Dn ((phaseAction V Ch c₀).letterElAt cnt enum) →
      (PhaseFamily.combFoldPAt (phaseWire V Ch c₀) (atomFamily V Ch c₀ hW hsplit hclose ρ hρ) Xs Pi
          eι i₀ K).run
          (((List.range (k + 1)).map fun i => ((a i).val, V.colourCode (cl i))), labs) =
        [(PhaseFamily.combTreeK (PhaseFamily.combStaticAt (phaseWire V Ch c₀)
          (atomFamily V Ch c₀ hW hsplit hclose ρ hρ)
          Xs Pi (phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass)
          (atomFamily_laws hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s hpass hreach hT)
          (phaseWire_laws hW hC) (phaseWire_cutLaws_cut hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s)
          (fun _ _ _ _ _ _ => trivial) hAL labs
          (k + 1) i₀ V.colourCode V.colourCode_injective) a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
            (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg)
              ((phaseAction V Ch c₀).letterElCountAt cnt) V.pieces)])
    (hΛP : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → V.Colour) (k : ℕ) (labs : List (List (ℕ × ℕ)))
      (Dn : ∀ k, ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀).NMor [] (pfx a k)), labs.length ≤ 1 →
      (∀ i j, cl i = cl j → a i = a j) →
      (∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k))) →
        ElemLaws (phaseWire V Ch c₀) (PhaseFamily.combStaticAt (phaseWire V Ch c₀)
          (atomFamily V Ch c₀ hW hsplit hclose ρ hρ) Xs Pi
          (phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass)
          (atomFamily_laws hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s hpass hreach hT)
          (phaseWire_laws hW hC) (phaseWire_cutLaws_cut hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s)
          (fun _ _ _ _ _ _ => trivial) hAL labs
          (k + 1) i₀ V.colourCode V.colourCode_injective) a cl Dn
          ((phaseAction V Ch c₀).letterElAt cnt enum)) :
    PhaseComp.CutMemberTables Rl
      (fun U cls D => PhaseComp.cutMembers ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀) gens bs U cls
        D) := by
  have hA := phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass
  have hspan := PhaseAction.letterElAt_hspan (A := phaseAction V Ch c₀) (cnt := cnt) enum
  obtain ⟨ue, hue, hunit⟩ :=
    PhaseComp.exists_unitCoeffsAt ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀) hA hspan
  obtain ⟨Etab, hE⟩ := PhaseComp.exists_exchTablesAt ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀) hA
    (fun b g => PhaseAction.isOE_letterElAt enum hA b g) hspan
  obtain ⟨β, hβ, hexp⟩ :=
    PhaseComp.exists_genTableAt ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀) hA hspan
    V.Colour V.colourLetter
  exact PhaseComp.cutMemberTables_of_memberPer (hAL i₀) Rl _
    (memberTablesPer_cutMembersAt hA
      (atomFamily_laws hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s hpass hreach hT)
      (phaseWire_laws hW hC) (phaseWire_cutLaws_cut hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s)
      (fun _ _ _ _ _ _ => trivial) hAL (fun _ => trivial) (fun U => W.passesOn_projWord hW i₀.1.2.1 (U.map Ch.ty))
      P pc hpc Rl gens bs Etab β (PhaseAction.letterElCountAt_pos (phaseAction V Ch c₀) cnt)
      (fun b g => PhaseAction.isOE_letterElAt enum hA b g) hue hunit hE (fun g _ hne => hβ g hne)
      (fun g _ => hexp g) hΛN hfoldN hKP hΛP)

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
