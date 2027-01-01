module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutMemberTablesOnAt
public import SymPlGH.Evaluation.Odd.Record.NeutralElemLawsAt

/-!
# The tables of the cut members at an atom of the whole lifts, with the neutral comb

See Section 15.

At an atom of the whole lifts, the neutral comb over the neutral representation (`PhaseComp.neutralRep`) has the
element laws on the letter elements `letterElAt` for the enumeration of the outgoing frames (`PhaseComp.nwFrameCount`,
`PhaseComp.nwFrameEnum`), when its static data carry the neutral actions of the letter elements and the neutral passage
coefficients (`PhaseComp.neutral_elemLawsR`). So `CutMemberTables` holds at every atom given the program computing the
fold of the neutral comb and the physical comb with the cap of its fold
(`PhaseWire.cutMemberTables_atomFamily_neutral`).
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

/-- **The tables of the cut members at an atom of the whole lifts, with the neutral comb**
(Section 15): over the neutral representation, on the letter elements for the enumeration of the outgoing frames,
static data carrying the neutral actions of the letter elements, the neutral passage coefficients and the unit states
of the letters give the element laws of the neutral comb; so `CutMemberTables` holds at every atom `i₀` below the
corner `c₀`, the charts being those of the readers cut by `c₀`, for every list of coloured generators, given the action
laws at the atoms, a program computing the fold of the neutral comb, and the physical comb with the cap of its fold. -/
theorem cutMemberTables_atomFamily_neutral {W : R.WholeLifts laws} {V : VerShared R laws}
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
    (bs : List (V.Colour → Bool))
    {StN : PhaseComp.ElemStaticR ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀)
      (PhaseComp.neutralRep ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀)) (fun _ => True) V.Colour
      ((phaseAction V Ch c₀).letterElCountAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀)))}
    (hXs : StN.Xs = PhaseComp.nXs ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀)
      ((phaseAction V Ch c₀).letterElAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀))
        (PhaseComp.nwFrameEnum (phaseAction V Ch c₀))))
    (hPi : StN.Pi = PhaseComp.nPi ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀)
      ((phaseAction V Ch c₀).letterElAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀))
        (PhaseComp.nwFrameEnum (phaseAction V Ch c₀))))
    (hcor : ∀ A' b, StN.letCor A' b =
      (PhaseComp.NMor.unitWord ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀) [b]).1)
    {foldN : Program (List (ℕ × ℕ)) (List (CVal L)) (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
      (listBitEncoding (CVB L))}
    (hfoldN : ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → V.Colour) (k : ℕ)
      (Dn : ∀ k, ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀).NMor [] (pfx a k)),
      PhaseComp.ElemLawsR (fun _ => True) (fun _ => ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀).comp)
        StN a cl Dn
        ((phaseAction V Ch c₀).letterElAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀))
          (PhaseComp.nwFrameEnum (phaseAction V Ch c₀))) →
        foldN.run ((List.range (k + 1)).map fun i => ((a i).val, V.colourCode (cl i))) =
          [(PhaseComp.combTreeKR StN a cl (k + 1)).eval R.conj (Fintype.card R.Reg)
            (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg)
              ((phaseAction V Ch c₀).letterElCountAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀)))
              V.pieces)])
    {Xs : (b : Fin V.pieces) →
      Fin ((phaseAction V Ch c₀).letterElCountAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀))) →
      Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K}
    {Pi : (W' : List (Fin V.pieces)) → Fin V.pieces →
      Fin ((phaseAction V Ch c₀).letterElCountAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀))) →
      Fin ((phaseAction V Ch c₀).letterElCountAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀))) →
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
        (k + 1) i₀ V.colourCode V.colourCode_injective) a cl Dn
        ((phaseAction V Ch c₀).letterElAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀))
          (PhaseComp.nwFrameEnum (phaseAction V Ch c₀))) →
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
              ((phaseAction V Ch c₀).letterElCountAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀)))
              V.pieces)])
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
          ((phaseAction V Ch c₀).letterElAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀))
            (PhaseComp.nwFrameEnum (phaseAction V Ch c₀)))) :
    PhaseComp.CutMemberTables Rl
      (fun U cls D => PhaseComp.cutMembers ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀) gens bs U cls
        D) := by
  have hA := phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass
  refine cutMemberTables_atomFamily hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s hpass hreach hT
    hAL eι i₀ P pc hpc Rl gens bs (PhaseComp.nwFrameCount (phaseAction V Ch c₀))
    (PhaseComp.nwFrameEnum (phaseAction V Ch c₀))
    (fun a cl Dn hcl hD => PhaseComp.neutral_elemLawsR hA StN a cl Dn _ hXs hPi hcor hcl hD
      (fun _ _ _ => trivial) (fun b k t hkt => ?_)
      (fun b g => PhaseAction.isOE_letterElAt (PhaseComp.nwFrameEnum (phaseAction V Ch c₀)) hA b g)
      (fun b => (Nat.le_add_right _ _).trans
        (PhaseAction.add_dimCAt_le (phaseAction V Ch c₀)
          (PhaseComp.nwFrameCount (phaseAction V Ch c₀)) b)))
    hfoldN hKP hΛP
  obtain ⟨hk, e⟩ := PhaseComp.frameIdx_eq_some hkt
  rw [PhaseAction.letterElAt_frame (PhaseComp.nwFrameEnum (phaseAction V Ch c₀)) b k hk, e]

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
