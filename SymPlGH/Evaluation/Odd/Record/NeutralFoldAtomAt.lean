module

public import SymPlGH.Evaluation.Odd.Record.NeutralRankAtoms
public import SymPlGH.Evaluation.Odd.Record.CombStaticBoundsN
public import SymPlGH.Evaluation.Odd.Record.NeutralPassGeomAt
public import SymPlGH.Evaluation.Odd.Record.NeutralWireRAt
public import SymPlGH.Evaluation.Odd.Record.NeutralRepAt

/-!
# The fold of the neutral comb at an atom of the whole lifts

See Section 15.

At the member of an atom of the whole lifts, the fold of the neutral comb over the opened neutral representations of
the left and the right multiplications (`PhaseComp.nWire`, `PhaseComp.nWireR`), with the neutral actions and the
neutral passage coefficients of a family of open-end letter elements, is computed by a program for one cap
(`WholeLifts.exists_combFoldPN_run_atomFamily`): the neutral passage coefficients are geometric in the length of the
word (`PhaseComp.exists_nPi_geom`), and an actual idempotent of a word at an atom has the rank of its fibre times
`dim(e R)` (`WholeLifts.rank_atUnit_idem_atomMember`), given the trace law of the range projections of the whole types.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum
open CombExt (pfx)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws} {V : VerShared R laws} {rd₀ : R.PieceReaders V.base}
  {Ch : W.LocalCharts rd₀} {c₀ : R.Reg → L.K}

/-- **The fold of the neutral comb at an atom as a program** (Section 15): at the member of an
atom `i₀` below the corner `c₀`, the charts being those of the readers cut by `c₀`, on pieces with nonempty neutral
words, for a family `xs` of open-end letter elements and the trace law of the range projections of the whole types,
one cap `K` makes the program of the fold of the neutral comb with the neutral actions and the neutral passage
coefficients of `xs` return the value of its root, at every word, class function and corners of the elementary laws. -/
theorem exists_combFoldPN_run_atomFamily (hW : W.Laws) (hsplit : W.Split) (hclose : ClosedBelow W rd₀ c₀)
    (ρ : ∀ i : AtomsBelow W c₀, W.AtomReading Ch.ty V.spin V.parity i.1) (hρ : ∀ i, (ρ i).Laws) (hC : Ch.Laws)
    (hrd : ∀ a, rd₀ a = ocut R c₀ (V.reader a)) (hrb : ∀ a, R.OBimod laws (V.reader a))
    (hri : ∀ a, ocomp laws (V.reader a) (V.reader a) = V.reader a) (snake : R.Snake) (hc₀ : R.IsCentral c₀)
    (hc₀i : R.prod c₀ c₀ = c₀) (hc₀s : R.star c₀ = c₀)
    (hpass : ∀ a, ocut R c₀ (V.reader a) = rcut laws c₀ (V.reader a)) (hb : R.StandardBends)
    (hTr : ∀ (t : W.T) {p : R.Reg → L.K}, R.IsCentral p → R.prod p (W.inc t) = p →
      Matrix.trace (atUnit (R.regAlgebra laws) (ocut R p (W.proj t))) =
        (W.dim t : L.K) ^ 2 * Matrix.trace (R.leftMul p))
    (hnw : ∀ b, (phaseAction V Ch c₀).nw [b] ≠ []) (i₀ : AtomsBelow W c₀) {Cl : Type} [Fintype Cl]
    [DecidableEq Cl] (code : Cl → ℕ) (hcode : Function.Injective code) {d : ℕ} (hd : 0 < d)
    (xs : (b : Fin V.pieces) → ℕ → (phaseAction V Ch c₀).St [b])
    (hxs : ∀ b g, (phaseAction V Ch c₀).IsOE [b] (xs b g)) :
    ∃ K : ℕ, ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ)
      (Dn : ∀ k, ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀).NMor [] (pfx a k))
      {G : List (Fin V.pieces) → Prop} {letCut : List (Fin V.pieces) → R.Reg → L.K},
      PhaseComp.ElemLawsR G letCut (PhaseComp.combStaticN
          (PhaseComp.nWire ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀))
          (PhaseComp.nWireR ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀))
          (PhaseComp.nXs ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀) (d := d) xs)
          (PhaseComp.nPi ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀) (d := d) xs)
          (phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass)
          (PhaseComp.nWire_laws (phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass))
          (PhaseComp.nWireR_lawsR (phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass))
          (PhaseComp.neutralRep_laws (phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass)) hnw code
          hcode) a cl Dn xs →
        (PhaseComp.combFoldPN (PhaseComp.nWire ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀))
            (PhaseComp.nWireR ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀))
            (PhaseComp.nXs ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀) (d := d) xs)
            (PhaseComp.nPi ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀) (d := d) xs) K).run
            ((List.range (k + 1)).map fun i => ((a i).val, code (cl i))) =
          [(PhaseComp.combTreeKR (PhaseComp.combStaticN
            (PhaseComp.nWire ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀))
            (PhaseComp.nWireR ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀))
            (PhaseComp.nXs ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀) (d := d) xs)
            (PhaseComp.nPi ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀) (d := d) xs)
            (phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass)
            (PhaseComp.nWire_laws (phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass))
            (PhaseComp.nWireR_lawsR (phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass))
            (PhaseComp.neutralRep_laws (phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass)) hnw code
            hcode) a cl (k + 1)).eval
            R.conj (Fintype.card R.Reg) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)] := by
  have hA := phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass
  obtain ⟨Eπ, Fπ, γπ, δπ, hEπ, hγπ, hPi⟩ :=
    PhaseComp.exists_nPi_geom (C := (atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀) (d := d) hA
      (fun _ => trivial) xs hxs
  exact PhaseComp.exists_combFoldPN_run_of_laws _ _ _ _ hA (PhaseComp.nWire_laws hA) (PhaseComp.nWireR_lawsR hA)
    (PhaseComp.neutralRep_laws hA) hnw code hcode hd (fun x => Finset.le_sup (f := R.letterDim) (Finset.mem_univ x))
    (fun x => Finset.le_sup (f := V.spin) (Finset.mem_univ x)) hEπ hγπ hPi
    (fun _ P hP => rank_atUnit_idem_atomMember V Ch c₀ hW hsplit i₀.1 i₀.2 (ρ i₀) (hρ i₀) hA snake hb hTr P hP) xs

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
