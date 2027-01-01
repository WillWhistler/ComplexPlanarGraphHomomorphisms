module

public import SymPlGH.Evaluation.Odd.Record.PhysReceiverAt
public import SymPlGH.Evaluation.Odd.Record.LetterSpanAt
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportLaws

/-!
# The element laws of the physical comb at an atom of the whole lifts

Lemma 15.24 (the passage coefficients, the return to columns, the faithful action), Lemma 15.17.

At an atom of the whole lifts below the corner `c₀`, the charts being those of the readers cut by `c₀`, the comb of the
physical static data carrying the actions `sXs` and the passage coefficients `sPi` of the letter elements for the
enumeration of the outgoing frames (`PhaseComp.nwFrameCount`, `PhaseComp.nwFrameEnum`) has the element laws
(`WholeLifts.elemLaws_atomFamily`): the open-end laws hold at every atom (a reached atom lies under the left support of
the chart, `WholeLifts.prod_leftSupp_of_reach_ne`), every piece is live there, the restricted passages carry the actual
states of the atom (the corner rule), and the passage coefficients of the letter family split over a receiving word
(`WholeLifts.phaseWire_sPi_receiver`). With the passage coefficients geometric in the length of the word, one cap
makes the program of the fold of the physical comb return the value of its root
(`WholeLifts.exists_combFoldPAt_run_atomFamily`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum
open CombExt (pfx clsPfx)
open VerShared (opCoords classAverageOp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws} {V : VerShared R laws} {rd₀ : R.PieceReaders V.base}
  {Ch : W.LocalCharts rd₀} {c₀ : R.Reg → L.K}

/-- **An atom reached by a piece lies under the left support of the chart of the piece.** -/
theorem prod_leftSupp_of_reach_ne (hW : W.Laws) (hC : Ch.Laws) (snake : R.Snake) (hR : W.ReaderLaws rd₀)
    (hrb : ∀ a, R.OBimod laws (rd₀ a)) (a : Fin V.pieces) (e : W.Atom) (hne : W.reach rd₀ a e ≠ none) :
    R.prod e.1 (Ch.leftSupp a) = e.1 := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hne
  exact LocalCharts.prod_leftSupp_of_reach hC hW snake hR hrb hk

/-- **The element laws of the physical comb at an atom** (Lemmas 15.17 and 15.24): at every atom `i₀` below the corner
`c₀`, the comb of the static data with the actions and the passage coefficients of the letter elements for the
enumeration of the outgoing frames has the element laws, for every class function refining the letters and the corner
projections of its class averages. -/
theorem elemLaws_atomFamily (hW : W.Laws) (hsplit : W.Split) (hclose : ClosedBelow W rd₀ c₀)
    (ρ : ∀ i : AtomsBelow W c₀, W.AtomReading Ch.ty V.spin V.parity i.1) (hρ : ∀ i, (ρ i).Laws) (hC : Ch.Laws)
    (hrd : ∀ a, rd₀ a = ocut R c₀ (V.reader a)) (hR : W.ReaderLaws rd₀) (hrb : ∀ a, R.OBimod laws (V.reader a))
    (hri : ∀ a, ocomp laws (V.reader a) (V.reader a) = V.reader a) (hra : ∀ a, oadj laws (V.reader a) = V.reader a)
    (snake : R.Snake) (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀) (hc₀s : R.star c₀ = c₀)
    (hpass : ∀ a, ocut R c₀ (V.reader a) = rcut laws c₀ (V.reader a))
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd₀ a) ≠ 0 → W.reach rd₀ a e ≠ none)
    (hT : AtomTransport V Ch)
    (hAL : ∀ i, ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i).ActionLaws) (i₀ : AtomsBelow W c₀) :
    ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → V.Colour) (k : ℕ) (labs : List (List (ℕ × ℕ)))
      (Dn : ∀ k, ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀).NMor [] (pfx a k)), labs.length ≤ 1 →
      (∀ i j, cl i = cl j → a i = a j) →
      (∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k))) →
        PhaseWire.ElemLaws (phaseWire V Ch c₀) (PhaseFamily.combStaticAt (phaseWire V Ch c₀)
          (atomFamily V Ch c₀ hW hsplit hclose ρ hρ)
          ((phaseWire V Ch c₀).sXs
            (d := (phaseAction V Ch c₀).letterElCountAt
              (PhaseComp.nwFrameCount (phaseAction V Ch c₀)))
            ((phaseAction V Ch c₀).letterElAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀))
              (PhaseComp.nwFrameEnum (phaseAction V Ch c₀))))
          ((phaseWire V Ch c₀).sPi
            (d := (phaseAction V Ch c₀).letterElCountAt
              (PhaseComp.nwFrameCount (phaseAction V Ch c₀)))
            ((phaseAction V Ch c₀).letterElAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀))
              (PhaseComp.nwFrameEnum (phaseAction V Ch c₀))))
          (phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass)
          (atomFamily_laws hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s hpass hreach hT)
          (phaseWire_laws hW hC)
          (phaseWire_cutLaws_cut hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s)
          (fun _ _ _ _ _ _ => trivial) hAL labs (k + 1) i₀ V.colourCode V.colourCode_injective) a cl Dn
          ((phaseAction V Ch c₀).letterElAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀))
            (PhaseComp.nwFrameEnum (phaseAction V Ch c₀))) := by
  intro a cl k labs Dn _ hcl hD
  have hA := phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass
  have hrb₀ : ∀ a, R.OBimod laws (rd₀ a) := fun a => by rw [hrd a]; exact obimod_cutReaders hc₀ hrb a
  have hri₀ : ∀ a, ocomp laws (rd₀ a) (rd₀ a) = rd₀ a := fun a => by
    rw [hrd a]; exact cutReaders_idem hc₀ hc₀i hrb hri a
  have hΘ : ∀ (e : W.Atom), R.prod e.1 c₀ = e.1 → ∀ U : List (Fin V.pieces),
      ocut R e.1 (readerWord laws rd₀ U) = ocut R e.1 (readerWord laws V.reader U) := fun e he U => by
    rw [show rd₀ = cutReaders R c₀ V.reader from funext hrd]
    exact ocut_readerWord_cutReaders hc₀ hc₀i hrb hpass he U
  have hxs : ∀ b g, (phaseAction V Ch c₀).IsOE [b] ((phaseAction V Ch c₀).letterElAt
      (PhaseComp.nwFrameCount (phaseAction V Ch c₀)) (PhaseComp.nwFrameEnum (phaseAction V Ch c₀))
        b g) :=
    fun b g => PhaseAction.isOE_letterElAt (PhaseComp.nwFrameEnum (phaseAction V Ch c₀)) hA b g
  have hframe : ∀ b (k : Fin ((phaseAction V Ch c₀).letterElCountAt
      (PhaseComp.nwFrameCount (phaseAction V Ch c₀)))) t,
      PhaseComp.frameIdx (phaseAction V Ch c₀) _ b k = some t →
        (phaseAction V Ch c₀).letterElAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀))
          (PhaseComp.nwFrameEnum (phaseAction V Ch c₀)) b k = (phaseAction V Ch c₀).frameAt b t := by
    intro b k t hkt
    obtain ⟨hk, e⟩ := PhaseComp.frameIdx_eq_some hkt
    rw [PhaseAction.letterElAt_frame (PhaseComp.nwFrameEnum (phaseAction V Ch c₀)) b k hk, e]
  have hdF : ∀ b, PhaseComp.nwFrameCount (phaseAction V Ch c₀) b ≤
      (phaseAction V Ch c₀).letterElCountAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀)) :=
    fun b => (Nat.le_add_right _ _).trans
      (PhaseAction.add_dimCAt_le (phaseAction V Ch c₀)
        (PhaseComp.nwFrameCount (phaseAction V Ch c₀)) b)
  exact PhaseWire.elemLaws_combStaticAt hA
    (atomFamily_laws hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s hpass hreach hT)
    (phaseWire_laws hW hC) (phaseWire_cutLaws_cut hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s)
    (fun _ _ _ _ _ _ => trivial) hAL
    (phaseWire_openEndLaws hW hsplit hclose ρ hρ hC hR hrb₀ hri₀ snake
      (prod_leftSupp_of_reach_ne hW hC snake hR hrb₀) (fun a e _ hne => hreach a e hne) hΘ i₀)
    ((phaseAction V Ch c₀).letterElAt (PhaseComp.nwFrameCount (phaseAction V Ch c₀))
      (PhaseComp.nwFrameEnum (phaseAction V Ch c₀))) hxs hframe hdF (fun _ _ => trivial)
    (fun U a' D => phaseWire_rpass_act hW hsplit hclose ρ hρ hC hR hrb₀ hri₀ snake i₀ U [a'] D)
    labs (k + 1) V.colourCode V.colourCode_injective hcl hD
    (fun P b a' k'' k₀ X₁ X₂ h₁ h₂ =>
      phaseWire_sPi_receiver hW hC hrb₀ snake _ hxs hframe hdF P b a' k'' k₀ X₁ X₂ h₁ h₂)

/-- **The fold of the physical comb at an atom as a program** (Section 15): at every atom `i₀` below the corner
`c₀`, one cap `K` makes the program of the fold of the physical comb with the actions and the passage coefficients of
a family of letter elements return the value of its root under the element laws, for every word, class function, label
list of at most one label and corners; the passage coefficients are geometric in the length of the word
(`exists_phaseWire_sPi_geom`). -/
theorem exists_combFoldPAt_run_atomFamily (hW : W.Laws) (hsplit : W.Split) (hclose : ClosedBelow W rd₀ c₀)
    (ρ : ∀ i : AtomsBelow W c₀, W.AtomReading Ch.ty V.spin V.parity i.1) (hρ : ∀ i, (ρ i).Laws) (hC : Ch.Laws)
    (hrd : ∀ a, rd₀ a = ocut R c₀ (V.reader a)) (hR : W.ReaderLaws rd₀) (hrb : ∀ a, R.OBimod laws (V.reader a))
    (hri : ∀ a, ocomp laws (V.reader a) (V.reader a) = V.reader a) (hra : ∀ a, oadj laws (V.reader a) = V.reader a)
    (snake : R.Snake) (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀) (hc₀s : R.star c₀ = c₀)
    (hpass : ∀ a, ocut R c₀ (V.reader a) = rcut laws c₀ (V.reader a))
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd₀ a) ≠ 0 → W.reach rd₀ a e ≠ none)
    (hT : AtomTransport V Ch)
    (hAL : ∀ i, ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i).ActionLaws) {M : ℕ}
    (eι : AtomsBelow W c₀ ≃ Fin M) (i₀ : AtomsBelow W c₀) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (code : Cl → ℕ) (hcode : Function.Injective code) {d : ℕ} (hd : 0 < d)
    (xs : (b : Fin V.pieces) → ℕ → (phaseAction V Ch c₀).St [b]) :
    ∃ K : ℕ, ∀ (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (k : ℕ) (labs : List (List (ℕ × ℕ))), labs.length ≤ 1 →
      ∀ Dn : ∀ k, ((atomFamily V Ch c₀ hW hsplit hclose ρ hρ).F i₀).NMor [] (pfx a k),
      PhaseWire.ElemLaws (phaseWire V Ch c₀) (PhaseFamily.combStaticAt (phaseWire V Ch c₀)
        (atomFamily V Ch c₀ hW hsplit hclose ρ hρ) ((phaseWire V Ch c₀).sXs (d := d) xs)
        ((phaseWire V Ch c₀).sPi (d := d) xs)
        (phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass)
        (atomFamily_laws hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s hpass hreach hT)
        (phaseWire_laws hW hC)
        (phaseWire_cutLaws_cut hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s)
        (fun _ _ _ _ _ _ => trivial) hAL labs (k + 1) i₀ code hcode) a cl Dn xs →
      (PhaseFamily.combFoldPAt (phaseWire V Ch c₀) (atomFamily V Ch c₀ hW hsplit hclose ρ hρ)
          ((phaseWire V Ch c₀).sXs (d := d) xs) ((phaseWire V Ch c₀).sPi (d := d) xs) eι i₀
          K).run
          (((List.range (k + 1)).map fun i => ((a i).val, code (cl i))), labs) =
        [(PhaseFamily.combTreeK (PhaseFamily.combStaticAt (phaseWire V Ch c₀)
          (atomFamily V Ch c₀ hW hsplit hclose ρ hρ)
          ((phaseWire V Ch c₀).sXs (d := d) xs) ((phaseWire V Ch c₀).sPi (d := d) xs)
          (phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass)
          (atomFamily_laws hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s hpass hreach hT)
          (phaseWire_laws hW hC)
          (phaseWire_cutLaws_cut hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s)
          (fun _ _ _ _ _ _ => trivial) hAL labs (k + 1) i₀ code hcode) a cl (k + 1)).eval R.conj
            (Fintype.card R.Reg) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)] := by
  have hrb₀ : ∀ a, R.OBimod laws (rd₀ a) := fun a => by rw [hrd a]; exact obimod_cutReaders hc₀ hrb a
  have hri₀ : ∀ a, ocomp laws (rd₀ a) (rd₀ a) = rd₀ a := fun a => by
    rw [hrd a]; exact cutReaders_idem hc₀ hc₀i hrb hri a
  have hΘ : ∀ (e : W.Atom), R.prod e.1 c₀ = e.1 → ∀ U : List (Fin V.pieces),
      ocut R e.1 (readerWord laws rd₀ U) = ocut R e.1 (readerWord laws V.reader U) := fun e he U => by
    rw [show rd₀ = cutReaders R c₀ V.reader from funext hrd]
    exact ocut_readerWord_cutReaders hc₀ hc₀i hrb hpass he U
  obtain ⟨Eπ, Fπ, γπ, δπ, hEπ, hγπ, hPi⟩ := exists_phaseWire_sPi_geom (d := d) hW hC hrb₀ snake xs
  exact PhaseWire.exists_combFoldPAt_run_of_laws (phaseWire V Ch c₀)
    (atomFamily V Ch c₀ hW hsplit hclose ρ hρ) _ _ eι i₀
    (phaseAction_laws hW hC hrd hrb hri snake hc₀ hc₀i hc₀s hpass)
    (atomFamily_laws hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s hpass hreach hT)
    (phaseWire_laws hW hC) (phaseWire_cutLaws_cut hW hsplit hclose ρ hρ hC hrd hR hrb hri hra snake hc₀ hc₀i hc₀s)
    (fun _ _ _ _ _ _ => trivial) hAL
    (phaseWire_openEndLaws hW hsplit hclose ρ hρ hC hR hrb₀ hri₀ snake
      (prod_leftSupp_of_reach_ne hW hC snake hR hrb₀) (fun a e _ hne => hreach a e hne) hΘ i₀)
    code hcode hd (fun x => Finset.le_sup (f := R.letterDim) (Finset.mem_univ x)) hEπ hγπ hPi xs
    (fun x => Finset.le_sup (f := V.spin) (Finset.mem_univ x))

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
