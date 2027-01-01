module

public import SymPlGH.Paper.Section15CutsPrintedCorner
public import SymPlGH.Paper.Section15EntryFormEveryCut
public import SymPlGH.Paper.Section15CutsClassCornerTests
public import SymPlGH.Paper.Section15CutsTestStrandNat
public import SymPlGH.Paper.Section15EntryFormEveryTreeMap

/-!
# Theorem 15.20 at the cuts of `𝒞` on the route

At the inputs of the route at the class corners, for an atom `c₀` of the scalars passing the embedded letters read as
one and a cut `e` of `𝒞` under `h c₀`: an atom `a` of the scalars of the whole lifts lies below `e`, a class corner
covers `a`, and when the test strand passes the realised idempotents of the empty word the cut lies below that
corner (`EntryRouteClassInputs.cut_le_classCorner`). The corner cell of `a` gives the shared data, the corner passing the readers, the reading at `a` and the realization of the phase data at
the member of `a`; its densities at `e` come from the calculus at `e` passed by the tests (`printedCornerDensities`),
and through the realization at `e` every gated read input of the domain of the route has the form of one entry
(`EntryRouteClassInputs.entryForm_printedCut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section15Steps

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}

theorem state_density_ocast {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    {w w' : List (Fin R.letters)} (h : w = w') (t : R.OMap [] w) :
    ocomp laws (ocast R rfl h t) (oadj laws (ocast R rfl h t)) = ocast R h h (ocomp laws t (oadj laws t)) := by
  subst h; rfl

theorem costate_density_ocast {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    {w w' : List (Fin R.letters)} (h : w = w') (c : R.OMap w []) :
    ocomp laws (oadj laws (ocast R h rfl c)) (ocast R h rfl c) = ocast R h h (ocomp laws (oadj laws c) c) := by
  subst h; rfl

/-- **The form of one entry at a cut of `𝒞` on the route** (Theorem 15.20, for every cut `e` under `h`): at the inputs
of the route at the class corners, for an atom `c₀` of the scalars passing the embedded letters read as one and a cut
`e` of `𝒞` under `h c₀`, when the test strand passes the realised idempotents of the empty word, the tests have a strand passing the whole lifts and the charts
of every corner, the bends of the datum are pivotal, and the densities of the tree states and cap systems of the gated read inputs of
the domain are passed by the whole types and the tests, there are an atom `a ≤ e`, shared data, a corner passing the
readers above `a`, a lawful reading of `a`, phase data on the domain of the route, a realization of the member of `a`
and the densities at `e` from the calculus at `e`, through which every gated read input of the domain, and every input
of a tree map of top label one into the string of an input with natural letter caps, has the form of one entry at
`e`. -/
theorem EntryRouteClassInputs.entryForm_printedCut {I : OddRecordInputs D period}
    {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a} (A : EntryRouteClassInputs I hatoms)
    (hs : I.datum.Snake)
    {c₀ : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (hc₀ : ((WireCell.lifts A.C).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (I.datum.adjoinWire A.W).reading i * c₀ i = 1)
    {T : LiftTests (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW)} (Q : TestStrand T)
    (hN : TestStrand.WholeNat Q (WireCell.lifts A.C))
    (hreal : ∀ i (J : (I.datum.adjoinWire A.W).OMap [] []), A.real J →
      (I.datum.adjoinWire A.W).OBimod (adjoinWire_laws I.laws A.hW) J →
      ocomp (adjoinWire_laws I.laws A.hW) J J = J → Q.Nat i J)
    (hch : ∀ (S : VerShared (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW))
      (K : (WireCell.lifts A.C).PassingCorner S) i b, Q.Nat i (K.Ch.chart b))
    (hpiv : (I.datum.adjoinWire A.W).PivotalBends')
    (htree : ∀ x : ShapedInput (I.datum.adjoinWire A.W), wembLetterDom A.W I.laws x →
      let t := Evaluation.Odd.Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.tree x.treeLabels
      (I.datum.adjoinWire A.W).OBimod (adjoinWire_laws I.laws A.hW) (ocomp (adjoinWire_laws I.laws A.hW) t
          (oadj (adjoinWire_laws I.laws A.hW) t)) ∧
        (∀ s, (WireCell.lifts A.C).PassesMap s (ocomp (adjoinWire_laws I.laws A.hW) t
          (oadj (adjoinWire_laws I.laws A.hW) t))) ∧
        ∀ i, Q.Nat i (ocomp (adjoinWire_laws I.laws A.hW) t (oadj (adjoinWire_laws I.laws A.hW) t)))
    (hcap : ∀ x : ShapedInput (I.datum.adjoinWire A.W), wembLetterDom A.W I.laws x →
      let c := Evaluation.Odd.Record.termOf (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW) x.caps x.capLabels
      (I.datum.adjoinWire A.W).OBimod (adjoinWire_laws I.laws A.hW) (ocomp (adjoinWire_laws I.laws A.hW)
          (oadj (adjoinWire_laws I.laws A.hW) c) c) ∧
        (∀ s, (WireCell.lifts A.C).PassesMap s (ocomp (adjoinWire_laws I.laws A.hW)
          (oadj (adjoinWire_laws I.laws A.hW) c) c)) ∧
        ∀ i, Q.Nat i (ocomp (adjoinWire_laws I.laws A.hW) (oadj (adjoinWire_laws I.laws A.hW) c) c))
    {e : (I.datum.adjoinWire A.W).Reg → I.L.K}
    (he : IsPrintedCutUnder (WireCell.lifts A.C) T
      ((I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀) e)
    {d : ℕ} (code : (I.datum.adjoinWire A.W).Perms ↪ Fin d) :
    ∃ (a : (WireCell.lifts A.C).Atom) (hae : (I.datum.adjoinWire A.W).prod a.1 e = a.1)
      (S : VerShared (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW))
      (K : (WireCell.lifts A.C).PassingCorner S) (hK : (I.datum.adjoinWire A.W).prod a.1 K.c = a.1)
      (hec : (I.datum.adjoinWire A.W).prod e K.c = e)
      (ρ : (WireCell.lifts A.C).AtomReading K.Ch.ty S.spin S.parity a) (hρ : ρ.Laws)
      (P : PhaseRecipe (I.datum.adjoinWire A.W) (adjoinWire_laws I.laws A.hW))
      (Rl : (atomMember S K.Ch K.c (WireCell.lifts_laws A.hC)
          ((WireCell.lifts A.C).split (WireCell.lifts_laws A.hC)
            fun a h => (wire_atom_split I A.W A.hW hatoms a h).1) a hK ρ hρ).Realizes P
        ((I.datum.adjoinWire A.W).recordTreeEncodingV (adjoinWire_laws I.laws A.hW) P code code.injective
          (I.datum.adjoinWire A.W).slotAct))
      (hD : CutDensities (printedTestCutDescent (WireCell.lifts_laws A.hC) hN
        (fun a h => (wire_atom_split I A.W A.hW hatoms a h).1) S K.Ch K.c he.1 hec
        ((WireCell.lifts A.C).split (WireCell.lifts_laws A.hC) fun a h => (wire_atom_split I A.W A.hW hatoms a h).1)
        a hK ρ hρ hae) Rl),
      P.dom = wembLetterDom A.W I.laws ∧
        (∀ x : ShapedInput (I.datum.adjoinWire A.W), x.gate → x.IsRead → P.dom x →
          EntryFormAt (PhaseComp.Realizes.toCut _ Rl hD) x) ∧
        ∀ (x₀ : ShapedInput I.datum), I.datum.LetterCapInput I.laws x₀ →
        ∀ (t₀ : Expr I.datum.signature [] x₀.word) (ht₀ : Bend.IsFlatTreeState t₀)
          (ℓ : Expr.Labels I.datum.Perms I.datum.readerCount (Bend.readAll t₀)),
          I.datum.topLabel (Bend.readAll t₀) ℓ = 1 →
          EntryFormAt (PhaseComp.Realizes.toCut _ Rl hD) (treeMapInput A.W x₀ t₀ ht₀ ℓ) := by
  classical
  have : Fintype (WireCell.lifts A.C).Atom := have := (WireCell.lifts A.C).finite_atom; Fintype.ofFinite _
  have hW := WireCell.lifts_laws A.hC
  obtain ⟨a, hae⟩ := exists_atom_le_printedCut he.1
  have ha : (I.datum.adjoinWire A.W).prod a.1
      ((I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀) = a.1 := by
    have hk : (I.datum.adjoinWire A.W).prod e
        ((I.datum.adjoinWire A.W).prod (I.datum.adjoinWire A.W).root c₀) = e :=
      (prod_comm_of_central he.1.1.1.1 _).trans he.2
    exact (congrArg (fun z => (I.datum.adjoinWire A.W).prod z _) hae.symm).trans
      (((I.datum.adjoinWire A.W).prod_assoc (adjoinWire_laws I.laws A.hW) _ _ _).trans
        ((congrArg _ hk).trans hae))
  obtain ⟨c, hcl, hce⟩ := A.cls_cover_root c₀ hc₀ hζ a ha
  have hec : (I.datum.adjoinWire A.W).prod e c = e := A.cut_le_classCorner Q hreal hc₀ he hcl a hae hce
  let CD := (A.nonempty_cornerData hc₀ hζ hcl).some
  let K := (A.corner c₀ hc₀ hζ c hcl).cornerCell (A.cls_central hcl) (A.cls_idem hcl) (A.cls_star hcl)
    (A.cls_readers hcl) (A.cls_closed hcl) CD.par CD.ρT CD.hρT CD.T CD.hS a hce
  obtain ⟨P, Rl, -, h1, -, -, -, h5⟩ := exists_atomPhaseData_table K.hcl K.top K.finite K.hX K.hA hW
    ((WireCell.lifts A.C).split hW fun a h => (wire_atom_split I A.W A.hW hatoms a h).1)
    K.T K.hρT a K.hK (K.hFb a K.hK) (fun b _ => K.hTS b) K.ha (K.hden a K.hK) (fun _ => True) code
  have hsW := adjoinWire_snake hs A.hW
  have hinD : ∀ x, Rl.inputs x → wembLetterDom A.W I.laws x := fun x hx => h1 ▸ Rl.inputs_dom x hx
  have hD := printedCornerDensities hW hN (fun a h => (wire_atom_split I A.W A.hW hatoms a h).1) K.K hsW he.1 hec
    ((WireCell.lifts A.C).split hW fun a h => (wire_atom_split I A.W A.hW hatoms a h).1) a K.hK (K.ρT a)
    (K.hρT a (K.hFb a K.hK)) hae (hch K.S K.K)
    (fun i => TestStrand.nat_pieceReader i hpiv hsW hW K.K.hCh K.K.obimod_rd (hN.cup i) (hch K.S K.K i) (hN.unit i)) Rl
    (fun x hx => by
      obtain ⟨hX, hP, hNt⟩ := htree x (hinD x hx)
      simp only
      rw [state_density_ocast]
      exact ⟨obimod_ocast _ _ hX, fun s => passes_ocast _ _ (hP s), fun i => TestStrand.nat_ocast i _ _ (hNt i)⟩)
    (fun x hx => by
      obtain ⟨hX, hP, hNt⟩ := hcap x (hinD x hx)
      simp only
      rw [costate_density_ocast]
      exact ⟨obimod_ocast _ _ hX, fun s => passes_ocast _ _ (hP s), fun i => TestStrand.nat_ocast i _ _ (hNt i)⟩)
  have hf : ∀ x : ShapedInput (I.datum.adjoinWire A.W), x.gate → x.IsRead → P.dom x →
      EntryFormAt (PhaseComp.Realizes.toCut _ Rl hD) x :=
    fun x hg hr hd => entryFormAt_of_inputs _ x (h5 x hg hr (h1 ▸ hd) trivial)
  exact ⟨a, hae, K.S, K.K, K.hK, hec, K.ρT a, K.hρT a (K.hFb a K.hK), P, Rl, hD, h1, hf,
    fun x₀ hx₀ t₀ ht₀ ℓ hℓ => hf _ (treeMapInput_gate A.W x₀ t₀ ht₀ ℓ hℓ) (treeMapInput_isRead A.W x₀ t₀ ht₀ ℓ)
      (h1 ▸ treeMapInput_dom A.W x₀ t₀ ht₀ ℓ hx₀)⟩

end SymPlGH.Paper.EntryForm
