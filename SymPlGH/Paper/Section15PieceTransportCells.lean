module

public import SymPlGH.Paper.Section15CutsAtCells
public import SymPlGH.Paper.Section15PieceTransportClauses

/-!
# Lemma 15.72 at the cells: the realisable central projections lie in `𝒞`

At every cell of every support pair of a two-power cyclic presentation of finite type (with conjugation roots), at
every record frame, the realisable central projections are scalars of the whole lifts of the cell: the projection
rule on the words of wire letters for the maps realised at the bend datum gives the equality of their two actions on
every vacuum (`bendAdjoin_lifts_scalar_of_avail`). So the hypothesis of `lemma_15_72_core` that the realisable
projections lie in `𝒞` holds at the cells, and there (`lemma_15_72_at_cells`), at every corner `c₀` read as `1` and
every member `e` below it, for the slot pieces cut by `e` with their end projections among the realisable projections
under `e`:

* every realisable central projection, and every realisable projection under `e`, lies in `𝒞`;
* (i) from a left cut to a right cut: for a cut `e₀` below the left end projection there is a cut `ẽ` below the right
  end projection with `e₀ Y = Y ẽ ≠ 0`;
* (iii) every realisable projection under `e` is the sum of the cuts below it, and distinct cuts are orthogonal.

`left_to_right_of_reach` is (i) for pieces on any number of letters, from the reach of the live cuts.

Paper: Lemma 15.72.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Paper.Section15 (PieceSupports)

open CategoryTheory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts

section Abstract

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- **Lemma 15.72(i) from the reach**, for pieces on any number of letters: when every live cut reaches a cut, the
end projections are realisable and the realisable projections lie in `𝒞`, every cut `e ≤ sp'` below the left end
projection has a cut `ẽ ≤ sp` below the right end projection with `e Y = Y ẽ ≠ 0`. -/
theorem left_to_right_of_reach (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    {Av : (R.Reg → L.K) → Prop} (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
    (hAvS : ∀ z, Av z → W.Scalar z) {Q' Q : Fin p → R.Reg → L.K}
    (hS : ∀ a, PieceSupports laws Av (rd a) (Q' a) (Q a)) (a : Fin p) (e : W.Atom) (he : R.prod (Q' a) e.1 = e.1) :
    ∃ e' : W.Atom, R.prod (Q a) e'.1 = e'.1 ∧ ocut R e.1 (rd a) = rcut laws e'.1 (rd a) ∧
      rcut laws e'.1 (rd a) ≠ 0 := by
  have hl : ocut R e.1 (rd a) ≠ 0 :=
    fun h0 => e.2.2.2.2.1 ((hS a).left_faithful e.1 e.2.1.1 e.2.2.2.1
      (by rw [R.prod_comm_of_central e.2.1.1]; exact he) h0)
  obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.mp (hreach a e hl)
  obtain ⟨-, heq⟩ := W.reach_some he'
  have hne : rcut laws e'.1 (rd a) ≠ 0 := heq ▸ hl
  refine ⟨e', ?_, heq, hne⟩
  obtain ⟨hQc, hQQ⟩ := hAv (Q a) (hS a).right_avail
  rcases Section15.atom_prod_eq_or (hAvS _ (hS a).right_avail) (star_eq_of_centralIdem laws hQc hQQ) hQQ e'.2
    with h | h
  · exact h
  · exfalso
    apply hne
    rw [← (hS a).right_fix, rcut_rcut hQc e'.2.1.1, h, rcut_zero_left]

end Abstract

section Cells

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}

set_option quotPrecheck false

set_option hygiene false in
local notation "Ib" => X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws

set_option hygiene false in
local notation "Wb" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
  (X.fusedWireSys E.srt E.rs E.readerL false)

set_option hygiene false in
local notation "hWb" => RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
  (X.fusedWire_lawsSys E.srt E.rs E.readerL false)

set_option hygiene false in
local notation "Rb" => (Ib).datum.adjoinWire (Wb)

set_option hygiene false in
local notation "lawsb" => adjoinWire_laws (Ib).laws (hWb)

set_option hygiene false in
local notation "rdW" => RecordDatum.wireSmReader (Wb) (Ib).laws

set_option hygiene false in
local notation "hbW" => RecordDatum.wemb_smBase_smSlotPiece (R := (Ib).datum)

set_option hygiene false in
local notation "hιW" => RecordDatum.heq_wireSmReader_smSlotPiece (Ib).laws (hWb)

set_option hygiene false in
local notation "EXE" => FrobNewCodes.Placement.bentExterior R' X E (Cw := B.Cw) B.Fl B.hH B.bp B.ξ (rdW) B.hfl e
  (tyM e he) (B.cornerType hc)

set_option hygiene false in
local notation "SCE" => RNatCell.slotCharts Np R' X E (Ib).datum.smSlotPiece (hbW) (hιW) e ((EXE).cut e).charts

set_option hygiene false in
local notation "ChUE" => (((EXE).toLocalActions.charts.restrict (Ib).datum.smSlotPiece).congrBase (hbW) (hιW))

set_option hygiene false in
local notation "WL" => WireCell.lifts B.Cw

set_option hygiene false in
local notation "RD" => wireCornerReaders (Ib) (Wb) (hWb) e

set_option hygiene false in
local notation "AvB" => FrobNewCodes.Placement.bendAvail R' Np cell.xfer cell.roots C cell.conj cell.keep X E

set_option maxHeartbeats 20000000 in
/-- **Lemma 15.72 at the cells**: at every cell and record frame there are cell premises and a member relation below
the corners such that, at every corner `c₀` read as `1` and every member `e` below it, the slot pieces cut by `e` have
their end projections among the realisable projections under `e`; every realisable central projection, and every
realisable projection under `e`, lies in `𝒞` (the scalars of the whole lifts of the cell); (i) every cut below the
left end projection of a cut piece has a cut below its right end projection with `e₀ Y = Y ẽ ≠ 0`; and (iii) every
realisable projection under `e` is the sum of the cuts below it, distinct cuts being orthogonal. -/
theorem lemma_15_72_at_cells :
  ∀ (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
    ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np →
      ∀ {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
        (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
          (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
        (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
        (_hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)
        (_hown : cell.OwnReadersAt Np R' X E)
        (_hrank : ∀ (t : N.τ) (j : Fin 2), HEq t (RNatSort.comp j) → Cd.rank (Sum.inr t) ≠ 0)
        (_hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd cell.O R').K)
        (_hO : MatOverL X.L cell.O.res.ι)
        (_hR : MatOverL X.L R'.ι) (_hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
        (_hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
          ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
        (_hsupp : X.SupportRecord pair),
        ∃ (B : RNatCell.BentCellPremises cell Np R' X E) (Mb : _ → _ → Prop), RNatCell.MemberLaws R' X E Mb ∧
          ∀ c₀ (_hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC)
              (Set.range wemb)).IsAtom c₀), ∑ i, (Rb).reading i * c₀ i = 1 →
            ∀ (e : (Rb).Reg → (Ib).L.K), Mb c₀ e →
              ∃ Q' Q : Fin (Ib).datum.slotPieces → (Rb).Reg → (Ib).L.K,
                (∀ a, PieceSupports (lawsb) (underPlace (Rb) (AvB) e) ((RD) a) (Q' a) (Q a)) ∧
                -- the realisable central projections lie in `𝒞`
                (∀ z, (AvB) z → (WL).Scalar z) ∧
                (∀ z, underPlace (Rb) (AvB) e z → (WL).Scalar z) ∧
                -- (i)
                (∀ (a : Fin (Ib).datum.slotPieces) (e₀ : (WL).Atom), (Rb).prod (Q' a) e₀.1 = e₀.1 →
                  ∃ e' : (WL).Atom, (Rb).prod (Q a) e'.1 = e'.1 ∧
                    ocut (Rb) e₀.1 ((RD) a) = rcut (lawsb) e'.1 ((RD) a) ∧ rcut (lawsb) e'.1 ((RD) a) ≠ 0) ∧
                -- (iii)
                (∀ k, underPlace (Rb) (AvB) e k →
                  ∃ T : Finset {e₀ : (WL).Atom // (Rb).prod e₀.1 k = e₀.1}, k = ∑ e₀ ∈ T, e₀.1.1) ∧
                (∀ e₀ e₁ : (WL).Atom, e₀ ≠ e₁ → (Rb).prod e₀.1 e₁.1 = 0) := by
  intro C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E rd hδ hown hrank hK hO hR hE hav hsupp
  obtain ⟨B, Mb, hMb, hV, hT, hCR, -, -, -, -, hCS, hP, hw, -⟩ :=
    rnatBentCellsMem C hs finite roots pair S cell N Np hN R' X E rd hδ hown hrank hK hO hR hE hav hsupp
  refine ⟨B, Mb, hMb, fun c₀ hc hζ e he => ?_⟩
  obtain ⟨tyM, ⟨Pt⟩⟩ := hP c₀ hc hζ
  obtain ⟨-, -, h3, -, -⟩ := RNatCell.BentCornerPartsMem.charts_facts rd hδ hav hsupp Pt hMb hV he (hT c₀ e he)
  have hcC : (Rb).IsCentral e := hMb.central c₀ e he
  have hcc : (Rb).prod e e = e := hMb.idem c₀ e he
  have hAvC : ∀ z, AvB z → (Rb).IsCentral z ∧ (Rb).prod z z = z := fun z hz =>
    FrobNewCodes.Placement.bendAvail_centralIdem hz
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hPr := Np.bendAdjoin_rootPieces R' cell.xfer cell.roots C cell.conj cell.keep X E rd hδ hsupp false hwire
  have hAvS : ∀ z, AvB z → (WL).Scalar z := fun z hz =>
    FrobNewCodes.Placement.bendAdjoin_lifts_scalar_of_avail R' Np cell.xfer cell.roots C cell.conj cell.keep X E rd
      hPr B.hC B.Fl hw B.hreal hz
  have hS0 : ∀ a, ∃ Q' Q, PieceSupports (lawsb) (AvB) (rdW ((Ib).datum.smSlotPiece a)) Q' Q := fun a =>
    SymPlGH.Paper.Section15.exists_slotPieceSupports rd hδ hav hsupp ((Ib).datum.smSlotPiece a)
  choose Q'₀ Q₀ hQ using hS0
  have hS1 : ∀ a, PieceSupports (lawsb) (AvB) (wireSlotReader (Wb) (lawsb) a) (Q'₀ a) (Q₀ a) :=
    pieceSupports_congr (rd₁ := fun a => rdW ((Ib).datum.smSlotPiece a)) (hbW) (hιW) hQ
  have hSc : ∀ a, PieceSupports (lawsb) (underPlace (Rb) (AvB) e) ((RD) a)
      ((Rb).prod e (Q'₀ a)) ((Rb).prod e (Q₀ a)) := fun a =>
    pieceSupports_underPlace hcC hcc hAvC (hCR c₀ e he a) (hS1 a)
  have hAvCe := underPlace_centralIdem (lawsb) hcC hcc hAvC
  have hAvSe := underPlace_scalar (hCS c₀ e he).1 hAvS
  refine ⟨fun a => (Rb).prod e (Q'₀ a), fun a => (Rb).prod e (Q₀ a), hSc, hAvS, hAvSe,
    fun a e₀ he₀ => left_to_right_of_reach h3 hAvCe hAvSe hSc a e₀ he₀, fun k hk => ?_,
    fun e₀ e₁ h => atom_prod_eq_zero_of_ne h⟩
  obtain ⟨hkc, hkk⟩ := hAvCe k hk
  exact exists_sum_atomsBelow (hAvSe k hk) (star_eq_of_centralIdem (lawsb) hkc hkk) hkk

end Cells

end SymPlGH.Paper.Section15Steps
