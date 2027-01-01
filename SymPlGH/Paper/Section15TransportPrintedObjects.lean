module

public import SymPlGH.Paper.Section15TransportUniquePrinted
public import SymPlGH.Paper.Section15StepsStringAlgebraPrinted
public import SymPlGH.Evaluation.Odd.Record.EntryRouteClass
public import SymPlGH.Evaluation.Odd.Record.CarriesActualCut

/-!
# Lemma 15.75 (T2a) and (T2e) at the lifts and charts of the route

Lemma 15.75 states the transport along a string at a cut `e` under a minimal realisable central projection. The route
(Lemma 15.17 and Theorem 15.20) constructs, at every atom `c₀` of the scalars read as one and every class corner `c` below
it, the whole lifts of the cell (`WireCell.lifts`) and the charts of the slot pieces at the readers of the pieces cut
by `c` (`wireCornerReaders`), with their laws; the snake identities are those of the datum of the inputs with the wire
adjoined. So the clauses (T2a) and (T2e) hold at these objects with no hypothesis on them.

* `printedCorner_snake`, `printedCorner_readers`: the snake identities of the wire datum, and the laws of the readers
  cut by a class corner.
* `printedCorner_exists`: whole lifts and charts at the readers cut by a class corner with all their laws exist.
* `PrintedRouteInputs`: the inputs of the route with the uncut charts of the corners, over which the lifts are actual.
* `printedCorner_realisable`: the transport at the charts of a class corner keeps the realisable maps.
* `lemma_15_75_T2a_printed_cut`: Lemma 15.75 (T2a) at the lifts and charts of the route.
* `lemma_15_75_T2e_printed_cut`: Lemma 15.75 (T2e) at the lifts and charts of the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron WordSiteIdx sgn)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  {I : OddRecordInputs D period} {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a}

set_option hygiene false in
local notation "RA" => I.datum.adjoinWire A.W

set_option hygiene false in
local notation "lawsA" => adjoinWire_laws I.laws A.hW

set_option hygiene false in
local notation "WA" => WireCell.lifts A.C

set_option hygiene false in
local notation "rdc" => wireCornerReaders I A.W A.hW c

set_option hygiene false in
local notation "KC" => (A.corner c₀ hc₀ hζ c h).Ch

set_option hygiene false in
local notation "VA" => wireSlotShared A.W lawsA spin spin_pos par bc bs bcoeff

set_option hygiene false in
local notation "rdV" => cutReaders (RA) c (VA).reader

set_option hygiene false in
local notation "KV" => (show (WA).LocalCharts (rdV) from KC)

/-- **The snake identities of the wire datum of the route**: those of the datum of the inputs, kept by the bends and
by the wire. -/
theorem printedCorner_snake (A : EntryRouteClassInputs I hatoms) : (RA).Snake :=
  adjoinWire_snake (bendDatum_snake _ _ I.snake) A.hW

/-- **The readers of the pieces cut by a class corner** are bimodule maps, idempotent and self-adjoint: the readers of
the pieces are (Lemma 15.17), and the class corner is a central self-adjoint idempotent. -/
theorem printedCorner_readers (A : EntryRouteClassInputs I hatoms) {c₀ c : (RA).Reg → I.L.K} (h : A.cls c₀ c) :
    (∀ a, (RA).OBimod (lawsA) (rdc a)) ∧ (∀ a, ocomp (lawsA) (rdc a) (rdc a) = rdc a) ∧
      (∀ a, oadj (lawsA) (rdc a) = rdc a) :=
  have hrb : ∀ a, (RA).OBimod (lawsA) (wireSlotReader A.W (lawsA) a) := fun _ => obimod_readerOfSlot _ _
  ⟨obimod_cutReaders (A.cls_central h) hrb, cutReaders_idem (A.cls_central h) (A.cls_idem h) hrb
      (fun _ => readerOfSlot_idem _ _),
    cutReaders_adj (A.cls_central h) hrb (A.cls_star h) (fun _ => oadj_readerOfSlot _ _)⟩

/-- **The lifts and charts of the route exist with their laws** (Lemmas 15.16 and 15.17 and Theorem 15.20): at every atom `c₀`
of the scalars of the whole lifts passing the embedded letters, read as one, and every class corner `c` below it,
there are whole lifts and charts of the pieces at the readers cut by `c` with the laws of the lifts, of the charts and
the projection rule, and the cups and caps of the datum satisfy the snake identities. -/
theorem printedCorner_exists (A : EntryRouteClassInputs I hatoms) {c₀ : (RA).Reg → I.L.K}
    (hc₀ : ((WA).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (RA).reading i * c₀ i = 1) {c : (RA).Reg → I.L.K} (h : A.cls c₀ c) :
    ∃ (W : (RA).WholeLifts (lawsA)) (Ch : W.LocalCharts (rdc)),
      W.Laws ∧ Ch.Laws ∧ (RA).Snake ∧ W.ReaderLaws (rdc) :=
  ⟨WA, KC, WireCell.lifts_laws A.hC, (A.corner c₀ hc₀ hζ c h).hCh, printedCorner_snake A,
    (A.corner c₀ hc₀ hζ c h).hR⟩

/-- **Every cut below the root cut of an atom lies below a class corner with lifts and charts** (Lemmas 15.17 and
15.24): at an atom `c₀` read as one, every atom `e` of the scalars of the whole lifts below `h c₀` lies below a class
corner `c`, at whose cut readers there are whole lifts and charts with all their laws. -/
theorem printedCorner_exists_above (A : EntryRouteClassInputs I hatoms) {c₀ : (RA).Reg → I.L.K}
    (hc₀ : ((WA).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (RA).reading i * c₀ i = 1) (e : (WA).Atom)
    (he : (RA).prod e.1 ((RA).prod (RA).root c₀) = e.1) :
    ∃ c, A.cls c₀ c ∧ (RA).prod e.1 c = e.1 ∧
      ∃ (W : (RA).WholeLifts (lawsA)) (Ch : W.LocalCharts (rdc)),
        W.Laws ∧ Ch.Laws ∧ (RA).Snake ∧ W.ReaderLaws (rdc) := by
  obtain ⟨c, h, hec⟩ := A.cls_cover_root c₀ hc₀ hζ e he
  exact ⟨c, h, hec, printedCorner_exists A hc₀ hζ h⟩

/-- **The inputs of the route with the uncut charts of the corners** (Lemma 15.17 and Theorem 15.20): the inputs of the route
at the class corners, with, at every class corner, charts of the uncut readers of the pieces with the whole types of
the charts of the corner, over which the whole lifts are actual with the leg generators of the corner: the charts of
the corner are those charts cut by the corner, and the realisable maps are those made from these generators. -/
structure PrintedRouteInputs (I : OddRecordInputs D period)
    (hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a) extends EntryRouteClassInputs I hatoms where
  uncut : ∀ (c₀ : (I.datum.adjoinWire W).Reg → I.L.K)
    (hc₀ : ((WireCell.lifts C).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (I.datum.adjoinWire W).reading i * c₀ i = 1) (c : (I.datum.adjoinWire W).Reg → I.L.K)
    (h : cls c₀ c),
    ∃ ChU : (WireCell.lifts C).LocalCharts (wireSlotReader W (adjoinWire_laws I.laws hW)),
      (∀ a, (corner c₀ hc₀ hζ c h).Ch.ty a = ChU.ty a) ∧
        (WireCell.lifts C).Actual (corner c₀ hc₀ hζ c h).CL (corner c₀ hc₀ hζ c h).X ChU

/-- **The transport at the charts of a class corner keeps the realisable maps** (Lemmas 15.17 and 15.75): along a
string from `e` to `k`, the transport of a map in the span of the actual neutral diagrams at `e` lies in that span at
`k`, the actual diagrams being made from the leg generators of the corner. -/
theorem printedCorner_realisable (A : PrintedRouteInputs I hatoms) {c₀ : (RA).Reg → I.L.K}
    (hc₀ : ((WA).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (RA).reading i * c₀ i = 1) {c : (RA).Reg → I.L.K} (h : A.cls c₀ c)
    {Lw : List (Fin I.datum.slotPieces)} {e k : (WA).Atom} (hek : (WA).trm (rdc) e Lw = some k)
    {U U' : List (WA).T} {g : (RA).OMap ((WA).wword U) ((WA).wword U')}
    (hg : g ∈ (WA).actSpan (A.corner c₀ hc₀ hζ c h).CL (A.corner c₀ hc₀ hζ c h).X e.1 U U') :
    tpAlong (KC) Lw g ∈ (WA).actSpan (A.corner c₀ hc₀ hζ c h).CL (A.corner c₀ hc₀ hζ c h).X k.1 U U' := by
  obtain ⟨ChU, hty, hAU⟩ := A.uncut c₀ hc₀ hζ c h
  obtain ⟨hrd, hri, hra⟩ := printedCorner_readers A.toEntryRouteClassInputs h
  have hC := (A.corner c₀ hc₀ hζ c h).hCh
  have hW := WireCell.lifts_laws A.hC
  have snake := printedCorner_snake A.toEntryRouteClassInputs
  have hR := (A.corner c₀ hc₀ hζ c h).hR
  obtain ⟨hEq, -⟩ := transport_along_string_core hC hW snake hR hrd hri hra hek
  have hrdb : ∀ a, (RA).OBimod (lawsA) (wireSlotReader A.W (lawsA) a) := fun _ => obimod_readerOfSlot _ _
  have hrdadj : ∀ a, oadj (lawsA) (wireSlotReader A.W (lawsA) a) = wireSlotReader A.W (lawsA) a :=
    fun _ => oadj_readerOfSlot _ _
  have hcC := A.cls_central h
  have hcc := A.cls_idem h
  have hcs := A.cls_star h
  have hcS := A.cls_scalar h
  have hcR := A.cls_readers h
  have hpassC : ∀ a, ocut (RA) c (rdc a) = rcut (lawsA) c (rdc a) := fun a => by
    show ocut (RA) c (ocut (RA) c (wireSlotReader A.W (lawsA) a)) =
      rcut (lawsA) c (ocut (RA) c (wireSlotReader A.W (lawsA) a))
    rw [rcut_ocut (lawsA) hcC, ← hcR a, ocut_ocut (lawsA), hcc]
  have hle : ((WA).actSpan (A.corner c₀ hc₀ hζ c h).CL (A.corner c₀ hc₀ hζ c h).X e.1 U U').map
      ((WA).transportPathInvL (KC) Lw U U') ≤
      (WA).actSpan (A.corner c₀ hc₀ hζ c h).CL (A.corner c₀ hc₀ hζ c h).X k.1 U U' := by
    unfold actSpan
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨g', hg', rfl⟩
    apply Submodule.subset_span
    have hneu : (WA).NeutralMap ((WA).transportPathInv (KC) Lw g') := by
      obtain ⟨hN, T, -, -, hT⟩ := hg'
      subst hT
      exact (hEq _ ⟨hN, ocut_ocut_atom e T⟩).1.1
    cases Lw with
    | nil =>
      obtain rfl : e = k := Option.some.inj hek
      exact hg'
    | cons a Lw =>
      exact transportPathInv_mem_actDiag_cut (hc := hcC) (hcR := hcR) (hcc := hcc) (hcs := hcs) (hrdb := hrdb)
        (hW := hW) hcS (KC) ChU hty hAU hrdadj (a :: Lw) hek
        (trm_le_of_passes hcS hcs hcc hpassC hek (prod_eq_of_trm_cutReaders hcS hcs hcc hek)) hg' hneu
  exact hle (Submodule.mem_map_of_mem hg)

/-- **Lemma 15.75 (T2a)** at the lifts and charts of the route, at the readers of the pieces cut by a class corner `c`:
let `e T₁ = T₁ k ≠ 0`. For every map `g` of the lifts from `X♮` to `X′♮` cut by `e`, the transport `tp_{T₁}(g)` is a
map of the lifts cut by `k` with `R_{X′,T₁}(g ⊗ 1) = (1 ⊗ tp_{T₁}(g)) R_{X,T₁}`; it is the only map of bimodules from
`k X♮` to `k X′♮` with this equation on `e X♮ ⊗ T₁`; and it is realisable when `g` is, realisable meaning made from
the leg generators of the corner. -/
theorem lemma_15_75_T2a_printed_cut (A : PrintedRouteInputs I hatoms) {c₀ : (RA).Reg → I.L.K}
    (hc₀ : ((WA).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (RA).reading i * c₀ i = 1) {c : (RA).Reg → I.L.K} (h : A.cls c₀ c)
    {Lw : List (Fin I.datum.slotPieces)} {e k : (WA).Atom} (hek : (WA).trm (rdc) e Lw = some k)
    {U U' : List (WA).T} (g : (RA).OMap ((WA).wword U) ((WA).wword U')) (hg : (WA).NeutralAt e g) :
    (WA).NeutralAt k (tpAlong (KC) Lw g) ∧
    ocomp (lawsA) ((WA).rpassWord (rdc) Lw U')
        (otensor (lawsA) g (oid (lawsA) (Lw.map (wemb ∘ I.datum.slotPieceBase)))) =
      ocomp (lawsA) (otensor (lawsA) (oid (lawsA) (Lw.map (wemb ∘ I.datum.slotPieceBase))) (tpAlong (KC) Lw g))
        ((WA).rpassWord (rdc) Lw U) ∧
    (∀ h' : (RA).OMap ((WA).wword U) ((WA).wword U'), (RA).OBimod (lawsA) h' → ocut (RA) k.1 h' = h' →
      ocomp (lawsA) h' ((WA).projWord U) = h' →
      ocut (RA) e.1 (ocomp (lawsA) ((WA).rpassWord (rdc) Lw U')
          (otensor (lawsA) g (oid (lawsA) (Lw.map (wemb ∘ I.datum.slotPieceBase))))) =
        ocut (RA) e.1 (ocomp (lawsA) (otensor (lawsA) (oid (lawsA) (Lw.map (wemb ∘ I.datum.slotPieceBase))) h')
          ((WA).rpassWord (rdc) Lw U)) →
      h' = tpAlong (KC) Lw g) ∧
    (g ∈ (WA).actSpan (A.corner c₀ hc₀ hζ c h).CL (A.corner c₀ hc₀ hζ c h).X e.1 U U' →
      tpAlong (KC) Lw g ∈ (WA).actSpan (A.corner c₀ hc₀ hζ c h).CL (A.corner c₀ hc₀ hζ c h).X k.1 U U') := by
  obtain ⟨hrd, hri, hra⟩ := printedCorner_readers A.toEntryRouteClassInputs h
  have hC := (A.corner c₀ hc₀ hζ c h).hCh
  have hW := WireCell.lifts_laws A.hC
  have snake := printedCorner_snake A.toEntryRouteClassInputs
  have hR := (A.corner c₀ hc₀ hζ c h).hR
  obtain ⟨hEq, -⟩ := transport_along_string_core hC hW snake hR hrd hri hra hek
  obtain ⟨htk, hsq, -⟩ := hEq g hg
  exact ⟨htk, hsq, fun h' hh hhk hhP heq => tpAlong_unique_bimod hC hW snake hR hrd hri hra hek hg hh hhk hhP heq,
    printedCorner_realisable A hc₀ hζ h hek⟩

/-- **Lemma 15.75 (T2e)** at the lifts and charts of the route, at the readers of the pieces cut by a class corner `c`,
with the slot pieces of the wire datum, any spins and parities, and any blocks: the coordinates at `e`, carried by the
transport, are signed coordinates at the cut reached; the factors of the letters of a string `T` live from `e` act on
`e T` together by an isomorphism `ch_T` of algebras, which keeps inner products and adjoints, from their product onto
the operators on `e T` that commute with the right action; in the coordinates at `e` this product, with its
multiplication, is the graded tensor product of the algebras `End(S_i)`, the algebra of all matrices of
`S_1 ⊗ ⋯ ⊗ S_N`, of both parities; for `T = T₁ T'`, `ω_e(1 ⊗ X) = 1 ⊗ ω(X)` in the carried coordinates, and the
closure of the letters of `T₁` from the left is the partial trace over their factors. The clauses are those of
`lemma_15_75_T2e`. -/
theorem lemma_15_75_T2e_printed_cut (A : EntryRouteClassInputs I hatoms) {c₀ : (RA).Reg → I.L.K}
    (hc₀ : ((WA).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (RA).reading i * c₀ i = 1) {c : (RA).Reg → I.L.K} (h : A.cls c₀ c)
    (spin : Fin I.datum.slotPieces → ℕ) (spin_pos : ∀ a, 0 < spin a) (par : Fin I.datum.slotPieces → ℕ → ZMod 2)
    (bc : ℕ) (bs : Fin bc → List (Fin I.datum.slotPieces)) (bcoeff : Fin bc → List ℕ → ℂ)
    (U : List (Fin (VA).pieces)) {e k : (WA).Atom} (he : (WA).trm (rdV) e U = some k)
    {ρ : (WA).AtomReading (KV).ty (VA).spin (VA).parity e} (hρ : ρ.Laws) :
    (∀ {T₁ : List (Fin (VA).pieces)} {k₁ : (WA).Atom}, (WA).trm (rdV) e T₁ = some k₁ →
      (carriedReading (KV) T₁ ρ k₁).Laws) ∧
    (((∀ x ∈ stringSourceR (KV) e U, (WA).act (KV) U x ∈ stringTargetR (lawsA) (rdV) e.1 U) ∧
      (∀ B ∈ stringTargetR (lawsA) (rdV) e.1 U, ocut (RA) e.1 ((WA).bend (KV) U B) ∈ stringSourceR (KV) e U ∧
        (WA).act (KV) U (ocut (RA) e.1 ((WA).bend (KV) U B)) = B) ∧
      (∀ x ∈ stringSourceR (KV) e U, ocut (RA) e.1 ((WA).bend (KV) U ((WA).act (KV) U x)) = x)) ∧
    ocast (RA) ((WA).wword_map_append_ty (KV).ty U U).symm rfl
      (ocut (RA) e.1 (ocomp (lawsA) (oadj (lawsA) ((WA).pathChart (KV) U))
        (ocomp (lawsA) (nestMul (lawsA) (VA).base U)
          (otensor (lawsA) ((WA).pathChart (KV) U) ((WA).pathChart (KV) U))))) =
      (Diag.wordMul (G := readingGens (KV).ty (VA).spin (VA).parity) U).phys e.1 ∧
    (∀ x ∈ stringSourceR (KV) e U, ∀ y ∈ stringSourceR (KV) e U,
      (WA).act (KV) U (ocomp (lawsA) ((Diag.wordMul (G := readingGens (KV).ty (VA).spin (VA).parity) U).phys e.1)
        (ocast (RA) (u' := (WA).wword (([] : List (Fin (VA).pieces)).map (KV).ty)) (by simp [wword])
          ((WA).wword_map_append_ty (KV).ty U U).symm (otensor (lawsA) x y))) =
        ocomp (lawsA) ((WA).act (KV) U x) ((WA).act (KV) U y)) ∧
    (ocut (RA) e.1 ((WA).unitWord (U.map (KV).ty)) ∈ stringSourceR (KV) e U ∧
      (WA).act (KV) U (ocut (RA) e.1 ((WA).unitWord (U.map (KV).ty))) = ocut (RA) e.1 (readerWord (lawsA) (rdV) U))) ∧
    ((∀ x ∈ stringSourceR (KV) e U, ∀ y ∈ stringSourceR (KV) e U,
      bendTrace (lawsA) (U.map (VA).base) (ocomp (lawsA) (oadj (lawsA) ((WA).act (KV) U x)) ((WA).act (KV) U y)) =
        ocomp (lawsA) (oadj (lawsA) x) y) ∧
      (∀ x ∈ stringSourceR (KV) e U, (WA).stateAdj (U.map (KV).ty) x ∈ stringSourceR (KV) e U ∧
        (WA).act (KV) U ((WA).stateAdj (U.map (KV).ty) x) = oadj (lawsA) ((WA).act (KV) U x)) ∧
      (∀ B ∈ stringTargetR (lawsA) (rdV) e.1 U, oadj (lawsA) B ∈ stringTargetR (lawsA) (rdV) e.1 U)) ∧
    ((∀ x ∈ stringSource (KV) e U, (WA).act (KV) U x ∈ stringTarget (lawsA) (rdV) e.1 U) ∧
      (∀ B ∈ stringTarget (lawsA) (rdV) e.1 U, ocut (RA) e.1 ((WA).bend (KV) U B) ∈ stringSource (KV) e U ∧
        (WA).act (KV) U (ocut (RA) e.1 ((WA).bend (KV) U B)) = B)) ∧
    ((∀ M₁ M₂ : SiteMatrix ℂ (pieceSites (VA).spin (VA).parity) [] U,
      opOf U (ρ.omega (U ++ U) U (cplx ((Diag.wordMul (G := readingGens (KV).ty (VA).spin (VA).parity) U).phys e.1)) *
        siteKron M₁ M₂) = opOf U M₁ * opOf U M₂) ∧
      Function.Bijective (opOf (spin := (VA).spin) (parity := (VA).parity) (𝕜 := ℂ) U)) ∧
    (∀ {T₁ M : List (Fin (VA).pieces)} {k₁ : (WA).Atom}, (WA).trm (rdV) e T₁ = some k₁ →
      ∀ {b : (RA).OMap [] ((WA).wword (M.map (KV).ty))}, (WA).NeutralAt k₁ (U := []) b →
      tpAlong (KV) T₁ (U := []) ((WA).transportPath (KV) T₁ (U := []) b) = b ∧
      (WA).NeutralAt e (U := []) ((WA).placeMidP (KV).ty T₁ M [] ((WA).transportPath (KV) T₁ (U := []) b)) ∧
      ocut (RA) e.1 ((WA).act (KV) (T₁ ++ M ++ [])
          ((WA).placeMidP (KV).ty T₁ M [] ((WA).transportPath (KV) T₁ (U := []) b))) =
        ocut (RA) e.1 (ocast (RA) (by simp) (by simp)
          (otensor (lawsA) (otensor (lawsA) (readerWord (lawsA) (rdV) T₁) ((WA).act (KV) M b))
            (readerWord (lawsA) (rdV) []))) ∧
      ρ.op (T₁ ++ M ++ []) ((WA).placeMidP (KV).ty T₁ M [] ((WA).transportPath (KV) T₁ (U := []) b)) =
        VerificationData.midOp T₁ [] M ((carriedReading (KV) T₁ ρ k₁).op M b)) ∧
    (∀ {T₁ T' : List (Fin (VA).pieces)} {k₁ : (WA).Atom}, (WA).trm (rdV) e T₁ = some k₁ →
      ∀ {x : (RA).OMap [] ((WA).wword (([] ++ T₁ ++ T').map (KV).ty))}, (WA).NeutralAt e (U := []) x →
      (WA).NeutralAt e (U := []) ((WA).midTraceP (KV).ty [] T₁ T' (ocut (RA) e.1 ((WA).unitWord (T₁.map (KV).ty))) x) ∧
      (carriedReading (KV) T₁ ρ k₁).op T'
          (tpAlong (KV) T₁ (U := [])
            ((WA).midTraceP (KV).ty [] T₁ T' (ocut (RA) e.1 ((WA).unitWord (T₁.map (KV).ty))) x)) =
        (VA).mptr [] T₁ T' (ρ.op ([] ++ T₁ ++ T') x)) :=
  have hr := printedCorner_readers A h
  lemma_15_75_T2e (V := VA) (base := (VA).base) (rd := rdV) (Ch := KV) (A.corner c₀ hc₀ hζ c h).hCh
    (WireCell.lifts_laws A.hC) (printedCorner_snake A) (A.corner c₀ hc₀ hζ c h).hR hr.1 hr.2.1 hr.2.2 U he hρ

end SymPlGH.Paper.Section15Steps
