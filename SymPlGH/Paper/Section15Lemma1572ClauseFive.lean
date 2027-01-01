module

public import SymPlGH.Paper.Section15CutsPrintedStrings
public import SymPlGH.Paper.Section15PiecesPrintedFamily
public import SymPlGH.Paper.Section15Lemma1572ClauseFour
public import SymPlGH.Paper.Section15BundlesNonempty
public import SymPlGH.Paper.Section15PiecesStringRight1572
public import SymPlGH.Paper.Section15PiecesPassages1572
public import SymPlGH.Paper.Section15PiecesDual1572

/-!
# Lemma 15.72(v): the clauses (T1), (T2) and (T3) for the cuts of `𝒞`

Let the pieces carry their two end projections among the realisable central projections `Av` (closed under products,
lying in the algebra `𝒞` of the cuts, read on the lifts at all places by the tests `T`), let the tests pass the readers
of the pieces through their strand, let `k₀` be minimal realisable and let the string `T₁ = U` run from `k₀` to `k`.

* `lemma_15_72_v_record`: **Lemma 15.72(v)** at the cuts of `𝒞`: (T1) for every cut `e ≤ k₀` exactly one cut
  `ẽ ≤ k` with `e T₁ = T₁ ẽ ≠ 0`, a bijection of the cuts, and the closure of an operator of a cut piece read as a
  trace (Lemma 15.74); and for `e T₁ = T₁ ẽ` with cuts `e ≤ k₀`, `ẽ ≤ k`: (T2a) the transport of the maps of the lifts
  (Lemma 15.75), (T2e) the carried coordinates and the algebra of a string (Lemma 15.75), and (T3) the insertion of
  labelled arcs (Lemma 15.76).
* `CutAlgebra.IsCCut`, `CutAlgebra.cut_reach`, `CutAlgebra.lemma_15_74_piece`: **(T1) for one piece in an algebra
  of cuts**: for a piece `G` with the end projections `sp′`, `sp` and minimal realisable `k₀ ≤ sp′`, `k ≤ sp` with
  `k₀ G = G k`, given (15.leftright) from a cut on either side, `𝒞` carried through the piece and the faithfulness
  of the two end projections, every cut `e ≤ k₀` of `𝒞` has exactly one cut `ẽ ≤ k` with `eG = Gẽ ≠ 0`, and `e ↦ ẽ`
  is a bijection of the cuts.
* `isHermitian_of_idem_normal`: a normal idempotent matrix is self-adjoint; `centralIdem_star`: **a central
  idempotent of `𝒩` is self-adjoint**, so that the central idempotents of `𝒩` are its central projections.
* `isLeftEndProj_faithful`, `isRightEndProj_faithful`: **the end projections of a piece are faithful for every
  central idempotent**: a central idempotent `y ≤ sp′` with `yG = 0` (`y ≤ sp` with `Gy = 0`) is zero.
* `realisableCentralProj_central_idem`, `realisableCentralProj_mul`: at the family of Lemma 15.67(a), the realisable
  central projections of `𝒩` are central idempotents, and they are closed under products.

Paper: Lemma 15.72(v); Lemmas 15.74, 15.75 and 15.76.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open SymPlGH.Paper.Section15 (PieceSupports)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {T : LiftTests R laws} [Fintype W.Atom] {Q : TestStrand T} {V : VerShared R laws}
  {base : Fin V.pieces → Fin R.letters} {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}

/-- **Lemma 15.72(v)** at the cuts of `𝒞`, the lifts taken at all places: (T1) (`lemma_15_74_printedCut`); and for
cuts `e ≤ k₀`, `ẽ ≤ k` of `𝒞` with `e T₁ = T₁ ẽ`, (T2a) (`lemma_15_75_T2a_printedCut`), (T2e)
(`lemma_15_75_T2e_printedCut`) and (T3) for every nonzero product of labelled arcs fixed by the projections of its
pieces (`lemma_15_76_printedCut`). -/
theorem lemma_15_72_v_record (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake) (hb : R.StandardBends)
    (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a)
    {Av : (R.Reg → L.K) → Prop} (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
    (hmul : ∀ x y, Av x → Av y → Av (R.prod x y)) (hAvT : ∀ z, Av z → TestScalar W T z)
    {Q' Qr : Fin V.pieces → R.Reg → L.K} (hS : ∀ a, PieceSupports laws Av (rd a) (Q' a) (Qr a))
    (hn : ∀ i a, Q.Nat i (rd a))
    {k₀ k : R.Reg → L.K} (hk₀ : R.MinimalAvail Av k₀) {U : List (Fin V.pieces)}
    (hU : PieceStringRuns laws Av rd k₀ U k) :
    type_of% (lemma_15_74_printedCut (Q := Q) hCh hW snake hb hR hrd hri hra hAv hmul hAvT hS hn hk₀ hU) ∧
    ∀ {e e' : R.Reg → L.K} (he : IsPrintedCutUnder W T k₀ e) (he' : IsPrintedCutUnder W T k e')
      (heq : ocut R e (readerWord laws rd U) = rcut laws e' (readerWord laws rd U)),
      type_of% (lemma_15_75_T2a_printedCut hCh hW snake hR hrd hri hra hAv hmul (fun z hz => (hAvT z hz).1) hS
        (fun a e hne => LocalCharts.reach_live_of_chart hCh hW snake hb hR hrd a (hri a) (hra a) e hne)
        hk₀ hU he he' heq) ∧
      type_of% (lemma_15_75_T2e_printedCut hCh hW snake hR hrd hri hra hAv hmul (fun z hz => (hAvT z hz).1) hS
        (fun a e hne => LocalCharts.reach_live_of_chart hCh hW snake hb hR hrd a (hri a) (hra a) e hne)
        hk₀ hU he he' heq) ∧
      ∀ {M : List (Fin V.pieces)} (hM : M ≠ []) {s : R.OMap [] (M.map base)}
        (hA : SymPlGH.Paper.OddWeight.ArcSystem W rd s) (hΘs : ocomp laws (readerWord laws rd M) s = s),
        type_of% (lemma_15_76_printedCut_core hCh hW snake hR hrd hri hra hAv hmul (fun z hz => (hAvT z hz).1) hS
          (fun a e hne => LocalCharts.reach_live_of_chart hCh hW snake hb hR hrd a (hri a) (hra a) e hne)
          hk₀ hU he he' heq hM hA hΘs) := by
  have hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none :=
    fun a e hne => LocalCharts.reach_live_of_chart hCh hW snake hb hR hrd a (hri a) (hra a) e hne
  refine ⟨lemma_15_74_printedCut hCh hW snake hb hR hrd hri hra hAv hmul hAvT hS hn hk₀ hU,
    fun {e e'} he he' heq => ⟨?_, ?_, fun {M} hM {s} hA hΘs => ?_⟩⟩
  · exact lemma_15_75_T2a_printedCut hCh hW snake hR hrd hri hra hAv hmul (fun z hz => (hAvT z hz).1) hS hreach
      hk₀ hU he he' heq
  · exact lemma_15_75_T2e_printedCut hCh hW snake hR hrd hri hra hAv hmul (fun z hz => (hAvT z hz).1) hS hreach
      hk₀ hU he he' heq
  · exact lemma_15_76_printedCut_core hCh hW snake hR hrd hri hra hAv hmul (fun z hz => (hAvT z hz).1) hS hreach
      hk₀ hU he he' heq hM hA hΘs

/-! ### (T1) for one piece in an algebra of cuts -/

namespace CutAlgebra

variable {Z O : Type} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup O] {S : CutAlgebra Z O}

variable (S) in
/-- **A cut under `k`** for a class `Cc` of projections (the projections of `𝒞`): a nonzero element of `Cc` below `k`
with no element of `Cc` strictly between `0` and it. -/
def IsCCut (Cc : Z → Prop) (k e : Z) : Prop :=
  Cc e ∧ S.p e k = e ∧ e ≠ 0 ∧ ∀ f, Cc f → S.p f e = f → f = 0 ∨ f = e

variable (hS : S.Laws) {Cc : Z → Prop} (hC : ∀ z, Cc z → S.Cen z ∧ S.p z z = z)
  (hCp : ∀ x y, Cc x → Cc y → Cc (S.p x y))

include hS hC hCp in
/-- **Distinct cuts are orthogonal.** -/
theorem cut_orth {k k' e e' : Z} (he : S.IsCCut Cc k e) (he' : S.IsCCut Cc k' e') (hne : e ≠ e') :
    S.p e e' = 0 := by
  obtain ⟨hec, hee⟩ := hC e he.1
  obtain ⟨he'c, he'e⟩ := hC e' he'.1
  have hx := hCp e e' he.1 he'.1
  have h1 : S.p (S.p e e') e = S.p e e' := p_le_left hS hec he'c hee
  have h2 : S.p (S.p e e') e' = S.p e e' := by rw [hS.assoc e e' e', he'e]
  rcases he.2.2.2 _ hx h1 with h | h
  · exact h
  · rcases he'.2.2.2 _ hx h2 with h' | h'
    · exact h'
    · exact absurd (h.symm.trans h') hne

/-- A cut below an element `f ≤ k` of `Cc` is a cut below `k`. -/
theorem isCCut_of_le {k f e : Z} (hS : S.Laws) (he : S.IsCCut Cc f e) (hfk : S.p f k = f) : S.IsCCut Cc k e :=
  ⟨he.1, by rw [← he.2.1, hS.assoc, hfk], he.2.2.1, he.2.2.2⟩

variable (hCsum : ∀ f, Cc f → ∃ T : Finset Z, (∀ e ∈ T, S.IsCCut Cc f e) ∧ f = ∑ e ∈ T, e)
  {G : O} {spa spb : Z}
  (hfa0 : ∀ y, S.Cen y → S.p y y = y → S.p y spa = y → S.a y G = 0 → y = 0)
  (hfb1 : ∀ x y, S.Cen x → S.p x x = x → S.Cen y → S.p y y = y → S.p x y = x → S.p y spb = y →
    S.b x G = S.b y G → x = y)
  (hfb0 : ∀ y, S.Cen y → S.p y y = y → S.p y spb = y → S.b y G = 0 → y = 0)
  (carryR : ∀ z z', Cc z → S.Cen z' → S.p z' z' = z' → S.p z' spb = z' → S.a z G = S.b z' G → Cc z')
  (carryL : ∀ z z', Cc z → S.Cen z' → S.p z' z' = z' → S.p z' spa = z' → S.b z G = S.a z' G → Cc z')
  {k₀ k : Z} (hk₀ : Cc k₀) (hk : Cc k) (hk₀a : S.p k₀ spa = k₀) (hrun : S.a k₀ G = S.b k G)
  (leftright : ∀ e, S.IsCCut Cc k₀ e → ∃ f, S.Cen f ∧ S.p f f = f ∧ S.p f spb = f ∧ S.a e G = S.b f G)
  (rightleft : ∀ e, S.IsCCut Cc k e → ∃ g, S.Cen g ∧ S.p g g = g ∧ S.p g spa = g ∧ S.b e G = S.a g G)

include hS hC hCp hCsum hfa0 hfb1 hfb0 carryR carryL hk₀ hk hk₀a hrun leftright rightleft in
/-- **A cut reaches a cut through one piece** (Lemma 15.74, *One piece*): for a cut `e ≤ k₀` of `𝒞`, the central
projection `ẽ` with `eG = Gẽ` (15.leftright) lies below `k` and in `𝒞` (`𝒞` is carried through the piece), and it is
a cut: the cuts below it are carried back to elements of `𝒞` above `e`, pairwise orthogonal, so there is only one. -/
theorem cut_reach {e : Z} (he : S.IsCCut Cc k₀ e) :
    ∃ e', S.IsCCut Cc k e' ∧ S.a e G = S.b e' G ∧ S.b e' G ≠ 0 := by
  classical
  obtain ⟨hec, hee⟩ := hC e he.1
  obtain ⟨hk₀c, -⟩ := hC k₀ hk₀
  obtain ⟨hkc, -⟩ := hC k hk
  obtain ⟨f, hfc, hff, hfs, hef⟩ := leftright e he
  have hea : S.p e spa = e := by rw [← he.2.1, hS.assoc, hk₀a]
  have hne : S.a e G ≠ 0 := fun h0 => he.2.2.1 (hfa0 e hec hee hea h0)
  -- `ẽ ≤ k`
  have hfk : S.p f k = f := by
    have hkf := hS.cen_p k f hkc hfc
    have hb : S.b (S.p k f) G = S.b f G := by
      rw [← hS.b_mul k f G hkc hfc, ← hef, ← hS.ab e k G hec hkc, ← hrun, hS.a_mul e k₀ G hec hk₀c, he.2.1]
    have hle : S.p (S.p k f) f = S.p k f := by rw [hS.assoc, hff]
    have hkfs : S.p (S.p k f) (S.p k f) = S.p k f := by
      rw [hS.comm k f hkc hfc]; exact idem_p hS hfc hkc hff (hC k hk).2
    rw [hS.comm f k hfc hkc]
    exact hfb1 _ _ hkf hkfs hfc hff hle hfs hb
  have hfC : Cc f := carryR e f he.1 hfc hff hfs hef
  have hf0 : f ≠ 0 := fun h0 => hne (by rw [hef, h0, b_zero_left hS])
  -- every cut below `ẽ` is carried back above `e`
  have hback : ∀ c, S.IsCCut Cc f c → ∃ g, S.Cen g ∧ S.p g g = g ∧ S.p g spa = g ∧ S.b c G = S.a g G ∧
      S.p e g = e := by
    intro c hc
    obtain ⟨hcc, hcc'⟩ := hC c hc.1
    obtain ⟨g, hgc, hgg, hgs, hcg⟩ := rightleft c (isCCut_of_le hS hc hfk)
    have hgC := carryL c g hc.1 hgc hgg hgs hcg
    have hcne : S.b c G ≠ 0 := fun h0 => hc.2.2.1 (hfb0 c hcc hcc' (by rw [← hc.2.1, hS.assoc, hfs]) h0)
    have heg : S.a (S.p e g) G = S.b c G := by
      rw [← hS.a_mul e g G hec hgc, ← hcg, hS.ab e c G hec hcc, hef, hS.b_mul c f G hcc hfc, hc.2.1]
    have hpne : S.p e g ≠ 0 := fun h0 => hcne (by rw [← heg, h0, a_zero_left hS])
    rcases he.2.2.2 _ (hCp e g he.1 hgC) (p_le_left hS hec hgc hee) with h | h
    · exact absurd h hpne
    · exact ⟨g, hgc, hgg, hgs, hcg, h⟩
  have huniq : ∀ c c', S.IsCCut Cc f c → S.IsCCut Cc f c' → c = c' := by
    intro c c' hc hc'
    by_contra hcc
    obtain ⟨g, hgc, hgg, hgs, hcg, heg⟩ := hback c hc
    obtain ⟨g', hg'c, hg'g, hg's, hcg', heg'⟩ := hback c' hc'
    have horth := cut_orth hS hC hCp hc' hc (Ne.symm hcc)
    obtain ⟨hccen, -⟩ := hC c hc.1
    obtain ⟨hc'cen, -⟩ := hC c' hc'.1
    have h0 : S.a (S.p g g') G = 0 := by
      rw [← hS.a_mul g g' G hgc hg'c, ← hcg', hS.ab g c' G hgc hc'cen, ← hcg, hS.b_mul c' c G hc'cen hccen, horth,
        b_zero_left hS]
    have hgg' : S.p g g' = 0 :=
      hfa0 _ (hS.cen_p g g' hgc hg'c) (idem_p hS hgc hg'c hgg hg'g) (by rw [hS.assoc, hg's]) h0
    apply he.2.2.1
    rw [← heg, ← heg', hS.assoc e g' g, hS.comm g' g hg'c hgc, hgg', p_zero_right hS]
  obtain ⟨T, hT, hTf⟩ := hCsum f hfC
  obtain ⟨c, hcT⟩ : T.Nonempty := by
    refine Finset.nonempty_of_ne_empty ?_
    rintro rfl
    exact hf0 (by rw [hTf, Finset.sum_empty])
  have hTc : T = {c} := Finset.eq_singleton_iff_unique_mem.2 ⟨hcT, fun c' hc' => huniq _ _ (hT c' hc') (hT c hcT)⟩
  have hfc' : f = c := by rw [hTf, hTc, Finset.sum_singleton]
  have hcut : S.IsCCut Cc f f := by
    have := hT c hcT
    rwa [← hfc'] at this
  exact ⟨f, isCCut_of_le hS hcut hfk, hef, fun h0 => hne (hef.trans h0)⟩

include hS hC hCp hCsum hfa0 hfb1 hfb0 carryR carryL hk₀ hk hk₀a hrun leftright rightleft in
/-- **Lemma 15.74 (T1) for one piece in an algebra of cuts**: for every cut `e ≤ k₀` exactly one cut `ẽ ≤ k` has
`eG = Gẽ ≠ 0`; and `e ↦ ẽ` is a bijection from the cuts below `k₀` onto the cuts below `k`. The hypotheses on the
right end are those on the left end with the two ends exchanged. -/
theorem lemma_15_74_piece
    (hfa1 : ∀ x y, S.Cen x → S.p x x = x → S.Cen y → S.p y y = y → S.p x y = x → S.p y spa = y →
      S.a x G = S.a y G → x = y)
    (hkb : S.p k spb = k) :
    (∀ e, S.IsCCut Cc k₀ e → ∃! e', S.IsCCut Cc k e' ∧ S.a e G = S.b e' G ∧ S.b e' G ≠ 0) ∧
    ∃ φ : {e // S.IsCCut Cc k₀ e} ≃ {e' // S.IsCCut Cc k e'}, ∀ e, S.a e.1 G = S.b (φ e).1 G ∧ S.b (φ e).1 G ≠ 0 := by
  classical
  have hex : ∀ e, S.IsCCut Cc k₀ e → ∃! e', S.IsCCut Cc k e' ∧ S.a e G = S.b e' G ∧ S.b e' G ≠ 0 := by
    intro e he
    obtain ⟨e', he', heq, hne⟩ := cut_reach hS hC hCp hCsum hfa0 hfb1 hfb0 carryR carryL hk₀ hk hk₀a hrun
      leftright rightleft he
    refine ⟨e', ⟨he', heq, hne⟩, fun e'' h'' => ?_⟩
    obtain ⟨he'', heq', -⟩ := h''
    by_contra h
    obtain ⟨he'c, he'e⟩ := hC e' he'.1
    obtain ⟨he''c, -⟩ := hC e'' he''.1
    apply hne
    rw [← he'e, ← hS.b_mul e' e' G he'c he'c, ← heq, heq', hS.b_mul e' e'' G he'c he''c,
      cut_orth hS hC hCp he' he'' (Ne.symm h), b_zero_left hS]
  -- the exchanged ends
  have hS' := hS.swap
  have hback : ∀ e', S.IsCCut Cc k e' → ∃ e, S.IsCCut Cc k₀ e ∧ S.b e' G = S.a e G ∧ S.a e G ≠ 0 :=
    fun e' he' => cut_reach (S := S.swap) hS' hC hCp hCsum hfb0 hfa1 hfa0 carryL carryR hk hk₀ hkb hrun.symm
      rightleft leftright he'
  let F : {e // S.IsCCut Cc k₀ e} → {e' // S.IsCCut Cc k e'} :=
    fun e => ⟨(hex e.1 e.2).exists.choose, (hex e.1 e.2).exists.choose_spec.1⟩
  have hF : ∀ e, S.a e.1 G = S.b (F e).1 G ∧ S.b (F e).1 G ≠ 0 := fun e => (hex e.1 e.2).exists.choose_spec.2
  have hinj : Function.Injective F := by
    intro e₁ e₂ h12
    by_contra hne
    have hne' : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
    obtain ⟨h1c, h1e⟩ := hC e₁.1 e₁.2.1
    obtain ⟨h2c, -⟩ := hC e₂.1 e₂.2.1
    have heq : S.a e₁.1 G = S.a e₂.1 G := by rw [(hF e₁).1, (hF e₂).1, h12]
    apply (hF e₁).2
    rw [← (hF e₁).1, ← h1e, ← hS.a_mul e₁.1 e₁.1 G h1c h1c, heq, hS.a_mul e₁.1 e₂.1 G h1c h2c,
      cut_orth hS hC hCp e₁.2 e₂.2 hne', a_zero_left hS]
  have hsurj : Function.Surjective F := by
    intro e'
    obtain ⟨e, he, heq, -⟩ := hback e'.1 e'.2
    refine ⟨⟨e, he⟩, Subtype.ext ?_⟩
    exact (hex e he).unique ⟨(F ⟨e, he⟩).2, (hF ⟨e, he⟩).1, (hF ⟨e, he⟩).2⟩
      ⟨e'.2, heq.symm, fun h0 => (hF ⟨e, he⟩).2 (by rw [← (hF ⟨e, he⟩).1, ← heq, h0])⟩
  exact ⟨hex, Equiv.ofBijective F ⟨hinj, hsurj⟩, hF⟩

/-! ### (T1) along a string, letter by letter -/

variable (S) in
/-- **A string runs from `k₀`**: a list of letters `(G, k₁)`, each piece `G` with `k₀ G = G k₁ ≠ 0` for the minimal
realisable projection `k₁` reached after it, from which the rest of the string runs. -/
def StringRuns (MinR : Z → Prop) : Z → List (O × Z) → Prop
  | _, [] => True
  | k₀, (G, k₁) :: L => S.a k₀ G = S.b k₁ G ∧ S.b k₁ G ≠ 0 ∧ MinR k₁ ∧ StringRuns MinR k₁ L

/-- The minimal realisable projection reached at the end of a string from `k₀`. -/
def stringEnd : Z → List (O × Z) → Z
  | k₀, [] => k₀
  | _, (_, k₁) :: L => stringEnd k₁ L

variable (S) in
/-- **A cut reaches a cut along a string**, letter by letter: `e G₁ = G₁ e₁ ≠ 0` with a cut `e₁ ≤ k₁`, and so on. -/
def StringReach (Cc : Z → Prop) : Z → List (O × Z) → Z → Prop
  | e, [], e' => e = e'
  | e, (G, k₁) :: L, e' => ∃ e₁, S.IsCCut Cc k₁ e₁ ∧ S.a e G = S.b e₁ G ∧ S.b e₁ G ≠ 0 ∧ StringReach Cc e₁ L e'

/-- **Lemma 15.74 (T1) along a string, in an algebra of cuts**: if (T1) holds for every letter of a string (a piece
`G` from a minimal realisable `k₀` to a minimal realisable `k₁` with `k₀ G = G k₁ ≠ 0`), then for a string running
from a minimal realisable `k₀`, every cut `e ≤ k₀` reaches along the string exactly one cut `ẽ` below the projection
reached at its end, and `e ↦ ẽ` is a bijection, a composite of the bijections of the letters. The letters are the
pieces `g i` of a family. -/
theorem lemma_15_74_string {Cc MinR : Z → Prop} {ι : Type} (g : ι → O)
    (hpiece : ∀ i k₀ k₁, MinR k₀ → MinR k₁ → S.a k₀ (g i) = S.b k₁ (g i) → S.b k₁ (g i) ≠ 0 →
      (∀ e, S.IsCCut Cc k₀ e → ∃! e', S.IsCCut Cc k₁ e' ∧ S.a e (g i) = S.b e' (g i) ∧ S.b e' (g i) ≠ 0) ∧
      ∃ φ : {e // S.IsCCut Cc k₀ e} ≃ {e' // S.IsCCut Cc k₁ e'},
        ∀ e, S.a e.1 (g i) = S.b (φ e).1 (g i) ∧ S.b (φ e).1 (g i) ≠ 0) :
    ∀ (L : List (ι × Z)) {k₀ : Z}, MinR k₀ → S.StringRuns MinR k₀ (L.map fun p => (g p.1, p.2)) →
      (∀ e, S.IsCCut Cc k₀ e → ∃! e', S.IsCCut Cc (stringEnd k₀ (L.map fun p => (g p.1, p.2))) e' ∧
        S.StringReach Cc e (L.map fun p => (g p.1, p.2)) e') ∧
      ∃ φ : {e // S.IsCCut Cc k₀ e} ≃ {e' // S.IsCCut Cc (stringEnd k₀ (L.map fun p => (g p.1, p.2))) e'},
        ∀ e, S.StringReach Cc e.1 (L.map fun p => (g p.1, p.2)) (φ e).1
  | [], k₀, _, _ =>
    ⟨fun e he => ⟨e, ⟨he, rfl⟩, fun e' h' => h'.2.symm⟩, Equiv.refl _, fun e => rfl⟩
  | (i, k₁) :: L, k₀, hk₀, ⟨hrun, hne, hk₁, hL⟩ => by
    obtain ⟨h1, φ₁, hφ₁⟩ := hpiece i k₀ k₁ hk₀ hk₁ hrun hne
    obtain ⟨h2, φ₂, hφ₂⟩ := lemma_15_74_string g hpiece L hk₁ hL
    refine ⟨fun e he => ?_, φ₁.trans φ₂, fun e => ⟨(φ₁ e).1, (φ₁ e).2, (hφ₁ e).1, (hφ₁ e).2, hφ₂ (φ₁ e)⟩⟩
    obtain ⟨e₁, ⟨he₁, heq, hne₁⟩, hu₁⟩ := h1 e he
    obtain ⟨e', ⟨he', hr⟩, hu'⟩ := h2 e₁ he₁
    refine ⟨e', ⟨he', e₁, he₁, heq, hne₁, hr⟩, fun e'' ⟨h''c, f₁, hf₁, hfeq, hfne, hfr⟩ => ?_⟩
    have : f₁ = e₁ := hu₁ f₁ ⟨hf₁, hfeq, hfne⟩
    subst this
    exact hu' e'' ⟨h''c, hfr⟩

end CutAlgebra

/-! ### Partial traces against products and passages -/

section PtrR

open scoped Kronecker

variable {X Y W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

theorem ptrR_kron_one_mul' (A : Matrix X X ℂ) (Mx : Matrix (X × Y) (X × Y) ℂ) :
    SymPlGH.Evaluation.Odd.Codes.ptrR ((A ⊗ₖ (1 : Matrix Y Y ℂ)) * Mx) = A * SymPlGH.Evaluation.Odd.Codes.ptrR Mx := by
  ext a b
  simp only [SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  exact Finset.sum_comm

theorem ptrR_mul_kron_one' (A : Matrix X X ℂ) (Mx : Matrix (X × Y) (X × Y) ℂ) :
    SymPlGH.Evaluation.Odd.Codes.ptrR (Mx * (A ⊗ₖ (1 : Matrix Y Y ℂ))) = SymPlGH.Evaluation.Odd.Codes.ptrR Mx * A := by
  ext a b
  simp only [SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul]
  exact Finset.sum_comm

theorem ptrR_smul_any (c : ℂ) (Mx : Matrix (X × Y) (X × Y) ℂ) : SymPlGH.Evaluation.Odd.Codes.ptrR (c • Mx) = c • SymPlGH.Evaluation.Odd.Codes.ptrR Mx := by
  ext a b
  simp only [SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- The partial trace of a sandwich by `A ⊗ 1` and `B ⊗ 1` is the sandwich of the partial trace. -/
theorem ptrR_sandwich {X' : Type} [Fintype X'] [DecidableEq X'] (A : Matrix X X' ℂ) (Mx : Matrix (X' × Y) (X' × Y) ℂ)
    (B : Matrix X' X ℂ) :
    SymPlGH.Evaluation.Odd.Codes.ptrR ((A ⊗ₖ (1 : Matrix Y Y ℂ)) * Mx * (B ⊗ₖ (1 : Matrix Y Y ℂ))) = A * SymPlGH.Evaluation.Odd.Codes.ptrR Mx * B := by
  ext a b
  simp only [SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The partial trace of `A ⊗ 1` is `|Y| A`. -/
theorem ptrR_kron_one (A : Matrix X X ℂ) : SymPlGH.Evaluation.Odd.Codes.ptrR (A ⊗ₖ (1 : Matrix Y Y ℂ)) = (Fintype.card Y : ℂ) • A := by
  ext a b
  simp [SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.kroneckerMap_apply]

/-- The partial trace over `W` of `1 ⊗ X`, reassociated, is `1 ⊗ tr_W X`. -/
theorem ptrR_one_kron_assoc (Mx : Matrix (X × W) (X × W) ℂ) :
    SymPlGH.Evaluation.Odd.Codes.ptrR (((1 : Matrix Y Y ℂ) ⊗ₖ Mx).submatrix (Equiv.prodAssoc Y X W) (Equiv.prodAssoc Y X W)) =
      (1 : Matrix Y Y ℂ) ⊗ₖ SymPlGH.Evaluation.Odd.Codes.ptrR Mx := by
  ext ⟨y, a⟩ ⟨y', b⟩
  simp only [SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
    Finset.mul_sum]

/-- **The partial trace over a reassociated pair of factors** is the iterated partial trace. -/
theorem ptrR_submatrix_equiv {S : Type} [Fintype S] [DecidableEq S] (f : S ≃ Y × W)
    (Mx : Matrix ((X × Y) × W) ((X × Y) × W) ℂ) :
    SymPlGH.Evaluation.Odd.Codes.ptrR (Mx.submatrix (fun p : X × S => ((p.1, (f p.2).1), (f p.2).2))
        (fun p : X × S => ((p.1, (f p.2).1), (f p.2).2))) = SymPlGH.Evaluation.Odd.Codes.ptrR (SymPlGH.Evaluation.Odd.Codes.ptrR Mx) := by
  ext a b
  simp only [SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.of_apply, Matrix.submatrix_apply]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv f _ _ fun s => rfl

end PtrR

section PrintedFamily

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

/-- **A normal idempotent matrix is self-adjoint**: `Pᴴ (1 - P) = 0`, its Gram matrix being that of `P (1 - P) = 0`. -/
theorem isHermitian_of_idem_normal {n : Type} [Fintype n] [DecidableEq n] {Pm : Matrix n n ℂ} (hP : Pm * Pm = Pm)
    (hN : Pm * Pmᴴ = Pmᴴ * Pm) : Pmᴴ = Pm := by
  have hQ : Pm * (1 - Pm) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
  have h0 : (Pmᴴ * (1 - Pm))ᴴ * (Pmᴴ * (1 - Pm)) = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Pm,
      hN, Matrix.mul_assoc, hQ, Matrix.mul_zero, Matrix.mul_zero]
  have h1 : Pmᴴ * (1 - Pm) = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp h0
  have h2 : Pmᴴ = Pmᴴ * Pm := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1
    exact h1
  calc Pmᴴ = Pmᴴ * Pm := h2
    _ = (Pmᴴ * Pm)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = Pm := by rw [← h2, Matrix.conjTranspose_conjTranspose]

/-- **A central idempotent of `𝒩` is self-adjoint**: `L_z` is idempotent and normal, `L_z^* = L_{z^*}` with `z^*`
central, and a normal idempotent is self-adjoint. -/
theorem centralIdem_star
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) {z : Fin k → ℂ} (hz : RegAlgCentral (frobRegAlg Rs) z)
    (hzz : regAlgProd (frobRegAlg Rs) z z = z) : regAlgStar (frobRegAlg Rs) z = z := by
  set A := frobRegAlg Rs
  have hA := frobRegAlg_assoc Rs
  have hmu := frobRegAlg_mul_unit Rs
  have hF : ∀ a b c d, ∑ t, star (A.mul t (a, b)) * A.mul t (c, d) = ∑ q, A.mul a (c, q) * star (A.mul d (q, b)) :=
    frobMatrix_entry (Cs.compMul Rs.ι) Rs.frobenius.frobenius
  have hadj : (leftMulR A z)ᴴ = leftMulR A (regAlgStar A z) := frobRegAlg_leftMulR_adj Rs z
  have hR := rightMulR_conjTranspose_star A hF hmu z
  have hs : (rightMulR A z)ᴴ *ᵥ A.unit = regAlgStar A z := by rw [regAlgStar, hz]
  rw [hs] at hR
  have hsc : RegAlgCentral A (regAlgStar A z) := by
    unfold RegAlgCentral
    rw [← hadj, ← hR, hz]
  have hP : leftMulR A z * leftMulR A z = leftMulR A z := by rw [← leftMulR_regAlgProd A hA, hzz]
  have hN : leftMulR A z * (leftMulR A z)ᴴ = (leftMulR A z)ᴴ * leftMulR A z := by
    rw [hadj, hsc, StepsBimoduleMaps.leftMulR_mul_rightMulR A hA, ← hsc]
  have hH := isHermitian_of_idem_normal hP hN
  rw [← StepsBimoduleMaps.leftMulR_mulVec_unit A hmu (regAlgStar A z), ← hadj, hH,
    StepsBimoduleMaps.leftMulR_mulVec_unit A hmu]

/-- **The left end projection is faithful for every central idempotent** below it: a central idempotent `y ≤ sp′` with
`yG = 0` is zero (it is self-adjoint, `centralIdem_star`). -/
theorem isLeftEndProj_faithful
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k)
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ} {e : Fin k → ℂ}
    (he : IsLeftEndProj M xfer roots conj keep positive d lxfer hpc Rs G e) (y : Fin k → ℂ)
    (hy : RegAlgCentral (frobRegAlg Rs) y) (hyy : regAlgProd (frobRegAlg Rs) y y = y)
    (hye : regAlgProd (frobRegAlg Rs) y e = y) (h0 : leftCut M xfer roots conj keep positive d lxfer hpc Rs y G = 0) :
    y = 0 :=
  he.2.2 y ⟨hy, hyy, centralIdem_star M xfer roots conj keep positive d lxfer hpc Rs hy hyy⟩ hye h0

/-- **The right end projection is faithful for every central idempotent** below it. -/
theorem isRightEndProj_faithful
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k)
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ} {e : Fin k → ℂ}
    (he : IsRightEndProj M xfer roots conj keep positive d lxfer hpc Rs G e) (y : Fin k → ℂ)
    (hy : RegAlgCentral (frobRegAlg Rs) y) (hyy : regAlgProd (frobRegAlg Rs) y y = y)
    (hye : regAlgProd (frobRegAlg Rs) y e = y) (h0 : rightCut M xfer roots conj keep positive d lxfer hpc Rs y G = 0) :
    y = 0 :=
  he.2.2 y ⟨hy, hyy, centralIdem_star M xfer roots conj keep positive d lxfer hpc Rs hy hyy⟩ hye h0


/-- **The difference of nested central idempotents** `x ≤ y` of `𝒩` is a central idempotent, below every central
idempotent above `y`. -/
theorem centralIdem_sub
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) {x y sp : Fin k → ℂ} (hx : RegAlgCentral (frobRegAlg Rs) x)
    (hxx : regAlgProd (frobRegAlg Rs) x x = x) (hy : RegAlgCentral (frobRegAlg Rs) y)
    (hyy : regAlgProd (frobRegAlg Rs) y y = y) (hxy : regAlgProd (frobRegAlg Rs) x y = x)
    (hys : regAlgProd (frobRegAlg Rs) y sp = y) :
    RegAlgCentral (frobRegAlg Rs) (y - x) ∧ regAlgProd (frobRegAlg Rs) (y - x) (y - x) = y - x ∧
      regAlgProd (frobRegAlg Rs) (y - x) sp = y - x := by
  set A := frobRegAlg Rs
  have hA := frobRegAlg_assoc Rs
  have hmu := frobRegAlg_mul_unit Rs
  have hL : ∀ u v, leftMulR A (regAlgProd A u v) = leftMulR A u * leftMulR A v :=
    fun u v => leftMulR_regAlgProd A hA u v
  have hinj : ∀ u v, leftMulR A u = leftMulR A v → u = v := fun u v h => by
    rw [← eq_leftMulR_mulVec_unit hmu u, ← eq_leftMulR_mulVec_unit hmu v, h]
  have hyx : regAlgProd A y x = x := by rw [regAlgProd_comm_of_central hy, hxy]
  have hLxy : leftMulR A x * leftMulR A y = leftMulR A x := by rw [← hL, hxy]
  have hLyx : leftMulR A y * leftMulR A x = leftMulR A x := by rw [← hL, hyx]
  have hLxx : leftMulR A x * leftMulR A x = leftMulR A x := by rw [← hL, hxx]
  have hLyy : leftMulR A y * leftMulR A y = leftMulR A y := by rw [← hL, hyy]
  have hxs : regAlgProd A x sp = x := by
    apply hinj; rw [hL, ← hxy, hL, Matrix.mul_assoc, ← hL y sp, hys]
  refine ⟨?_, ?_, ?_⟩
  · unfold RegAlgCentral
    rw [leftMulR_sub', rightMulR_sub', hx, hy]
  · apply hinj
    rw [hL, leftMulR_sub', Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hLyy, hLyx, hLxy, hLxx]
    abel
  · apply hinj
    rw [hL, leftMulR_sub', Matrix.sub_mul, ← hL, ← hL, hys, hxs]

/-- **The right end projection separates nested central idempotents**: for central idempotents `x ≤ y ≤ sp` with
`Gx = Gy`, `x = y`. -/
theorem isRightEndProj_eq_of_le
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k)
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ} {sp : Fin k → ℂ}
    (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc Rs G sp) {x y : Fin k → ℂ}
    (hx : RegAlgCentral (frobRegAlg Rs) x) (hxx : regAlgProd (frobRegAlg Rs) x x = x)
    (hy : RegAlgCentral (frobRegAlg Rs) y) (hyy : regAlgProd (frobRegAlg Rs) y y = y)
    (hxy : regAlgProd (frobRegAlg Rs) x y = x) (hys : regAlgProd (frobRegAlg Rs) y sp = y)
    (h : rightCut M xfer roots conj keep positive d lxfer hpc Rs x G =
      rightCut M xfer roots conj keep positive d lxfer hpc Rs y G) : x = y := by
  obtain ⟨hc, hi, hs⟩ := centralIdem_sub M xfer roots conj keep positive d lxfer hpc Rs hx hxx hy hyy hxy hys
  have h0 := isRightEndProj_faithful M xfer roots conj keep positive d lxfer hpc Rs hsp (y - x) hc hi hs (by
    rw [rightCut, numRight_sub, Matrix.mul_sub, ← rightCut, ← rightCut, h, sub_self])
  exact (sub_eq_zero.mp h0).symm

/-- **The left end projection separates nested central idempotents**: for central idempotents `x ≤ y ≤ sp′` with
`xG = yG`, `x = y`. -/
theorem isLeftEndProj_eq_of_le
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k)
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ} {sp : Fin k → ℂ}
    (hsp : IsLeftEndProj M xfer roots conj keep positive d lxfer hpc Rs G sp) {x y : Fin k → ℂ}
    (hx : RegAlgCentral (frobRegAlg Rs) x) (hxx : regAlgProd (frobRegAlg Rs) x x = x)
    (hy : RegAlgCentral (frobRegAlg Rs) y) (hyy : regAlgProd (frobRegAlg Rs) y y = y)
    (hxy : regAlgProd (frobRegAlg Rs) x y = x) (hys : regAlgProd (frobRegAlg Rs) y sp = y)
    (h : leftCut M xfer roots conj keep positive d lxfer hpc Rs x G =
      leftCut M xfer roots conj keep positive d lxfer hpc Rs y G) : x = y := by
  obtain ⟨hc, hi, hs⟩ := centralIdem_sub M xfer roots conj keep positive d lxfer hpc Rs hx hxx hy hyy hxy hys
  have h0 := isLeftEndProj_faithful M xfer roots conj keep positive d lxfer hpc Rs hsp (y - x) hc hi hs (by
    rw [leftCut, numLeft_sub, Matrix.sub_mul, ← leftCut, ← leftCut, h, sub_self])
  exact (sub_eq_zero.mp h0).symm


/-- **The closed diagrams of the lifts are scalars on every cut** (Lemma 15.72(iii), the second property of Lemma 15.71
at the cuts): a map `T` of `𝒩` commuting with the two actions is the multiplication by the central element
`t = T 1`; when it is natural for the passages of `𝒩` through the numbered bundles of the parts of grade zero of the
two-letter strings, `t` lies in `𝒞` (the finite test), and so it is a scalar on every cut. -/
theorem cut_closedDiagramsScalar
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) {kk e : Fin k → ℂ}
    (he : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      Rs O kk e)
    (T : Matrix (Fin k) (Fin k) ℂ) (hTL : ∀ a, T * leftMulR (frobRegAlg Rs) a = leftMulR (frobRegAlg Rs) a * T)
    (hTR : ∀ a, T * rightMulR (frobRegAlg Rs) a = rightMulR (frobRegAlg Rs) a * T)
    (hTn : ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc, IsTwoLetterPart B.X →
      MatrixPassNatural (Rs.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
        (Rs.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) T) :
    ∃ c : ℂ, regAlgProd (frobRegAlg Rs) e (T *ᵥ (frobRegAlg Rs).unit) = c • e := by
  set A := frobRegAlg Rs
  have hmu := frobRegAlg_mul_unit Rs
  set t := T *ᵥ A.unit with ht
  have hmv : ∀ X Y : Matrix (Fin k) (Fin k) ℂ, (∀ v, X *ᵥ v = Y *ᵥ v) → X = Y := fun X Y h =>
    Matrix.toLin'.injective (LinearMap.ext fun v => by simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, h])
  have hunitL : ∀ v, regAlgProd A A.unit v = v := fun v => by
    rw [regAlgProd_eq_leftMulR, leftMulR_unit', Matrix.one_mulVec]
  -- `T` is the right multiplication by `t`
  have hTR' : T = rightMulR A t := hmv _ _ fun v => by
    conv_lhs => rw [← eq_leftMulR_mulVec_unit hmu v, Matrix.mulVec_mulVec, hTL v, ← Matrix.mulVec_mulVec]
    rw [← regAlgProd_eq_leftMulR, regAlgProd_eq_rightMulR]
  have hRt1 : ∀ a, rightMulR A a *ᵥ A.unit = a := fun a => by rw [← regAlgProd_eq_rightMulR, hunitL]
  -- `t` is central
  have hcomm : ∀ a, regAlgProd A t a = regAlgProd A a t := fun a => by
    rw [regAlgProd_eq_rightMulR, regAlgProd_eq_rightMulR]
    calc rightMulR A a *ᵥ t = (rightMulR A a * T) *ᵥ A.unit := by rw [ht, Matrix.mulVec_mulVec]
      _ = T *ᵥ (rightMulR A a *ᵥ A.unit) := by rw [← hTR a, ← Matrix.mulVec_mulVec]
      _ = rightMulR A t *ᵥ a := by rw [hRt1, ← hTR']
  have htc : RegAlgCentral A t := hmv _ _ fun a => by
    rw [← regAlgProd_eq_leftMulR, hcomm, regAlgProd_eq_rightMulR]
  have hTL' : T = leftMulR A t := by rw [hTR', ← htc]
  have hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      Rs O t := by
    refine (inNumberedC_iff M xfer roots conj keep positive d lxfer _ Rs O t).2 ⟨htc, ?_⟩
    refine (wholeBundle_criterion M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) Rs (leftMulR A t)).2 fun B hB => ?_
    rw [← hTL']
    exact hTn B hB
  obtain ⟨hC1, hs, hidem, -, h0, hmin⟩ := he
  obtain ⟨S', hS', -, -, hsc⟩ := numbered_cuts_under M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) Rs O hC1 hs hidem
  exact hsc e ((hS' e).2 ⟨hC1, hs, hidem, hidem, h0, hmin⟩) t hC


/-- **The two actions of an element of `𝒞` agree on the whole lift of every object of grade zero**: the right action
`r_X(z)` through the passage of `𝒩` through the numbered bundle `X^♮` is `L_z ⊗ 1` on all of `𝒩 ⊗ X̲`. -/
theorem inNumberedC_rightAct_eq_leftAct
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) {z : Fin k → ℂ}
    (hz : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Rs O z)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) :
    SymPlGH.Paper.numberedRightAct (frobRegAlg Rs)
        (frobRefPass Rs (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) z =
      leftMulR (frobRegAlg Rs) z ⊗ₖ (1 : Matrix B.L B.L ℂ) :=
  (inNumberedC_algebra M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
    Rs O).2.2.2.2.2.2.2 z hz B

/-! ### The projections of `𝒞` and their cuts -/

/-- **A projection of `𝒞`**: a self-adjoint idempotent of `𝒩` in the algebra `𝒞` of Lemma 15.72(iii). -/
def IsCProj {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) (z : Fin k → ℂ) : Prop :=
  InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Rs O z ∧
    regAlgStar (frobRegAlg Rs) z = z ∧ regAlgProd (frobRegAlg Rs) z z = z

/-- The cuts of the algebra of cuts for the projections of `𝒞` are the cuts of Lemma 15.72(iii). -/
theorem isCCut_iff_isNumberedCutUnder
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) (kk e : Fin k → ℂ) :
    (printedCuts M xfer roots conj keep positive d lxfer hpc Rs).IsCCut
        (IsCProj M xfer roots conj keep positive d lxfer hpc Rs O) kk e ↔
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
        Rs O kk e :=
  ⟨fun ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, fun f hf hfs hff hfe => h6 f ⟨hf, hfs, hff⟩ hfe⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨⟨h1, h2, h3⟩, h4, h5, fun f ⟨hf, hfs, hff⟩ hfe => h6 f hf hfs hff hfe⟩⟩

/-- A projection of `𝒞` is a central idempotent. -/
theorem isCProj_central_idem
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) {z : Fin k → ℂ}
    (hz : IsCProj M xfer roots conj keep positive d lxfer hpc Rs O z) :
    RegAlgCentral (frobRegAlg Rs) z ∧ regAlgProd (frobRegAlg Rs) z z = z :=
  ⟨hz.1.1, hz.2.2⟩

/-- **The projections of `𝒞` are closed under products.** -/
theorem isCProj_prod
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) {x y : Fin k → ℂ}
    (hx : IsCProj M xfer roots conj keep positive d lxfer hpc Rs O x)
    (hy : IsCProj M xfer roots conj keep positive d lxfer hpc Rs O y) :
    IsCProj M xfer roots conj keep positive d lxfer hpc Rs O (regAlgProd (frobRegAlg Rs) x y) := by
  have hS := printedCuts_laws M xfer roots conj keep positive d lxfer hpc Rs
  obtain ⟨-, -, -, -, h5, -⟩ :=
    inNumberedC_algebra M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Rs O
  have hxy := h5 x y hx.1 hy.1
  have hidem : regAlgProd (frobRegAlg Rs) (regAlgProd (frobRegAlg Rs) x y) (regAlgProd (frobRegAlg Rs) x y) =
      regAlgProd (frobRegAlg Rs) x y :=
    CutAlgebra.idem_p (S := printedCuts M xfer roots conj keep positive d lxfer hpc Rs) hS hx.1.1 hy.1.1 hx.2.2 hy.2.2
  exact ⟨hxy, centralIdem_star M xfer roots conj keep positive d lxfer hpc Rs hxy.1 hidem, hidem⟩

/-- **A projection of `𝒞` is the sum of the cuts below it** (Lemma 15.72(iii)). -/
theorem isCProj_sum_cuts
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) {f : Fin k → ℂ}
    (hf : IsCProj M xfer roots conj keep positive d lxfer hpc Rs O f) :
    ∃ T : Finset (Fin k → ℂ), (∀ e ∈ T, (printedCuts M xfer roots conj keep positive d lxfer hpc Rs).IsCCut
        (IsCProj M xfer roots conj keep positive d lxfer hpc Rs O) f e) ∧ f = ∑ e ∈ T, e := by
  obtain ⟨T, hT, hsum, -, -⟩ := numbered_cuts_under M xfer roots conj keep positive d lxfer
    (partCFamily M xfer roots conj keep positive d hpc) Rs O hf.1 hf.2.1 hf.2.2
  exact ⟨T, fun e he => (isCCut_iff_isNumberedCutUnder M xfer roots conj keep positive d lxfer hpc Rs O f e).2
    ((hT e).1 he), hsum⟩

/-- A realisable central projection of `𝒩` is a central idempotent. -/
theorem realisableCentralProj_central_idem
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) {z : Fin k → ℂ}
    (hz : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs z) :
    RegAlgCentral (frobRegAlg Rs) z ∧ regAlgProd (frobRegAlg Rs) z z = z :=
  ⟨hz.1, hz.2.1⟩

/-- **The realisable central projections of `𝒩` are closed under products**: `L_{zz'} = L_z L_{z'}` is central,
idempotent and self-adjoint, and `ι L_{zz'} ι^* = (ι L_z ι^*)(ι L_{z'} ι^*)` is realisable, the series of two
realisable maps on the full lists at one isometric chart. -/
theorem realisableCentralProj_mul
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) {z z' : Fin k → ℂ}
    (hz : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs z)
    (hz' : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs z') :
    RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs (regAlgProd (frobRegAlg Rs) z z') := by
  set A := frobRegAlg Rs
  have hA := frobRegAlg_assoc Rs
  have hmu := frobRegAlg_mul_unit Rs
  have hL : ∀ x y, leftMulR A (regAlgProd A x y) = leftMulR A x * leftMulR A y :=
    fun x y => leftMulR_regAlgProd A hA x y
  have hinj : ∀ x y, leftMulR A x = leftMulR A y → x = y := fun x y h => by
    rw [← StepsBimoduleMaps.leftMulR_mulVec_unit A hmu x, ← StepsBimoduleMaps.leftMulR_mulVec_unit A hmu y, h]
  obtain ⟨hc, hi, hs, hE⟩ := hz
  obtain ⟨hc', hi', hs', hE'⟩ := hz'
  have hcomm : leftMulR A z' * leftMulR A z = leftMulR A z * leftMulR A z' := by
    rw [hc, StepsBimoduleMaps.leftMulR_mul_rightMulR A hA, ← hc]
  have hii : leftMulR A z * leftMulR A z = leftMulR A z := by rw [← hL, hi]
  have hii' : leftMulR A z' * leftMulR A z' = leftMulR A z' := by rw [← hL, hi']
  have hadj : ∀ x, (leftMulR A x)ᴴ = leftMulR A (regAlgStar A x) := fun x => frobRegAlg_leftMulR_adj Rs x
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold RegAlgCentral
    rw [hL, rightMulR_regAlgProd A hA, ← hc, ← hc', hcomm]
  · apply hinj
    rw [hL, hL, Matrix.mul_assoc, ← Matrix.mul_assoc (leftMulR A z'), hcomm, Matrix.mul_assoc, hii',
      ← Matrix.mul_assoc, hii]
  · apply hinj
    rw [← hadj, hL, Matrix.conjTranspose_mul, hadj, hadj, hs, hs', hcomm]
  · rw [hL]
    exact numberingRealisable_mul M xfer roots conj keep positive d lxfer hpc hper Rs hE hE'


/-- **A minimal realisable projection meeting a piece at its left end lies below the left end projection**, when the
left end projection is realisable: `k₀ sp′` is realisable and below `k₀`, and not zero since `k₀ G = k₀ sp′ G ≠ 0`. -/
theorem minimalRealisable_le_leftEnd
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k)
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ} {sp k₀ : Fin k → ℂ}
    (hsp : IsLeftEndProj M xfer roots conj keep positive d lxfer hpc Rs G sp)
    (hspr : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs sp)
    (hk₀ : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₀)
    (hne : leftCut M xfer roots conj keep positive d lxfer hpc Rs k₀ G ≠ 0) :
    regAlgProd (frobRegAlg Rs) k₀ sp = k₀ := by
  have hS := printedCuts_laws M xfer roots conj keep positive d lxfer hpc Rs
  have hr := realisableCentralProj_mul M xfer roots conj keep positive d lxfer hpc hper Rs hk₀.1 hspr
  have hle : regAlgProd (frobRegAlg Rs) (regAlgProd (frobRegAlg Rs) k₀ sp) k₀ = regAlgProd (frobRegAlg Rs) k₀ sp :=
    CutAlgebra.p_le_left (S := printedCuts M xfer roots conj keep positive d lxfer hpc Rs) hS hk₀.1.1 hspr.1
      hk₀.1.2.1
  rcases hk₀.2.2 _ hr hle with h | h
  · exfalso
    apply hne
    have e := hS.a_mul k₀ sp G hk₀.1.1 hspr.1
    change leftCut M xfer roots conj keep positive d lxfer hpc Rs k₀
        (leftCut M xfer roots conj keep positive d lxfer hpc Rs sp G) =
      leftCut M xfer roots conj keep positive d lxfer hpc Rs (regAlgProd (frobRegAlg Rs) k₀ sp) G at e
    rw [hsp.2.1, h] at e
    rw [e]
    exact CutAlgebra.a_zero_left (S := printedCuts M xfer roots conj keep positive d lxfer hpc Rs) hS G
  · exact h

/-- **A minimal realisable projection meeting a piece at its right end lies below the right end projection**, when the
right end projection is realisable. -/
theorem minimalRealisable_le_rightEnd
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k)
    {G : Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ} {sp k₁ : Fin k → ℂ}
    (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc Rs G sp)
    (hspr : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs sp)
    (hk₁ : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₁)
    (hne : rightCut M xfer roots conj keep positive d lxfer hpc Rs k₁ G ≠ 0) :
    regAlgProd (frobRegAlg Rs) k₁ sp = k₁ := by
  have hS := printedCuts_laws M xfer roots conj keep positive d lxfer hpc Rs
  have hr := realisableCentralProj_mul M xfer roots conj keep positive d lxfer hpc hper Rs hk₁.1 hspr
  have hle : regAlgProd (frobRegAlg Rs) (regAlgProd (frobRegAlg Rs) k₁ sp) k₁ = regAlgProd (frobRegAlg Rs) k₁ sp :=
    CutAlgebra.p_le_left (S := printedCuts M xfer roots conj keep positive d lxfer hpc Rs) hS hk₁.1.1 hspr.1
      hk₁.1.2.1
  rcases hk₁.2.2 _ hr hle with h | h
  · exfalso
    apply hne
    have e := hS.b_mul k₁ sp G hk₁.1.1 hspr.1
    change rightCut M xfer roots conj keep positive d lxfer hpc Rs k₁
        (rightCut M xfer roots conj keep positive d lxfer hpc Rs sp G) =
      rightCut M xfer roots conj keep positive d lxfer hpc Rs (regAlgProd (frobRegAlg Rs) k₁ sp) G at e
    rw [hsp.2.1, h] at e
    rw [e]
    exact CutAlgebra.b_zero_left (S := printedCuts M xfer roots conj keep positive d lxfer hpc Rs) hS G
  · exact h


/-- **Lemma 15.74 (T1) for one piece at the family of Lemma 15.67(a)**, from its inputs: the end projections `sp′`,
`sp` of the piece `G = Θ_x` realisable; (15.leftright) from a left cut and from a right cut (Lemma 15.72(i) and its
mirror); and `𝒞` carried through the piece on either side. For minimal realisable `k₀`, `k` with
`k₀ G = G k ≠ 0`, every cut `e ≤ k₀` of `𝒞` has exactly one cut `ẽ ≤ k` with `eG = Gẽ ≠ 0`, and `e ↦ ẽ` is a
bijection from the cuts below `k₀` onto the cuts below `k`. -/
theorem lemma_15_74_piece_printed_of
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) {sp' sp : Fin k → ℂ}
    (hsp' : IsLeftEndProj M xfer roots conj keep positive d lxfer hpc Rs
      (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) sp')
    (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc Rs
      (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) sp)
    (hsp'r : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs sp')
    (hspr : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs sp)
    (hleft : ∀ e, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc Rs e →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Rs O e →
      (∀ T : Matrix (Fin k) (Fin k) ℂ, (∀ a, T * leftMulR (frobRegAlg Rs) a = leftMulR (frobRegAlg Rs) a * T) →
        (∀ a, T * rightMulR (frobRegAlg Rs) a = rightMulR (frobRegAlg Rs) a * T) →
        (∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) hpc, IsTwoLetterPart B.X →
          MatrixPassNatural
            (Rs.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
            (Rs.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) T) →
        ∃ c : ℂ, regAlgProd (frobRegAlg Rs) e (T *ᵥ (frobRegAlg Rs).unit) = c • e) →
      regAlgProd (frobRegAlg Rs) e sp' = e →
      leftCut M xfer roots conj keep positive d lxfer hpc Rs e (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)
        ≠ 0 →
      ∃ e' : Fin k → ℂ, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc Rs e' ∧
        regAlgProd (frobRegAlg Rs) e' sp = e' ∧
        leftCut M xfer roots conj keep positive d lxfer hpc Rs e (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)
          = rightCut M xfer roots conj keep positive d lxfer hpc Rs e'
            (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x))
    (hright : ∀ e, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc Rs e →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Rs O e →
      (∀ T : Matrix (Fin k) (Fin k) ℂ, (∀ a, T * leftMulR (frobRegAlg Rs) a = leftMulR (frobRegAlg Rs) a * T) →
        (∀ a, T * rightMulR (frobRegAlg Rs) a = rightMulR (frobRegAlg Rs) a * T) →
        (∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) hpc, IsTwoLetterPart B.X →
          MatrixPassNatural
            (Rs.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
            (Rs.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) T) →
        ∃ c : ℂ, regAlgProd (frobRegAlg Rs) e (T *ᵥ (frobRegAlg Rs).unit) = c • e) →
      regAlgProd (frobRegAlg Rs) e sp = e →
      rightCut M xfer roots conj keep positive d lxfer hpc Rs e (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)
        ≠ 0 →
      ∃ e' : Fin k → ℂ, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc Rs e' ∧
        regAlgProd (frobRegAlg Rs) e' sp' = e' ∧
        rightCut M xfer roots conj keep positive d lxfer hpc Rs e (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)
          = leftCut M xfer roots conj keep positive d lxfer hpc Rs e'
            (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x))
    (carryR : ∀ z z', IsCProj M xfer roots conj keep positive d lxfer hpc Rs O z → RegAlgCentral (frobRegAlg Rs) z' →
      regAlgProd (frobRegAlg Rs) z' z' = z' → regAlgProd (frobRegAlg Rs) z' sp = z' →
      leftCut M xfer roots conj keep positive d lxfer hpc Rs z (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)
        = rightCut M xfer roots conj keep positive d lxfer hpc Rs z'
          (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Rs O z')
    (carryL : ∀ z z', IsCProj M xfer roots conj keep positive d lxfer hpc Rs O z → RegAlgCentral (frobRegAlg Rs) z' →
      regAlgProd (frobRegAlg Rs) z' z' = z' → regAlgProd (frobRegAlg Rs) z' sp' = z' →
      rightCut M xfer roots conj keep positive d lxfer hpc Rs z (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)
        = leftCut M xfer roots conj keep positive d lxfer hpc Rs z'
          (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Rs O z')
    {k₀ k₁ : Fin k → ℂ} (hk₀ : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₀)
    (hk₁ : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₁)
    (hrun : leftCut M xfer roots conj keep positive d lxfer hpc Rs k₀
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
      rightCut M xfer roots conj keep positive d lxfer hpc Rs k₁
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x))
    (hne : rightCut M xfer roots conj keep positive d lxfer hpc Rs k₁
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ≠ 0) :
    (∀ e, IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
        Rs O k₀ e →
      ∃! e', IsNumberedCutUnder M xfer roots conj keep positive d lxfer
          (partCFamily M xfer roots conj keep positive d hpc) Rs O k₁ e' ∧
        leftCut M xfer roots conj keep positive d lxfer hpc Rs e (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)
          = rightCut M xfer roots conj keep positive d lxfer hpc Rs e'
            (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ∧
        rightCut M xfer roots conj keep positive d lxfer hpc Rs e'
          (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ≠ 0) ∧
    ∃ φ : {e // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) Rs O k₀ e} ≃
      {e' // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) Rs O k₁ e'},
      ∀ e, leftCut M xfer roots conj keep positive d lxfer hpc Rs e.1
          (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
        rightCut M xfer roots conj keep positive d lxfer hpc Rs (φ e).1
          (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ∧
        rightCut M xfer roots conj keep positive d lxfer hpc Rs (φ e).1
          (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ≠ 0 := by
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc Rs x
  set S := printedCuts M xfer roots conj keep positive d lxfer hpc Rs
  set Cc := IsCProj M xfer roots conj keep positive d lxfer hpc Rs O
  have hS := printedCuts_laws M xfer roots conj keep positive d lxfer hpc Rs
  have hcut := isCCut_iff_isNumberedCutUnder M xfer roots conj keep positive d lxfer hpc Rs O
  have hstar : ∀ z, RegAlgCentral (frobRegAlg Rs) z → regAlgProd (frobRegAlg Rs) z z = z →
      regAlgStar (frobRegAlg Rs) z = z := fun z hz hzz => centralIdem_star M xfer roots conj keep positive d lxfer hpc Rs hz hzz
  have hreal : ∀ z, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs z → Cc z := fun z hz =>
    ⟨realisableCentralProj_inNumberedC_of_nonempty M xfer roots conj keep positive d lxfer hpc hper
      ⟨Sum.inr (Sum.inl ()), partCFamily_bundle_nonempty M xfer roots conj keep positive d hpc _⟩ Rs O hz,
      hz.2.2.1, hz.2.1⟩
  have hne₀ : leftCut M xfer roots conj keep positive d lxfer hpc Rs k₀ G ≠ 0 := by rw [hrun]; exact hne
  have hk₀a := minimalRealisable_le_leftEnd M xfer roots conj keep positive d lxfer hpc hper Rs hsp' hsp'r hk₀ hne₀
  have hk₁b := minimalRealisable_le_rightEnd M xfer roots conj keep positive d lxfer hpc hper Rs hsp hspr hk₁ hne
  have hscal : ∀ kk e, IsNumberedCutUnder M xfer roots conj keep positive d lxfer
      (partCFamily M xfer roots conj keep positive d hpc) Rs O kk e → _ :=
    fun kk e he => cut_closedDiagramsScalar M xfer roots conj keep positive d lxfer hpc Rs O he
  have key := CutAlgebra.lemma_15_74_piece (S := S) (Cc := Cc) (G := G) (spa := sp') (spb := sp) (k₀ := k₀) (k := k₁) hS
    (fun z hz => isCProj_central_idem M xfer roots conj keep positive d lxfer hpc Rs O hz)
    (fun x y hx hy => isCProj_prod M xfer roots conj keep positive d lxfer hpc Rs O hx hy)
    (fun f hf => isCProj_sum_cuts M xfer roots conj keep positive d lxfer hpc Rs O hf)
    (fun y hy hyy hys h0 => isLeftEndProj_faithful M xfer roots conj keep positive d lxfer hpc Rs hsp' y hy hyy hys h0)
    (fun x y hx hxx hy hyy hxy hys h =>
      isRightEndProj_eq_of_le M xfer roots conj keep positive d lxfer hpc Rs hsp hx hxx hy hyy hxy hys h)
    (fun y hy hyy hys h0 => isRightEndProj_faithful M xfer roots conj keep positive d lxfer hpc Rs hsp y hy hyy hys h0)
    (fun z z' hz hz' hzz' hzs h => ⟨carryR z z' hz hz' hzz' hzs h, hstar z' hz' hzz', hzz'⟩)
    (fun z z' hz hz' hzz' hzs h => ⟨carryL z z' hz hz' hzz' hzs h, hstar z' hz' hzz', hzz'⟩)
    (hreal k₀ hk₀.1) (hreal k₁ hk₁.1) hk₀a hrun
    (fun e he => by
      have he' := (hcut k₀ e).1 he
      have hea : regAlgProd (frobRegAlg Rs) e sp' = e := by
        have h1 := hS.assoc e k₀ sp'
        change regAlgProd (frobRegAlg Rs) (regAlgProd (frobRegAlg Rs) e k₀) sp' =
          regAlgProd (frobRegAlg Rs) e (regAlgProd (frobRegAlg Rs) k₀ sp') at h1
        rw [hk₀a, he'.2.2.2.1] at h1
        exact h1
      have hne' : leftCut M xfer roots conj keep positive d lxfer hpc Rs e G ≠ 0 := fun h0 =>
        he'.2.2.2.2.1 (isLeftEndProj_faithful M xfer roots conj keep positive d lxfer hpc Rs hsp' e he'.1.1
          he'.2.2.1 hea h0)
      obtain ⟨f, hf, hfs, hfe⟩ := hleft e ⟨he'.1.1, he'.2.2.1, he'.2.1⟩ he'.1 (hscal k₀ e he') hea hne'
      exact ⟨f, hf.1, hf.2.1, hfs, hfe⟩)
    (fun e he => by
      have he' := (hcut k₁ e).1 he
      have heb : regAlgProd (frobRegAlg Rs) e sp = e := by
        have h1 := hS.assoc e k₁ sp
        change regAlgProd (frobRegAlg Rs) (regAlgProd (frobRegAlg Rs) e k₁) sp =
          regAlgProd (frobRegAlg Rs) e (regAlgProd (frobRegAlg Rs) k₁ sp) at h1
        rw [hk₁b, he'.2.2.2.1] at h1
        exact h1
      have hne' : rightCut M xfer roots conj keep positive d lxfer hpc Rs e G ≠ 0 := fun h0 =>
        he'.2.2.2.2.1 (isRightEndProj_faithful M xfer roots conj keep positive d lxfer hpc Rs hsp e he'.1.1
          he'.2.2.1 heb h0)
      obtain ⟨f, hf, hfs, hfe⟩ := hright e ⟨he'.1.1, he'.2.2.1, he'.2.1⟩ he'.1 (hscal k₁ e he') heb hne'
      exact ⟨f, hf.1, hf.2.1, hfs, hfe⟩)
    (fun x y hx hxx hy hyy hxy hys h =>
      isLeftEndProj_eq_of_le M xfer roots conj keep positive d lxfer hpc Rs hsp' hx hxx hy hyy hxy hys h) hk₁b
  obtain ⟨h1, φ, hφ⟩ := key
  refine ⟨fun e he => ?_, ?_⟩
  · obtain ⟨e', ⟨he'1, he'2, he'3⟩, hu⟩ := h1 e ((hcut k₀ e).2 he)
    exact ⟨e', ⟨(hcut k₁ e').1 he'1, he'2, he'3⟩, fun e'' ⟨h''1, h''2, h''3⟩ => hu e'' ⟨(hcut k₁ e'').2 h''1, h''2, h''3⟩⟩
  · let ψ₀ : {e // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) Rs O k₀ e} ≃ {e // S.IsCCut Cc k₀ e} :=
      Equiv.subtypeEquivRight fun e => (hcut k₀ e).symm
    let ψ₁ : {e // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) Rs O k₁ e} ≃ {e // S.IsCCut Cc k₁ e} :=
      Equiv.subtypeEquivRight fun e => (hcut k₁ e).symm
    exact ⟨ψ₀.trans (φ.trans ψ₁.symm), fun e => hφ (ψ₀ e)⟩


/-! ### The cuts of a string of pieces -/

/-- The left action on `𝒩 ⊗ (Vᵛ V)^(n+1)` read on `(𝒩 ⊗ Vᵛ V) ⊗ (Vᵛ V)^n` is the left action on the first doubled
wire. -/
theorem leftMulR_kron_doubledSplit
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (n : ℕ) (z : Fin k → ℂ) :
    leftMulR (frobRegAlg Rs) z ⊗ₖ (1 : Matrix (strType q (doubledWord (n + 1))) (strType q (doubledWord (n + 1))) ℂ) =
      (numLeft M xfer roots conj keep positive d lxfer hpc Rs z ⊗ₖ
        (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)).submatrix
        (doubledSplit n) (doubledSplit n) := by
  ext ⟨i, s⟩ ⟨j, s'⟩
  set f := strAppendEquiv (q := q) [false, true] (doubledWord n) with hf
  have key : ∀ a : Fin k × strType q (doubledWord (n + 1)), doubledSplit (k := k) n a =
      ((a.1, (f a.2).1), (f a.2).2) := fun a => rfl
  rw [Matrix.submatrix_apply, key, key]
  simp only [numLeft, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hiff : s = s' ↔ (f s).1 = (f s').1 ∧ (f s).2 = (f s').2 :=
    ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨a, b⟩ => f.injective (Prod.ext a b)⟩
  simp only [hiff]
  split_ifs <;> simp_all

/-- **A cut reaching a cut along a string, letter by letter, gives the cut equation of the string**: if
`e G₁ = G₁ e₁`, `e₁ G₂ = G₂ e₂`, … with central `eᵢ` and the last `ẽ`, then `e T = T ẽ` for the string
`T = G₁ ⊗_𝒩 G₂ ⊗_𝒩 ⋯` (`(Y z) ⊗_𝒩 T′ = Y ⊗_𝒩 (z T′)` for central `z`). -/
theorem pieceString_cut_of_reach
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) :
    ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) {e e' : Fin k → ℂ}, RegAlgCentral (frobRegAlg Rs) e →
      (printedCuts M xfer roots conj keep positive d lxfer hpc Rs).StringReach
        (IsCProj M xfer roots conj keep positive d lxfer hpc Rs O) e
        (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2)) e' →
      (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
          (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
          pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) =
        pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) *
          numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length e'
  | [], e, e', he, h => by
    change e = e' at h
    subst h
    change (leftMulR (frobRegAlg Rs) e ⊗ₖ _) * 1 = 1 * (rightMulR (frobRegAlg Rs) e ⊗ₖ _)
    rw [Matrix.mul_one, Matrix.one_mul, ← he]
  | (x, k₁) :: L, e, e', he, ⟨e₁, he₁, heq, _hne, hr⟩ => by
    have he₁c : RegAlgCentral (frobRegAlg Rs) e₁ := he₁.1.1.1
    have ih := pieceString_cut_of_reach Rs O L he₁c hr
    have heq' : leftCut M xfer roots conj keep positive d lxfer hpc Rs e
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
      rightCut M xfer roots conj keep positive d lxfer hpc Rs e₁
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) := heq
    have hlen : ((x, k₁) :: L).map Prod.fst = x :: L.map Prod.fst := rfl
    rw [hlen, pieceString_rightCut, ← ih]
    change (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q (doubledWord ((L.map Prod.fst).length + 1)))
        (strType q (doubledWord ((L.map Prod.fst).length + 1))) ℂ)) *
        ((pieceProj M xfer roots conj keep positive d lxfer hpc Rs x ⊗ₖ 1) *
          afterDoubled M xfer roots conj keep positive d lxfer hpc Rs
            (pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst))).submatrix
          (doubledSplit _) (doubledSplit _) = _
    rw [leftMulR_kron_doubledSplit, Matrix.submatrix_mul_equiv, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
    rw [show numLeft M xfer roots conj keep positive d lxfer hpc Rs e *
        pieceProj M xfer roots conj keep positive d lxfer hpc Rs x =
        leftCut M xfer roots conj keep positive d lxfer hpc Rs e
          (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) from rfl, heq']
    unfold rightCut
    have hk : (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x *
        numRight M xfer roots conj keep positive d lxfer hpc Rs e₁) ⊗ₖ
          (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
            (strType q (doubledWord (L.map Prod.fst).length)) ℂ) =
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x ⊗ₖ
          (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
            (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
        (numRight M xfer roots conj keep positive d lxfer hpc Rs e₁ ⊗ₖ
          (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
            (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hk, afterDoubled_mul, ← afterDoubled_rightMulR, ← he₁c, Matrix.mul_assoc]



/-- **Lemma 15.74 (T1) along a string of pieces at the family of Lemma 15.67(a)**, from (T1) for every piece and the
nonvanishing of the cut strings: for a string `T₁` of pieces running from a minimal realisable `k₀` to `k` (each letter
`Θ_x` with `kᵢ₋₁ Θ_x = Θ_x kᵢ ≠ 0`, `kᵢ` minimal realisable), every cut `e ≤ k₀` of `𝒞` has exactly one cut `ẽ ≤ k`
with `e T₁ = T₁ ẽ ≠ 0`, and `e ↦ ẽ` is a bijection from the cuts below `k₀` onto the cuts below `k`. -/
theorem lemma_15_74_string_printed_of
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))
    (hpiece : ∀ (x : Cs.X pieceSort) (k₀ k₁ : Fin k → ℂ),
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₀ →
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₁ →
      leftCut M xfer roots conj keep positive d lxfer hpc Rs k₀ (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)
        = rightCut M xfer roots conj keep positive d lxfer hpc Rs k₁
          (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) →
      rightCut M xfer roots conj keep positive d lxfer hpc Rs k₁ (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)
        ≠ 0 →
      (∀ e, IsNumberedCutUnder M xfer roots conj keep positive d lxfer
          (partCFamily M xfer roots conj keep positive d hpc) Rs O k₀ e →
        ∃! e', IsNumberedCutUnder M xfer roots conj keep positive d lxfer
            (partCFamily M xfer roots conj keep positive d hpc) Rs O k₁ e' ∧
          leftCut M xfer roots conj keep positive d lxfer hpc Rs e
              (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
            rightCut M xfer roots conj keep positive d lxfer hpc Rs e'
              (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ∧
          rightCut M xfer roots conj keep positive d lxfer hpc Rs e'
            (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ≠ 0) ∧
      ∃ φ : {e // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
          (partCFamily M xfer roots conj keep positive d hpc) Rs O k₀ e} ≃
        {e' // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
          (partCFamily M xfer roots conj keep positive d hpc) Rs O k₁ e'},
        ∀ e, leftCut M xfer roots conj keep positive d lxfer hpc Rs e.1
            (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
          rightCut M xfer roots conj keep positive d lxfer hpc Rs (φ e).1
            (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ∧
          rightCut M xfer roots conj keep positive d lxfer hpc Rs (φ e).1
            (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ≠ 0)
    (hnz : ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) (k₀ e e' : Fin k → ℂ),
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₀ →
      (printedCuts M xfer roots conj keep positive d lxfer hpc Rs).StringRuns
        (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs) k₀
        (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2)) →
      IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
        Rs O k₀ e →
      (printedCuts M xfer roots conj keep positive d lxfer hpc Rs).StringReach
        (IsCProj M xfer roots conj keep positive d lxfer hpc Rs O) e
        (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2)) e' →
      pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) *
        numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length e' ≠ 0)
    (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ : Fin k → ℂ}
    (hk₀ : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₀)
    (hL : (printedCuts M xfer roots conj keep positive d lxfer hpc Rs).StringRuns
      (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs) k₀
      (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2))) :
    (∀ e, IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) Rs O k₀ e →
      ∃! e', IsNumberedCutUnder M xfer roots conj keep positive d lxfer
          (partCFamily M xfer roots conj keep positive d hpc) Rs O
          (CutAlgebra.stringEnd k₀ (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2)))
          e' ∧
        (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
            (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
            pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) =
          pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) *
            numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length e' ∧
        pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) *
            numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length e' ≠ 0) ∧
    ∃ φ : {e // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) Rs O k₀ e} ≃
      {e' // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) Rs O
        (CutAlgebra.stringEnd k₀ (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2)))
        e'},
      ∀ e, (leftMulR (frobRegAlg Rs) e.1 ⊗ₖ (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
            (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
            pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) =
          pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) *
            numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length (φ e).1 := by
  set S := printedCuts M xfer roots conj keep positive d lxfer hpc Rs
  set Cc := IsCProj M xfer roots conj keep positive d lxfer hpc Rs O
  have hS := printedCuts_laws M xfer roots conj keep positive d lxfer hpc Rs
  have hcut := isCCut_iff_isNumberedCutUnder M xfer roots conj keep positive d lxfer hpc Rs O
  have hpc' : ∀ (x : Cs.X pieceSort) (k₀ k₁ : Fin k → ℂ),
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₀ →
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₁ →
      S.a k₀ (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
        S.b k₁ (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) →
      S.b k₁ (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ≠ 0 →
      (∀ e, S.IsCCut Cc k₀ e → ∃! e', S.IsCCut Cc k₁ e' ∧
        S.a e (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
          S.b e' (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ∧
        S.b e' (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ≠ 0) ∧
      ∃ φ : {e // S.IsCCut Cc k₀ e} ≃ {e' // S.IsCCut Cc k₁ e'},
        ∀ e, S.a e.1 (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
            S.b (φ e).1 (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ∧
          S.b (φ e).1 (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ≠ 0 := by
    intro x k₀ k₁ hk₀ hk₁ hrun hne
    obtain ⟨h1, φ, hφ⟩ := hpiece x k₀ k₁ hk₀ hk₁ hrun hne
    refine ⟨fun e he => ?_, ?_⟩
    · obtain ⟨e', ⟨h'1, h'2, h'3⟩, hu⟩ := h1 e ((hcut k₀ e).1 he)
      exact ⟨e', ⟨(hcut k₁ e').2 h'1, h'2, h'3⟩, fun e'' h'' => hu e'' ⟨(hcut k₁ e'').1 h''.1, h''.2.1, h''.2.2⟩⟩
    · let ψ₀ : {e // S.IsCCut Cc k₀ e} ≃ {e // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
          (partCFamily M xfer roots conj keep positive d hpc) Rs O k₀ e} :=
        Equiv.subtypeEquivRight fun e => hcut k₀ e
      let ψ₁ : {e // S.IsCCut Cc k₁ e} ≃ {e // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
          (partCFamily M xfer roots conj keep positive d hpc) Rs O k₁ e} :=
        Equiv.subtypeEquivRight fun e => hcut k₁ e
      exact ⟨ψ₀.trans (φ.trans ψ₁.symm), fun e => hφ (ψ₀ e)⟩
  have key := CutAlgebra.lemma_15_74_string (S := S) (Cc := Cc)
    (MinR := MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs)
    (pieceProj M xfer roots conj keep positive d lxfer hpc Rs) hpc' L hk₀ hL
  obtain ⟨h1, φ, hφ⟩ := key
  have hN0 : numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length 0 = 0 := by
    have h := numRightString_sub M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length 0 0
    rwa [sub_self, sub_self] at h
  refine ⟨fun e he => ?_, ?_⟩
  · have heC := (hcut k₀ e).2 he
    obtain ⟨e', ⟨he', hr⟩, -⟩ := h1 e heC
    have heq := pieceString_cut_of_reach M xfer roots conj keep positive d lxfer hpc Rs O L he.1.1 hr
    have hne := hnz L k₀ e e' hk₀ hL he hr
    refine ⟨e', ⟨(hcut _ e').1 he', heq, hne⟩, fun e'' h'' => ?_⟩
    obtain ⟨he'', heq'', -⟩ := h''
    by_contra hdiff
    apply hne
    have horth := CutAlgebra.cut_orth hS (fun z hz => isCProj_central_idem M xfer roots conj keep positive d lxfer hpc
      Rs O hz) (fun x y hx hy => isCProj_prod M xfer roots conj keep positive d lxfer hpc Rs O hx hy) he'
      ((hcut _ e'').2 he'') (Ne.symm hdiff)
    have hidem := he'.2.1
    calc pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) *
          numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length e'
        = pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) *
          numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length e' *
          numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length e' := by
          rw [Matrix.mul_assoc, ← numRightString_prod, he'.1.2.2]
      _ = pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) *
          numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length
            (regAlgProd (frobRegAlg Rs) e' e'') := by
          rw [← heq, heq'', Matrix.mul_assoc, ← numRightString_prod]
      _ = 0 := by
          change _ * numRightString M xfer roots conj keep positive d lxfer hpc Rs _ (S.p e' e'') = 0
          rw [horth, hN0, Matrix.mul_zero]
  · let ψ₀ : {e // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) Rs O k₀ e} ≃ {e // S.IsCCut Cc k₀ e} :=
      Equiv.subtypeEquivRight fun e => (hcut k₀ e).symm
    let ψ₁ : {e // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) Rs O (CutAlgebra.stringEnd k₀
          (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2))) e} ≃
        {e // S.IsCCut Cc (CutAlgebra.stringEnd k₀
          (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2))) e} :=
      Equiv.subtypeEquivRight fun e => (hcut _ e).symm
    exact ⟨ψ₀.trans (φ.trans ψ₁.symm), fun e =>
      pieceString_cut_of_reach M xfer roots conj keep positive d lxfer hpc Rs O L e.2.1.1 (hφ (ψ₀ e))⟩


/-- **One letter of a string cut by a central projection at the left**: for central `e`, `e₁` with `e G = G e₁`,
`e (G ⊗_𝒩 T′) = G ⊗_𝒩 (e₁ T′)`. -/
theorem pieceString_leftCut_cons
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (x : Cs.X pieceSort) (xs : List (Cs.X pieceSort)) {e e₁ : Fin k → ℂ}
    (he₁ : RegAlgCentral (frobRegAlg Rs) e₁)
    (heq : leftCut M xfer roots conj keep positive d lxfer hpc Rs e
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
      rightCut M xfer roots conj keep positive d lxfer hpc Rs e₁
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)) :
    (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q (doubledWord (xs.length + 1)))
        (strType q (doubledWord (xs.length + 1))) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc Rs (x :: xs) =
      ((pieceProj M xfer roots conj keep positive d lxfer hpc Rs x ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
        afterDoubled M xfer roots conj keep positive d lxfer hpc Rs
          ((leftMulR (frobRegAlg Rs) e₁ ⊗ₖ
              (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
            pieceString M xfer roots conj keep positive d lxfer hpc Rs xs)).submatrix
        (doubledSplit xs.length) (doubledSplit xs.length) := by
  change (leftMulR (frobRegAlg Rs) e ⊗ₖ _) *
      ((pieceProj M xfer roots conj keep positive d lxfer hpc Rs x ⊗ₖ 1) *
        afterDoubled M xfer roots conj keep positive d lxfer hpc Rs
          (pieceString M xfer roots conj keep positive d lxfer hpc Rs xs)).submatrix
        (doubledSplit _) (doubledSplit _) = _
  rw [leftMulR_kron_doubledSplit, Matrix.submatrix_mul_equiv, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]
  rw [show numLeft M xfer roots conj keep positive d lxfer hpc Rs e *
      pieceProj M xfer roots conj keep positive d lxfer hpc Rs x =
      leftCut M xfer roots conj keep positive d lxfer hpc Rs e
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) from rfl, heq]
  unfold rightCut
  have hk : (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x *
      numRight M xfer roots conj keep positive d lxfer hpc Rs e₁) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ) =
      (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
      (numRight M xfer roots conj keep positive d lxfer hpc Rs e₁ ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hk, afterDoubled_mul, ← afterDoubled_rightMulR, ← he₁, Matrix.mul_assoc]

/-- The partial trace over the doubled wire of an operator placed after it: `tr(c^*(1 ⊗ X)c) = c^*(1 ⊗ tr X)c`
read before closing, i.e. `tr_T (afterDoubled X) = c^* (1 ⊗ tr_T X) c`. -/
theorem ptrR_afterDoubled
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) {T : Type} [Fintype T] [DecidableEq T] (X : Matrix (Fin k × T) (Fin k × T) ℂ) :
    SymPlGH.Evaluation.Odd.Codes.ptrR (afterDoubled M xfer roots conj keep positive d lxfer hpc Rs X) =
      (Rs.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ *
        ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ
          SymPlGH.Evaluation.Odd.Codes.ptrR X) *
        Rs.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) := by
  unfold afterDoubled
  refine (ptrR_sandwich _ _ _).trans ?_
  rw [ptrR_one_kron_assoc]

/-- The partial trace over `(Vᵛ V)^(n+1)` read on `(𝒩 ⊗ Vᵛ V) ⊗ (Vᵛ V)^n` is the iterated partial trace. -/
theorem ptrR_doubledSplit
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ} (n : ℕ)
    (Z : Matrix ((Fin k × strType q [false, true]) × strType q (doubledWord n))
      ((Fin k × strType q [false, true]) × strType q (doubledWord n)) ℂ) :
    SymPlGH.Evaluation.Odd.Codes.ptrR (Z.submatrix (doubledSplit n) (doubledSplit n)) =
      SymPlGH.Evaluation.Odd.Codes.ptrR (SymPlGH.Evaluation.Odd.Codes.ptrR Z) := by
  ext a b
  simp only [SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.of_apply, Matrix.submatrix_apply]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (strAppendEquiv (q := q) [false, true] (doubledWord n)) _ _ fun s => rfl

/-- The partial trace over a one-point factor. -/
theorem ptrR_kron_one_unit {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ) :
    SymPlGH.Evaluation.Odd.Codes.ptrR (A ⊗ₖ (1 : Matrix Unit Unit ℂ)) = A := by
  ext a b
  simp [SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.kroneckerMap_apply]

/-- **The right action on the doubled wire is the right multiplication carried by the passage**:
`r(z) = c^* (1 ⊗ R_z) c`. -/
theorem numRight_eq_carried
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (z : Fin k → ℂ) :
    numRight M xfer roots conj keep positive d lxfer hpc Rs z =
      (Rs.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ *
        ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ rightMulR (frobRegAlg Rs) z) *
        Rs.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) := by
  have h := congrArg SymPlGH.Evaluation.Odd.Codes.ptrR
    (afterDoubled_rightMulR M xfer roots conj keep positive d lxfer hpc Rs (T := Unit) z)
  rw [ptrR_afterDoubled, ptrR_kron_one_unit, ptrR_kron_one_unit] at h
  exact h.symm

/-- **The closure of a cut string from the right** (the left weight, letter by letter): if the closure of every piece
from the right is `r L_(sp′)` and every minimal realisable projection meeting a piece at its left end lies below its
left end projection, then for a string running from `k₀` and a cut `e ≤ k₀` reaching `ẽ` letter by letter, the
closure of `e T` over all its doubled wires is `r^N L_e`. -/
theorem ptrR_leftCut_pieceString
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) {r : ℂ}
    (htr : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrR
      (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
        r • leftMulR (frobRegAlg Rs)
          (leftEndProj M xfer roots conj keep positive d lxfer hpc Rs
            (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)))
    (hle : ∀ (x : Cs.X pieceSort) (k₀ k₁ : Fin k → ℂ),
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₀ →
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₁ →
      leftCut M xfer roots conj keep positive d lxfer hpc Rs k₀ (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)
        = rightCut M xfer roots conj keep positive d lxfer hpc Rs k₁
          (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) →
      rightCut M xfer roots conj keep positive d lxfer hpc Rs k₁ (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)
        ≠ 0 →
      regAlgProd (frobRegAlg Rs) k₀ (leftEndProj M xfer roots conj keep positive d lxfer hpc Rs
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)) = k₀) :
    ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ e e' : Fin k → ℂ},
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₀ →
      (printedCuts M xfer roots conj keep positive d lxfer hpc Rs).StringRuns
        (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs) k₀
        (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2)) →
      (printedCuts M xfer roots conj keep positive d lxfer hpc Rs).IsCCut
        (IsCProj M xfer roots conj keep positive d lxfer hpc Rs O) k₀ e →
      (printedCuts M xfer roots conj keep positive d lxfer hpc Rs).StringReach
        (IsCProj M xfer roots conj keep positive d lxfer hpc Rs O) e
        (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2)) e' →
      SymPlGH.Evaluation.Odd.Codes.ptrR
        ((leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
          (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
          pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst)) =
        r ^ L.length • leftMulR (frobRegAlg Rs) e
  | [], k₀, e, e', _, _, _, _ => by
    rw [List.length_nil, pow_zero, one_smul]
    have h := ptrR_kron_one (Y := strType q (doubledWord 0)) (leftMulR (frobRegAlg Rs) e)
    rw [show Fintype.card (strType q (doubledWord 0)) = 1 from rfl, Nat.cast_one, one_smul] at h
    exact (congrArg SymPlGH.Evaluation.Odd.Codes.ptrR (Matrix.mul_one _)).trans h
  | (x, k₁) :: L, k₀, e, e', hk₀, ⟨hrun, hne, hk₁, hL⟩, he, ⟨e₁, he₁, heq, _hne₁, hr⟩ => by
    have hS := printedCuts_laws M xfer roots conj keep positive d lxfer hpc Rs
    have he₁c : RegAlgCentral (frobRegAlg Rs) e₁ := he₁.1.1.1
    have ih := ptrR_leftCut_pieceString Rs O htr hle L hk₁ hL he₁ hr
    have heq' : leftCut M xfer roots conj keep positive d lxfer hpc Rs e
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
      rightCut M xfer roots conj keep positive d lxfer hpc Rs e₁
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) := heq
    have hk₀a := hle x k₀ k₁ hk₀ hk₁ hrun hne
    have hea : regAlgProd (frobRegAlg Rs) e (leftEndProj M xfer roots conj keep positive d lxfer hpc Rs
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)) = e := by
      have h1 := hS.assoc e k₀ (leftEndProj M xfer roots conj keep positive d lxfer hpc Rs
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x))
      have he21 : regAlgProd (frobRegAlg Rs) e k₀ = e := he.2.1
      change regAlgProd (frobRegAlg Rs) (regAlgProd (frobRegAlg Rs) e k₀) _ =
        regAlgProd (frobRegAlg Rs) e (regAlgProd (frobRegAlg Rs) k₀ _) at h1
      rw [hk₀a, he21] at h1
      exact h1
    change SymPlGH.Evaluation.Odd.Codes.ptrR
        ((leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q (doubledWord ((L.map Prod.fst).length + 1)))
          (strType q (doubledWord ((L.map Prod.fst).length + 1))) ℂ)) *
          pieceString M xfer roots conj keep positive d lxfer hpc Rs (x :: L.map Prod.fst)) = _
    rw [pieceString_leftCut_cons M xfer roots conj keep positive d lxfer hpc Rs x (L.map Prod.fst) he₁c heq']
    rw [ptrR_doubledSplit (Cs := Cs)]
    refine (congrArg SymPlGH.Evaluation.Odd.Codes.ptrR (ptrR_kron_one_mul' _ _)).trans ?_
    rw [ptrR_afterDoubled, ih, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, he₁c,
      ← numRight_eq_carried]
    refine (ptrR_smul_any _ _).trans ?_
    rw [show pieceProj M xfer roots conj keep positive d lxfer hpc Rs x *
        numRight M xfer roots conj keep positive d lxfer hpc Rs e₁ =
        rightCut M xfer roots conj keep positive d lxfer hpc Rs e₁
          (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) from rfl, ← heq']
    unfold leftCut numLeft
    rw [show SymPlGH.Evaluation.Odd.Codes.ptrR ((leftMulR (frobRegAlg Rs) e ⊗ₖ
        (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
        pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
        leftMulR (frobRegAlg Rs) e * SymPlGH.Evaluation.Odd.Codes.ptrR
          (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) from ptrR_kron_one_mul' _ _,
      htr, Matrix.mul_smul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc Rs), hea, smul_smul,
      List.length_cons, pow_succ]

/-- **A cut string does not vanish**: under the hypotheses of `ptrR_leftCut_pieceString`, with `r ≠ 0`, for a cut
`e ≤ k₀` reaching `ẽ` along the string, `T ẽ = e T ≠ 0`. -/
theorem pieceString_rightCut_ne_zero
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) {r : ℂ} (hr0 : r ≠ 0)
    (htr : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrR
      (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
        r • leftMulR (frobRegAlg Rs)
          (leftEndProj M xfer roots conj keep positive d lxfer hpc Rs
            (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)))
    (hle : ∀ (x : Cs.X pieceSort) (k₀ k₁ : Fin k → ℂ),
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₀ →
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₁ →
      leftCut M xfer roots conj keep positive d lxfer hpc Rs k₀ (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)
        = rightCut M xfer roots conj keep positive d lxfer hpc Rs k₁
          (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) →
      rightCut M xfer roots conj keep positive d lxfer hpc Rs k₁ (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)
        ≠ 0 →
      regAlgProd (frobRegAlg Rs) k₀ (leftEndProj M xfer roots conj keep positive d lxfer hpc Rs
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)) = k₀)
    (L : List (Cs.X pieceSort × (Fin k → ℂ))) (k₀ e e' : Fin k → ℂ)
    (hk₀ : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₀)
    (hL : (printedCuts M xfer roots conj keep positive d lxfer hpc Rs).StringRuns
      (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs) k₀
      (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2)))
    (he : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      Rs O k₀ e)
    (hr : (printedCuts M xfer roots conj keep positive d lxfer hpc Rs).StringReach
      (IsCProj M xfer roots conj keep positive d lxfer hpc Rs O) e
      (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2)) e') :
    pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) *
      numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length e' ≠ 0 := by
  have hcut := (isCCut_iff_isNumberedCutUnder M xfer roots conj keep positive d lxfer hpc Rs O k₀ e).2 he
  have htrace := ptrR_leftCut_pieceString M xfer roots conj keep positive d lxfer hpc hper Rs O htr hle L hk₀ hL hcut hr
  rw [pieceString_cut_of_reach M xfer roots conj keep positive d lxfer hpc Rs O L he.1.1 hr] at htrace
  intro h0
  rw [h0] at htrace
  have hz : SymPlGH.Evaluation.Odd.Codes.ptrR (0 : Matrix (Fin k × strType q (doubledWord (L.map Prod.fst).length))
      (Fin k × strType q (doubledWord (L.map Prod.fst).length)) ℂ) = 0 := by
    ext a b; simp [SymPlGH.Evaluation.Odd.Codes.ptrR]
  rw [hz] at htrace
  have hL0 : leftMulR (frobRegAlg Rs) e = 0 :=
    (smul_eq_zero.mp htrace.symm).resolve_left (pow_ne_zero _ hr0)
  apply he.2.2.2.2.1
  rw [← eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit Rs) e, hL0, Matrix.zero_mulVec]


/-! ### `𝒞` is carried through a piece -/

/-- **Left multiplications commute with the right action through a carrier.** -/
theorem leftMul_comm_numberedRightAct
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) {U : Type} [Fintype U] [DecidableEq U]
    (V : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Carrier U) (a z : Fin k → ℂ) :
    (leftMulR (frobRegAlg Rs) a ⊗ₖ (1 : Matrix U U ℂ)) *
        SymPlGH.Paper.numberedRightAct (frobRegAlg Rs) (frobRefPass Rs V) z =
      SymPlGH.Paper.numberedRightAct (frobRegAlg Rs) (frobRefPass Rs V) z *
        (leftMulR (frobRegAlg Rs) a ⊗ₖ (1 : Matrix U U ℂ)) := by
  have hL := SymPlGH.Evaluation.Odd.Record.passLeft_of_passMul (frobRegAlg Rs) _ (frobRefPass_productLaw Rs V)
  rw [← SymPlGH.Paper.passRightAct_eq_numbered (frobRegAlg Rs) (frobRegAlg_assoc Rs) (frobRegAlg_mul_unit Rs) _ hL
    (frobRefPass_unit Rs V) z]
  exact SymPlGH.Evaluation.Odd.Record.leftMul_comm_rightAct (frobRegAlg Rs) (frobRegAlg_assoc Rs) _ hL a z

/-- **The right action through a carrier is antimultiplicative**: `r(z) r(w) = r(w z)`. -/
theorem numberedRightAct_mul'
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) {U : Type} [Fintype U] [DecidableEq U]
    (V : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Carrier U) (z w : Fin k → ℂ) :
    SymPlGH.Paper.numberedRightAct (frobRegAlg Rs) (frobRefPass Rs V) z *
        SymPlGH.Paper.numberedRightAct (frobRegAlg Rs) (frobRefPass Rs V) w =
      SymPlGH.Paper.numberedRightAct (frobRegAlg Rs) (frobRefPass Rs V) (regAlgProd (frobRegAlg Rs) w z) := by
  have hc := (Rs.carrierPass_unitary V).2
  rw [numberedRightAct_eq_carrierConj Rs V, numberedRightAct_eq_carrierConj Rs V,
    numberedRightAct_eq_carrierConj Rs V, rightMulR_regAlgProd _ (frobRegAlg_assoc Rs)]
  calc (Rs.carrierPass V)ᴴ * ((1 : Matrix U U ℂ) ⊗ₖ rightMulR (frobRegAlg Rs) z) * Rs.carrierPass V *
        ((Rs.carrierPass V)ᴴ * ((1 : Matrix U U ℂ) ⊗ₖ rightMulR (frobRegAlg Rs) w) * Rs.carrierPass V)
      = (Rs.carrierPass V)ᴴ * ((1 : Matrix U U ℂ) ⊗ₖ rightMulR (frobRegAlg Rs) z) *
          (Rs.carrierPass V * (Rs.carrierPass V)ᴴ) *
          ((1 : Matrix U U ℂ) ⊗ₖ rightMulR (frobRegAlg Rs) w) * Rs.carrierPass V := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hc, Matrix.mul_one, Matrix.mul_assoc (Rs.carrierPass V)ᴴ, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- For `z ∈ 𝒞`, the left action of `z` on `X^♮ ⊗_𝒩 Y` is its left action on the piece placed after `X^♮`. -/
theorem afterCarrier_numLeft_of_inC
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {z : Fin k → ℂ}
    (hz : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Rs O z) :
    afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc Rs B)
        (numLeft M xfer roots conj keep positive d lxfer hpc Rs z) =
      liftLeftAct M xfer roots conj keep positive d lxfer hpc Rs B z := by
  obtain ⟨-, -, -, -, -, -, -, h8⟩ :=
    inNumberedC_algebra M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Rs O
  have hr := h8 z hz B
  unfold numLeft liftLeftAct
  rw [afterCarrier_kron]
  congr 1
  rw [← hr, numberedRightAct_eq_carrierConj Rs, ← hz.1]

/-- **`𝒞` is carried through a piece, to its right end** (Lemma 15.74, proof): for a projection `z ∈ 𝒞` and a central
idempotent `z′ ≤ sp` with `zG = Gz′`, `z′ ∈ 𝒞`. The passage `R_{X,Y}` of the lift of every object of grade zero
carries `zX^♮ ⊗ Y = X^♮ ⊗ zY = X^♮ ⊗ Yz′` onto `Y ⊗ z′X^♮` and onto `Y ⊗ X^♮z′`, so the two actions of `z′` agree after
the piece, and by the faithfulness of tensoring with the piece (T0b) on `X^♮`. -/
theorem carry_right_printed
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) {sp : Fin k → ℂ}
    (hsp : IsRightEndProj M xfer roots conj keep positive d lxfer hpc Rs
      (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) sp)
    (hspC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      Rs O sp)
    {z z' : Fin k → ℂ} (hz : IsCProj M xfer roots conj keep positive d lxfer hpc Rs O z)
    (hz' : RegAlgCentral (frobRegAlg Rs) z') (hz'z' : regAlgProd (frobRegAlg Rs) z' z' = z')
    (hz's : regAlgProd (frobRegAlg Rs) z' sp = z')
    (heq : leftCut M xfer roots conj keep positive d lxfer hpc Rs z
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
      rightCut M xfer roots conj keep positive d lxfer hpc Rs z'
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)) :
    InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Rs O z' := by
  set A := frobRegAlg Rs
  have hA := frobRegAlg_assoc Rs
  obtain ⟨-, -, -, -, -, -, -, h8⟩ :=
    inNumberedC_algebra M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Rs O
  refine (inNumberedC_iff M xfer roots conj keep positive d lxfer _ Rs O z').2 ⟨hz', fun B => ?_⟩
  rw [← agree_iff_passNatural Rs _ z' hz']
  have hU := piecePass_unitary M xfer roots conj keep positive d lxfer hpc Rs B x
  have hran := piecePass_ranges M xfer roots conj keep positive d lxfer hpc Rs B x
  have hc := (Rs.carrierPass_unitary (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)).2
  have hIL := piecePass_intertwine_left M xfer roots conj keep positive d lxfer hpc Rs B x z
  have hIR := piecePass_intertwine_right M xfer roots conj keep positive d lxfer hpc Rs B x z'
  have hAIR := piecePass_adjoint_intertwine_right M xfer roots conj keep positive d lxfer hpc Rs B x z'
  have hP1h := liftPieceProj_herm M xfer roots conj keep positive d lxfer hpc Rs B x
  set V := bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc Rs x
  set Rp := piecePass M xfer roots conj keep positive d lxfer hpc Rs B x
  set P₁ := liftPieceProj M xfer roots conj keep positive d lxfer hpc Rs B x
  set P₂ := pieceLiftProj M xfer roots conj keep positive d lxfer hpc Rs B x
  set rB := bundleRightAct M xfer roots conj keep positive d lxfer hpc Rs B
  -- `z X^♮ ⊗ Y = X^♮ ⊗ Y z′`
  have hLP : liftLeftAct M xfer roots conj keep positive d lxfer hpc Rs B z * P₁ =
      P₁ * afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc Rs B)
        (numRight M xfer roots conj keep positive d lxfer hpc Rs z') := by
    rw [← afterCarrier_numLeft_of_inC M xfer roots conj keep positive d lxfer hpc Rs O B hz.1]
    change afterCarrier _ _ * afterCarrier _ G = afterCarrier _ G * afterCarrier _ _
    rw [afterCarrier_mul _ hc, afterCarrier_mul _ hc]
    exact congrArg _ heq
  have hP1R : P₁ * Rpᴴ = Rpᴴ := by
    have := congrArg Matrix.conjTranspose hran.2
    rwa [Matrix.conjTranspose_mul, hP1h] at this
  -- after the piece: `(z ⊗ 1) P₂ = r(z′) P₂`, and `P₂` commutes with `r(z′)`
  have h1 : (numLeft M xfer roots conj keep positive d lxfer hpc Rs z ⊗ₖ (1 : Matrix B.L B.L ℂ)) * P₂ =
      afterDoubled M xfer roots conj keep positive d lxfer hpc Rs (rB z') * P₂ := by
    calc (numLeft M xfer roots conj keep positive d lxfer hpc Rs z ⊗ₖ (1 : Matrix B.L B.L ℂ)) * P₂
        = (numLeft M xfer roots conj keep positive d lxfer hpc Rs z ⊗ₖ (1 : Matrix B.L B.L ℂ)) * Rp * Rpᴴ := by
          rw [← hU.2, Matrix.mul_assoc]
      _ = Rp * (liftLeftAct M xfer roots conj keep positive d lxfer hpc Rs B z * P₁) * Rpᴴ := by
          rw [← hIL, Matrix.mul_assoc Rp (liftLeftAct M xfer roots conj keep positive d lxfer hpc Rs B z * P₁),
            Matrix.mul_assoc _ P₁, hP1R, Matrix.mul_assoc]
      _ = Rp * afterCarrier (bundleNumPass M xfer roots conj keep positive d lxfer hpc Rs B)
            (numRight M xfer roots conj keep positive d lxfer hpc Rs z') * Rpᴴ := by
          rw [hLP, ← Matrix.mul_assoc Rp P₁, hran.2]
      _ = afterDoubled M xfer roots conj keep positive d lxfer hpc Rs (rB z') * P₂ := by
          rw [hIR, Matrix.mul_assoc, hU.2]
  have h2 : P₂ * afterDoubled M xfer roots conj keep positive d lxfer hpc Rs (rB z') =
      afterDoubled M xfer roots conj keep positive d lxfer hpc Rs (rB z') * P₂ := by
    rw [← hU.2, Matrix.mul_assoc, hAIR, ← Matrix.mul_assoc, hIR, Matrix.mul_assoc]
  have h3 : P₂ * afterDoubled M xfer roots conj keep positive d lxfer hpc Rs
      (leftMulR A z' ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
      (numLeft M xfer roots conj keep positive d lxfer hpc Rs z ⊗ₖ (1 : Matrix B.L B.L ℂ)) * P₂ := by
    rw [hz', afterDoubled_rightMulR]
    change (G ⊗ₖ (1 : Matrix B.L B.L ℂ)) * _ = _ * (G ⊗ₖ (1 : Matrix B.L B.L ℂ))
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    exact congrArg (· ⊗ₖ (1 : Matrix B.L B.L ℂ)) heq.symm
  -- the difference of the two actions of `z′` on `X^♮` is killed by the piece
  set f := leftMulR A z' ⊗ₖ (1 : Matrix B.L B.L ℂ) - rB z' with hf
  have hrC : ∀ w, RegAlgCentral A w → rB w = SymPlGH.Paper.numberedRightAct A (frobRefPass Rs V) w := fun w _ => rfl
  have hfl : ∀ a, f * (leftMulR A a ⊗ₖ (1 : Matrix B.L B.L ℂ)) = (leftMulR A a ⊗ₖ (1 : Matrix B.L B.L ℂ)) * f := by
    intro a
    have e1 : (leftMulR A z' ⊗ₖ (1 : Matrix B.L B.L ℂ)) * (leftMulR A a ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
        (leftMulR A a ⊗ₖ (1 : Matrix B.L B.L ℂ)) * (leftMulR A z' ⊗ₖ (1 : Matrix B.L B.L ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hz', ← StepsBimoduleMaps.leftMulR_mul_rightMulR A hA]
    rw [hf, Matrix.sub_mul, Matrix.mul_sub, e1]
    rw [show rB z' * (leftMulR A a ⊗ₖ (1 : Matrix B.L B.L ℂ)) = (leftMulR A a ⊗ₖ (1 : Matrix B.L B.L ℂ)) * rB z' from
      (leftMul_comm_numberedRightAct M xfer roots conj keep positive d lxfer hpc Rs V a z').symm]
  have hfr : ∀ a, f * SymPlGH.Paper.numberedRightAct A (frobRefPass Rs V) a =
      SymPlGH.Paper.numberedRightAct A (frobRefPass Rs V) a * f := by
    intro a
    rw [hf, Matrix.sub_mul, Matrix.mul_sub, leftMul_comm_numberedRightAct M xfer roots conj keep positive d lxfer hpc Rs V]
    change _ - SymPlGH.Paper.numberedRightAct A (frobRefPass Rs V) z' * _ = _ - _ * SymPlGH.Paper.numberedRightAct A (frobRefPass Rs V) z'
    rw [numberedRightAct_mul' M xfer roots conj keep positive d lxfer hpc Rs V,
      numberedRightAct_mul' M xfer roots conj keep positive d lxfer hpc Rs V, regAlgProd_comm_of_central hz']
  have hfsp : (leftMulR A sp ⊗ₖ (1 : Matrix B.L B.L ℂ)) * f = f := by
    have hspz : regAlgProd A sp z' = z' := by rw [regAlgProd_comm_of_central hspC.1, hz's]
    rw [hf, Matrix.mul_sub, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← leftMulR_regAlgProd A hA, hspz]
    rw [← h8 sp hspC B]
    change _ - SymPlGH.Paper.numberedRightAct A (frobRefPass Rs V) sp * SymPlGH.Paper.numberedRightAct A (frobRefPass Rs V) z' = _
    rw [numberedRightAct_mul' M xfer roots conj keep positive d lxfer hpc Rs V, hz's]
  have h0 : (G ⊗ₖ (1 : Matrix B.L B.L ℂ)) * afterDoubled M xfer roots conj keep positive d lxfer hpc Rs f = 0 := by
    rw [hf, afterDoubled_sub]
    change P₂ * _ = 0
    rw [Matrix.mul_sub, h3, h1, h2, sub_self]
  have hf0 := pieceTensor_faithful_right Rs (pieceLabelProjections M xfer roots conj keep positive d lxfer hpc Rs) x V
    hsp f hfl hfr hfsp h0
  exact (sub_eq_zero.mp hf0).symm


/-- **`𝒞` is carried through a piece, to its left end** (Lemma 15.74, proof, the mirror): for a projection `z ∈ 𝒞` and
a central idempotent `z′ ≤ sp′` with `Gz = z′G`, `z′ ∈ 𝒞`: the passage `R_{X,Y}` carries `X^♮z′ ⊗ Y = X^♮ ⊗ z′Y =
X^♮ ⊗ Yz` onto `Y z ⊗ X^♮ = Y ⊗ zX^♮ = z′Y ⊗ X^♮`, the image of `z′X^♮ ⊗ Y`, so the two actions of `z′` agree before the
piece, and by the faithfulness of tensoring with the piece on the right (T0b) on `X^♮`. -/
theorem carry_left_printed
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) {sp' : Fin k → ℂ}
    (hsp' : IsLeftEndProj M xfer roots conj keep positive d lxfer hpc Rs
      (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) sp')
    (hspC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      Rs O sp')
    {z z' : Fin k → ℂ} (hz : IsCProj M xfer roots conj keep positive d lxfer hpc Rs O z)
    (hz' : RegAlgCentral (frobRegAlg Rs) z') (hz'z' : regAlgProd (frobRegAlg Rs) z' z' = z')
    (hz's : regAlgProd (frobRegAlg Rs) z' sp' = z')
    (heq : rightCut M xfer roots conj keep positive d lxfer hpc Rs z
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
      leftCut M xfer roots conj keep positive d lxfer hpc Rs z'
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)) :
    InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Rs O z' := by
  set A := frobRegAlg Rs
  have hA := frobRegAlg_assoc Rs
  obtain ⟨-, -, -, -, -, -, -, h8⟩ :=
    inNumberedC_algebra M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Rs O
  refine (inNumberedC_iff M xfer roots conj keep positive d lxfer _ Rs O z').2 ⟨hz', fun B => ?_⟩
  rw [← agree_iff_passNatural Rs _ z' hz']
  have hU := piecePass_unitary M xfer roots conj keep positive d lxfer hpc Rs B x
  have hran := piecePass_ranges M xfer roots conj keep positive d lxfer hpc Rs B x
  have hc := (Rs.carrierPass_unitary (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)).2
  have hIL := piecePass_intertwine_left M xfer roots conj keep positive d lxfer hpc Rs B x z'
  have hAIL := piecePass_adjoint_intertwine_left M xfer roots conj keep positive d lxfer hpc Rs B x z'
  have hIR := piecePass_intertwine_right M xfer roots conj keep positive d lxfer hpc Rs B x z
  have hP1i := liftPieceProj_idem M xfer roots conj keep positive d lxfer hpc Rs B x
  have hrz := h8 z hz.1 B
  have hcomm := numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc Rs x z'
  have hGR := pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc Rs x z
  set V := bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc Rs x
  set Rp := piecePass M xfer roots conj keep positive d lxfer hpc Rs B x
  set P₁ := liftPieceProj M xfer roots conj keep positive d lxfer hpc Rs B x
  set P₂ := pieceLiftProj M xfer roots conj keep positive d lxfer hpc Rs B x
  set rB := bundleRightAct M xfer roots conj keep positive d lxfer hpc Rs B
  set L₁ := liftLeftAct M xfer roots conj keep positive d lxfer hpc Rs B z'
  set c := bundleNumPass M xfer roots conj keep positive d lxfer hpc Rs B
  -- the right action of `z′` on `X^♮`, before the piece
  have hnl : afterCarrier c (numLeft M xfer roots conj keep positive d lxfer hpc Rs z') =
      rB z' ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) := by
    unfold numLeft
    rw [afterCarrier_kron, hz']
    exact congrArg (· ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ))
      (numberedRightAct_eq_carrierConj Rs V z').symm
  have hP1L : P₁ * L₁ = L₁ * P₁ := by
    rw [← hU.1, Matrix.mul_assoc, hIL, ← Matrix.mul_assoc, hAIL, Matrix.mul_assoc]
  have hP1r : P₁ * (rB z' ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      (rB z' ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) * P₁ := by
    rw [← hnl]
    change afterCarrier c G * _ = _ * afterCarrier c G
    rw [afterCarrier_mul _ hc, afterCarrier_mul _ hc, hcomm]
  -- `X^♮ z′ ⊗ Y = X^♮ ⊗ Y z`
  have hPR : (rB z' ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) * P₁ =
      P₁ * afterCarrier c (numRight M xfer roots conj keep positive d lxfer hpc Rs z) := by
    rw [← hnl]
    change _ * afterCarrier c G = afterCarrier c G * _
    rw [afterCarrier_mul _ hc, afterCarrier_mul _ hc]
    exact congrArg _ heq.symm
  have hP1R : P₁ * Rpᴴ = Rpᴴ := by
    have := congrArg Matrix.conjTranspose hran.2
    rwa [Matrix.conjTranspose_mul, liftPieceProj_herm] at this
  -- after the piece both are `z′ Y ⊗ X^♮`
  have hADz : afterDoubled M xfer roots conj keep positive d lxfer hpc Rs (rB z) =
      numRight M xfer roots conj keep positive d lxfer hpc Rs z ⊗ₖ (1 : Matrix B.L B.L ℂ) := by
    change afterDoubled M xfer roots conj keep positive d lxfer hpc Rs
      (SymPlGH.Paper.numberedRightAct A (frobRefPass Rs V) z) = _
    rw [hrz, hz.1.1, afterDoubled_rightMulR]
  have himg : Rp * ((rB z' ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) * P₁) * Rpᴴ =
      Rp * (L₁ * P₁) * Rpᴴ := by
    calc Rp * ((rB z' ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) * P₁) * Rpᴴ
        = Rp * afterCarrier c (numRight M xfer roots conj keep positive d lxfer hpc Rs z) * Rpᴴ := by
          rw [hPR, ← Matrix.mul_assoc Rp P₁, hran.2]
      _ = (numRight M xfer roots conj keep positive d lxfer hpc Rs z ⊗ₖ (1 : Matrix B.L B.L ℂ)) * P₂ := by
          rw [hIR, Matrix.mul_assoc, hU.2, hADz]
      _ = (numLeft M xfer roots conj keep positive d lxfer hpc Rs z' ⊗ₖ (1 : Matrix B.L B.L ℂ)) * P₂ := by
          change _ * (G ⊗ₖ (1 : Matrix B.L B.L ℂ)) = _ * (G ⊗ₖ (1 : Matrix B.L B.L ℂ))
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hGR]
          exact congrArg (· ⊗ₖ (1 : Matrix B.L B.L ℂ)) heq
      _ = Rp * (L₁ * P₁) * Rpᴴ := by
          rw [← hU.2, ← Matrix.mul_assoc, ← hIL, Matrix.mul_assoc Rp (L₁ * P₁), Matrix.mul_assoc L₁, hP1R,
            Matrix.mul_assoc]
  -- so `(r(z′) ⊗ 1 - L_{z′}) P₁ = 0`
  set Δ := rB z' ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) - L₁ with hΔ
  have hΔc : Δ * P₁ = P₁ * Δ := by rw [hΔ, Matrix.sub_mul, Matrix.mul_sub, hP1r, hP1L]
  have hΔ0 : Rp * (Δ * P₁) * Rpᴴ = 0 := by
    rw [hΔ, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, himg, sub_self]
  have hΔP : P₁ * Δ = 0 := by
    calc P₁ * Δ = Δ * P₁ * P₁ := by rw [Matrix.mul_assoc, hP1i, hΔc]
      _ = P₁ * (Δ * P₁) * P₁ := by rw [hΔc, ← Matrix.mul_assoc, hP1i]
      _ = Rpᴴ * (Rp * (Δ * P₁) * Rpᴴ) * Rp := by rw [← hU.1]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hΔ0, Matrix.mul_zero, Matrix.zero_mul]
  set f := rB z' - leftMulR A z' ⊗ₖ (1 : Matrix B.L B.L ℂ) with hf
  have hΔf : Δ = f ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) := by
    rw [hΔ, hf, kronecker_sub_left']
    rfl
  have hfl : ∀ a, f * (leftMulR A a ⊗ₖ (1 : Matrix B.L B.L ℂ)) = (leftMulR A a ⊗ₖ (1 : Matrix B.L B.L ℂ)) * f := by
    intro a
    have e1 : (leftMulR A z' ⊗ₖ (1 : Matrix B.L B.L ℂ)) * (leftMulR A a ⊗ₖ (1 : Matrix B.L B.L ℂ)) =
        (leftMulR A a ⊗ₖ (1 : Matrix B.L B.L ℂ)) * (leftMulR A z' ⊗ₖ (1 : Matrix B.L B.L ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hz', ← StepsBimoduleMaps.leftMulR_mul_rightMulR A hA]
    rw [hf, Matrix.sub_mul, Matrix.mul_sub, e1]
    rw [show rB z' * (leftMulR A a ⊗ₖ (1 : Matrix B.L B.L ℂ)) = (leftMulR A a ⊗ₖ (1 : Matrix B.L B.L ℂ)) * rB z' from
      (leftMul_comm_numberedRightAct M xfer roots conj keep positive d lxfer hpc Rs V a z').symm]
  have hfr : ∀ a, f * SymPlGH.Paper.numberedRightAct A (frobRefPass Rs V) a =
      SymPlGH.Paper.numberedRightAct A (frobRefPass Rs V) a * f := by
    intro a
    rw [hf, Matrix.sub_mul, Matrix.mul_sub, leftMul_comm_numberedRightAct M xfer roots conj keep positive d lxfer hpc Rs V]
    change SymPlGH.Paper.numberedRightAct A (frobRefPass Rs V) z' * _ - _ = _ * SymPlGH.Paper.numberedRightAct A (frobRefPass Rs V) z' - _
    rw [numberedRightAct_mul' M xfer roots conj keep positive d lxfer hpc Rs V,
      numberedRightAct_mul' M xfer roots conj keep positive d lxfer hpc Rs V, regAlgProd_comm_of_central hz']
  have hfsp : f * SymPlGH.Paper.numberedRightAct A (frobRefPass Rs V) sp' = f := by
    have hspz : regAlgProd A sp' z' = z' := by rw [regAlgProd_comm_of_central hspC.1, hz's]
    rw [hf, Matrix.sub_mul]
    change SymPlGH.Paper.numberedRightAct A (frobRefPass Rs V) z' * SymPlGH.Paper.numberedRightAct A (frobRefPass Rs V) sp' - _ = _
    rw [numberedRightAct_mul' M xfer roots conj keep positive d lxfer hpc Rs V, hspz, h8 sp' hspC B,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← leftMulR_regAlgProd A hA, hz's]
  have h0 : ((Rs.carrierPass V)ᴴ ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ G).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (Rs.carrierPass V ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) *
      (f ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) = 0 := by
    rw [← hΔf]
    exact hΔP
  have hf0 := pieceTensor_faithful_left Rs x V hsp' f hfl hfr hfsp h0
  exact sub_eq_zero.mp hf0


/-- **(15.leftright) at a piece**, the input of (T1) from Lemma 15.72(i): for a central projection `e ≤ sp′` in `𝒞`
on which the closed diagrams of the lifts are scalars and with `eG ≠ 0`, a central projection `ẽ ≤ sp` with
`eG = Gẽ`. -/
def LeftRightAt
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) : Prop :=
  ∀ e, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc Rs e →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Rs O e →
      (∀ T : Matrix (Fin k) (Fin k) ℂ, (∀ a, T * leftMulR (frobRegAlg Rs) a = leftMulR (frobRegAlg Rs) a * T) →
        (∀ a, T * rightMulR (frobRegAlg Rs) a = rightMulR (frobRegAlg Rs) a * T) →
        (∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) hpc, IsTwoLetterPart B.X →
          MatrixPassNatural
            (Rs.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
            (Rs.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) T) →
        ∃ c : ℂ, regAlgProd (frobRegAlg Rs) e (T *ᵥ (frobRegAlg Rs).unit) = c • e) →
      regAlgProd (frobRegAlg Rs) e (leftEndProj M xfer roots conj keep positive d lxfer hpc Rs (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)) = e →
      leftCut M xfer roots conj keep positive d lxfer hpc Rs e (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ≠ 0 →
      ∃ e' : Fin k → ℂ, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc Rs e' ∧
        regAlgProd (frobRegAlg Rs) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc Rs (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)) = e' ∧
        leftCut M xfer roots conj keep positive d lxfer hpc Rs e (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
          rightCut M xfer roots conj keep positive d lxfer hpc Rs e' (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)

/-- **(15.leftright) at a piece, from the right end**, the input of (T1) from the mirror of Lemma 15.72(i). -/
def RightLeftAt
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) : Prop :=
  ∀ e, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc Rs e →
      InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Rs O e →
      (∀ T : Matrix (Fin k) (Fin k) ℂ, (∀ a, T * leftMulR (frobRegAlg Rs) a = leftMulR (frobRegAlg Rs) a * T) →
        (∀ a, T * rightMulR (frobRegAlg Rs) a = rightMulR (frobRegAlg Rs) a * T) →
        (∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
          (positive := positive) (d := d) hpc, IsTwoLetterPart B.X →
          MatrixPassNatural
            (Rs.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B))
            (Rs.carrierPass (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B)) T) →
        ∃ c : ℂ, regAlgProd (frobRegAlg Rs) e (T *ᵥ (frobRegAlg Rs).unit) = c • e) →
      regAlgProd (frobRegAlg Rs) e (rightEndProj M xfer roots conj keep positive d lxfer hpc Rs (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)) = e →
      rightCut M xfer roots conj keep positive d lxfer hpc Rs e (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) ≠ 0 →
      ∃ e' : Fin k → ℂ, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc Rs e' ∧
        regAlgProd (frobRegAlg Rs) e' (leftEndProj M xfer roots conj keep positive d lxfer hpc Rs (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)) = e' ∧
        rightCut M xfer roots conj keep positive d lxfer hpc Rs e (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) =
          leftCut M xfer roots conj keep positive d lxfer hpc Rs e' (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)

/-- **Lemma 15.74 (T1) at the family of Lemma 15.67(a)**, from the facts on the pieces: the end projections of every
piece realisable, (15.leftright) from either end, and the closure of every piece from the right `r L_(sp′)`,
`r ≠ 0`. For a string `T₁` of pieces running from a minimal realisable `k₀`, every cut `e ≤ k₀` of `𝒞` has exactly
one cut `ẽ` below the projection `k` reached with `e T₁ = T₁ ẽ ≠ 0`, and `e ↦ ẽ` is a bijection from the cuts below
`k₀` onto the cuts below `k`. -/
theorem lemma_15_74_printed_of_pieces
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))
    (hreal' : ∀ x : Cs.X pieceSort, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs (leftEndProj M xfer roots conj keep positive d lxfer hpc Rs (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)))
    (hreal : ∀ x : Cs.X pieceSort, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs (rightEndProj M xfer roots conj keep positive d lxfer hpc Rs (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)))
    (hleft : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc Rs O x)
    (hright : ∀ x, RightLeftAt M xfer roots conj keep positive d lxfer hpc Rs O x)
    {r : ℂ} (hr0 : r ≠ 0)
    (htr : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrR (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) = r • leftMulR (frobRegAlg Rs) (leftEndProj M xfer roots conj keep positive d lxfer hpc Rs (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)))
    (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ : Fin k → ℂ}
    (hk₀ : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₀)
    (hL : (printedCuts M xfer roots conj keep positive d lxfer hpc Rs).StringRuns
      (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs) k₀
      (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2))) :
    (∀ e, IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) Rs O k₀ e →
      ∃! e', IsNumberedCutUnder M xfer roots conj keep positive d lxfer
          (partCFamily M xfer roots conj keep positive d hpc) Rs O
          (CutAlgebra.stringEnd k₀ (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2)))
          e' ∧
        (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
            (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
            pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) =
          pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) *
            numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length e' ∧
        pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) *
            numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length e' ≠ 0) ∧
    ∃ φ : {e // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) Rs O k₀ e} ≃
      {e' // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) Rs O
        (CutAlgebra.stringEnd k₀ (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2)))
        e'},
      ∀ e, (leftMulR (frobRegAlg Rs) e.1 ⊗ₖ (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
            (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
            pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) =
          pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) *
            numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length (φ e).1 := by
  have hle : ∀ (x : Cs.X pieceSort) (k₀ k₁ : Fin k → ℂ),
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₀ →
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₁ →
      leftCut M xfer roots conj keep positive d lxfer hpc Rs k₀ (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)
        = rightCut M xfer roots conj keep positive d lxfer hpc Rs k₁
          (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) →
      rightCut M xfer roots conj keep positive d lxfer hpc Rs k₁ (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)
        ≠ 0 →
      regAlgProd (frobRegAlg Rs) k₀ (leftEndProj M xfer roots conj keep positive d lxfer hpc Rs
        (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)) = k₀ := by
    intro x k₀ k₁ hk₀ hk₁ hrun hne
    refine minimalRealisable_le_leftEnd M xfer roots conj keep positive d lxfer hpc hper Rs
      (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc Rs _) (hreal' x) hk₀ ?_
    rw [hrun]; exact hne
  exact lemma_15_74_string_printed_of M xfer roots conj keep positive d lxfer hpc hper Rs O
    (fun x k₀ k₁ hk₀ hk₁ hrun hne => lemma_15_74_piece_printed_of M xfer roots conj keep positive d lxfer hpc
      hper Rs O x (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc Rs _)
      (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc Rs _) (hreal' x) (hreal x) (hleft x) (hright x)
      (fun z z' hz hz' hzz hzs h => carry_right_printed M xfer roots conj keep positive d lxfer hpc Rs O x
        (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc Rs _)
        (realisableCentralProj_inNumberedC_of_nonempty M xfer roots conj keep positive d lxfer hpc hper
          ⟨Sum.inr (Sum.inl ()), partCFamily_bundle_nonempty M xfer roots conj keep positive d hpc _⟩ Rs O (hreal x))
        hz hz' hzz hzs h)
      (fun z z' hz hz' hzz hzs h => carry_left_printed M xfer roots conj keep positive d lxfer hpc Rs O x
        (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc Rs _)
        (realisableCentralProj_inNumberedC_of_nonempty M xfer roots conj keep positive d lxfer hpc hper
          ⟨Sum.inr (Sum.inl ()), partCFamily_bundle_nonempty M xfer roots conj keep positive d hpc _⟩ Rs O (hreal' x))
        hz hz' hzz hzs h)
      hk₀ hk₁ hrun hne)
    (pieceString_rightCut_ne_zero M xfer roots conj keep positive d lxfer hpc hper Rs O hr0 htr hle) L hk₀ hL


/-- **Lemma 15.74 (T1) at the family of Lemma 15.67(a)**: the end projections of every piece are realisable
(Lemma 15.69); with (15.leftright) from either end and the closure of every piece from the right `r L_(sp′)`,
`r ≠ 0`, every cut `e ≤ k₀` of `𝒞` has exactly one cut `ẽ` below the projection reached after a string `T₁` of pieces
from `k₀` with `e T₁ = T₁ ẽ ≠ 0`, and `e ↦ ẽ` is a bijection of the cuts. -/
theorem lemma_15_74_printed_of_leftright
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))
    (hleft : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc Rs O x)
    (hright : ∀ x, RightLeftAt M xfer roots conj keep positive d lxfer hpc Rs O x)
    {r : ℂ} (hr0 : r ≠ 0)
    (htr : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrR (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x) = r • leftMulR (frobRegAlg Rs) (leftEndProj M xfer roots conj keep positive d lxfer hpc Rs (pieceProj M xfer roots conj keep positive d lxfer hpc Rs x)))
    (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ : Fin k → ℂ}
    (hk₀ : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs k₀)
    (hL : (printedCuts M xfer roots conj keep positive d lxfer hpc Rs).StringRuns
      (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper Rs) k₀
      (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2))) :
    (∀ e, IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) Rs O k₀ e →
      ∃! e', IsNumberedCutUnder M xfer roots conj keep positive d lxfer
          (partCFamily M xfer roots conj keep positive d hpc) Rs O
          (CutAlgebra.stringEnd k₀ (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2)))
          e' ∧
        (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
            (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
            pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) =
          pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) *
            numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length e' ∧
        pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) *
            numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length e' ≠ 0) ∧
    ∃ φ : {e // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) Rs O k₀ e} ≃
      {e' // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) Rs O
        (CutAlgebra.stringEnd k₀ (L.map fun p => (pieceProj M xfer roots conj keep positive d lxfer hpc Rs p.1, p.2)))
        e'},
      ∀ e, (leftMulR (frobRegAlg Rs) e.1 ⊗ₖ (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
            (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
            pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) =
          pieceString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst) *
            numRightString M xfer roots conj keep positive d lxfer hpc Rs (L.map Prod.fst).length (φ e).1 :=
  lemma_15_74_printed_of_pieces M xfer roots conj keep positive d lxfer hpc hper Rs O
    (fun x => leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper Rs x)
    (fun x => rightEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper Rs x)
    hleft hright hr0 htr L hk₀ hL

end PrintedFamily

end SymPlGH.Paper.Section15Steps
