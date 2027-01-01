module

public import SymPlGH.Paper.Section44WithinBoundsVB1
public import SymPlGH.Decision.Compile.Bal.OddCol.SumEx

/-!
# The lists that rule (VB1) reads do not depend on the lists they bound

The lists of rule (VB1) of Section 41.4 that bound the members of the later lists of a shape (Theorem 44.4) are
read from the earlier data only:

* the generators of the plain calculus do not depend on the matrices, the generators of the whole category, the
  queries and the further identities (`sharpItems_withMEQ`, `sharpItems_withCats`);
* the rows asked for by validity do not depend on the matrices, the queries and the further identities
  (`reqRowKeys_withMEQ`), nor on the rows of the layout (`reqRowKeys_eraseRows`);
* the identities asked for do not depend on the queries and the further identities (`reqIdsAll_withMEQ`);
* the queries asked for depend on the further identities only through the header of the layout
  (`reqQueryKeys_withMEQ`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch

variable (s : Shape) (m : List (ℕ × ℕ × Option (List (List NumC)))) (e : List (List MTok × List MTok))
  (qs : List (List ℕ × List ℕ × List (List ℕ)))

/-! ### The generators of the plain calculus -/

/-- The flat code of the remainder of a code. -/
theorem rcode_odec_eq (k : ℕ) :
    s.rcode (s.odec k) = if k = 0 then 0 else if k - 1 < s.nrem then s.nsym + (k - 1) + 1 else 0 := by
  unfold Shape.odec
  by_cases h0 : k = 0
  · simp [h0, Shape.rcode]
  · by_cases h1 : k - 1 < s.nrem
    · simp [h0, h1, Shape.rcode]
    · simp [h0, h1, Shape.rcode]

theorem sharpItems_withMEQ : (s.withMEQ m e qs).sharpItems = s.sharpItems := by
  simp only [Shape.sharpItems, rcode_odec_eq]
  rfl

theorem sharpItems_withCats (gs : List (List ℕ × List ℕ × ℕ)) : (s.withCats gs).sharpItems = s.sharpItems := by
  simp only [Shape.sharpItems, rcode_odec_eq]
  rfl

/-! ### The rows -/

theorem encLit_withMEQ (L : List (List ℕ × ℕ)) (eta : ℕ) (X : List ℕ) :
    Cols.encLit (s.withMEQ m e qs) L eta X = Cols.encLit s L eta X := by
  unfold Cols.encLit
  congr 1
  induction X with
  | nil => rfl
  | cons i X ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    simp only [Cols.encLitStep, Cols.starTok, tFP_withMEQ]

theorem reqRowKeys_withMEQ (lay : Cols.ColsLayout) (L : List (List MTok × List ℕ)) :
    reqRowKeys (s.withMEQ m e qs) lay L = reqRowKeys s lay L := by
  simp only [reqRowKeys, Cols.joinLhsC, Cols.bendLhsC, Cols.leafLhsC, Cols.starTok, tFP_withMEQ, tLu_withMEQ,
    tRu_withMEQ, tWl_withMEQ, encLit_withMEQ]

section WithCats

variable (gs : List (List ℕ × List ℕ × ℕ)) (bas : List ℕ)

theorem tFP_withCats : ∀ l : List ℕ, tFP (s.withCats gs) l = tFP s l
  | [] => rfl
  | [_] => rfl
  | c :: d :: l => by
    rw [tFP, tFP, tFP_withCats (d :: l)]; rfl

theorem tRact_withCats : ∀ (l : List ℕ) (i : ℕ), tRact (s.withCats gs) l i = tRact s l i
  | [], _ => rfl
  | [_], _ => rfl
  | c :: d :: l, i => by
    rw [tRact, tRact, tRact_withCats (d :: l) i]; rfl

theorem tLu_withCats (l : List ℕ) : tLu (s.withCats gs) bas l = tLu s bas l := by
  have h : ∀ l i, tLact (s.withCats gs) l i = tLact s l i := fun _ _ => rfl
  simp only [tLu, tFP_withCats, h]; rfl

theorem tRu_withCats (l : List ℕ) : tRu (s.withCats gs) bas l = tRu s bas l := by
  simp only [tRu, tFP_withCats, tRact_withCats]; rfl

theorem tWl_withCats (lX lZ : List ℕ) (g : List MTok) : tWl (s.withCats gs) lX lZ g = tWl s lX lZ g := by
  simp only [tWl, tFP_withCats]

theorem encLit_withCats (L : List (List ℕ × ℕ)) (eta : ℕ) (X : List ℕ) :
    Cols.encLit (s.withCats gs) L eta X = Cols.encLit s L eta X := by
  unfold Cols.encLit
  congr 1
  induction X with
  | nil => rfl
  | cons i X ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    simp only [Cols.encLitStep, Cols.starTok, tFP_withCats]

/-- **The rows asked for do not depend on the generators of the whole category.** -/
theorem reqRowKeys_withCats (lay : Cols.ColsLayout) (L : List (List MTok × List ℕ)) :
    reqRowKeys (s.withCats gs) lay L = reqRowKeys s lay L := by
  simp only [reqRowKeys, Cols.joinLhsC, Cols.bendLhsC, Cols.leafLhsC, Cols.starTok, tFP_withCats, tLu_withCats,
    tRu_withCats, tWl_withCats, encLit_withCats]

end WithCats

/-- The layout without its rows. -/
def eraseRows (lay : Cols.ColsLayout) : Cols.ColsLayout := (lay.1, lay.2.1, lay.2.2.1, lay.2.2.2.1, [])

theorem reqRowKeys_eraseRows (t : Shape) (lay : Cols.ColsLayout) (L : List (List MTok × List ℕ)) :
    reqRowKeys t (eraseRows lay) L = reqRowKeys t lay L := rfl

/-! ### The identities -/

theorem intwIdsW_withMEQ (lay : Cols.ColsLayout) :
    Cols.intwIdsW (s.withMEQ m e qs) lay = Cols.intwIdsW s lay := by
  funext x
  simp only [Cols.intwIdsW, encLit_withMEQ]

theorem sortIds_withMEQ (bas : List ℕ) (eta : ℕ) :
    Cols.sortIds (s.withMEQ m e qs) bas eta = Cols.sortIds s bas eta := by
  funext x
  simp only [Cols.sortIds, Cols.starTok, tFP_withMEQ, tLu_withMEQ, tRu_withMEQ]

theorem unitPIds_withMEQ (bas : List ℕ) (eta : ℕ) :
    Cols.unitPIds (s.withMEQ m e qs) bas eta = Cols.unitPIds s bas eta := by
  funext x
  rfl

theorem colIds_withMEQ (lay : Cols.ColsLayout) (pb : List MTok × ℕ) :
    Cols.colIds (s.withMEQ m e qs) lay pb = Cols.colIds s lay pb := by
  simp only [Cols.colIds, Cols.intwReqW, intwIdsW_withMEQ, Cols.decReqC, Cols.colFixReq, Cols.sortReq,
    sortIds_withMEQ, Cols.unitPReq, unitPIds_withMEQ, encLit_withMEQ, tFP_withMEQ]

theorem reqIdsPlain_withMEQ (c : SheetCode) (w : PrimCert) (lay : Cols.ColsLayout) :
    reqIdsPlain c w (s.withMEQ m e qs) lay = reqIdsPlain c w s lay := by
  simp only [reqIdsPlain, colIds_withMEQ, blkReq_withMEQ, sizeReq_withMEQ]
  rfl

theorem colShape_withMEQ (g : GPart) (lay : Cols.ColsLayout) :
    colShape (s.withMEQ s.mats e qs) g lay = (colShape s g lay).withMEQ s.mats e qs := rfl

theorem blkSz_withMEQ (lay : Cols.ColsLayout) : Cols.blkSz (s.withMEQ m e qs) lay = Cols.blkSz s lay := by
  simp only [Cols.blkSz, Shape.gl'_canonG_withMEQ, sizeReq_withMEQ]
  rfl

theorem reqIdsBrg_withMEQ (c : SheetCode) (w : PrimCert) (g : GPart) (lay : Cols.ColsLayout) :
    reqIdsBrg c w (s.withMEQ s.mats e qs) g lay = reqIdsBrg c w s g lay := by
  simp only [reqIdsBrg, colShape_withMEQ, colIds_withMEQ, OddCol.decEntsLay_withMEQ, blkSz_withMEQ,
    Shape.gl'_canonG_withMEQ]
  rfl

theorem reqIdsGraded_withMEQ (g : GPart) : reqIdsGraded (s.withMEQ m e qs) g = reqIdsGraded s g := rfl

theorem slotEqIds_withMEQ : (s.withMEQ m e qs).slotEqIds = s.slotEqIds := by
  simp only [Shape.slotEqIds, sharpItems_withMEQ]
  rfl

theorem fillUniv_withMEQ' : (s.withMEQ m e qs).fillUniv =
    s.withMEQ m e (qs.map fun x => (x.1, x.2.1, (s.withMEQ m e qs).univQ x.1 x.2.1)) := rfl

/-- **The identities asked for do not depend on the queries and the further identities.** -/
theorem reqIdsAll_withMEQ (c : SheetCode) (w : PrimCert) (g : GPart) (lay : Cols.ColsLayout) :
    reqIdsAll c w (s.withMEQ s.mats e qs) g lay = reqIdsAll c w s g lay := by
  have h1 : (s.withMEQ s.mats e qs).fillUniv = s.fillUniv.withMEQ s.fillUniv.mats e
      (qs.map fun x => (x.1, x.2.1, (s.withMEQ s.mats e qs).univQ x.1 x.2.1)) := rfl
  unfold reqIdsAll
  rw [h1, reqIdsPlain_withMEQ, reqIdsBrg_withMEQ, reqIdsGraded_withMEQ, slotEqIds_withMEQ]

/-! ### The queries -/

/-- The header of a shape is read from the first further identity. -/
theorem header_withMEQ_take (h : e.take 1 = s.extra.take 1) : (s.withMEQ m e qs).header = s.header := by
  unfold Shape.header
  show (match e with | (t :: _, _) :: _ => t.2.2 | _ => 0) = (match s.extra with | (t :: _, _) :: _ => t.2.2 | _ => 0)
  rcases e with _ | ⟨⟨_ | ⟨t, _⟩, _⟩, _⟩ <;> rcases hs : s.extra with _ | ⟨⟨_ | ⟨t', _⟩, _⟩, _⟩ <;>
    simp_all [Shape.extra]

theorem layout_withMEQ_take (h : e.take 1 = s.extra.take 1) :
    (s.withMEQ m e qs).layout Cols.ColsLayout = s.layout Cols.ColsLayout := by
  unfold Shape.layout
  rw [header_withMEQ_take s m e qs h]

/-- The remainder code and the word of a block. -/
def wbPrB (p : Prog.TB) : ℕ × List ℕ := (p.1, p.2.1)

/-- The remainder code and the word of a partial block. -/
def wbPrT (t : Prog.TT) : ℕ × List ℕ := (t.1, t.2.1)

theorem ocode_odec_withMEQ (k : ℕ) : (s.withMEQ s.mats e qs).ocode ((s.withMEQ s.mats e qs).odec k) = s.ocode (s.odec k) := by
  rw [Shape.ocode_withMEQ]
  rfl

theorem leafEncT_prB (c k : ℕ) (u : List ℕ) :
    (Prog.leafEncT (s.withMEQ s.mats e qs) c k u).map wbPrB = (Prog.leafEncT s c k u).map wbPrB := by
  unfold Prog.leafEncT
  have h1 : (s.withMEQ s.mats e qs).nsym = s.nsym := rfl
  have h2 : (s.withMEQ s.mats e qs).nrem = s.nrem := rfl
  have h3 : ∀ u, Prog.nrm (s.withMEQ s.mats e qs) u = Prog.nrm s u := fun _ => rfl
  rw [h1, h2]
  split_ifs
  · simp only [List.map_cons, List.map_nil, wbPrB, h3]
  · simp only [List.map_cons, List.map_nil, wbPrB, h3]
  · rw [ocode_odec_withMEQ]
    simp only [List.map_map, Function.comp_def, wbPrB, h3]
    rfl
  · simp only [List.map_cons, List.map_nil, wbPrB, h3]

theorem applyFT_prB (t : Shape) (fs : List Shape.Frame) (q : Prog.TB) : wbPrB (Prog.applyFT t fs q) = wbPrB q := by
  unfold Prog.applyFT
  induction fs generalizing q with
  | nil => rfl
  | cons f fs ih => rw [List.foldl_cons, ih]; rfl

theorem finalT_prB (c : ℕ) (t t' : Prog.TT) (h : wbPrT t = wbPrT t') :
    (Prog.finalT (s.withMEQ s.mats e qs) c t).map wbPrB = (Prog.finalT s c t').map wbPrB := by
  unfold Prog.finalT
  rw [List.map_map, List.map_map]
  have e1 : (wbPrB ∘ Prog.applyFT (s.withMEQ s.mats e qs) t.2.2) = wbPrB := funext fun q => applyFT_prB _ _ q
  have e2 : (wbPrB ∘ Prog.applyFT s t'.2.2) = wbPrB := funext fun q => applyFT_prB _ _ q
  rw [e1, e2]
  simp only [wbPrT, Prod.mk.injEq] at h
  obtain ⟨ht1, ht2⟩ := h
  rw [ht1, ht2, leafEncT_prB]

theorem stepTT_prT (c : ℕ) (rest : List ℕ) (t t' : Prog.TT) (h : wbPrT t = wbPrT t') :
    (Prog.stepTT (s.withMEQ s.mats e qs) c rest t).map wbPrT = (Prog.stepTT s c rest t').map wbPrT := by
  unfold Prog.stepTT
  rw [List.map_map, List.map_map]
  simp only [wbPrT, Prod.mk.injEq] at h
  obtain ⟨ht1, ht2⟩ := h
  have e1 : (wbPrT ∘ fun p : Prog.TB => (p.1, p.2.1, Prog.frameT (s.withMEQ s.mats e qs) t.1 t.2.1 c rest p :: t.2.2)) =
      wbPrB := rfl
  have e2 : (wbPrT ∘ fun p : Prog.TB => (p.1, p.2.1, Prog.frameT s t'.1 t'.2.1 c rest p :: t'.2.2)) = wbPrB := rfl
  rw [e1, e2, ht1, ht2, leafEncT_prB]

theorem flatMap_map_congr {α β γ δ : Type} (f : α → List β) (f' : γ → List β) (pa : α → δ) (pc : γ → δ)
    {ε : Type} (pb : β → ε) (l : List α) (l' : List γ) (h : l.map pa = l'.map pc)
    (hf : ∀ a c, pa a = pc c → (f a).map pb = (f' c).map pb) : (l.flatMap f).map pb = (l'.flatMap f').map pb := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons _ _ => exact absurd h (by simp)
  | cons a l ih =>
    cases l' with
    | nil => exact absurd h (by simp)
    | cons c l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.flatMap_cons, List.map_append]
      rw [hf a c h.1, ih l' h.2]

/-- **The blocks of the forward pass, read without their matrices, do not depend on the queries and the further
identities.** -/
theorem sencTT_prB : ∀ (l : List ℕ) (ts ts' : List Prog.TT), ts.map wbPrT = ts'.map wbPrT →
    (Prog.sencTT (s.withMEQ s.mats e qs) l ts).map wbPrB = (Prog.sencTT s l ts').map wbPrB
  | [], ts, ts', h => by
    rw [Prog.sencTT, Prog.sencTT]
    refine flatMap_map_congr _ _ wbPrT wbPrT wbPrB ts ts' h fun t t' ht => ?_
    simp only [wbPrT, Prod.mk.injEq] at ht
    obtain ⟨ht1, ht2⟩ := ht
    simp only [List.map_cons, List.map_nil, applyFT_prB]
    rw [ht1, ht2]
    simp only [wbPrB]
    rfl
  | [c], ts, ts', h => by
    rw [Prog.sencTT, Prog.sencTT]
    exact flatMap_map_congr _ _ wbPrT wbPrT wbPrB ts ts' h fun t t' ht => finalT_prB s e qs c t t' ht
  | c :: d :: l, ts, ts', h => by
    rw [Prog.sencTT, Prog.sencTT]
    refine sencTT_prB (d :: l) _ _ ?_
    exact flatMap_map_congr _ _ wbPrT wbPrT wbPrT ts ts' h fun t t' ht => stepTT_prT s e qs c (d :: l) t t' ht

theorem memSpaces_withMEQ (g : GPart) (h : e.take 1 = s.extra.take 1) :
    (s.withMEQ s.mats e qs).memSpaces g = s.memSpaces g := by
  have hl := layout_withMEQ_take s s.mats e qs h
  have hr : reqList (s.withMEQ s.mats e qs) g = reqList s g := by
    simp only [reqList, hl]
    rfl
  unfold Shape.memSpaces
  rw [hr]
  refine List.flatMap_congr fun x _ => ?_
  have k1 := sencTT_prB s e qs x.1 [(0, [0], [])] [(0, [0], [])] rfl
  have k2 := sencTT_prB s e qs x.2.1 [(0, [0], [])] [(0, [0], [])] rfl
  have f1 : ∀ (A : List Prog.TB) (B : List Prog.TB), A.flatMap (fun p => B.map fun p' =>
      ((p.1, p.2.1), (p'.1, p'.2.1))) = (A.map wbPrB).flatMap (fun p => (B.map wbPrB).map fun p' => (p, p')) := by
    intro A B
    simp only [List.flatMap_map, List.map_map]
    rfl
  rw [f1, f1, k1, k2]

theorem reqQueries_withMEQ (g : GPart) (lay : Cols.ColsLayout) :
    reqQueries (s.withMEQ s.mats e qs) g lay = reqQueries s g lay := by
  simp only [reqQueries, testsAtFn_withMEQ, OddCol.decEntsLay_withMEQ]
  rfl

theorem startB_withMEQ (k : ℕ) : (s.withMEQ s.mats e qs).startB k = s.startB k := rfl

/-- **The spaces of the listed checks do not depend on the queries and the further identities.** -/
theorem checkSpaces_withMEQ : (s.withMEQ s.mats e qs).checkSpaces = s.checkSpaces := by
  have hctx : (s.withMEQ s.mats e qs).ctxSpaces = s.ctxSpaces := by
    unfold Shape.ctxSpaces
    have hc : (s.withMEQ s.mats e qs).catGens = s.catGens := rfl
    have hn : (s.withMEQ s.mats e qs).nrem = s.nrem := rfl
    rw [hc, hn]
    refine List.flatMap_congr fun x _ => List.flatMap_congr fun k _ => ?_
    rw [startB_withMEQ]
    cases s.startB k
    · rfl
    · have k1 := sencTT_prB s e qs x.1 [(k, [0], [])] [(k, [0], [])] rfl
      have k2 := sencTT_prB s e qs x.2.1 [(k, [0], [])] [(k, [0], [])] rfl
      have f1 : ∀ (A : List Prog.TB) (B : List Prog.TB), A.flatMap (fun p => B.map fun p' =>
          ((p.1, p.2.1), (p'.1, p'.2.1))) = (A.map wbPrB).flatMap (fun p => (B.map wbPrB).map fun p' => (p, p')) := by
        intro A B
        simp only [List.flatMap_map, List.map_map]
        rfl
      simp only [cond_true]
      rw [f1, f1, k1, k2]
  unfold Shape.checkSpaces
  rw [hctx]
  rfl

/-- **The keys that the sentence reads depend on the tests only through their tested spaces.** -/
theorem readKeys_withMEQ {ts ts' : List TestSpec} (h : ts.map Prod.fst = ts'.map Prod.fst) :
    (s.withMEQ s.mats e qs).readKeys ts = s.readKeys ts' := by
  unfold Shape.readKeys Shape.readSpaces
  rw [checkSpaces_withMEQ, h]
  rfl

/-- **The queries asked for depend on the further identities only through the header.** -/
theorem reqQueryKeys_withMEQ (w : PrimCert) (g : GPart) (lay : Cols.ColsLayout) (h : e.take 1 = s.extra.take 1) :
    reqQueryKeys w (s.withMEQ s.mats e qs) g lay = reqQueryKeys w s g lay := by
  simp only [reqQueryKeys, reqQueries_withMEQ, Shape.memQueryKeys, memSpaces_withMEQ s e qs g h,
    readKeys_withMEQ s e qs (oddTestsAt_withMEQ w s g lay e qs)]
  rfl

/-! ### At any matrices -/

section AnyMats

set_option smartUnfolding false

/-- The tested spaces of the branch at any matrices. -/
theorem oddTestsAt_withMEQM (w : PrimCert) (g : GPart) (lay : Cols.ColsLayout) :
    (oddTestsAt w (s.withMEQ m e qs) g lay).map Prod.fst = (oddTestsAt w s g lay).map Prod.fst := by
  have hd : decEntsLay (s.withMEQ m e qs) g lay = decEntsLay s g lay := rfl
  unfold oddTestsAt
  split_ifs
  · rw [testsAtFn_withMEQ]
  · simp only [decTests, List.map_map, Function.comp_def, hd]

theorem ocode_odec_withMEQM (k : ℕ) : (s.withMEQ m e qs).ocode ((s.withMEQ m e qs).odec k) = s.ocode (s.odec k) := by
  rw [Shape.ocode_withMEQ]
  rfl

theorem leafEncT_prBM (c k : ℕ) (u : List ℕ) :
    (Prog.leafEncT (s.withMEQ m e qs) c k u).map wbPrB = (Prog.leafEncT s c k u).map wbPrB := by
  unfold Prog.leafEncT
  have h1 : (s.withMEQ m e qs).nsym = s.nsym := rfl
  have h2 : (s.withMEQ m e qs).nrem = s.nrem := rfl
  have h3 : ∀ u, Prog.nrm (s.withMEQ m e qs) u = Prog.nrm s u := fun _ => rfl
  rw [h1, h2]
  split_ifs
  · simp only [List.map_cons, List.map_nil, wbPrB, h3]
  · simp only [List.map_cons, List.map_nil, wbPrB, h3]
  · rw [ocode_odec_withMEQM]
    simp only [List.map_map, Function.comp_def, wbPrB, h3]
    rfl
  · simp only [List.map_cons, List.map_nil, wbPrB, h3]

theorem applyFT_prBM (t : Shape) (fs : List Shape.Frame) (q : Prog.TB) : wbPrB (Prog.applyFT t fs q) = wbPrB q := by
  unfold Prog.applyFT
  induction fs generalizing q with
  | nil => rfl
  | cons f fs ih => rw [List.foldl_cons, ih]; rfl

theorem finalT_prBM (c : ℕ) (t t' : Prog.TT) (h : wbPrT t = wbPrT t') :
    (Prog.finalT (s.withMEQ m e qs) c t).map wbPrB = (Prog.finalT s c t').map wbPrB := by
  unfold Prog.finalT
  rw [List.map_map, List.map_map]
  have e1 : (wbPrB ∘ Prog.applyFT (s.withMEQ m e qs) t.2.2) = wbPrB := funext fun q => applyFT_prBM _ _ q
  have e2 : (wbPrB ∘ Prog.applyFT s t'.2.2) = wbPrB := funext fun q => applyFT_prBM _ _ q
  rw [e1, e2]
  simp only [wbPrT, Prod.mk.injEq] at h
  obtain ⟨ht1, ht2⟩ := h
  rw [ht1, ht2, leafEncT_prBM]

theorem stepTT_prTM (c : ℕ) (rest : List ℕ) (t t' : Prog.TT) (h : wbPrT t = wbPrT t') :
    (Prog.stepTT (s.withMEQ m e qs) c rest t).map wbPrT = (Prog.stepTT s c rest t').map wbPrT := by
  unfold Prog.stepTT
  rw [List.map_map, List.map_map]
  simp only [wbPrT, Prod.mk.injEq] at h
  obtain ⟨ht1, ht2⟩ := h
  have e1 : (wbPrT ∘ fun p : Prog.TB => (p.1, p.2.1, Prog.frameT (s.withMEQ m e qs) t.1 t.2.1 c rest p :: t.2.2)) =
      wbPrB := rfl
  have e2 : (wbPrT ∘ fun p : Prog.TB => (p.1, p.2.1, Prog.frameT s t'.1 t'.2.1 c rest p :: t'.2.2)) = wbPrB := rfl
  rw [e1, e2, ht1, ht2, leafEncT_prBM]

theorem flatMap_map_congrM {α β γ δ : Type} (f : α → List β) (f' : γ → List β) (pa : α → δ) (pc : γ → δ)
    {ε : Type} (pb : β → ε) (l : List α) (l' : List γ) (h : l.map pa = l'.map pc)
    (hf : ∀ a c, pa a = pc c → (f a).map pb = (f' c).map pb) : (l.flatMap f).map pb = (l'.flatMap f').map pb := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons _ _ => exact absurd h (by simp)
  | cons a l ih =>
    cases l' with
    | nil => exact absurd h (by simp)
    | cons c l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.flatMap_cons, List.map_append]
      rw [hf a c h.1, ih l' h.2]

/-- **The blocks of the forward pass, read without their matrices, do not depend on the queries and the further
identities.** -/
theorem sencTT_prBM : ∀ (l : List ℕ) (ts ts' : List Prog.TT), ts.map wbPrT = ts'.map wbPrT →
    (Prog.sencTT (s.withMEQ m e qs) l ts).map wbPrB = (Prog.sencTT s l ts').map wbPrB
  | [], ts, ts', h => by
    rw [Prog.sencTT, Prog.sencTT]
    refine flatMap_map_congrM _ _ wbPrT wbPrT wbPrB ts ts' h fun t t' ht => ?_
    simp only [wbPrT, Prod.mk.injEq] at ht
    obtain ⟨ht1, ht2⟩ := ht
    simp only [List.map_cons, List.map_nil, applyFT_prBM]
    rw [ht1, ht2]
    simp only [wbPrB]
    rfl
  | [c], ts, ts', h => by
    rw [Prog.sencTT, Prog.sencTT]
    exact flatMap_map_congrM _ _ wbPrT wbPrT wbPrB ts ts' h fun t t' ht => finalT_prBM s m e qs c t t' ht
  | c :: d :: l, ts, ts', h => by
    rw [Prog.sencTT, Prog.sencTT]
    refine sencTT_prBM (d :: l) _ _ ?_
    exact flatMap_map_congrM _ _ wbPrT wbPrT wbPrT ts ts' h fun t t' ht => stepTT_prTM s m e qs c (d :: l) t t' ht

theorem memSpaces_withMEQM (g : GPart) (h : e.take 1 = s.extra.take 1) :
    (s.withMEQ m e qs).memSpaces g = s.memSpaces g := by
  have hl := layout_withMEQ_take s m e qs h
  have hr : reqList (s.withMEQ m e qs) g = reqList s g := by
    simp only [reqList, hl]
    rfl
  unfold Shape.memSpaces
  rw [hr]
  refine List.flatMap_congr fun x _ => ?_
  have k1 := sencTT_prBM s m e qs x.1 [(0, [0], [])] [(0, [0], [])] rfl
  have k2 := sencTT_prBM s m e qs x.2.1 [(0, [0], [])] [(0, [0], [])] rfl
  have f1 : ∀ (A : List Prog.TB) (B : List Prog.TB), A.flatMap (fun p => B.map fun p' =>
      ((p.1, p.2.1), (p'.1, p'.2.1))) = (A.map wbPrB).flatMap (fun p => (B.map wbPrB).map fun p' => (p, p')) := by
    intro A B
    simp only [List.flatMap_map, List.map_map]
    rfl
  rw [f1, f1, k1, k2]



theorem reqQueries_withMEQM (g : GPart) (lay : Cols.ColsLayout) :
    reqQueries (s.withMEQ m e qs) g lay = reqQueries s g lay := by
  have hd : decEntsLay (s.withMEQ m e qs) g lay = decEntsLay s g lay := rfl
  simp only [reqQueries, testsAtFn_withMEQ, hd]
  rfl

end AnyMats

section AnyMats2

theorem startB_withMEQM (k : ℕ) : (s.withMEQ m e qs).startB k = s.startB k := rfl

/-- The spaces of the context tests through the projected blocks of the forward pass. -/
def ctxF (gs : List (List ℕ × List ℕ × ℕ)) (nr : ℕ) (st : ℕ → Bool)
    (enc : List ℕ → List Prog.TT → List (ℕ × List ℕ)) : List Shape.Space :=
  gs.flatMap fun g => (List.range (nr + 1)).flatMap fun k =>
    cond (st k) ((enc g.1 [(k, [0], [])]).flatMap fun p => (enc g.2.1 [(k, [0], [])]).map fun p' => (p, p')) []

theorem ctxSpaces_eq_ctxF (t : Shape) :
    t.ctxSpaces = ctxF t.catGens t.nrem t.startB fun l ts => (Prog.sencTT t l ts).map wbPrB := by
  unfold Shape.ctxSpaces ctxF
  refine List.flatMap_congr fun x _ => List.flatMap_congr fun k _ => ?_
  cases t.startB k
  · rfl
  · simp only [cond_true, List.flatMap_map, List.map_map]
    rfl

theorem ctxSpaces_withMEQM : (s.withMEQ m e qs).ctxSpaces = s.ctxSpaces := by
  rw [ctxSpaces_eq_ctxF, ctxSpaces_eq_ctxF]
  have he : (fun l ts => (Prog.sencTT (s.withMEQ m e qs) l ts).map wbPrB) =
      fun l ts => (Prog.sencTT s l ts).map wbPrB := by
    funext l ts
    exact sencTT_prBM s m e qs l ts ts rfl
  have hs : (s.withMEQ m e qs).startB = s.startB := funext fun k => startB_withMEQM s m e qs k
  rw [he, hs]
  rfl

theorem pairSpaces_withMEQM : (s.withMEQ m e qs).pairSpaces = s.pairSpaces := rfl
theorem adjSpaces_withMEQM : (s.withMEQ m e qs).adjSpaces = s.adjSpaces := rfl
theorem remSpaces_withMEQM : (s.withMEQ m e qs).remSpaces = s.remSpaces := rfl
theorem rangeSpaces_withMEQM : (s.withMEQ m e qs).rangeSpaces = s.rangeSpaces := rfl
theorem pfxSpaces_withMEQM : (s.withMEQ m e qs).pfxSpaces = s.pfxSpaces := rfl
theorem passSpaces_withMEQM : (s.withMEQ m e qs).passSpaces = s.passSpaces := rfl

/-- **The spaces of the listed checks do not depend on the matrices, the queries and the further identities.** -/
theorem checkSpaces_withMEQM : (s.withMEQ m e qs).checkSpaces = s.checkSpaces := by
  unfold Shape.checkSpaces
  rw [ctxSpaces_withMEQM, pairSpaces_withMEQM, adjSpaces_withMEQM, remSpaces_withMEQM, rangeSpaces_withMEQM,
    pfxSpaces_withMEQM, passSpaces_withMEQM]

/-- **The keys that the sentence reads depend on the tests only through their tested spaces.** -/
theorem readKeys_withMEQM {ts ts' : List TestSpec} (h : ts.map Prod.fst = ts'.map Prod.fst) :
    (s.withMEQ m e qs).readKeys ts = s.readKeys ts' := by
  unfold Shape.readKeys Shape.readSpaces
  rw [checkSpaces_withMEQM, h]
  rfl

/-- **The queries asked for depend on the further identities only through the header.** -/
theorem reqQueryKeys_withMEQM (w : PrimCert) (g : GPart) (lay : Cols.ColsLayout) (h : e.take 1 = s.extra.take 1) :
    reqQueryKeys w (s.withMEQ m e qs) g lay = reqQueryKeys w s g lay := by
  simp only [reqQueryKeys, reqQueries_withMEQM, Shape.memQueryKeys, memSpaces_withMEQM s m e qs g h,
    readKeys_withMEQM s m e qs (oddTestsAt_withMEQM s m e qs w g lay)]
  rfl

end AnyMats2

end SymPlGH.Paper.PrintedRows
