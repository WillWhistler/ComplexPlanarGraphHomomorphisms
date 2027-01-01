module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyFold
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyFits

/-!
# The table of the keys and the keys of the plane (Lemma 14.36)

The keys of all nodes at the leaf zero are written node after node: one step (`keyTabStepP`) appends the keys printed by
the program of the next node, read from the table of the earlier nodes. The fold over the nodes (`keyFoldP`), capped by
`C · (s + 1) ^ e`, prints the table `keyTab` of the keys of the kept nodes, none at the others, where every state fits
the cap and the marking is closed under the children (`keyFoldP_run`). The cap of the fold on the subtrees of a detached
tree is the one given by `detFits_exists`.

The keys of the plane are the keys of its node read from the table, moved to its leaf and kept where the node of the
key has a word that is not empty (`keysP`); at a closed run they are the keys of the wraps of the plane
(`keysP_run`: `keysP = Record.wrapKeys root o₀`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CoreProg (wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run
  boundedFold boundedFold_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (CP : Cat.Programs) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData) (lensI : Program I (List ℕ) eI LNB)
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
  (gapP : Program I (List ℕ) eI LNB)
  (bodyP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB)
  (tracesP : Program (I × ℕ) (Option (List (List Step × ℕ))) (prodBitEncoding eI NB)
    (optionBitEncoding (listBitEncoding traceBits)))
  (rotItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (mcompP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (detSrcP : Program (I × ℕ) (Option (Bool × ℕ)) (prodBitEncoding eI NB) (optionBitEncoding (prodBitEncoding BB NB)))
  (cntP lcP : Program ((I × (ℕ × Bool)) × (RTree × ℕ)) ℕ
    (prodBitEncoding (prodBitEncoding eI (prodBitEncoding NB BB)) (prodBitEncoding rtreeBits NB)) NB)
  (rotMapP : Program (I × ℕ) (Option (List Item × Bool × Bool × ℕ)) (prodBitEncoding eI NB)
    (optionBitEncoding (prodBitEncoding ItemsB (prodBitEncoding BB (prodBitEncoding BB NB)))))

/-- The cap of the fold on the subtrees of a detached tree. -/
def detCapC : ℕ := (detFits_exists Cat CP recP lensI gapP detSrcP cntP lcP).choose

def detCapE : ℕ := (detFits_exists Cat CP recP lensI gapP detSrcP cntP lcP).choose_spec.choose

theorem detCap_fits (i : ℕ) (x : I) (hl : lensI.run x = wordLens (Cat.plusProgram (recP.run x).program))
    (hcnt : ∀ s t c, cntP.run ((x, (i, s)), (t, c)) = Record.dCnt Cat K (recP.run x) i s t c)
    (hlc : ∀ s t c, lcP.run ((x, (i, s)), (t, c)) = Record.dLc Cat K (recP.run x) i s t c)
    (tab : List KK) (bm : Bool) (t : RTree) (w : ℕ) :
    DetFits Cat K recP gapP detSrcP tab bm i x (detCapC Cat CP recP lensI gapP detSrcP cntP lcP)
      (detCapE Cat CP recP lensI gapP detSrcP cntP lcP) t w :=
  (detFits_exists Cat CP recP lensI gapP detSrcP cntP lcP).choose_spec.choose_spec K i x hl hcnt hlc tab bm t w

/-- The program of a node, with the cap of the detached trees. -/
abbrev keyNodeP : Program (KJ I) KK (kjB eI) kkB :=
  nodeKKP Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP
    (detCapC Cat CP recP lensI gapP detSrcP cntP lcP) (detCapE Cat CP recP lensI gapP detSrcP cntP lcP)

/-- **One step of the fold**: the keys of the next node appended. -/
def keyTabStepP : Program (KJ I) (List KK) (kjB eI) (listBitEncoding kkB) :=
  appP kTabP (singleProgram (keyNodeP Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP))

/-- **The fold over the nodes**, capped by `C · (s + 1) ^ e`. -/
def keyFoldP (C e : ℕ) : Program (List (KElem I)) (List KK) (listBitEncoding (kelemB eI)) (listBitEncoding kkB) :=
  (boundedFold (listBitEncoding kkB) (kelemB eI)
    (keyTabStepP Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP) [] C e).comp
    ((constant (listBitEncoding (kelemB eI)) (listBitEncoding kkB) []).fanout (Program.identity _))

/-- The nodes of a record with their marks. -/
def keyElems (r : Record) (mk : ℕ → Bool) : List (Bool × (ℕ × ENode)) :=
  (List.range r.exprs.length).map fun j => (mk j, (j, r.exprs.getD j (.cup 0)))

/-- **The table of the keys**: the keys at the leaf zero of the kept nodes, none at the others. -/
def keyTab (r : Record) (mk : ℕ → Bool) : List KK :=
  (List.range r.exprs.length).map fun j => if mk j then Record.keys0 Cat K r leg j else ([], [])

section Fold

variable (x : I) (mk : ℕ → Bool)
  (hl : lensI.run x = wordLens (Cat.plusProgram (recP.run x).program))
  (hg : gapP.run x = Record.gapPlan Cat K (recP.run x))
  (hb : Backward (recP.run x).program)
  (hcnt : ∀ i s t c, cntP.run ((x, (i, s)), (t, c)) = Record.dCnt Cat K (recP.run x) i s t c)
  (hlc : ∀ i s t c, lcP.run ((x, (i, s)), (t, c)) = Record.dLc Cat K (recP.run x) i s t c)
  (hmk : ∀ j a, j < (recP.run x).exprs.length → mk j = true → a ∈ ((recP.run x).exprs.getD j (.cup 0)).refs →
    mk a = true)
  (hdata : ∀ j, j < (recP.run x).exprs.length → mk j = true →
    KData Cat K leg recP offP bodyP tracesP rotItemsP mcompP detSrcP rotMapP j x ((recP.run x).exprs.getD j (.cup 0)))

include hl hg hb hcnt hlc hmk hdata in
theorem keyStep_at (k : ℕ) (hk : k < (recP.run x).exprs.length) :
    (keyTabStepP Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP).run
        ((keyTab Cat K leg (recP.run x) mk).take k, ((mk k, (k, (recP.run x).exprs.getD k (.cup 0))), x)) =
      (keyTab Cat K leg (recP.run x) mk).take (k + 1) := by
  have hE : (recP.run x).exprs[k]? = some ((recP.run x).exprs.getD k (.cup 0)) := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem?_eq_getElem hk
  have hlen : (keyTab Cat K leg (recP.run x) mk).length = (recP.run x).exprs.length := by simp [keyTab]
  have hnode : (keyNodeP Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP).run
      ((keyTab Cat K leg (recP.run x) mk).take k, ((mk k, (k, (recP.run x).exprs.getD k (.cup 0))), x)) =
      (keyTab Cat K leg (recP.run x) mk)[k]'(by omega) := by
    simp only [keyTab, List.getElem_map, List.getElem_range]
    cases hm : mk k
    · simp only [Bool.false_eq_true, ite_false]
      exact nodeKKP_false Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP _ _ _ _ _ _
    · simp only [ite_true]
      apply nodeKKP_run Cat CP K leg recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP
        _ _ _ _ _ hE hl hg hb (hcnt k) (hlc k)
        (fun t w => detCap_fits Cat CP K recP lensI gapP detSrcP cntP lcP k x hl (hcnt k) (hlc k) _ _ t w)
        (hdata k hk hm)
      intro a ha
      unfold KTabOK Record.childKeys Record.child0
      by_cases hak : a < k
      · have hma := hmk k a hk hm ha
        rw [if_pos hak, List.getD_eq_getElem _ _ (by simp [hlen]; omega)]
        simp [keyTab, hma, Record.keys0]
      · rw [if_neg hak, List.getD_eq_default _ _ (by simp; omega)]
        rfl
  simp only [keyTabStepP, appP_run, singleProgram_run, kTabP, projectFirst_run, hnode]
  rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
  rfl

include hl hg hb hcnt hlc hmk hdata in
theorem foldl_keyStep : ∀ k ≤ (recP.run x).exprs.length,
    (((keyElems (recP.run x) mk).take k).map fun y => (y, x)).foldl
        (fun s y => (keyTabStepP Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP).run
          (s, y)) [] =
      (keyTab Cat K leg (recP.run x) mk).take k
  | 0, _ => by simp
  | k + 1, hk => by
      have ih := foldl_keyStep k (by omega)
      have ht : (keyElems (recP.run x) mk).take (k + 1) =
          (keyElems (recP.run x) mk).take k ++ [(mk k, (k, (recP.run x).exprs.getD k (.cup 0)))] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [keyElems]; omega)]
        simp [keyElems]
      rw [ht, List.map_append, List.foldl_append, ih, List.map_singleton, List.foldl_cons, List.foldl_nil]
      exact keyStep_at Cat CP K leg recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP x mk
        hl hg hb hcnt hlc hmk hdata k (by omega)

include hl hg hb hcnt hlc hmk hdata in
/-- **Where every state fits the cap, the fold prints the table of the keys.** -/
theorem keyFoldP_run (C e : ℕ)
    (hbound : ∀ k ≤ (recP.run x).exprs.length,
      (listBitEncoding kkB).size ((keyTab Cat K leg (recP.run x) mk).take k) ≤
        C * ((prodBitEncoding (listBitEncoding kkB) (listBitEncoding (kelemB eI))).size
          ([], (keyElems (recP.run x) mk).map fun y => (y, x)) + 1) ^ e) :
    (keyFoldP Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP C e).run
        ((keyElems (recP.run x) mk).map fun y => (y, x)) =
      keyTab Cat K leg (recP.run x) mk := by
  have hlen : (keyElems (recP.run x) mk).length = (recP.run x).exprs.length := by simp [keyElems]
  simp only [keyFoldP, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run]
  rw [boundedFold_run]
  · have := foldl_keyStep Cat CP K leg recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP x
      mk hl hg hb hcnt hlc hmk hdata _ le_rfl
    rw [← hlen, List.take_length] at this
    rw [this, hlen]
    exact List.take_of_length_le (by simp [keyTab])
  · intro consumed remaining h
    have hk : consumed = ((keyElems (recP.run x) mk).take consumed.length).map fun y => (y, x) := by
      have h2 := congrArg (List.take consumed.length) h
      rw [List.take_left, ← List.map_take] at h2
      exact h2.symm
    have hle : consumed.length ≤ (recP.run x).exprs.length := by
      have := congrArg List.length h; simp at this; omega
    rw [SymPlGH.Complexity.TM2ThreadedListFold.stateAfter, hk, foldl_keyStep Cat CP K leg recP lensI offP gapP bodyP
      tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP x mk hl hg hb hcnt hlc hmk hdata _ hle]
    exact hbound _ hle

end Fold

/-! ## The keys of the plane -/

variable (o₀P rootP : Program I ℕ eI NB) (entsP : Program I (List (KElem I)) eI (listBitEncoding (kelemB eI)))

/-- **The keys of the wraps of the plane**, as a program: the keys of its node at the leaf zero read from the table,
moved to the leaf of the plane, those of nodes with a word that is not empty. -/
def keysP (C e : ℕ) : Program I (List (List Step × OccKey)) eI geomKeysBits :=
  wrapKeysOfZeroP.comp (lensI.fanout (o₀P.fanout ((projectFirst _ _).comp
    (getDP rootP ((keyFoldP Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP C e).comp
      entsP) ([], [])))))

variable (x : I) (mk : ℕ → Bool)
  (hl : lensI.run x = wordLens (Cat.plusProgram (recP.run x).program))
  (hg : gapP.run x = Record.gapPlan Cat K (recP.run x))
  (hb : Backward (recP.run x).program)
  (hcnt : ∀ i s t c, cntP.run ((x, (i, s)), (t, c)) = Record.dCnt Cat K (recP.run x) i s t c)
  (hlc : ∀ i s t c, lcP.run ((x, (i, s)), (t, c)) = Record.dLc Cat K (recP.run x) i s t c)
  (hmk : ∀ j a, j < (recP.run x).exprs.length → mk j = true → a ∈ ((recP.run x).exprs.getD j (.cup 0)).refs →
    mk a = true)
  (hdata : ∀ j, j < (recP.run x).exprs.length → mk j = true →
    KData Cat K leg recP offP bodyP tracesP rotItemsP mcompP detSrcP rotMapP j x ((recP.run x).exprs.getD j (.cup 0)))
  (wl : ℕ → Word) (hf : Cat.flat (recP.run x).program = flatD wl (recP.run x).program)
  (ha : Cat.flatAddr (recP.run x).program = flatAddrD wl (recP.run x).program)
  (htr : Cat.TransColour) (hcov : (recP.run x).Covered Cat K) {root : ℕ} (hc : (recP.run x).IsClosed root)
  (hinv : PlusRunInvW Cat K (recP.run x)) (hflat : Cat.FlatTops (recP.run x).program)
  (hwt : (recP.run x).WellTyped K) (hlin : (recP.run x).ExprsLinear) (hs : ExprsTgtShape (recP.run x).exprs)

include hl hg hb hcnt hlc hmk hdata hf ha htr hcov hc hinv hflat hwt hlin hs in
/-- **The program computes the keys of the wraps of the plane**: at a closed run, where the marking is closed under
the children and keeps the node `i` of the plane, where the data programs are right at the kept nodes and every state
of the fold fits the cap, `keysP` prints `Record.wrapKeys i o₀`. -/
theorem keysP_run (C e : ℕ) {i o₀ : ℕ} (hi : i < (recP.run x).exprs.length) (hmi : mk i = true)
    (hn : WrapNodeAt Cat K (recP.run x) i o₀) {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt Cat leg K (recP.run x) i = some Δ)
    (ho : o₀P.run x = o₀) (hroot : rootP.run x = i)
    (hent : entsP.run x = (keyElems (recP.run x) mk).map fun y => (y, x))
    (hbound : ∀ k ≤ (recP.run x).exprs.length,
      (listBitEncoding kkB).size ((keyTab Cat K leg (recP.run x) mk).take k) ≤
        C * ((prodBitEncoding (listBitEncoding kkB) (listBitEncoding (kelemB eI))).size
          ([], (keyElems (recP.run x) mk).map fun y => (y, x)) + 1) ^ e) :
    (keysP Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP o₀P rootP entsP C e).run x =
      Record.wrapKeys Cat K (recP.run x) leg i o₀ := by
  have hfold := keyFoldP_run Cat CP K leg recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP
    x mk hl hg hb hcnt hlc hmk hdata C e hbound
  have htab : (keyTab Cat K leg (recP.run x) mk).getD i ([], []) = Record.keys0 Cat K (recP.run x) leg i := by
    rw [List.getD_eq_getElem _ _ (by simp [keyTab, hi])]
    simp [keyTab, hmi]
  simp only [keysP, Program.comp_run, Program.fanout_run, projectFirst_run, getDP_run, hent, hfold, hroot, ho, hl,
    htab, Record.keys0]
  exact Record.wrapKeysOfZeroP_keys Cat K (recP.run x) leg wl hf ha hb htr hcov hc hinv hflat hwt hlin hs hn hΔ

end SymPlGH.Paper.Section14Composite
