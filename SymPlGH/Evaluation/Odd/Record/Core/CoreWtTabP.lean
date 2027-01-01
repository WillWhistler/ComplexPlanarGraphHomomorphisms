module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtKeysP
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtSegmentP
public import SymPlGH.Evaluation.Odd.Record.WordTabDefs
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListPrefixRange

/-!
# The places of the readings and the indices of the word tables as programs

Lemma 14.36, Theorem 14.1 (the programs of the record).

* `posSP`: **the place of the reading of a side of a letter of a word subdivision** (`posS`, the first descriptor at a
  token of the offset reading the variable), as the first index of `true` in the tests of the descriptors
  (`findIdx_eq_idxOf_true_map`, `posSP_run`); `coreWtBFP`: the first fibre of that reading (`coreWtBFP_run`).
* `coreWtTabProgram`: **the index of the word table of a key at a table `t`**: the start of the tables, the address of the
  typed copy of the node of the port at the lift moved back by the permutation of the node in the orientation `true`
  times the width of a node, and the number of the key read in a table of the finite data (`coreWtTabProgram_run`); at
  `t = col · nC + K` it is `tabIdx` at the column and the class (`coreWtTabP_tOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits liftPairBits liftTableBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run takeP takeP_run natMulProgram natMulProgram_run)
open EvenProg (addP addP_run getDP getDP_run)
open SymPlGH.Evaluation.Summation (FoldDefs foldDefsBits)

/-- **The first index satisfying a test** is the first index of `true` among the tests. -/
theorem findIdx_eq_idxOf_true_map {α : Type} (p : α → Bool) : ∀ l : List α, l.findIdx p = (l.map p).idxOf true
  | [] => rfl
  | a :: l => by
      rw [List.findIdx_cons, List.map_cons, List.idxOf_cons, findIdx_eq_idxOf_true_map p l]
      cases p a <;> rfl

/-- The first index of a value in a singleton list is `0` exactly when the entry is the value. -/
theorem idxOf_singleton_eq_zero_iff {α : Type} [BEq α] [LawfulBEq α] (x y : α) : [y].idxOf x = 0 ↔ y = x := by
  unfold List.idxOf
  rw [List.findIdx_cons]
  by_cases h : y = x
  · simp [h]
  · simp [h]

section Places

variable {E Ctx : Type} {eE : BitEncoding E} {bits : BitEncoding Ctx} (ctxP : Program E Ctx eE bits)
  {H : Type} [Fintype H] {G : Type} (eG : BitEncoding G)
  {Ξ : Type} [DecidableEq Ξ] (eΞ : BitEncoding Ξ) (ξS : Ξ)
  (readLP : Program Ctx (List (ℕ × ℕ × (Ξ × Option ℕ))) bits (listBitEncoding (stripDescBits eΞ)))
  (offAtP yoffP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (farP dualP : Program (E × (ℕ × ℕ)) ℕ (prodBitEncoding eE (prodBitEncoding NB NB)) NB)

/-- The input of a letter of a key: the letter, the key and the environment. -/
abbrev wtLetterBits (eE : BitEncoding E) (eG : BitEncoding G) : BitEncoding (ℕ × ((ℕ × H × G × ℕ) × E)) :=
  prodBitEncoding NB (prodBitEncoding (stripSiteBits (H := H) eG) eE)

/-- **The test of a descriptor** for the side `o` of the letter `k` of the subdivision of offset `off`. -/
def posTestProgram (o : Bool) : Program ((ℕ × ℕ × (Ξ × Option ℕ)) × (ℕ × ((ℕ × H × G × ℕ) × E))) Bool
    (prodBitEncoding (stripDescBits eΞ) (wtLetterBits eE eG)) BB :=
  let J := prodBitEncoding (stripDescBits eΞ) (wtLetterBits eE eG)
  let dP : Program _ (ℕ × ℕ × (Ξ × Option ℕ)) J (stripDescBits eΞ) := projectFirst _ _
  let tP : Program _ ℕ J NB := (projectFirst _ _).comp ((projectSecond _ _).comp dP)
  let kP : Program _ ℕ J NB := (projectFirst _ _).comp (projectSecond _ _)
  let aP : Program _ (ℕ × H × G × ℕ) J (stripSiteBits eG) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let eP : Program _ E J eE := (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let sideP : Program _ ℕ J NB := (if o then dualP else farP).comp (eP.fanout (tP.fanout kP))
  let wantP : Program _ (Ξ × Option ℕ) J (prodBitEncoding eΞ (optionBitEncoding NB)) :=
    (constant _ eΞ ξS).fanout ((optionSome NB).comp (addP (yoffP.comp (eP.fanout tP)) sideP))
  EvenProg.andBP (equal.comp ((offAtP.comp (eP.fanout tP)).fanout ((projectFirst _ _).comp aP)))
    (EvenProg.isNatProgram ((firstIndexFramedList (prodBitEncoding eΞ (optionBitEncoding NB))).comp
      (wantP.fanout (EvenProg.singleProgram ((projectSecond _ _).comp ((projectSecond _ _).comp dP))))) 0)

/-- **The place of the reading of the side `o` of the letter `k` of a key, as a program.** -/
def posSP (o : Bool) : Program (ℕ × ((ℕ × H × G × ℕ) × E)) ℕ (wtLetterBits eE eG) NB :=
  (firstIndexFramedList BB).comp ((constant _ BB true).fanout
    (mapWithProgram (readLP.comp (ctxP.comp ((projectSecond _ _).comp (projectSecond _ _))))
      (posTestProgram (eG := eG) (eΞ := eΞ) (ξS := ξS) (offAtP := offAtP) (yoffP := yoffP) (farP := farP)
        (dualP := dualP) o)))

/-- The position program computes the position. -/
theorem posSP_run (o : Bool) (k : ℕ) (a : ℕ × H × G × ℕ) (e : E) :
    (posSP (ctxP := ctxP) (eG := eG) (eΞ := eΞ) (ξS := ξS) (readLP := readLP) (offAtP := offAtP)
      (yoffP := yoffP) (farP := farP) (dualP := dualP) o).run (k, (a, e)) =
      posS ξS (fun t => yoffP.run (e, t)) (fun t => offAtP.run (e, t)) (fun t k => farP.run (e, (t, k)))
        (fun t k => dualP.run (e, (t, k))) (readLP.run (ctxP.run e)) a.1 k o := by
  unfold posS
  rw [findIdx_eq_idxOf_true_map]
  simp only [posSP, Program.comp_run, Program.fanout_run, constant_run, firstIndexFramedList_run, mapWithProgram_run]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  simp only [posTestProgram, EvenProg.andBP_run, EvenProg.isNatProgram_run, Program.comp_run, Program.fanout_run, equal_run,
    projectFirst_run, projectSecond_run, constant_run, firstIndexFramedList_run, EvenProg.singleProgram_run, addP_run,
    optionSome_run]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, idxOf_singleton_eq_zero_iff]
  cases o <;> simp only [sideAt, Bool.false_eq_true, ↓reduceIte]

variable {r : ℕ} (rdsProgram : Program Ctx (List (ℕ × List (Fin r))) bits (readingsBits r)) (BaseP : Program Ctx ℕ bits NB)

/-- **The first fibre of the reading of the side `o` of the letter `k` of a key, as a program.** -/
def coreWtBFP (o : Bool) : Program (ℕ × ((ℕ × H × G × ℕ) × E)) ℕ (wtLetterBits eE eG) NB :=
  let cP := ctxP.comp ((projectSecond _ _).comp (projectSecond _ _))
  addP (BaseP.comp cP) (valueCountProgram (takeP (posSP (ctxP := ctxP) (eG := eG) (eΞ := eΞ) (ξS := ξS) (readLP := readLP)
    (offAtP := offAtP) (yoffP := yoffP) (farP := farP) (dualP := dualP) o) (rdsProgram.comp cP)))

/-- The block program of the word tables. -/
theorem coreWtBFP_run (o : Bool) (k : ℕ) (a : ℕ × H × G × ℕ) (e : E) :
    (coreWtBFP (ctxP := ctxP) (eG := eG) (eΞ := eΞ) (ξS := ξS) (readLP := readLP) (offAtP := offAtP)
      (yoffP := yoffP) (farP := farP) (dualP := dualP) (rdsProgram := rdsProgram) (BaseP := BaseP) o).run (k, (a, e)) =
      BaseP.run (ctxP.run e) + valueCount ((rdsProgram.run (ctxP.run e)).take
        (posS ξS (fun t => yoffP.run (e, t)) (fun t => offAtP.run (e, t)) (fun t k => farP.run (e, (t, k)))
          (fun t k => dualP.run (e, (t, k))) (readLP.run (ctxP.run e)) a.1 k o)) := by
  simp only [coreWtBFP, addP_run, Program.comp_run, valueCountProgram_run, takeP_run, projectSecond_run,
    posSP_run]

end Places

section Tables

variable {E Ctx : Type} {eE : BitEncoding E} {bits : BitEncoding Ctx} (ctxP : Program E Ctx eE bits)
  {H : Type} [Group H] [Fintype H]
  (wptP : Program Ctx (List (H × H)) bits (liftTableBits H)) (L0P : Program Ctx ℕ bits NB) (tw : ℕ)
  (keyTab : Bool × H → List ℕ)

/-- **The index of the word table of a key at the table `t`, as a program**: `L0 + addr · tw + keyTab (b, ρ) [t]`,
`addr` the address of the typed copy of the node of the port `(j, b)` at the lift of the copy, `ρ` the right lift. -/
def coreWtTabProgram : Program (ℕ × ((ℕ × H × (ℕ × Bool) × ℕ) × E)) ℕ (wtLetterBits eE (prodBitEncoding NB BB)) NB :=
  let J := wtLetterBits (H := H) eE (prodBitEncoding NB BB)
  let tP : Program _ ℕ J NB := projectFirst _ _
  let aP : Program _ (ℕ × H × (ℕ × Bool) × ℕ) J (stripSiteBits (prodBitEncoding NB BB)) :=
    (projectFirst _ _).comp (projectSecond _ _)
  let cP : Program _ Ctx J bits := ctxP.comp ((projectSecond _ _).comp (projectSecond _ _))
  let jProgram : Program _ ℕ J NB :=
    (projectFirst _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp aP)))
  let bP : Program _ Bool J BB :=
    (projectSecond _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp aP)))
  let ρP : Program _ H J (liftBits H) := (projectFirst _ _).comp ((projectSecond _ _).comp aP)
  let permP : Program _ H J (liftBits H) := (projectFirst _ _).comp (getDP jProgram (wptP.comp cP) (1, 1))
  let lProgram : Program _ H J (liftBits H) :=
    (ofFiniteDomain (prodBitEncoding BB (liftPairBits H)) (liftBits H)
      fun q : Bool × H × H => if q.1 then q.2.1⁻¹ * q.2.2 else q.2.2).comp (bP.fanout (permP.fanout ρP))
  let addrProgram : Program _ ℕ J NB :=
    addP (constant _ NB 1) (addP (natMulProgram jProgram (constant _ NB (Fintype.card H)))
      ((ofFiniteDomain (liftBits H) NB fun h => ((Fintype.equivFin H h : Fin _) : ℕ)).comp lProgram))
  addP (L0P.comp cP) (addP (natMulProgram addrProgram (constant _ NB tw))
    (getDP tP ((ofFiniteDomain (prodBitEncoding BB (liftBits H)) (listBitEncoding NB) keyTab).comp (bP.fanout ρP)) 0))

/-- The table program of the word tables. -/
theorem coreWtTabProgram_run (t : ℕ) (a : ℕ × H × (ℕ × Bool) × ℕ) (e : E) :
    (coreWtTabProgram ctxP wptP L0P tw keyTab).run (t, (a, e)) =
      L0P.run (ctxP.run e) + ((1 + (a.2.2.1.1 * Fintype.card H + (Fintype.equivFin H
        (if a.2.2.1.2 then (((wptP.run (ctxP.run e)).getD a.2.2.1.1 (1, 1)).1)⁻¹ * a.2.1 else a.2.1) : ℕ))) * tw +
        (keyTab (a.2.2.1.2, a.2.1)).getD t 0) := by
  simp only [coreWtTabProgram, addP_run, natMulProgram_run, Program.comp_run, Program.fanout_run, constant_run, getDP_run,
    projectFirst_run, projectSecond_run]
  rfl

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ}
  {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type} {nH nG : ℕ}
  (eH : H ≃ Fin nH) (eG : G ≃ Fin nG) (g₁ : G)

/-- **The numbers of the keys of a node at an orientation and a lift**, at the tables `t = col · nC + K`. -/
def coreWtKeyTab (q : Bool × H) : List ℕ :=
  List.ofFn fun t : Fin (M.blocks * VC.classes) =>
    (tabKeyEquiv VC eH eG (q.1, q.2, g₁, (finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2) : ℕ)

omit [Fintype H] in
/-- The key table at the table index of `col` and `K` is the code of the table key. -/
theorem coreWtKeyTab_tOf (q : Bool × H) (col : Fin M.blocks) (K : Fin VC.classes) :
    (coreWtKeyTab VC eH eG g₁ q).getD (coreWtTOf col K) 0 = (tabKeyEquiv VC eH eG (q.1, q.2, g₁, col, K) : ℕ) := by
  have hlt : coreWtTOf col K < M.blocks * VC.classes := coreWtTOf_lt col K
  unfold coreWtKeyTab
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  have e : finProdFinEquiv.symm (⟨coreWtTOf col K, hlt⟩ : Fin (M.blocks * VC.classes)) = (col, K) := by
    rw [Equiv.symm_apply_eq]
    ext
    simp only [finProdFinEquiv_apply_val, coreWtTOf]
    ring
  simp only [hlt, ↓reduceDIte, Option.getD_some]
  rw [e]

end Tables

section Congr

variable {r : ℕ} {κ : Type} (mW cnt nt : ℕ) (mOf : κ → ℕ) (bF bG : κ → ℕ → ℕ)

/-- **The segment reads the tables of a key only below `nt`.** -/
theorem coreWtDefs_congr_tab (tab tab' : κ → ℕ → ℕ) (h : ∀ a t, t < nt → tab a t = tab' a t) :
    ∀ (keys : List κ) (s : ℕ), coreWtDefs (r := r) mW cnt nt mOf bF bG tab keys s =
      coreWtDefs (r := r) mW cnt nt mOf bF bG tab' keys s
  | [], _ => rfl
  | a :: as, s => by
      rw [coreWtDefs, coreWtDefs, coreWtDefs_congr_tab tab tab' h as]
      congr 1
      unfold coreWtItem
      congr 2
      refine List.map_congr_left fun t ht => ?_
      rw [h a t (List.mem_range.mp ht)]

/-- **The segment reads the letters of the keys only at the keys.** -/
theorem coreWtDefs_congr_mOf (tab : κ → ℕ → ℕ) (mOf' : κ → ℕ) :
    ∀ (keys : List κ) (s : ℕ), (∀ a ∈ keys, mOf a = mOf' a) →
      coreWtDefs (r := r) mW cnt nt mOf bF bG tab keys s = coreWtDefs (r := r) mW cnt nt mOf' bF bG tab keys s
  | [], _, _ => rfl
  | a :: as, s, h => by
      rw [coreWtDefs, coreWtDefs, coreWtDefs_congr_mOf tab mOf' as _ fun b hb => h b (List.mem_cons_of_mem a hb)]
      unfold coreWtItem
      rw [h a List.mem_cons_self]

end Congr

section Assembly

variable {E Ctx : Type} {eE : BitEncoding E} {bits : BitEncoding Ctx} (ctxP : Program E Ctx eE bits)
  {H : Type} [Group H] [Fintype H] {X : Type} {eX : BitEncoding X}
  (coresP : Program E (List X) eE (listBitEncoding eX))
  (sitesP : Program (X × E) (List (ℕ × H × (ℕ × Bool) × ℕ)) (prodBitEncoding eX eE)
    (listBitEncoding (stripSiteBits (prodBitEncoding NB BB))))
  (dummy : ℕ × H × (ℕ × Bool) × ℕ) {δ : Type} {eδ : BitEncoding δ} (descsP : Program E (List δ) eE (listBitEncoding eδ))
  {Ξ : Type} [DecidableEq Ξ] (eΞ : BitEncoding Ξ) (ξS : Ξ)
  (readLP : Program Ctx (List (ℕ × ℕ × (Ξ × Option ℕ))) bits (listBitEncoding (stripDescBits eΞ)))
  (offAtP yoffP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (farP dualP : Program (E × (ℕ × ℕ)) ℕ (prodBitEncoding eE (prodBitEncoding NB NB)) NB)
  {r : ℕ} (rdsProgram : Program Ctx (List (ℕ × List (Fin r))) bits (readingsBits r)) (BaseP : Program Ctx ℕ bits NB)
  (wptP : Program Ctx (List (H × H)) bits (liftTableBits H)) (L0P : Program Ctx ℕ bits NB) (tw : ℕ)
  (keyTab : Bool × H → List ℕ) (bP : Program E ℕ eE NB) (cnt nt : ℕ)

/-- **The segment of the word tables as a program of the environment**: the keys of the cores, the readings of the
word subdivisions bounding the letters, the places of the readings of the letters and the tables of the keys. -/
def coreWtEnvProgram : Program E (FoldDefs r) eE (foldDefsBits r) :=
  let K := prodBitEncoding (stripSiteBits (H := H) (prodBitEncoding NB BB)) eE
  let rangeW : Program E (List ℕ) eE (listBitEncoding NB) := (EvenProg.rangeOfProgram eδ).comp descsP
  let rangeM : Program ((ℕ × H × (ℕ × Bool) × ℕ) × E) (List ℕ) K (listBitEncoding NB) :=
    (framedPrefixRange NB).comp (((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
      (projectFirst _ _)))).fanout (rangeW.comp (projectSecond _ _)))
  coreWtProgram bP (SymPlGH.Record.Direct.CoreProg.lengthProgram descsP) (constant _ NB nt) rangeW
    (constant _ _ (List.range nt)) (constant _ _ (List.range cnt)) (SymPlGH.Record.Direct.CoreProg.lengthProgram rangeM)
    rangeM
    (coreWtBFP (ctxP := ctxP) (eG := prodBitEncoding NB BB) (eΞ := eΞ) (ξS := ξS) (readLP := readLP)
      (offAtP := offAtP) (yoffP := yoffP) (farP := farP) (dualP := dualP) (rdsProgram := rdsProgram) (BaseP := BaseP) false)
    (coreWtBFP (ctxP := ctxP) (eG := prodBitEncoding NB BB) (eΞ := eΞ) (ξS := ξS) (readLP := readLP)
      (offAtP := offAtP) (yoffP := yoffP) (farP := farP) (dualP := dualP) (rdsProgram := rdsProgram) (BaseP := BaseP) true)
    (coreWtTabProgram ctxP wptP L0P tw keyTab) (coreWtKeysProgram coresP sitesP dummy)

/-- **The program runs the segment** at the keys of the cores, the number of the readings as the bound of the
letters, the first fibres of the readings at their places and the tables of the keys, when the letters of every key
are at most the readings. -/
theorem coreWtEnvProgram_run (e : E) :
    (coreWtEnvProgram ctxP coresP sitesP dummy descsP eΞ ξS readLP offAtP yoffP farP dualP rdsProgram BaseP wptP L0P tw keyTab bP
        cnt nt).run e =
      coreWtDefs (descsP.run e).length cnt nt (fun a => min a.2.2.2 (descsP.run e).length)
        (fun a k => BaseP.run (ctxP.run e) + valueCount ((rdsProgram.run (ctxP.run e)).take
          (posS ξS (fun t => yoffP.run (e, t)) (fun t => offAtP.run (e, t)) (fun t k => farP.run (e, (t, k)))
            (fun t k => dualP.run (e, (t, k))) (readLP.run (ctxP.run e)) a.1 k false)))
        (fun a k => BaseP.run (ctxP.run e) + valueCount ((rdsProgram.run (ctxP.run e)).take
          (posS ξS (fun t => yoffP.run (e, t)) (fun t => offAtP.run (e, t)) (fun t k => farP.run (e, (t, k)))
            (fun t k => dualP.run (e, (t, k))) (readLP.run (ctxP.run e)) a.1 k true)))
        (fun a t => (coreWtTabProgram ctxP wptP L0P tw keyTab).run (t, (a, e)))
        ((coreWtKeysProgram coresP sitesP dummy).run e) (bP.run e) := by
  unfold coreWtEnvProgram
  rw [coreWtProgram_run (i := e) (mW := (descsP.run e).length) (nt := nt) (cnt := cnt) _ _ _ _ _ _ _ _ _ _ _ _
    (by simp [SymPlGH.Record.Direct.CoreProg.lengthProgram_run]) (by simp) (by simp [EvenProg.rangeOfProgram_run]) (by simp)
    (by simp) (fun a => by simp [SymPlGH.Record.Direct.CoreProg.lengthProgram_run, EvenProg.rangeOfProgram_run])]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, coreWtBFP_run,
    SymPlGH.Record.Direct.CoreProg.lengthProgram_run, framedPrefixRange_run, EvenProg.rangeOfProgram_run, List.length_range]

/-- **The program runs the segment at the letters of the keys**, when the letters of every key are at most the
readings. -/
theorem coreWtEnvProgram_run_le (e : E)
    (hm : ∀ a ∈ (coreWtKeysProgram coresP sitesP dummy).run e, a.2.2.2 ≤ (descsP.run e).length) :
    (coreWtEnvProgram ctxP coresP sitesP dummy descsP eΞ ξS readLP offAtP yoffP farP dualP rdsProgram BaseP wptP L0P tw keyTab bP
        cnt nt).run e =
      coreWtDefs (descsP.run e).length cnt nt (fun a => a.2.2.2)
        (fun a k => BaseP.run (ctxP.run e) + valueCount ((rdsProgram.run (ctxP.run e)).take
          (posS ξS (fun t => yoffP.run (e, t)) (fun t => offAtP.run (e, t)) (fun t k => farP.run (e, (t, k)))
            (fun t k => dualP.run (e, (t, k))) (readLP.run (ctxP.run e)) a.1 k false)))
        (fun a k => BaseP.run (ctxP.run e) + valueCount ((rdsProgram.run (ctxP.run e)).take
          (posS ξS (fun t => yoffP.run (e, t)) (fun t => offAtP.run (e, t)) (fun t k => farP.run (e, (t, k)))
            (fun t k => dualP.run (e, (t, k))) (readLP.run (ctxP.run e)) a.1 k true)))
        (fun a t => (coreWtTabProgram ctxP wptP L0P tw keyTab).run (t, (a, e)))
        ((coreWtKeysProgram coresP sitesP dummy).run e) (bP.run e) := by
  rw [coreWtEnvProgram_run]
  exact coreWtDefs_congr_mOf _ _ _ _ _ _ _ _ _ _ fun a ha => Nat.min_eq_left (hm a ha)

end Assembly

end SymPlGH.Evaluation.Odd.Record
