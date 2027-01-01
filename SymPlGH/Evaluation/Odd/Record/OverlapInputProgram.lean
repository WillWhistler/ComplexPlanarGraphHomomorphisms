module

public import SymPlGH.Evaluation.Odd.Record.BlockTablesExist
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocksFlat
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVerticesSize
public import SymPlGH.Complexity.Structured.FramedOptionCompact

/-!
# The product pair of a tree state and a cap system as a program

See Section 15.

The word of a tree state without grows is read off its coded vertices: every external output carries
its position and, through the output table of its coupon, its letter (`letterPairs`, `wordOfC`,
`wordOfC_treeVertices`). From the word, the word of pieces is read by the piece table
(`TreeFold.selNat`), and the block lists of the tree state and of the cap system by the key tables
(`TreeFold.blockListX`, `CapFold.capBlockListC`). `overlapNat` assembles the three lists, the
product pair of the phase program (`overlapNat_eq`), and `overlapNatProgram` computes it from the
coded vertices and caps (`overlapNatProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace TreeFold

open SymPlGH.Complexity SymPlGH.Complexity.Structured

variable (F : FoldTables)

/-- The external outputs of coded vertices with their positions and letters. -/
def letterPairs (vs : List XCode) : List (ℕ × ℕ) :=
  vs.flatMap fun x => (x.1.2.2.mapIdx fun j o => o.map fun y => (y.1, (F.outLetters x.1.1).getD j 0)).filterMap id

/-- **The word of a tree state from its coded vertices**: at every position the letter of the
external output there. -/
def wordOfC (vs : List XCode) : List ℕ :=
  (List.range (letterPairs F vs).length).map fun q =>
    (((letterPairs F vs).find? fun pr => pr.1 = q).map Prod.snd).getD 0

/-- The first components of the filtered indexed pairs are the filtered mapped options. -/
theorem filterMap_mapIdx_fst {α : Type} (g : ℕ → α → ℕ) (f : α → ℕ) :
    ∀ (l : List (Option α)) (k : ℕ),
      ((l.mapIdx fun j o => o.map fun y => (f y, g (k + j) y)).filterMap id).map Prod.fst =
        l.filterMap fun o => o.map f
  | [], _ => rfl
  | o :: l, k => by
    have ih := filterMap_mapIdx_fst g f l (k + 1)
    have e : (fun (j : ℕ) (o : Option α) => o.map fun y => (f y, g (k + (j + 1)) y)) =
        fun j o => o.map fun y => (f y, g (k + 1 + j) y) := by
      funext j o; rw [show k + (j + 1) = k + 1 + j by omega]
    rw [List.mapIdx_cons, e]
    cases o with
    | none => simpa using ih
    | some y => simpa using ih

section Spec

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d)
  {act : G → Fin n → ℕ → ℕ}

/-- The first components of the letter pairs are all the positions of the vertices. -/
theorem letterPairs_fst (vs : List (TreeVertex S G)) :
    (letterPairs F (vs.map (codeX code))).map Prod.fst = allPositions vs := by
  unfold letterPairs allPositions
  rw [List.flatMap_map, List.map_flatMap]
  congr 1
  funext x
  have := filterMap_mapIdx_fst (fun j (_ : ℕ × List ℕ) => (F.outLetters x.coupon.val).getD j 0) Prod.fst
    x.outputs 0
  simpa [codeX, codeV, TreeVertex.positions] using this

/-- Every letter pair comes from a vertex, a slot `j` holding a position `y`, and the output letter
at `j`. -/
theorem mem_letterPairs {vs : List XCode} {pr : ℕ × ℕ} (h : pr ∈ letterPairs F vs) :
    ∃ x ∈ vs, ∃ j y, x.1.2.2[j]? = some (some y) ∧ pr = (y.1, (F.outLetters x.1.1).getD j 0) := by
  simp only [letterPairs, List.mem_flatMap, List.mem_filterMap, id, List.mem_mapIdx] at h
  obtain ⟨x, hx, o, ⟨j, hj, rfl⟩, ho⟩ := h
  cases hoj : x.1.2.2[j] with
  | none => rw [hoj] at ho; simp at ho
  | some y =>
    rw [hoj] at ho
    simp only [Option.map_some, Option.some.injEq] at ho
    exact ⟨x, hx, j, y, by rw [List.getElem?_eq_getElem hj, hoj], ho.symm⟩

variable (hout : ∀ k : Fin S.coupons, F.outLetters k.val = (S.output k).map Fin.val)

include hout in
/-- **The word of a tree state without grows is read off its coded vertices.** -/
theorem wordOfC_treeVertices {w : List (Fin n)} {t : Expr S [] w} (ht : Bend.IsFlatTreeState t)
    (ℓ : Expr.Labels G readers t) :
    wordOfC F ((treeVertices act t ℓ).map (codeX code)) = w.map Fin.val := by
  have hperm := treeVertices_positions_flat act ht ℓ
  have hfst := letterPairs_fst F code (treeVertices act t ℓ)
  rw [← hfst] at hperm
  have hlen : (letterPairs F ((treeVertices act t ℓ).map (codeX code))).length = w.length := by
    simpa using hperm.length_eq
  have hletter : ∀ pr ∈ letterPairs F ((treeVertices act t ℓ).map (codeX code)),
      (w.map Fin.val)[pr.1]? = some pr.2 := by
    intro pr hpr
    obtain ⟨x, hx, j, y, hy, rfl⟩ := mem_letterPairs F hpr
    simp only [List.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    simp only [codeX, codeV] at hy ⊢
    have hw := treeVertices_letter_flat act ht ℓ v hv j y.1 y.2 hy
    have hp : y.1 < w.length := by
      have : y.1 ∈ (letterPairs F ((treeVertices act t ℓ).map (codeX code))).map Prod.fst :=
        List.mem_map.mpr ⟨_, hpr, rfl⟩
      exact List.mem_range.mp (hperm.subset this)
    rw [List.getElem?_eq_getElem hp] at hw
    rw [List.getElem?_map, List.getElem?_eq_getElem hp, hout, List.getD_eq_getElem?_getD, List.getElem?_map,
      ← hw]
    rfl
  unfold wordOfC
  rw [hlen]
  apply List.ext_getElem
  · simp
  · intro q h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hq : q ∈ (letterPairs F ((treeVertices act t ℓ).map (codeX code))).map Prod.fst :=
      hperm.symm.subset (List.mem_range.mpr (by simpa using h1))
    obtain ⟨pr, hpr, hq'⟩ := List.mem_map.mp hq
    obtain ⟨pr', hfind⟩ : ∃ pr', (letterPairs F ((treeVertices act t ℓ).map (codeX code))).find?
        (fun pr => pr.1 = q) = some pr' := by
      cases hf : (letterPairs F ((treeVertices act t ℓ).map (codeX code))).find? (fun pr => pr.1 = q) with
      | none => exact absurd (List.find?_eq_none.mp hf pr hpr) (by simp [hq'])
      | some pr' => exact ⟨pr', rfl⟩
    have hmem := List.mem_of_find?_eq_some hfind
    have hpq : pr'.1 = q := by simpa using List.find?_some hfind
    have := hletter pr' hmem
    rw [hpq] at this
    rw [hfind, Option.map_some, Option.getD_some]
    rw [List.getElem?_eq_getElem (by simpa using h1)] at this
    simpa using (Option.some.inj this).symm

end Spec

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "NN" => prodBitEncoding natBitEncoding natBitEncoding
local notation "PB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "OB" => optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "OL" => listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))
local notation "VB" => prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))
local notation "GB" => prodBitEncoding (optionBitEncoding natBitEncoding)
  (listBitEncoding (listBitEncoding natBitEncoding))
local notation "XB" => prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
  (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding)))
local notation "XL" => listBitEncoding (prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
  (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding))))

local notation "EI" => prodBitEncoding (prodBitEncoding natBitEncoding
  (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))
  (listBitEncoding natBitEncoding)

/-- `((j, o), letters)` ↦ the position of `o` with the letter `j`. -/
def pairEntry : Program ((ℕ × Option (ℕ × List ℕ)) × List ℕ) (Option (ℕ × ℕ)) EI (optionBitEncoding NN) := by
  let client : Program ((ℕ × List ℕ) × (ℕ × List ℕ)) (Option (ℕ × ℕ)) (prodBitEncoding PB PB)
      (optionBitEncoding NN) :=
    (optionSome NN).comp (((projectFirst NB NL).comp (projectFirst PB PB)).fanout
      ((selectFramedListGetD NB 0).comp (((projectFirst NB NL).comp (projectSecond PB PB)).fanout
        ((projectSecond NB NL).comp (projectSecond PB PB)))))
  exact (bindOptionWithRetained client (0, [])).comp
    (((projectSecond NB OB).comp (projectFirst _ NL)).fanout
      (((projectFirst NB OB).comp (projectFirst _ NL)).fanout (projectSecond _ NL)))

/-- Running `pairEntry` pairs a position with the letter at `j`. -/
theorem pairEntry_run (j : ℕ) (o : Option (ℕ × List ℕ)) (letters : List ℕ) :
    pairEntry.run ((j, o), letters) = o.map fun y => (y.1, letters.getD j 0) := by
  cases o <;> simp [pairEntry, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

/-- The positions and letters of the external outputs of one coded vertex. -/
def vertexPairs : Program XCode (List (ℕ × ℕ)) XB (listBitEncoding NN) := by
  let core : Program XCode VCode XB VB := projectFirst VB GB
  let k := (projectFirst NB (prodBitEncoding NL OL)).comp core
  let outs := (projectSecond NL OL).comp ((projectSecond NB (prodBitEncoding NL OL)).comp core)
  let letters := (lettersProgram F).comp k
  exact (compactOptionFramedList NN (0, 0)).comp ((mapFramedList pairEntry).comp
    ((attachRetainedToFramedList (prodBitEncoding NB OB) NL).comp
      (((enumerateFramedList OB).comp outs).fanout letters)))

/-- Running `vertexPairs` lists the position and output letter of each filled slot of the vertex. -/
theorem vertexPairs_run (x : XCode) :
    (vertexPairs F).run x =
      (x.1.2.2.mapIdx fun j o => o.map fun y => (y.1, (F.outLetters x.1.1).getD j 0)).filterMap id := by
  simp (config := { zetaDelta := true }) only [vertexPairs, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, lettersProgram_run, enumerateFramedList_run,
    attachRetainedToFramedList_run, mapFramedList_run, compactOptionFramedList_run, List.map_map]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [pairEntry_run]

/-- **The positions and letters of the external outputs** as a program. -/
def letterPairsProgram : Program (List XCode) (List (ℕ × ℕ)) XL (listBitEncoding NN) :=
  (flattenFramedList NN).comp (mapFramedList (vertexPairs F))

/-- Running `letterPairsProgram` computes the letter pairs. -/
theorem letterPairsProgram_run (vs : List XCode) : (letterPairsProgram F).run vs = letterPairs F vs := by
  simp only [letterPairsProgram, Program.comp_run, mapFramedList_run, flattenFramedList_run, letterPairs,
    List.flatMap_def]
  congr 1
  exact List.map_congr_left fun x _ => vertexPairs_run F x

local notation "QP" => prodBitEncoding natBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))

/-- `(q, pairs)` ↦ the letter of the first pair at `q`. -/
def letterAt : Program (ℕ × List (ℕ × ℕ)) ℕ QP NB := by
  let atQ : Program ((ℕ × ℕ) × ℕ) Bool (prodBitEncoding NN NB) boolBitEncoding :=
    equal.comp (((projectFirst NB NB).comp (projectFirst NN NB)).fanout (projectSecond NN NB))
  let found := (mapFramedList (projectFirst NN NB)).comp ((filterFramedList atQ).comp
    ((attachRetainedToFramedList NN NB).comp ((projectSecond NB _).fanout (projectFirst NB _))))
  exact (projectSecond NB NB).comp ((selectFramedListGetD NN (0, 0)).comp ((constant QP NB 0).fanout found))

/-- Running `letterAt` finds the letter paired with the position `q`, or `0`. -/
theorem letterAt_run (q : ℕ) (pairs : List (ℕ × ℕ)) :
    letterAt.run (q, pairs) = ((pairs.find? fun pr => pr.1 = q).map Prod.snd).getD 0 := by
  simp (config := { zetaDelta := true }) only [letterAt, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, attachRetainedToFramedList_run, filterFramedList_run,
    mapFramedList_run, constant_run, selectFramedListGetD_run]
  induction pairs with
  | nil => rfl
  | cons pr l ih =>
    by_cases h : pr.1 = q
    · simp [h, equal_run]
    · simpa [List.find?_cons, List.filter_cons, h, equal_run] using ih

/-- **The word of a tree state from its coded vertices** as a program. -/
def wordProgram : Program (List XCode) (List ℕ) XL NL := by
  let pairs := letterPairsProgram F
  let idx := (framedPrefixRange NN).comp (((lengthFramedList NN).comp pairs).fanout pairs)
  exact (mapFramedList letterAt).comp ((attachRetainedToFramedList NB (listBitEncoding NN)).comp
    (idx.fanout pairs))

/-- Running `wordProgram` computes the word of the vertices. -/
theorem wordProgram_run (vs : List XCode) : (wordProgram F).run vs = wordOfC F vs := by
  simp (config := { zetaDelta := true }) only [wordProgram, Program.comp_run, Program.fanout_run,
    letterPairsProgram_run, lengthFramedList_run, framedPrefixRange_run, min_self,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map, wordOfC]
  exact List.map_congr_left fun q _ => letterAt_run q _

/-! ## The product pair -/

/-- **The product pair of a tree state and a cap system** from the coded vertices and the coded caps:
the word of pieces and the two block lists, as naturals. -/
def overlapNat (T : CapFold.TwTables) (pk : List (ℕ × ℕ)) (pv : ℕ × ℕ → ℕ)
    (tk : List (ℕ × (List ℕ × List (Option (ℕ × ℕ))))) (tv : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ)
    (ck : List (ℕ × (List ℕ × List (Option (ℕ × ℕ))))) (cv : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ)
    (c₁ : ℕ) (vs : List XCode) (cs : List VCode) : List ℕ × (List (ℕ × List ℕ) × List (ℕ × List ℕ)) :=
  (selNat pk pv (wordOfC F vs) vs,
    (blockListX F T tk tv c₁ (selNat pk pv (wordOfC F vs) vs) vs,
      CapFold.capBlockListC T ck cv c₁ (selNat pk pv (wordOfC F vs) vs) cs))

/-- **The product pair is read from the coded vertices and caps** (Section 15): the word of
pieces `treeSel`, the block list of the tree state and the twisted block list of the cap system. -/
theorem overlapNat_eq {n p m m' : ℕ} {S : CouponSignature n} {G : Type} [Monoid G] {readers : Fin n → ℕ}
    {d : ℕ} (code : G ↪ Fin d) {act : G → Fin n → ℕ → ℕ}
    (hout : ∀ k : Fin S.coupons, F.outLetters k.val = (S.output k).map Fin.val)
    (T : CapFold.TwTables) (pieceOf : Fin n → List ℕ → Fin p) (pk : List (ℕ × ℕ)) (pv : ℕ × ℕ → ℕ)
    (hp : PieceTable pieceOf pk pv)
    (bt : TreeVertex S G → Fin m) (tk : List (ℕ × (List ℕ × List (Option (ℕ × ℕ)))))
    (tv : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ)
    (bc : CapVertex S G × List G → Fin m') (ck : List (ℕ × (List ℕ × List (Option (ℕ × ℕ)))))
    (cv : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ) (c₁ : ℕ)
    {w : List (Fin n)} {t : Expr S [] w} (ht : Bend.IsFlatTreeState t) (ℓ : Expr.Labels G readers t)
    (hbt : BlockTableX F T code bt tk tv c₁ (treeSel act pieceOf t ℓ))
    {c : Expr S w []} (hc : IsCapSystem c) (ℓc : Expr.Labels G readers c)
    (hbc : CapFold.CapBlockTable T code bc ck cv c₁ (treeSel act pieceOf t ℓ)) :
    overlapNat F T pk pv tk tv ck cv c₁ ((treeVertices act t ℓ).map (codeX code))
        ((capVerticesTw c ℓc (List.range w.length) (List.replicate w.length 1)).map (CapFold.codeTw code)) =
      ((treeSel act pieceOf t ℓ).map Fin.val,
        ((treeBlockList act bt t ℓ).map fun b => (b.1.val, b.2),
          (capBlockListTw bc c ℓc).map fun b => (b.1.val, b.2))) := by
  have hw := wordOfC_treeVertices F code (act := act) hout ht ℓ
  have hs := selNat_treeVertices code act pieceOf pk pv hp t ℓ
  simp only [overlapNat, hw, hs, blockListX_treeVertices F T code act bt tk tv c₁ _ hbt t ℓ,
    CapFold.capBlockListC_capVerticesTw T code bc ck cv c₁ _ hbc hc ℓc]

local notation "OVO" => prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding
  (listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))
  (listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))
local notation "VL" => listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))

/-- **The product pair** as a program on the coded vertices and caps. -/
def overlapNatProgram (T : CapFold.TwTables) (pk : List (ℕ × ℕ)) (pv : ℕ × ℕ → ℕ)
    (tk : List (ℕ × (List ℕ × List (Option (ℕ × ℕ))))) (tv : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ)
    (ck : List (ℕ × (List ℕ × List (Option (ℕ × ℕ))))) (cv : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ)
    (c₁ : ℕ) : Program (List XCode × List VCode) (List ℕ × (List (ℕ × List ℕ) × List (ℕ × List ℕ)))
      (prodBitEncoding XL VL) OVO := by
  let I := prodBitEncoding XL VL
  let vs : Program (List XCode × List VCode) (List XCode) I XL := projectFirst XL VL
  let cs : Program (List XCode × List VCode) (List VCode) I VL := projectSecond XL VL
  let U := (selProgram pk pv).comp (((wordProgram F).comp vs).fanout vs)
  exact U.fanout (((blockListProgram F T tk tv c₁).comp (U.fanout vs)).fanout
    ((CapFold.capBlockListProgram T ck cv c₁).comp (U.fanout cs)))

/-- Running `overlapNatProgram` computes the coded product pair of the tree state and the cap
system. -/
theorem overlapNatProgram_run (T : CapFold.TwTables) (pk : List (ℕ × ℕ)) (pv : ℕ × ℕ → ℕ)
    (tk : List (ℕ × (List ℕ × List (Option (ℕ × ℕ))))) (tv : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ)
    (ck : List (ℕ × (List ℕ × List (Option (ℕ × ℕ))))) (cv : ℕ × (List ℕ × List (Option (ℕ × ℕ))) → ℕ)
    (c₁ : ℕ) (vs : List XCode) (cs : List VCode) :
    (overlapNatProgram F T pk pv tk tv ck cv c₁).run (vs, cs) = overlapNat F T pk pv tk tv ck cv c₁ vs cs := by
  simp (config := { zetaDelta := true }) only [overlapNatProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, wordProgram_run, selProgram_run, blockListProgram_run,
    CapFold.capBlockListProgram_run, overlapNat]

end TreeFold

end SymPlGH.Evaluation.Odd.Record
