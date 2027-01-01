module

public import SymPlGH.Even.Direct.Cut.CutKeySegsC
public import SymPlGH.Even.Direct.Cut.CutSystemC

/-!
# The reads of the cut graph from numbers

Lemmas 14.23 and 14.37 (the positions are never expanded). The reads of the cut graph (`cutReadsOf`) other
than the value word are computed from numbers:
* the segments at the word nodes of an owner are those of its leaves at their offsets (`ownerSegsK`, `ownerSegsK_eq`),
  under the agreement of the data with the recipe (`KeySegFacts`);
* the segments of the exposed ends of a port are the runs of the port cut at the blocks of the owners, with the end
  bit at the first coordinate of each run read off the vertex whose block contains it (`bitOfC`, `endBit_endOfPos`,
  `portSegsC`, `portSegs_eqC`);
* the segments at the origins of the keys and at the inputs (`originSegsC`, `originSegs_eqC`, `inputSegOfC`,
  `inputSegOf_eqC`), and the members of the carried positions read at the coordinates of their ends
  (`memberAtOfC`, `memberAtOf_eqC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (WInfo winfo windowsOf windowsOf_getD)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The segments at the word nodes of an owner -/

/-- Offsets depend only on the word counts of the recipes. -/
theorem withOffs_congr {wc wc' : Recipe → ℕ} : ∀ {es : List Recipe}, (∀ e ∈ es, wc e = wc' e) → ∀ o,
    withOffs wc es o = withOffs wc' es o
  | [], _, _ => rfl
  | e :: es, h, o => by
      rw [withOffs, withOffs, h e (List.mem_cons.mpr (Or.inl rfl)),
        withOffs_congr (fun e' he' => h e' (List.mem_cons.mpr (Or.inr he')))]

/-- Every recipe with an offset is one of the recipes. -/
theorem fst_mem_withOffs {wc : Recipe → ℕ} : ∀ {es : List Recipe} {o : ℕ} {eo : Recipe × ℕ},
    eo ∈ withOffs wc es o → eo.1 ∈ es
  | [], _, _, h => absurd h List.not_mem_nil
  | e :: es, o, eo, h => by
      rw [withOffs, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (fst_mem_withOffs h))

section OwnerDefs

variable {L : ExactFieldPresentation} {R : RecordDatum L} (rail0 : Bool) (c : JCtx) (base0 : ℕ) (listOne : ℕ → Bool)
  (kd : ℕ → ℕ) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ) (wins : List WInfo)
  (wct iwt : List (ℕ × ℕ))

/-- **The segments at the word nodes of an owner recipe, from numbers**: those of its leaves at their offsets. -/
def ownerSegsK (r : Recipe) : List (ℕ × List (ReadSeg R)) :=
  (withOffs (wcL wct) (leavesOf r) 0).flatMap fun eo =>
    leafSegsK rail0 c base0 listOne kd tl xt bw K wins wct (fun _ _ t => (iwt.lookup t).getD 0) eo.2 eo.1

/-- **The segments at the inputs of an owner recipe, from numbers.** -/
def ownerInSegsK (r : Recipe) : List (ℕ × ReadSeg R) :=
  (withOffs (wcL wct) (leavesOf r) 0).flatMap fun eo =>
    leafInSegsK c base0 listOne tl (fun _ _ t => (iwt.lookup t).getD 0) eo.2 eo.1

end OwnerDefs

section OwnerEq

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The agreement of the data of the segments with an owner recipe**: the lengths of the segments of its words
and the words of the program of the compilation are those of the state; the words of the tables of list `1` other
than the transports, the strips and the leaves of the cores have at most `bw` letters, and the target words of the
leaves of the cores at most `K`; the table of word nodes holds four word nodes per cut of a cap and its cap, and the
number of word nodes of the expression of a coupon at its target; the table of the inputs holds the number of word
nodes of the readers of the read inputs of a coupon at its target. -/
structure KeySegFacts (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (Dd : ReplayDeco)
    (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (p : MacroState)
    (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ) (wct iwt : List (ℕ × ℕ)) (r : Recipe) : Prop where
  seg : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length
  words : ∀ a ∈ r.addresses, portWordAt (Dd.words p) (Dd.raOf p a, false) = p.1.1.word a
  table : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → NT.listOne l = true → l ≠ transportLabel →
    coreKindCode (coreOf l) = 0 → (p.1.1.word s).length ≤ bw ∧ (p.1.1.word t).length ≤ bw ∧
      xt.lookup (l, (p.1.1.word s, p.1.1.word t)) = (X.table l (p.1.1.word s) (p.1.1.word t)).map fun e =>
        (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)).map ReadSeg.lit
  leaf : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → coreKindCode (coreOf l) = 2 → (p.1.1.word t).length ≤ K
  caps : ∀ w, Expr.cap w ∈ leavesOf r → (wct.lookup w).getD 0 = 4 * (Dd.cutsAt p w).length + 1
  coupons : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → (wct.lookup t).getD 0 = wcR NT Dd p (.coupon l s t)
  inputs : ∀ l s t, Expr.coupon l s t ∈ leavesOf r →
    (iwt.lookup t).getD 0 = inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)

variable {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {Dd : ReplayDeco}
  {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool}
  {p : MacroState} {vi : ℕ} {r : Recipe} {xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))} {bw K : ℕ}
  {wct iwt : List (ℕ × ℕ)}

/-- **The table of word nodes counts the word nodes of the leaves.** -/
theorem wcL_eq_of (hF : KeySegFacts X NT Dd hpos transportLabel coreOf p xt bw K wct iwt r) :
    ∀ e ∈ leavesOf r, wcL wct e = wcR NT Dd p e := by
  intro e he
  cases e with
  | coupon l s t => exact hF.coupons l s t he
  | identity _ => rfl
  | cup _ => rfl
  | cap w =>
      show (wct.lookup w).getD 0 = wordCount (cutCap (readLetterAt NT (Dd.words p)) (Dd.raOf p w)
        ((Dd.cutsAt p w).map Prod.snd))
      rw [hF.caps w he, wordCount_cutCap, List.length_map]
  | comp f g => exact absurd he not_comp_mem_leavesOf
  | tensor f g => exact absurd he not_tensor_mem_leavesOf

/-- **The segments at the word nodes of an owner from numbers are its segments.** -/
theorem ownerSegsK_eq (hrail : ∀ a, rail (dualLetter a) = rail a) (hnd : (recipeAddrsOf p.1.2.2).Nodup)
    (hvi : vi < p.1.2.2.length) (hr : (vertexAt p vi).1 = .inr r)
    {listOne : ℕ → Bool} (hL : ∀ l, listOne l = NT.listOne l) {kd : ℕ → ℕ} (hkd : ∀ l, kd l = coreKindCode (coreOf l))
    (hF : KeySegFacts X NT Dd hpos transportLabel coreOf p xt bw K wct iwt r) :
    ownerSegsK (rail (0, false)) (ctxOf rail p.1.1 r) (endTotal rail p + vertexOff rail p vi) listOne kd
        transportLabel xt bw K (windowsOf bw p.1.1) wct iwt r =
      passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r r 0 := by
  rw [passReadSegs_leaves, ownerSegsK, withOffs_congr (wcL_eq_of hF)]
  refine List.flatMap_congr fun eo heo => ?_
  exact leafSegsK_eq hrail hnd hvi hr hL hkd hF.seg hF.words hF.table hF.leaf hF.caps hF.inputs (fst_mem_withOffs heo)
    eo.2

/-- **The segments at the inputs of an owner from numbers are its segments.** -/
theorem ownerInSegsK_eq (hrail : ∀ a, rail (dualLetter a) = rail a) {listOne : ℕ → Bool}
    (hL : ∀ l, listOne l = NT.listOne l) (hF : KeySegFacts X NT Dd hpos transportLabel coreOf p xt bw K wct iwt r) :
    ownerInSegsK (ctxOf rail p.1.1 r) (endTotal rail p + vertexOff rail p vi) listOne transportLabel wct iwt r =
      passInputSegs NT Dd transportLabel rail p vi r r 0 := by
  rw [passInputSegs_leaves, ownerInSegsK, withOffs_congr (wcL_eq_of hF)]
  refine List.flatMap_congr fun eo heo => ?_
  exact leafInSegsK_eq hrail hL hF.seg hF.inputs (fst_mem_withOffs heo) eo.2

end OwnerEq

/-! ## The segments of the exposed ends of a port -/

section PortDefs

variable {L : ExactFieldPresentation} {R : RecordDatum L} (rail : Letter → Bool) (p : MacroState)

/-- **The vertex whose block contains a coordinate.** -/
def blockOfC (y : ℕ) : Option ℕ :=
  (List.range p.1.2.2.length).find? fun u =>
    decide (voffC rail p u ≤ y ∧ y < voffC rail p u + (sizesC rail p).getD u 0)

/-- **The end bit at a coordinate**: read off the vertex whose block contains it; `true` past the ends. -/
def bitOfC (y : ℕ) : Bool :=
  match blockOfC rail p y with
  | some u => bitAtC rail p u y
  | none => true

/-- **The segments of the exposed ends of a port, from numbers** (`portSegs`). -/
def portSegsC (q : ℕ × Bool) (d : Bool) (g : AccTerm) : List (ReadSeg R) :=
  match portVertex p q with
  | some vk => (refineRuns (blockBoundsC rail p) (portRunsC rail p vk.1 vk.2)).map fun a =>
      .run (totalC rail p + a.1) a.2.1 a.2.2 (d == bitOfC rail p (runAt a 0)) g
  | none => []

/-- **The segments at the cup and the cap of a rotation and at the cap of a ribbon, from numbers**
(`portOriginSegs`). -/
def portOriginSegsC : KeyOrigin → List (ReadSeg R)
  | .word _ _ => []
  | .rotCup q P => revSegs (portSegsC rail p q true P) ++ portSegsC rail p q false P
  | .rotCap q P => revSegs (portSegsC rail p q true P) ++ portSegsC rail p q false P
  | .ribCap q₀ P₀ q₁ P₁ => portSegsC rail p q₀ false P₀ ++ portSegsC rail p q₁ false P₁

end PortDefs

section PortEq

variable {L : ExactFieldPresentation} {R : RecordDatum L} {rail : Letter → Bool} {p : MacroState}

/-- The size read at a vertex is the size of the vertex. -/
theorem sizesC_getD {u : ℕ} (hu : u < p.1.2.2.length) : (sizesC rail p).getD u 0 = vsizeC rail p (vertexAt p u) := by
  unfold sizesC vertexAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hu, Option.map_some,
    Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]

/-- **The end bit of the end at a coordinate is read off the vertex whose block contains it.** -/
theorem endBit_endOfPos (hrail : ∀ a, rail (dualLetter a) = rail a) (hnd : (recipeAddrsOf p.1.2.2).Nodup)
    (hpr : PortsOff rail p) (y : ℕ) : endBit (endOfPos rail p y) = bitOfC rail p y := by
  have hblk : ∀ u < p.1.2.2.length, (voffC rail p u ≤ y ∧ y < voffC rail p u + (sizesC rail p).getD u 0) ↔
      (vertexOff rail p u ≤ y ∧ y < vertexOff rail p u + vertexSize rail p u) := by
    intro u hu
    rw [vertexOff_eq hrail hpr hu.le, vertexSize_eq hrail hpr hu, sizesC_getD hu]
  by_cases hy : y < endTotal rail p
  · obtain ⟨hmem, hpos⟩ := endOfPos_mem hnd hy
    obtain ⟨v, hv, h1, h2⟩ := endPos_block hnd hmem
    rw [hpos] at h1 h2
    have hb : blockOfC rail p y = some v := by
      unfold blockOfC
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨decide_eq_true ((hblk v hv).mpr ⟨h1, h2⟩), v, by simpa using hv, by simp, fun j hj => ?_⟩
      have hjn : j < p.1.2.2.length := by omega
      simp only [List.getElem_range, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      intro hcon
      have := vertex_eq_of_block (rail := rail) (p := p) ((hblk j hjn).mp hcon) ⟨h1, h2⟩
      omega
    unfold bitOfC
    rw [hb]
    dsimp only
    generalize hE : endOfPos rail p y = E at hmem hpos
    obtain ⟨v', hv', ⟨r, hr, x, b, rfl, hx⟩ | ⟨c, hc, k, hk, i, hi, rfl⟩⟩ := mem_endsOf.mp hmem
    · obtain ⟨e1, l1⟩ := endPos_own_block hnd hv' hr hx b
      have hvv : v' = v := vertex_eq_of_block (rail := rail) (p := p) ⟨by omega, by omega⟩ ⟨h1, h2⟩
      subst hvv
      rw [e1] at hpos
      simp only [endBit, bitAtC, hr]
      rw [← vertexOff_eq hrail hpr hv'.le, ctx_nret (ws := p.1.1) r hrail, ← hpos]
      have hidx := Expr.idxOf_lt_of_mem hx
      unfold Expr.endCoord
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact (decide_eq_false (by omega)).symm
      · simp only [↓reduceIte]
        exact (decide_eq_true (by omega)).symm
    · have l2 := endPos_term_block hc hk hi
      rw [endPos_term] at hpos
      have hvv : v' = v := vertex_eq_of_block (rail := rail) (p := p) ⟨by omega, by omega⟩ ⟨h1, h2⟩
      subst hvv
      simp only [endBit, bitAtC, hc]
  · have hnone : ¬ ∃ e ∈ endsOf rail p, endPos rail p e = y := fun ⟨e, he, hey⟩ => by
      have := endPos_lt hnd he
      omega
    have hE : endOfPos rail p y = .term 0 0 0 := by
      unfold endOfPos
      rw [dite_eq_right_iff]
      exact fun h => absurd h hnone
    have hb : blockOfC rail p y = none := by
      unfold blockOfC
      rw [List.find?_eq_none]
      intro u hu
      have hu' : u < p.1.2.2.length := List.mem_range.mp hu
      have := vertexOff_add_le_total (rail := rail) (p := p) hu'
      simp only [decide_eq_true_eq]
      rw [hblk u hu']
      omega
    unfold bitOfC
    rw [hE, hb]
    rfl

/-- **The segments of the exposed ends of a port from numbers are its segments.** -/
theorem portSegs_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hnd : (recipeAddrsOf p.1.2.2).Nodup)
    (hpr : PortsOff rail p) (q : ℕ × Bool) (d : Bool) (g : AccTerm) :
    portSegs (R := R) rail p q d g = portSegsC rail p q d g := by
  unfold portSegs portSegsC portRunsCut
  cases portVertex p q with
  | none => rfl
  | some vk =>
      dsimp only
      rw [portRuns_eqC hrail hpr, blockBounds_eqC hrail hpr, endTotal_eq hrail hpr]
      refine List.map_congr_left fun a _ => ?_
      rw [endBit_endOfPos hrail hnd hpr]

/-- The segments of the port origins, from the numbers. -/
theorem portOriginSegs_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hnd : (recipeAddrsOf p.1.2.2).Nodup)
    (hpr : PortsOff rail p) (o : KeyOrigin) :
    portOriginSegs (R := R) rail p o = portOriginSegsC rail p o := by
  cases o <;> simp only [portOriginSegs, portOriginSegsC, portSegs_eqC hrail hnd hpr]

end PortEq

/-! ## The segments at the origins of the keys and at the inputs, and the carried members -/

section OriginDefs

variable {L : ExactFieldPresentation} {R : RecordDatum L} (rail : Letter → Bool) (p : MacroState) (listOne : ℕ → Bool)
  (kd : ℕ → ℕ) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ) (wct iwt : List (ℕ × ℕ))

/-- **The segments at an origin of a key, from numbers** (`originSegs`). -/
def originSegsC : KeyOrigin → List (ReadSeg R)
  | .word v k =>
      match (vertexAt p v).1 with
      | .inr r => ((ownerSegsK (rail (0, false)) (ctxOf rail p.1.1 r) (totalC rail p + voffC rail p v) listOne kd tl xt
          bw K (windowsOf bw p.1.1) wct iwt r).lookup k).getD []
      | .inl _ => []
  | .rotCup q P => portOriginSegsC rail p (.rotCup q P)
  | .rotCap q P => portOriginSegsC rail p (.rotCap q P)
  | .ribCap q₀ P₀ q₁ P₁ => portOriginSegsC rail p (.ribCap q₀ P₀ q₁ P₁)

/-- **The segment at the input of an origin, from numbers** (`inputSegOf`). -/
def inputSegOfC : KeyOrigin → Option (ReadSeg R)
  | .word v k =>
      match (vertexAt p v).1 with
      | .inr r => (ownerInSegsK (ctxOf rail p.1.1 r) (totalC rail p + voffC rail p v) listOne tl wct iwt r).lookup k
      | .inl _ => none
  | _ => none

end OriginDefs

section MemberDefs

variable (rail : Letter → Bool) (p : MacroState)

/-- **A member read at the coordinates of its ends, from numbers** (`memberAtOf`). -/
def memberAtOfC : MemberRead → MemberAt
  | .at e g => .coord (totalC rail p + endPosC rail p e) g
  | .ratio t a b => .ratio (memberAtOfC t) (memberAtOfC a) (memberAtOfC b)

end MemberDefs

section OriginEq

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
  {NT : NodeTables R.signature} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool} {p : MacroState} {bw K : ℕ} {wct iwt : List (ℕ × ℕ)}

/-- **The segments at an origin from numbers are its segments**, when the data agree with every owner recipe. -/
theorem originSegs_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hnd : (recipeAddrsOf p.1.2.2).Nodup)
    (hpr : PortsOff rail p) {listOne : ℕ → Bool} (hL : ∀ l, listOne l = NT.listOne l) {kd : ℕ → ℕ}
    (hkd : ∀ l, kd l = coreKindCode (coreOf l)) {xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))}
    (hfacts : ∀ v r, (vertexAt p v).1 = .inr r → KeySegFacts X NT Dd hpos transportLabel coreOf p xt bw K wct iwt r)
    (o : KeyOrigin) :
    originSegs X NT Dd hpos transportLabel coreOf rail p o =
      originSegsC rail p listOne kd transportLabel xt bw K wct iwt o := by
  cases o with
  | word v k =>
      dsimp only [originSegs, originSegsC]
      cases hvt : (vertexAt p v).1 with
      | inl c => rfl
      | inr r =>
          have hvi := lt_of_vertexAt_inr hvt
          dsimp only
          rw [← endTotal_eq hrail hpr, ← vertexOff_eq hrail hpr hvi.le,
            ownerSegsK_eq hrail hnd hvi hvt hL hkd (hfacts v r hvt)]
  | rotCup q P => exact portOriginSegs_eqC hrail hnd hpr (.rotCup q P)
  | rotCap q P => exact portOriginSegs_eqC hrail hnd hpr (.rotCap q P)
  | ribCap q₀ P₀ q₁ P₁ => exact portOriginSegs_eqC hrail hnd hpr (.ribCap q₀ P₀ q₁ P₁)

/-- **The segment at the input of an origin from numbers is its segment.** -/
theorem inputSegOf_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p) {listOne : ℕ → Bool}
    (hL : ∀ l, listOne l = NT.listOne l) {xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))}
    (hfacts : ∀ v r, (vertexAt p v).1 = .inr r → KeySegFacts X NT Dd hpos transportLabel coreOf p xt bw K wct iwt r)
    (o : KeyOrigin) :
    inputSegOf (R := R) NT Dd transportLabel rail p o = inputSegOfC rail p listOne transportLabel wct iwt o := by
  cases o with
  | word v k =>
      dsimp only [inputSegOf, inputSegOfC]
      cases hvt : (vertexAt p v).1 with
      | inl c => rfl
      | inr r =>
          have hvi := lt_of_vertexAt_inr hvt
          dsimp only
          rw [← endTotal_eq hrail hpr, ← vertexOff_eq hrail hpr hvi.le,
            ownerInSegsK_eq hrail hL (hfacts v r hvt)]
  | rotCup q P => rfl
  | rotCap q P => rfl
  | ribCap q₀ P₀ q₁ P₁ => rfl

/-- **A member read at coordinates from numbers is the member read at coordinates**, when its ends are ends of the
state. -/
theorem memberAtOf_eqC (hrail : ∀ a, rail (dualLetter a) = rail a) (hpr : PortsOff rail p) :
    ∀ m : MemberRead, (∀ e ∈ m.ends, e ∈ endsOf rail p) → memberAtOf rail p m = memberAtOfC rail p m
  | .at e g, h => by
      have he := h e (by simp [MemberRead.ends])
      simp only [memberAtOf, memberAtOfC, cutCoord, Bool.false_eq_true, ↓reduceIte, endTotal_eq hrail hpr,
        endPos_eq hrail hpr he]
  | .ratio t a b, h => by
      simp only [memberAtOf, memberAtOfC]
      rw [memberAtOf_eqC hrail hpr t fun e he => h e (by simp [MemberRead.ends, he]),
        memberAtOf_eqC hrail hpr a fun e he => h e (by simp [MemberRead.ends, he]),
        memberAtOf_eqC hrail hpr b fun e he => h e (by simp [MemberRead.ends, he])]

end OriginEq

end CutGraph

end SymPlGH.Record.Direct
