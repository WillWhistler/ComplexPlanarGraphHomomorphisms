module

public import SymPlGH.Even.Direct.Cut.CutFinal
public import SymPlGH.Even.Direct.Cut.CutFactorWords
public import SymPlGH.Even.Direct.Cut.CutCoordsC
public import SymPlGH.Even.Direct.Cut.CutRibbons
public import SymPlGH.Even.Direct.Compile.CompileProgramWindows

/-!
# The segments at the word nodes of an owner from numbers

Lemmas 14.23 and 14.37 (the positions are never expanded; prefix counts and selection by retained index
descend one path). The segments read at the word nodes of an owner recipe are those of its leaves, each at the number
of word nodes before it (`withOffs`, `passReadSegs_leaves`, `passInputSegs_leaves`). The segments of a leaf are read
off numbers: the first coordinate of the block of the owner, the numbers of letters off the rails before the words and
in the prefixes of the words, the lengths of the words, the number of word nodes of a cap, the number of word nodes of
the readers of the read inputs of a coupon, the windows of the bounded words of the tables and a finite table of the
segments of the tables at bounded words (`leafSegsK`, `leafSegsK_eq`, `leafInSegsK_eq`).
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

/-! ## The leaves of a recipe with the numbers of word nodes before them -/

section Offsets

variable (wc : Recipe → ℕ)

/-- **The leaves with offsets**: each leaf with the offset plus the number of word nodes of the leaves before it. -/
def withOffs : List Recipe → ℕ → List (Recipe × ℕ)
  | [], _ => []
  | e :: es, o => (e, o) :: withOffs es (o + wc e)

/-- Offsets of a concatenation are those of the first part followed by the shifted offsets of the
second. -/
theorem withOffs_append : ∀ (as bs : List Recipe) (o : ℕ),
    withOffs wc (as ++ bs) o = withOffs wc as o ++ withOffs wc bs (o + (as.map wc).sum)
  | [], bs, o => by simp [withOffs]
  | a :: as, bs, o => by
      simp only [List.cons_append, withOffs, List.map_cons, List.sum_cons]
      rw [withOffs_append as bs (o + wc a), Nat.add_assoc]

/-- **The leaves with offsets by their places**: the offset of a leaf is the sum over the leaves before it. -/
theorem withOffs_eq : ∀ (es : List Recipe) (o : ℕ),
    withOffs wc es o = es.mapIdx fun i e => (e, o + ((es.take i).map wc).sum)
  | [], _ => rfl
  | e :: es, o => by
      rw [withOffs, withOffs_eq es (o + wc e), List.mapIdx_cons]
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.take_succ_cons, List.map_cons,
        List.sum_cons, Nat.add_assoc]

end Offsets

/-- The addresses of a leaf of a recipe are addresses of the recipe. -/
theorem addresses_of_mem_leavesOf : ∀ {r e : Recipe}, e ∈ leavesOf r → ∀ a ∈ e.addresses, a ∈ r.addresses
  | .coupon _ _ _, e, h, a, ha => by
      rw [show leavesOf (.coupon _ _ _) = [_] from rfl, List.mem_singleton] at h
      subst h
      exact ha
  | .identity _, e, h, a, ha => by
      rw [show leavesOf (.identity _) = [_] from rfl, List.mem_singleton] at h
      subst h
      exact ha
  | .cup _, e, h, a, ha => by
      rw [show leavesOf (.cup _) = [_] from rfl, List.mem_singleton] at h
      subst h
      exact ha
  | .cap _, e, h, a, ha => by
      rw [show leavesOf (.cap _) = [_] from rfl, List.mem_singleton] at h
      subst h
      exact ha
  | .comp f g, e, h, a, ha => by
      rw [show leavesOf (.comp f g) = leavesOf f ++ leavesOf g from rfl, List.mem_append] at h
      simp only [Expr.addresses, List.mem_append]
      rcases h with h | h
      · exact Or.inl (addresses_of_mem_leavesOf h a ha)
      · exact Or.inr (addresses_of_mem_leavesOf h a ha)
  | .tensor f g, e, h, a, ha => by
      rw [show leavesOf (.tensor f g) = leavesOf f ++ leavesOf g from rfl, List.mem_append] at h
      simp only [Expr.addresses, List.mem_append]
      rcases h with h | h
      · exact Or.inl (addresses_of_mem_leavesOf h a ha)
      · exact Or.inr (addresses_of_mem_leavesOf h a ha)

/-- No composite is a leaf of a recipe. -/
theorem not_comp_mem_leavesOf : ∀ {r f g : Recipe}, Expr.comp f g ∉ leavesOf r
  | .coupon _ _ _, _, _ => by simp [leavesOf]
  | .identity _, _, _ => by simp [leavesOf]
  | .cup _, _, _ => by simp [leavesOf]
  | .cap _, _, _ => by simp [leavesOf]
  | .comp a b, _, _ => by
      rw [show leavesOf (.comp a b) = leavesOf a ++ leavesOf b from rfl, List.mem_append]
      exact fun h => h.elim (fun h => not_comp_mem_leavesOf h) (fun h => not_comp_mem_leavesOf h)
  | .tensor a b, _, _ => by
      rw [show leavesOf (.tensor a b) = leavesOf a ++ leavesOf b from rfl, List.mem_append]
      exact fun h => h.elim (fun h => not_comp_mem_leavesOf h) (fun h => not_comp_mem_leavesOf h)

/-- No tensor is a leaf of a recipe. -/
theorem not_tensor_mem_leavesOf : ∀ {r f g : Recipe}, Expr.tensor f g ∉ leavesOf r
  | .coupon _ _ _, _, _ => by simp [leavesOf]
  | .identity _, _, _ => by simp [leavesOf]
  | .cup _, _, _ => by simp [leavesOf]
  | .cap _, _, _ => by simp [leavesOf]
  | .comp a b, _, _ => by
      rw [show leavesOf (.comp a b) = leavesOf a ++ leavesOf b from rfl, List.mem_append]
      exact fun h => h.elim (fun h => not_tensor_mem_leavesOf h) (fun h => not_tensor_mem_leavesOf h)
  | .tensor a b, _, _ => by
      rw [show leavesOf (.tensor a b) = leavesOf a ++ leavesOf b from rfl, List.mem_append]
      exact fun h => h.elim (fun h => not_tensor_mem_leavesOf h) (fun h => not_tensor_mem_leavesOf h)

section Leaves

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (Dd : ReplayDeco) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ)
  (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool) (p : MacroState) (vi : ℕ) (r : Recipe)

/-- The number of word nodes of the expression of a subrecipe. -/
abbrev wcR (e : Recipe) : ℕ := wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) e)

/-- **The number of word nodes of a subrecipe is the sum over its leaves.** -/
theorem wordCount_recipeC_leaves : ∀ e : Recipe, wcR NT Dd p e = ((leavesOf e).map (wcR NT Dd p)).sum
  | .coupon _ _ _ => by simp [leavesOf]
  | .identity _ => by simp [leavesOf]
  | .cup _ => by simp [leavesOf]
  | .cap _ => by simp [leavesOf]
  | .comp f g => by
      rw [show leavesOf (.comp f g) = leavesOf f ++ leavesOf g from rfl, List.map_append, List.sum_append,
        ← wordCount_recipeC_leaves f, ← wordCount_recipeC_leaves g]
      exact wordCount_recipeC_comp f g
  | .tensor f g => by
      rw [show leavesOf (.tensor f g) = leavesOf f ++ leavesOf g from rfl, List.map_append, List.sum_append,
        ← wordCount_recipeC_leaves f, ← wordCount_recipeC_leaves g]
      exact wordCount_recipeC_tensor f g

/-- **The segments at the word nodes of a subrecipe are those of its leaves**, each at its offset. -/
theorem passReadSegs_leaves : ∀ (r' : Recipe) (offW : ℕ),
    passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r r' offW =
      (withOffs (wcR NT Dd p) (leavesOf r') offW).flatMap fun eo =>
        passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r eo.1 eo.2
  | .coupon _ _ _, _ => by simp [leavesOf, withOffs]
  | .identity _, _ => by simp [leavesOf, withOffs]
  | .cup _, _ => by simp [leavesOf, withOffs]
  | .cap _, _ => by simp [leavesOf, withOffs]
  | .comp f g, offW => by
      rw [show leavesOf (.comp f g) = leavesOf f ++ leavesOf g from rfl, withOffs_append, List.flatMap_append,
        ← passReadSegs_leaves f offW, ← wordCount_recipeC_leaves, ← passReadSegs_leaves g]
      rfl
  | .tensor f g, offW => by
      rw [show leavesOf (.tensor f g) = leavesOf f ++ leavesOf g from rfl, withOffs_append, List.flatMap_append,
        ← passReadSegs_leaves f offW, ← wordCount_recipeC_leaves, ← passReadSegs_leaves g]
      rfl

/-- **The segments at the inputs of a subrecipe are those of its leaves**, each at its offset. -/
theorem passInputSegs_leaves : ∀ (r' : Recipe) (offW : ℕ),
    passInputSegs NT Dd transportLabel rail p vi r r' offW =
      (withOffs (wcR NT Dd p) (leavesOf r') offW).flatMap fun eo =>
        passInputSegs NT Dd transportLabel rail p vi r eo.1 eo.2
  | .coupon _ _ _, _ => by simp [leavesOf, withOffs]
  | .identity _, _ => by simp [leavesOf, withOffs]
  | .cup _, _ => by simp [leavesOf, withOffs]
  | .cap _, _ => by simp [leavesOf, withOffs]
  | .comp f g, offW => by
      rw [show leavesOf (.comp f g) = leavesOf f ++ leavesOf g from rfl, withOffs_append, List.flatMap_append,
        ← passInputSegs_leaves f offW, ← wordCount_recipeC_leaves, ← passInputSegs_leaves g]
      rfl
  | .tensor f g, offW => by
      rw [show leavesOf (.tensor f g) = leavesOf f ++ leavesOf g from rfl, withOffs_append, List.flatMap_append,
        ← passInputSegs_leaves f offW, ← wordCount_recipeC_leaves, ← passInputSegs_leaves g]
      rfl

end Leaves

/-! ## The segments of a leaf from numbers -/

section Ctx

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The code of the kind of a label**: `1` at a strip, `2` at a leaf of a core, `0` otherwise. -/
def coreKindCode : Option CoreKind → ℕ
  | some (.sl _) => 1
  | some (.dl _) => 2
  | _ => 0

variable (rail0 : Bool) (c : JCtx) (base0 : ℕ)

/-- **The run of the first `n` letters of a word** at their ends `b`, from numbers (`wordRun`). -/
def runK (w n : ℕ) (b rev d : Bool) : ReadSeg R :=
  .run (base0 + (if b then c.nret else 0) + c.base w) (prefOff c.1 w n) rev d .one

/-- **A letter of a word read as a run of one value**, from numbers (`letterSegs`); past the end of the word, the
letter `(0, false)` at the end of the letters off the rails. -/
def letterK (t j : ℕ) (b d : Bool) : List (ReadSeg R) :=
  if j < c.len t then
    (if prefOff c.1 t (j + 1) = prefOff c.1 t j then [] else
      [.run (base0 + (if b then c.nret else 0) + c.base t + prefOff c.1 t j) 1 false d .one])
  else if rail0 then [] else [.run (base0 + (if b then c.nret else 0) + c.nret) 1 false d .one]

variable (listOne : ℕ → Bool) (kd : ℕ → ℕ) (tl : ℕ) (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R)))
  (bw K : ℕ) (wins : List WInfo) (wct : List (ℕ × ℕ)) (inw : ℕ → ℕ → ℕ → ℕ)

/-- The bounded word at an address, from the windows. -/
def winWord (a : ℕ) : Word := (wins.getD a (winfo bw [])).1

/-- **The number of word nodes of a leaf**, from a table at the targets of the coupons and at the words of the caps. -/
def wcL : Recipe → ℕ
  | .coupon _ _ t => (wct.lookup t).getD 0
  | .identity _ => 1
  | .cup _ => 1
  | .cap w => (wct.lookup w).getD 0
  | .comp _ _ => 0
  | .tensor _ _ => 0

/-- **The segments at the word nodes of a leaf at an offset, from numbers** (`passReadSegs`), a coupon after the word
nodes of the readers of its read inputs (`inw`): a transport its first target letter; a strip the run of its far word,
then the same run reversed and dualized; a leaf of a core every target letter at its four slots, below the bound `K`;
another table of list `1` the segments of a finite table at the bounded words of its ends; a cup the run of its word,
then the run at the other ends reversed and dualized; a cap off the rails the run reversed and dualized, then the run at
the other ends, at its last word node. -/
def leafSegsK (o : ℕ) : Recipe → List (ℕ × List (ReadSeg R))
  | .coupon l s t =>
      if listOne l then
        if l = tl then [(o + inw l s t, letterK rail0 c base0 t 0 true false)]
        else if kd l = 1 then
          [(o + inw l s t, [runK c base0 t ((c.len t - c.len s) / 2) true false false,
            runK c base0 t ((c.len t - c.len s) / 2) true true true])]
        else if kd l = 2 then
          [(o + inw l s t, ((List.range K).filter fun j => decide (j < c.len t)).flatMap fun j =>
            letterK rail0 c base0 t j true false ++ letterK rail0 c base0 t j true true ++
              letterK rail0 c base0 t j true true ++ letterK rail0 c base0 t j true false)]
        else ((xt.lookup (l, (winWord bw wins s, winWord bw wins t))).map fun segs => (o + inw l s t, segs)).toList
      else []
  | .identity _ => []
  | .cup w => [(o, [runK c base0 w (c.len w) true false false, runK c base0 w (c.len w) false true true])]
  | .cap w => if c.len w ≠ 0 ∧ c.cnt w = 0 then [] else
      [(o + wcL wct (.cap w) - 1,
        [runK c base0 w (c.len w) true true true, runK c base0 w (c.len w) false false false])]
  | .comp _ _ => []
  | .tensor _ _ => []

/-- **The segment at the input of a leaf at an offset, from numbers** (`passInputSegs`): the run of the source
letters of a transport at their first ends. -/
def leafInSegsK (o : ℕ) : Recipe → List (ℕ × ReadSeg R)
  | .coupon l s t =>
      if listOne l = true ∧ l = tl then [(o + inw l s t, runK c base0 s (c.len s) false false false)] else []
  | _ => []

end Ctx

section CtxEq

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
  {NT : NodeTables R.signature} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool} {p : MacroState} {vi : ℕ} {r : Recipe}

/-- The prefix offset at zero is zero. -/
theorem prefOff_zero (ps : DecoProgram) (w : ℕ) : prefOff ps w 0 = 0 := by
  rw [prefOff_eq_take, List.take_zero]
  rfl

/-- **The run of the first letters of a word from numbers is the run of the word.** -/
theorem runK_eq (hrail : ∀ a, rail (dualLetter a) = rail a) (w n : ℕ) (b rev d : Bool) :
    runK (R := R) (ctxOf rail p.1.1 r) (endTotal rail p + vertexOff rail p vi) w n b rev d =
      wordRun rail p vi r w n b rev d := by
  have h0 := ctx_rb (ws := p.1.1) r hrail w 0
  have hn := ctx_rb (ws := p.1.1) r hrail w n
  unfold JCtx.rb at h0 hn
  rw [prefOff_zero, Nat.add_zero] at h0
  unfold runK wordRun wordStart
  rw [ctx_nret (ws := p.1.1) r hrail, ← h0, ← hn]
  congr 1
  omega

/-- **A letter of a word from numbers is the letter read as a run of one value.** -/
theorem letterK_eq (hrail : ∀ a, rail (dualLetter a) = rail a) (hnd : (recipeAddrsOf p.1.2.2).Nodup)
    (hvi : vi < p.1.2.2.length) (hr : (vertexAt p vi).1 = .inr r) {t : ℕ} (ht : t ∈ r.addresses) (j : ℕ)
    (b d : Bool) :
    letterK (R := R) (rail (0, false)) (ctxOf rail p.1.1 r) (endTotal rail p + vertexOff rail p vi) t j b d =
      letterSegs rail p (t, j) b d := by
  unfold letterK letterSegs
  rw [ctx_len]
  by_cases hj : j < (p.1.1.word t).length
  · rw [ite_eq_left hj]
    have hpre : prefOff (ctxOf rail p.1.1 r).1 t (j + 1) =
        prefOff (ctxOf rail p.1.1 r).1 t j + if rail (p.1.1.word t)[j] then 0 else 1 := by
      show prefOff (railDeco rail p.1.1) t (j + 1) = prefOff (railDeco rail p.1.1) t j + _
      rw [prefOff_eq hrail, prefOff_eq hrail, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
        List.countP_append, List.countP_singleton]
      cases rail (p.1.1.word t)[j] <;> rfl
    have hl := Expr.letterOf_eq (ws := p.1.1) hj
    cases hrl : rail (p.1.1.word t)[j]
    · have hrl' : rail (Expr.letterOf p.1.1 (t, j)) = false := by rw [hl, hrl]
      rw [hpre, hrl, hrl']
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_eq_left, Nat.one_ne_zero]
      rw [cutCoord_own_word hnd hvi hr ht hj hrl' b]
      have h0 := ctx_rb (ws := p.1.1) r hrail t 0
      have hn := ctx_rb (ws := p.1.1) r hrail t j
      unfold JCtx.rb at h0 hn
      rw [prefOff_zero, Nat.add_zero] at h0
      unfold wordStart
      rw [ctx_nret (ws := p.1.1) r hrail, ← h0, ← hn]
      congr 2
      omega
    · rw [hpre, hl, hrl]
      simp
  · rw [ite_eq_right hj]
    have hl : Expr.letterOf p.1.1 (t, j) = (0, false) := by
      show (p.1.1.word t).getD j (0, false) = (0, false)
      exact List.getD_eq_default _ _ (by omega)
    rw [hl]
    cases h0 : rail (0, false)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hown := ownerOf_vertex hnd hvi hr ht
      have hnot : (t, j) ∉ Expr.retained p.1.1 rail r := fun hx => by
        obtain ⟨hpos', -⟩ := Expr.mem_retained.mp hx
        obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hpos'
        obtain ⟨h1, h2⟩ := (Expr.mem_posWord p.1.1).mp ha
        simp only at h1 h2
        subst h1
        exact hj h2
      simp only [cutCoord, Bool.false_eq_true, ↓reduceIte]
      rw [endPos_own hown]
      unfold Expr.endCoord
      rw [List.idxOf_eq_length hnot, ctx_nret (ws := p.1.1) r hrail]
      congr 2
      dsimp only
      omega
    · rfl


/-- Filtering the range of `K` by `j < n` gives the range of `n` when `n ≤ K`. -/
theorem range_filter_lt : ∀ {n K : ℕ}, n ≤ K → (List.range K).filter (fun j => decide (j < n)) = List.range n
  | n, 0, h => by
      rw [Nat.le_zero.mp h]
      rfl
  | n, K + 1, h => by
      rw [List.range_succ, List.filter_append]
      by_cases hn : n ≤ K
      · rw [range_filter_lt hn]
        simp [show ¬ K < n by omega]
      · have hK : n = K + 1 := by omega
        subst hK
        rw [List.filter_eq_self.mpr (fun j hj => by simp at hj ⊢; omega)]
        simp [List.range_succ]

/-- The window word of a word fitting the bound is the word. -/
theorem winWord_eq {ws : WordProgram} {bw a : ℕ} (h : (ws.word a).length ≤ bw) :
    winWord bw (windowsOf bw ws) a = ws.word a := by
  unfold winWord
  rw [windowsOf_getD]
  exact List.take_of_length_le h

/-- A word is a rail word exactly when it is nonempty and has no off-rail letters. -/
theorem railWord_iff_counts (w : Word) :
    railWord rail w = true ↔ w.length ≠ 0 ∧ (w.countP fun c => !rail c) = 0 := by
  unfold railWord
  rw [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, List.countP_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (List.length_eq_zero_iff.mp h), fun a ha => by simp [h2 a ha]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (by simp [h]), fun a ha => by simpa using h2 a ha⟩

/-- **The segments of a leaf from numbers are its segments**, under the agreement of the data with the state: the
lengths of the segments of the words and the words of the program of the compilation are those of the state, the
labels of list `1` and the kinds of the core labels are read by `listOne` and `kd`, the words of the other tables of
list `1` have at most `bw` letters and the finite table holds the segments of the tables at them, the target words of
the leaves of the cores have at most `K` letters, and the table of word nodes counts four word nodes per cut of a cap
and its cap. -/
theorem leafSegsK_eq (hrail : ∀ a, rail (dualLetter a) = rail a) (hnd : (recipeAddrsOf p.1.2.2).Nodup)
    (hvi : vi < p.1.2.2.length) (hr : (vertexAt p vi).1 = .inr r)
    {listOne : ℕ → Bool} (hL : ∀ l, listOne l = NT.listOne l) {kd : ℕ → ℕ} (hkd : ∀ l, kd l = coreKindCode (coreOf l))
    {xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))} {bw K : ℕ} {wct : List (ℕ × ℕ)}
    (hseg : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    (hwd : ∀ a ∈ r.addresses, portWordAt (Dd.words p) (Dd.raOf p a, false) = p.1.1.word a)
    (htab : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → NT.listOne l = true → l ≠ transportLabel →
      coreKindCode (coreOf l) = 0 → (p.1.1.word s).length ≤ bw ∧ (p.1.1.word t).length ≤ bw ∧
        xt.lookup (l, (p.1.1.word s, p.1.1.word t)) = (X.table l (p.1.1.word s) (p.1.1.word t)).map fun e =>
          (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)).map ReadSeg.lit)
    (hK : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → coreKindCode (coreOf l) = 2 → (p.1.1.word t).length ≤ K)
    (hwc : ∀ w, Expr.cap w ∈ leavesOf r → (wct.lookup w).getD 0 = 4 * (Dd.cutsAt p w).length + 1)
    {inw : ℕ → ℕ → ℕ → ℕ}
    (hinw : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → inw l s t = inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t))
    {e : Recipe} (he : e ∈ leavesOf r) (o : ℕ) :
    leafSegsK (rail (0, false)) (ctxOf rail p.1.1 r) (endTotal rail p + vertexOff rail p vi) listOne kd
        transportLabel xt bw K (windowsOf bw p.1.1) wct inw o e =
      passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r e o := by
  have hadd := addresses_of_mem_leavesOf he
  cases e with
  | coupon l s t =>
      have hs : s ∈ r.addresses := hadd s (by simp [Expr.addresses])
      have ht : t ∈ r.addresses := hadd t (by simp [Expr.addresses])
      simp only [leafSegsK, passReadSegs]
      rw [hL l, hinw l s t he]
      by_cases hl1 : NT.listOne l = true
      · rw [ite_eq_left hl1, ite_eq_left hl1]
        by_cases htl : l = transportLabel
        · rw [ite_eq_left htl, ite_eq_left htl, letterK_eq hrail hnd hvi hr ht 0 true false]
        · rw [ite_eq_right htl, ite_eq_right htl, hkd l]
          have hgen : coreKindCode (coreOf l) = 0 →
              ((xt.lookup (l, (winWord bw (windowsOf bw p.1.1) s, winWord bw (windowsOf bw p.1.1) t))).map
                fun segs => (o + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t), segs)).toList =
              ((X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                (portWordAt (Dd.words p) (Dd.raOf p t, false))).map fun e =>
                  (o + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                    (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)).map ReadSeg.lit)).toList := by
            intro h0
            obtain ⟨hs', ht', hx⟩ := htab l s t he hl1 htl h0
            rw [winWord_eq hs', winWord_eq ht', hx, hwd s hs, hwd t ht, Option.map_map]
            rfl
          cases hco : coreOf l with
          | none =>
              have := hgen (by rw [hco]; rfl)
              simpa [coreKindCode] using this
          | some k =>
              cases k with
              | cl sg ch =>
                  have := hgen (by rw [hco]; rfl)
                  simpa [coreKindCode] using this
              | cu sg =>
                  have := hgen (by rw [hco]; rfl)
                  simpa [coreKindCode] using this
              | dp sg =>
                  have := hgen (by rw [hco]; rfl)
                  simpa [coreKindCode] using this
              | sl sg =>
                  simp only [coreKindCode, ↓reduceIte, ctx_len, hseg s hs, hseg t ht, runK_eq hrail]
              | dl sg =>
                  have hKt := hK l s t he (by rw [hco]; rfl)
                  simp only [coreKindCode, OfNat.ofNat_ne_one, ↓reduceIte, ctx_len, hseg t ht,
                    range_filter_lt hKt]
                  congr 2
                  refine List.flatMap_congr fun j _ => ?_
                  rw [letterK_eq hrail hnd hvi hr ht, letterK_eq hrail hnd hvi hr ht]
      · rw [ite_eq_right hl1, ite_eq_right hl1]
  | identity w => rfl
  | cup w =>
      have hw : w ∈ r.addresses := hadd w (by simp [Expr.addresses])
      simp only [leafSegsK, passReadSegs, ctx_len, hseg w hw, runK_eq hrail]
  | cap w =>
      have hw : w ∈ r.addresses := hadd w (by simp [Expr.addresses])
      simp only [leafSegsK, passReadSegs, wcL, hwc w he, ctx_len, hseg w hw, runK_eq hrail, hwd w hw]
      have hiff := railWord_iff_counts (rail := rail) (p.1.1.word w)
      rw [← ctx_cnt (ws := p.1.1) r hrail] at hiff
      by_cases hrw : railWord rail (p.1.1.word w) = true
      · rw [ite_eq_left hrw, ite_eq_left (hiff.mp hrw)]
      · rw [ite_eq_right hrw, ite_eq_right (fun h => hrw (hiff.mpr h)),
          show o + (4 * (Dd.cutsAt p w).length + 1) - 1 = o + 4 * (Dd.cutsAt p w).length by omega]
  | comp f g => exact absurd he not_comp_mem_leavesOf
  | tensor f g => exact absurd he not_tensor_mem_leavesOf

/-- **The segment at the input of a leaf from numbers is its segment.** -/
theorem leafInSegsK_eq (hrail : ∀ a, rail (dualLetter a) = rail a) {listOne : ℕ → Bool}
    (hL : ∀ l, listOne l = NT.listOne l)
    (hseg : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    {inw : ℕ → ℕ → ℕ → ℕ}
    (hinw : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → inw l s t = inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t))
    {e : Recipe} (he : e ∈ leavesOf r) (o : ℕ) :
    leafInSegsK (ctxOf rail p.1.1 r) (endTotal rail p + vertexOff rail p vi) listOne transportLabel inw o e =
      passInputSegs NT Dd transportLabel rail p vi r e o := by
  have hadd := addresses_of_mem_leavesOf he
  cases e with
  | coupon l s t =>
      have hs : s ∈ r.addresses := hadd s (by simp [Expr.addresses])
      simp only [leafInSegsK, passInputSegs, hL l, ctx_len, hseg s hs, runK_eq hrail, hinw l s t he]
  | identity _ => rfl
  | cup _ => rfl
  | cap _ => rfl
  | comp f g => exact absurd he not_comp_mem_leavesOf
  | tensor f g => exact absurd he not_tensor_mem_leavesOf

end CtxEq

end CutGraph

end SymPlGH.Record.Direct
