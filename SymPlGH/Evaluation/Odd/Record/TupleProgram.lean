module

public import SymPlGH.Evaluation.Odd.Record.ProductValues
public import SymPlGH.Complexity.Structured.FramedListAnyBool

/-!
# The checking tuples of the realization condition as a program

See Section 15.

For every spinor of the list a fixed index list in range is chosen, at which its coordinate is nonzero when it
has a nonzero coordinate at all (`ProductValues.nz`). The tuple of a product is obtained by placing, at every
position of the word, the chosen index of the block covering it at the slot of that position
(`CheckTables.pullNat` of the concatenated positions and the concatenated chosen lists). At it the coordinate
of the product is nonzero whenever the product has a nonzero coordinate (`tuplesProgramAt`), at the inputs whose
word of pieces is live, where the sites carry the spin dimensions of the pieces.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SpinorList RawProductPair rawProductPairBits Block positions
  signOf BlocksFit BlocksCover OverlapValid)
open SymPlGH.Evaluation.Odd.Phase (PhysTreeInput physTreeInputBits)
open scoped BigOperators

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding

namespace ProductValues

variable {L' : ExactFieldPresentation} {S : SiteAlphabet}

open Classical in
/-- **The chosen index list of a spinor**: one in range at which its coordinate is nonzero, if there is one;
otherwise the zero list of its length. -/
def nz (spinors : SpinorList L' S) (j : Fin spinors.size) : List ℕ :=
  if h : ∃ l ∈ idxLists S (spinors.sites j), spinors.coeff j l ≠ 0 then Classical.choose h
  else List.replicate (spinors.sites j).length 0

/-- The positions and the chosen index lists of a block list, concatenated. -/
def tupleOf (spinors : SpinorList L' S) (blocks : List (Block spinors.size)) : List ℕ :=
  CheckTables.pullNat (positions blocks) ((blocks.map fun b => nz spinors b.1).flatten)

/-- The tuple of a block list as a program. -/
def tupleProgram (spinors : SpinorList L' S) :
    Program (List (Block spinors.size)) (List ℕ)
      (listBitEncoding (prodBitEncoding (finBitEncoding spinors.size) NL)) NL := by
  let BE := prodBitEncoding (finBitEncoding spinors.size) NL
  let nzP : Program (Fin spinors.size) (List ℕ) (finBitEncoding spinors.size) NL :=
    fixedFiniteValueTableProgram (finBitEncoding spinors.size) NL (List.finRange spinors.size) (nz spinors) []
  let ord := (flattenFramedList NB).comp (mapFramedList (projectSecond (finBitEncoding spinors.size) NL))
  let vals := (flattenFramedList NB).comp (mapFramedList (nzP.comp (projectFirst (finBitEncoding spinors.size) NL)))
  exact CheckProgram.pullProgram.comp (ord.fanout vals)

/-- Running the tuple program computes the tuple of the blocks. -/
theorem tupleProgram_run (spinors : SpinorList L' S) (blocks : List (Block spinors.size)) :
    (tupleProgram spinors).run blocks = tupleOf spinors blocks := by
  simp only [tupleProgram, Program.comp_run, Program.fanout_run, flattenFramedList_run, mapFramedList_run,
    CheckProgram.pullProgram_run, tupleOf, positions]
  have e1 : (projectSecond (finBitEncoding spinors.size) NL).run =
      (Prod.snd : Fin spinors.size × List ℕ → List ℕ) := rfl
  have e2 : ((fixedFiniteValueTableProgram (finBitEncoding spinors.size) NL (List.finRange spinors.size)
      (nz spinors) []).comp (projectFirst (finBitEncoding spinors.size) NL)).run =
      fun b => nz spinors b.1 := by
    funext b
    simp
  rw [e1, e2, List.flatMap]

/-- The nonzero index of a spinor is an index list of its sites. -/
theorem nz_mem (spinors : SpinorList L' S) (j : Fin spinors.size) (hspin : ∀ t ∈ spinors.sites j, 0 < S.spin t) :
    nz spinors j ∈ idxLists S (spinors.sites j) := by
  unfold nz
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · apply mem_idxLists
    generalize spinors.sites j = ts at hspin ⊢
    induction ts with
    | nil => exact List.Forall₂.nil
    | cons t ts ih =>
      exact List.Forall₂.cons (hspin t (by simp)) (ih fun t' ht' => hspin t' (List.mem_cons_of_mem _ ht'))

/-- The spinor coefficient at its nonzero index is nonzero. -/
theorem nz_ne (spinors : SpinorList L' S) (j : Fin spinors.size) {l : List ℕ}
    (hl : l ∈ idxLists S (spinors.sites j)) (hne : spinors.coeff j l ≠ 0) : spinors.coeff j (nz spinors j) ≠ 0 := by
  unfold nz
  have h : ∃ l ∈ idxLists S (spinors.sites j), spinors.coeff j l ≠ 0 := ⟨l, hl, hne⟩
  simp only [h, ↓reduceDIte]
  exact (Classical.choose_spec h).2

/-- Every index list has the length of its types. -/
theorem length_of_mem_idxLists : ∀ {ts : List (Fin S.types)} {l : List ℕ}, l ∈ idxLists S ts →
    l.length = ts.length
  | [], l, h => by simp [idxLists] at h; simp [h]
  | t :: ts, l, h => by
    simp only [idxLists, List.mem_flatMap, List.mem_map] at h
    obtain ⟨k, -, l', hl', rfl⟩ := h
    simp [length_of_mem_idxLists hl']

/-- Every entry of an index list is below the spin of its type. -/
theorem getElem_of_mem_idxLists : ∀ {ts : List (Fin S.types)} {l : List ℕ}, l ∈ idxLists S ts →
    ∀ (r : ℕ) (h1 : r < l.length) (h2 : r < ts.length), l[r] < S.spin ts[r]
  | [], _, _, r, _, h2 => absurd h2 (Nat.not_lt_zero r)
  | t :: ts, l, h, r, h1, h2 => by
    simp only [idxLists, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨k, hk, l', hl', rfl⟩ := h
    cases r with
    | zero => simpa using hk
    | succ r => simpa using getElem_of_mem_idxLists hl' r (by simpa using h1) (by simpa using h2)

/-- **Reading a concatenation through the first index**: with no repeated key, the entry of the
concatenated values at the first index of a key of the `i`-th list is the entry of the `i`-th values. -/
theorem getD_idxOf_flatten : ∀ (kv : List (List ℕ × List ℕ)), (∀ p ∈ kv, p.1.length = p.2.length) →
    ((kv.map Prod.fst).flatten).Nodup → ∀ p ∈ kv, ∀ (r : ℕ) (hr : r < p.1.length),
      ((kv.map Prod.snd).flatten).getD (((kv.map Prod.fst).flatten).idxOf p.1[r]) 0 = p.2.getD r 0
  | [], _, _, p, hp, _, _ => absurd hp (List.not_mem_nil)
  | q :: kv, hlen, hnd, p, hp, r, hr => by
    simp only [List.map_cons, List.flatten_cons] at hnd ⊢
    rw [List.nodup_append] at hnd
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [List.idxOf_append_of_mem (List.getElem_mem hr), List.Nodup.idxOf_getElem hnd.1,
        List.getD_append _ _ _ _ (by rw [← hlen _ (List.mem_cons_self ..)]; exact hr)]
    · have hnot : p.1[r] ∉ q.1 := fun hin =>
        hnd.2.2 _ hin _ (List.mem_flatten.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp', rfl⟩, List.getElem_mem hr⟩) rfl
      rw [List.idxOf_append_of_notMem hnot, List.getD_append_right _ _ _ _
        (by rw [← hlen _ (List.mem_cons_self ..)]; omega)]
      rw [show q.1.length + ((kv.map Prod.fst).flatten).idxOf p.1[r] - q.2.length =
        ((kv.map Prod.fst).flatten).idxOf p.1[r] by rw [hlen _ (List.mem_cons_self ..)]; omega]
      exact getD_idxOf_flatten kv (fun p hp => hlen p (List.mem_cons_of_mem _ hp)) hnd.2.1 p hp' r hr

/-- The sites of a block fitting a word whose sites have positive spin dimensions have positive spin dimensions. -/
theorem sites_pos_of_fit {spinors : SpinorList L' S} {word : List (Fin S.types)} {blocks : List (Block spinors.size)}
    (hfit : BlocksFit spinors word blocks) (hspin : ∀ q (hq : q < word.length), 0 < S.spin word[q])
    {b : Block spinors.size} (hb : b ∈ blocks) : ∀ t ∈ spinors.sites b.1, 0 < S.spin t := by
  intro t ht
  have hmem : some t ∈ b.2.map (fun q => word[q]?) := by
    rw [hfit.2 b hb]
    exact List.mem_map_of_mem ht
  obtain ⟨q, -, hq⟩ := List.mem_map.mp hmem
  obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp hq
  rw [← e]
  exact hspin q hlt

/-- Blocks covering the word have as many positions as the word. -/
theorem length_positions_of_cover (spinors : SpinorList L' S) (word : List (Fin S.types))
    (blocks : List (Block spinors.size)) (hcov : BlocksCover spinors word blocks) :
    (positions blocks).length = word.length := by
  have h1 : (positions blocks).toFinset = Finset.range word.length := by
    ext p
    simp [hcov.2 p]
  rw [← List.toFinset_card_of_nodup hcov.1.1, h1, Finset.card_range]

/-- **The tuple places the chosen index lists on the blocks.** -/
theorem tupleOf_getD (spinors : SpinorList L' S) (word : List (Fin S.types)) (blocks : List (Block spinors.size))
    (hcov : BlocksCover spinors word blocks) (hspin : ∀ q (hq : q < word.length), 0 < S.spin word[q])
    (b : Block spinors.size) (hb : b ∈ blocks) (r : ℕ) (hr : r < b.2.length) :
    (tupleOf spinors blocks).getD b.2[r] 0 = (nz spinors b.1).getD r 0 := by
  have hlen : ∀ b ∈ blocks, b.2.length = (nz spinors b.1).length := by
    intro b hb
    rw [length_of_mem_idxLists (nz_mem spinors b.1 (sites_pos_of_fit hcov.1 hspin hb))]
    have := congrArg List.length (hcov.1.2 b hb)
    simpa using this
  have hmem : b.2[r] ∈ positions blocks := List.mem_flatMap.mpr ⟨b, hb, List.getElem_mem hr⟩
  have hlt : b.2[r] < (positions blocks).length := by
    rw [length_positions_of_cover spinors word blocks hcov]
    exact (hcov.2 _).mp hmem
  unfold tupleOf CheckTables.pullNat
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
    Option.getD_some]
  have key := getD_idxOf_flatten (blocks.map fun b => (b.2, nz spinors b.1))
    (fun p hp => by
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hp
      exact hlen b' hb')
    (by simpa [positions, List.flatMap, Function.comp_def] using hcov.1.1)
    (b.2, nz spinors b.1) (List.mem_map.mpr ⟨b, hb, rfl⟩) r hr
  simpa [positions, List.flatMap, Function.comp_def] using key

/-- The index list of a fitting block read from indices in range is in range. -/
theorem map_mem_idxLists {spinors : SpinorList L' S} {word : List (Fin S.types)}
    {blocks : List (Block spinors.size)} (hfit : BlocksFit spinors word blocks) {b : Block spinors.size}
    (hb : b ∈ blocks) {l : List ℕ} (hl : ∀ q (hq : q < word.length), l.getD q 0 < S.spin word[q]) :
    b.2.map (fun q => l.getD q 0) ∈ idxLists S (spinors.sites b.1) := by
  apply mem_idxLists
  rw [List.forall₂_iff_get]
  have hlen : b.2.length = (spinors.sites b.1).length := by
    have := congrArg List.length (hfit.2 b hb)
    simpa using this
  refine ⟨by simp [hlen], fun r hr1 hr2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map]
  have hr : r < b.2.length := by simpa using hr1
  obtain ⟨hr', h⟩ := fit_get hfit hb hr
  have hq : b.2[r] < word.length := by
    by_contra hlt
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h
    exact absurd h (by simp)
  rw [List.getElem?_eq_getElem hq] at h
  have := hl _ hq
  rw [Option.some.inj h] at this
  exact this

/-- The sign of `e` is nonzero. -/
theorem signOf_ne_zero (e : ZMod 2) : signOf L' e ≠ 0 := by
  unfold signOf
  split_ifs <;> simp

/-- **At the tuple, the product of block spinors does not vanish** when it has a nonzero coordinate in
range. -/
theorem listProductValue_tupleOf_ne_zero (spinors : SpinorList L' S) (word : List (Fin S.types))
    (blocks : List (Block spinors.size)) (hcov : BlocksCover spinors word blocks)
    (hspin : ∀ q (hq : q < word.length), 0 < S.spin word[q])
    (l : List ℕ) (hl : ∀ q (hq : q < word.length), l.getD q 0 < S.spin word[q])
    (hne : listProductValue spinors word blocks l ≠ 0) :
    listProductValue spinors word blocks (tupleOf spinors blocks) ≠ 0 := by
  unfold listProductValue at hne ⊢
  refine mul_ne_zero (signOf_ne_zero _) ?_
  have hne' := right_ne_zero_of_mul hne
  refine List.prod_ne_zero fun h0 => ?_
  obtain ⟨b, hb, hb0⟩ := List.mem_map.mp h0
  have hmap : b.2.map (fun q => (tupleOf spinors blocks).getD q 0) = nz spinors b.1 := by
    apply List.ext_getElem
    · rw [List.length_map, length_of_mem_idxLists (nz_mem spinors b.1 (sites_pos_of_fit hcov.1 hspin hb))]
      have := congrArg List.length (hcov.1.2 b hb)
      simpa using this
    · intro r h1 h2
      rw [List.getElem_map, tupleOf_getD spinors word blocks hcov hspin b hb r (by simpa using h1),
        List.getD_eq_getElem _ _ h2]
  rw [hmap] at hb0
  have hb' : spinors.coeff b.1 (b.2.map fun q => l.getD q 0) ≠ 0 := fun h =>
    hne' (List.prod_eq_zero (List.mem_map.mpr ⟨b, hb, h⟩))
  exact nz_ne spinors b.1 (map_mem_idxLists hcov.1 hb hl) hb' hb0

end ProductValues

/-- Every index list bounded by the spins is the list of a word index. -/
theorem exists_wordIdx_of_list {p : ℕ} {spin : Fin p → ℕ} : ∀ (U : List (Fin p)) (l : List ℕ),
    l.length = U.length → (∀ q (hq : q < U.length), l.getD q 0 < spin U[q]) →
      ∃ s : WordIdx spin U, wordIdxNats s = l
  | [], [], _, _ => ⟨(), rfl⟩
  | a :: U, k :: l, hlen, h => by
    obtain ⟨s, hs⟩ := exists_wordIdx_of_list U l (by simpa using hlen)
      (fun q hq => by
        have := h (q + 1) (by simpa using hq)
        simpa only [List.getD_cons_succ, List.getElem_cons_succ] using this)
    refine ⟨(⟨k, ?_⟩, s), by simp [wordIdxNats, hs]⟩
    have := h 0 (by simp)
    simpa only [List.getD_cons_zero, List.getElem_cons_zero] using this
  | [], _ :: _, hlen, _ => absurd hlen (by simp)
  | _ :: _, [], hlen, _ => absurd hlen (by simp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws} {P : PhaseRecipe R laws} {E : TreeEncoding P}

/-- **The checking tuples of Lemma 15.24 as a program** (a procedure that finds nonzero coordinates
(psi_P)_x, (psi_Q)_y): from the tree input of a gated read shaped input whose word of pieces is live, two basis
tuples of its word of pieces at which the two products of block spinors do not vanish, when they do not vanish
identically. -/
def TuplesProgramAt (Rl : P.Realizes V E) : Prop :=
  ∃ program : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size) (List ℕ × List ℕ)
      (physTreeInputBits (F := E.frame) E.T P.spinors.size) (prodBitEncoding NL NL),
    ∀ x : ShapedInput R, x.gate → x.IsRead → V.LiveWord (Rl.pieceWord x) →
      ∃ sx sy : WordIdx V.spin (Rl.pieceWord x),
        program.run (E.raw x) = (wordIdxNats sx, wordIdxNats sy) ∧
        ((∃ s, Rl.treeSpinor x s ≠ 0) → Rl.treeSpinor x sx ≠ 0) ∧
        ((∃ s, Rl.capSpinor x s ≠ 0) → Rl.capSpinor x sy ≠ 0)

/-- **The checking tuples of the realization condition are computed** by placing the chosen nonzero
coordinates of the block
spinors on their blocks, the spin dimensions of the pieces being positive. -/
theorem tuplesProgramAt (Rl : P.Realizes V E) (hspin : ∀ a, 0 < V.spin a) : TuplesProgramAt Rl := by
  let BE := listBitEncoding (prodBitEncoding (finBitEncoding P.spinors.size) NL)
  let NodesE := listBitEncoding (finBitEncoding E.T.nodes)
  let PairE := rawProductPairBits P.sites P.spinors.size
  let pairP : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size) (RawProductPair P.sites P.spinors.size)
      (physTreeInputBits (F := E.frame) E.T P.spinors.size) PairE :=
    (projectSecond NodesE PairE).comp (projectSecond NodesE (prodBitEncoding NodesE PairE))
  let blA := (projectFirst BE BE).comp ((projectSecond (listBitEncoding (finBitEncoding P.sites.types))
    (prodBitEncoding BE BE)).comp pairP)
  let blB := (projectSecond BE BE).comp ((projectSecond (listBitEncoding (finBitEncoding P.sites.types))
    (prodBitEncoding BE BE)).comp pairP)
  refine ⟨((ProductValues.tupleProgram P.spinors).comp blA).fanout ((ProductValues.tupleProgram P.spinors).comp blB),
    fun x _ _ hl => ?_⟩
  have hpair : pairP.run (E.raw x) = P.overlapInput x := E.raw_pair x
  have hword : (P.overlapInput x).1 = (Rl.pieceWord x).map Rl.siteOf := Rl.pair_word x
  have hwlen : (P.overlapInput x).1.length = (Rl.pieceWord x).length := by rw [hword, List.length_map]
  have hsite : ∀ q (hq : q < (P.overlapInput x).1.length),
      P.sites.spin (P.overlapInput x).1[q] = V.spin (Rl.pieceWord x)[q] := by
    intro q hq
    simp only [hword, List.getElem_map]
    exact Rl.spin_eq _ (hl _ (List.getElem_mem _))
  have hpos : ∀ q (hq : q < (P.overlapInput x).1.length), 0 < P.sites.spin (P.overlapInput x).1[q] := by
    intro q hq
    rw [hsite q hq]
    exact hspin _
  -- the tuple of a covering block list is a basis tuple
  have htuple : ∀ blocks : List (Block P.spinors.size), Overlap.BlocksCover P.spinors (P.overlapInput x).1 blocks →
      ∃ s : WordIdx V.spin (Rl.pieceWord x), wordIdxNats s = ProductValues.tupleOf P.spinors blocks := by
    intro blocks hcov
    refine exists_wordIdx_of_list _ _ ?_ (fun q hq => ?_)
    · unfold ProductValues.tupleOf CheckTables.pullNat
      rw [List.length_map, List.length_range,
        ProductValues.length_positions_of_cover _ _ _ hcov, hwlen]
    · have hq' : q < (P.overlapInput x).1.length := by rw [hwlen]; exact hq
      obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.mp ((hcov.2 q).mpr hq')
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hqb
      rw [ProductValues.tupleOf_getD _ _ _ hcov hpos b hb r hr]
      obtain ⟨hr', h⟩ := ProductValues.fit_get hcov.1 hb hr
      have hmem := ProductValues.nz_mem P.spinors b.1 (ProductValues.sites_pos_of_fit hcov.1 hpos hb)
      have hlen := ProductValues.length_of_mem_idxLists hmem
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hr')]
      have hlt := ProductValues.getElem_of_mem_idxLists hmem r (by rw [hlen]; exact hr') hr'
      rw [List.getElem?_eq_getElem hq'] at h
      rw [← Option.some.inj h, hsite _ hq'] at hlt
      exact hlt
  have hcovA := (P.overlapValid x).1
  have hcovB := (P.overlapValid x).2
  obtain ⟨sx, hsx⟩ := htuple _ hcovA
  obtain ⟨sy, hsy⟩ := htuple _ hcovB
  have hidx : ∀ (t : WordIdx V.spin (Rl.pieceWord x)) q (hq : q < (P.overlapInput x).1.length),
      (wordIdxNats t).getD q 0 < P.sites.spin (P.overlapInput x).1[q] := by
    intro t q hq
    rw [hsite q hq]
    exact getD_wordIdxNats_lt t q (by rw [← hwlen]; exact hq)
  refine ⟨sx, sy, ?_, fun ⟨s, hs⟩ => ?_, fun ⟨s, hs⟩ => ?_⟩
  · change ((ProductValues.tupleProgram P.spinors).run (pairP.run (E.raw x)).2.1,
      (ProductValues.tupleProgram P.spinors).run (pairP.run (E.raw x)).2.2) = _
    rw [hpair, ProductValues.tupleProgram_run, ProductValues.tupleProgram_run, hsx, hsy]
  · unfold PhaseRecipe.Realizes.treeSpinor at hs ⊢
    rw [hsx]
    exact ProductValues.listProductValue_tupleOf_ne_zero _ _ _ hcovA hpos _ (hidx s) hs
  · unfold PhaseRecipe.Realizes.capSpinor at hs ⊢
    rw [hsy]
    exact ProductValues.listProductValue_tupleOf_ne_zero _ _ _ hcovB hpos _ (hidx s) hs

/-- **The live words are tested on the tree inputs**: the word of sites of the pair of a gated read shaped input has
a site of spin dimension zero exactly when its word of pieces has a dead piece, the spin dimensions of the pieces
being positive. -/
theorem liveTestAt (Rl : P.Realizes V E) (hspin : ∀ a, 0 < V.spin a) : LiveTestAt Rl := by
  let NodesE := listBitEncoding (finBitEncoding E.T.nodes)
  let BE := listBitEncoding (prodBitEncoding (finBitEncoding P.spinors.size) NL)
  let WE := listBitEncoding (finBitEncoding P.sites.types)
  let PairE := rawProductPairBits P.sites P.spinors.size
  let pairP : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size) (RawProductPair P.sites P.spinors.size)
      (physTreeInputBits (F := E.frame) E.T P.spinors.size) PairE :=
    (projectSecond NodesE PairE).comp (projectSecond NodesE (prodBitEncoding NodesE PairE))
  let wordP := (projectFirst WE (prodBitEncoding BE BE)).comp pairP
  let zeroP : Program (Fin P.sites.types) Bool (finBitEncoding P.sites.types) boolBitEncoding :=
    ofFiniteDomain _ _ fun t => decide (P.sites.spin t = 0)
  refine ⟨anyBoolFramedListProgram.comp ((mapFramedList zeroP).comp wordP), fun x _ _ => ?_⟩
  have hpair : pairP.run (E.raw x) = P.overlapInput x := E.raw_pair x
  have hword : (P.overlapInput x).1 = (Rl.pieceWord x).map Rl.siteOf := Rl.pair_word x
  change anyBoolFramedListProgram.run ((pairP.run (E.raw x)).1.map fun t => decide (P.sites.spin t = 0)) = false ↔ _
  rw [hpair, hword, List.map_map]
  constructor
  · intro h a ha
    by_contra hd
    have h1 : anyBoolFramedListProgram.run
        ((Rl.pieceWord x).map ((fun t => decide (P.sites.spin t = 0)) ∘ Rl.siteOf)) = true :=
      (anyBoolFramedListProgram_eq_true_iff _).2
        ⟨true, List.mem_map.2 ⟨a, ha, by simp [Rl.spin_dead a hd]⟩, rfl⟩
    rw [h] at h1
    exact Bool.false_ne_true h1
  · intro hl
    by_contra h
    have h' : anyBoolFramedListProgram.run
        ((Rl.pieceWord x).map ((fun t => decide (P.sites.spin t = 0)) ∘ Rl.siteOf)) = true := by
      simpa using h
    obtain ⟨v, hv, hv1⟩ := (anyBoolFramedListProgram_eq_true_iff _).1 h'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    simp only [Function.comp_apply, decide_eq_true_eq] at hv1
    rw [Rl.spin_eq a (hl a ha)] at hv1
    exact (hspin a).ne' hv1

end SymPlGH.Evaluation.Odd.Record
