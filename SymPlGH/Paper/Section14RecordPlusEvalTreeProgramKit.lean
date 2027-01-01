module

public import SymPlGH.Paper.Section14RecordPlusEvalTreeProgram
public import SymPlGH.Paper.Section14RecordPlusDatumCatalogue
public import SymPlGH.Paper.Section14RecordDetachedSpec
public import SymPlGH.Paper.Section14RecordPlusWords

/-!
# The tree of the strand of a detached tree at the kit, read on its strings (Section 14.10; Lemma 14.22)

At the kit the tree of the strand of a detached tree with its strings by reference, read on the words of the program
of the expansion, at the labels and the strings of the listed readouts, is the closed tree of the record read on the
wires (`toG_detachedP`, `toG_detachedP_route`), when the nodes of the program refer to earlier nodes: the port of the
flattened node of a node reads its string spelled on the wires, and a readout absorbs at most as many crossings as the
program has nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
  SymPlGH.Decision.Even.Open SymPlGH.Decision.Even.Exist

/-! ## Words -/

theorem expandW_eq_flatMap (wl : ℕ → Word) : ∀ W : Word, expandW wl W = W.flatMap (flatLetter wl)
  | [] => rfl
  | a :: W => by
      rw [expandW, expandW_eq_flatMap wl W, List.flatMap_cons]
      rfl

theorem flatMap_dualWord (wl : ℕ → Word) : ∀ W : Word,
    (WordNode.dualWord W).flatMap (flatLetter wl) = WordNode.dualWord (W.flatMap (flatLetter wl))
  | [] => rfl
  | a :: W => by
      have h : WordNode.dualWord (a :: W) = WordNode.dualWord W ++ [(a.1, !a.2)] := by
        rw [show a :: W = [a] ++ W from rfl, WordNode.dualWord_append]
        rfl
      rw [h, List.flatMap_append, flatMap_dualWord wl W, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, WordNode.dualWord_append, flatLetter_dual]

theorem WordProgram.word_of_le (ws : WordProgram) {p : ℕ} (hp : ¬ p < ws.length) : ws.word p = [] := by
  have hl := WordProgram.length_readsFrom [] ws
  simp only [List.length_nil, Nat.zero_add] at hl
  unfold WordProgram.word WordProgram.reads
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

/-- **The port of the flattened node of a node reads its string spelled on the wires.** -/
theorem PlusCatalogue.portWord_nodePort {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (p : ℕ)
    (b : Bool) : portWord (Cat.plusProgram ws).word (Cat.nodePort ws p b) =
      if b then WordNode.dualWord ((ws.word p).flatMap Cat.wl) else (ws.word p).flatMap Cat.wl := by
  unfold PlusCatalogue.nodePort
  split_ifs with h hb
  · simp [portWord, hb, Cat.word_flatAddr ws p h]
  · simp [portWord, hb, Cat.word_flatAddr ws p h]
  · simp [portWord, Cat.word_emptyAddr ws, WordProgram.word_of_le ws h, WordNode.dualWord]
  · simp [portWord, Cat.word_emptyAddr ws, WordProgram.word_of_le ws h]

/-! ## The absorbed crossings -/

theorem absorbedNodes_none (ws : WordProgram) {p : ℕ} (h : readoutSplit ws p = none) :
    ∀ n, absorbedNodes ws p n = []
  | 0 => rfl
  | n + 1 => by simp [absorbedNodes, h]

/-- The absorbed strings of a readout are the strings of its absorbed nodes. -/
theorem peel_eq_absorbedNodes (ws : WordProgram) : ∀ (d p : ℕ), (peel ws p d).1 = (absorbedNodes ws p d).map ws.word
  | 0, p => rfl
  | d + 1, p => by
      have ih := fun z => peel_eq_absorbedNodes ws d z
      unfold peel absorbedNodes readoutSplit nodeAt
      cases ws.getD p .empty with
      | cat l x =>
          simp only
          cases ws.getD l .empty with
          | cat a z => simp [ih z]
          | _ => rfl
      | _ => rfl

theorem readoutSplit_lt_backward (ws : WordProgram) (hb : Backward ws) {p : ℕ} {xz : ℕ × ℕ}
    (h : readoutSplit ws p = some xz) : xz.2 < p ∧ p < ws.length := by
  unfold readoutSplit at h
  by_cases hp : p < ws.length
  · have hget : ws.getD p .empty = ws[p] := by simp [List.getD_eq_getElem?_getD, hp]
    rw [hget] at h
    have hbp := hb p hp
    revert h hbp
    cases ws[p] with
    | cat l x =>
        intro h hbp
        obtain ⟨hl, -⟩ := hbp
        have hl' : l < ws.length := by omega
        have hget2 : ws.getD l .empty = ws[l] := by simp [List.getD_eq_getElem?_getD, hl']
        simp only [hget2] at h
        have hbl := hb l hl'
        revert h hbl
        cases ws[l] with
        | cat a z =>
            intro h hbl
            simp only [Option.some.injEq] at h
            subst h
            obtain ⟨-, hz⟩ := hbl
            exact ⟨by simp; omega, hp⟩
        | _ => intro h; simp at h
    | _ => intro h; simp at h
  · have hget : ws.getD p .empty = .empty := by simp [List.getD_eq_getElem?_getD, hp]
    rw [hget] at h
    simp at h

theorem absorbedNodes_congr (ws : WordProgram) (hb : Backward ws) :
    ∀ (p d e : ℕ), p < d → p < e → absorbedNodes ws p d = absorbedNodes ws p e := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
      intro d e hd he
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simp only [absorbedNodes]
      cases h : readoutSplit ws p with
      | none => rfl
      | some xz =>
          have hlt := (readoutSplit_lt_backward ws hb h).1
          simp only
          rw [ih xz.2 hlt d e (by omega) (by omega)]

/-- **A readout absorbs at most as many crossings as the program has nodes**, when its nodes refer to earlier
nodes. -/
theorem absorbedNodes_min (ws : WordProgram) (hb : Backward ws) (p d : ℕ) :
    absorbedNodes ws p (min d ws.length) = absorbedNodes ws p d := by
  by_cases hd : d ≤ ws.length
  · rw [Nat.min_eq_left hd]
  · rw [Nat.min_eq_right (by omega)]
    by_cases hp : p < ws.length
    · exact absorbedNodes_congr ws hb p _ _ hp (by omega)
    · have hn : readoutSplit ws p = none := by
        cases h : readoutSplit ws p with
        | none => rfl
        | some xz => exact absurd (readoutSplit_lt_backward ws hb h).2 hp
      rw [absorbedNodes_none ws hn, absorbedNodes_none ws hn]

/-! ## The tree at the kit -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable {X} in
theorem ctreeG_readoutC (B : KitBlocks X) (s : Bool) (nm : Naming) (key k : ℕ) : ∀ (Xs : List Word) (st len : ℕ),
    ctreeG B s (readoutC nm key k Xs st len) =
      Xs.foldr (fun W acc => .strip (WordNode.dualWord (expandW B.wl W)) acc) (.dec (B.label s k) (B.wl (B.block s k)))
  | [], _, _ => rfl
  | W :: Xs, st, len => by
      rw [readoutC, ctreeG, ctreeG_readoutC B s nm key k Xs]
      rfl

theorem toG_foldr_strip (word : ℕ → Word) (lab : ℕ → ℕ) (Zw : ℕ → Word) (f : ℕ → ℕ × Bool) (k : ℕ) :
    ∀ xs : List ℕ, (xs.foldr (fun x acc => GPTree.strip (f x) acc) (.dec k)).toG word lab Zw =
      xs.foldr (fun x acc => GTree.strip (portWord word (f x)) acc) (.dec (lab k) (Zw k))
  | [] => rfl
  | x :: xs => by simp [GPTree.toG, toG_foldr_strip word lab Zw f k xs]


variable {X} in
theorem readoutC_fits_mem (B : KitBlocks X) (s : Bool) (nm : Naming) (key k : ℕ) : ∀ (Xs : List Word) (st len : ℕ),
    ctreeFits B s (readoutC nm key k Xs st len) → k ∈ B.decs s
  | [], _, _, h => h.2
  | _ :: Xs, st, len, h => readoutC_fits_mem B s nm key k Xs _ _ h.2.2

theorem decs_foldr_strip (f : ℕ → ℕ × Bool) (k : ℕ) : ∀ xs : List ℕ,
    (xs.foldr (fun x acc => GPTree.strip (f x) acc) (.dec k)).decs = [k]
  | [] => rfl
  | x :: xs => by simp [GPTree.decs, decs_foldr_strip f k xs]

mutual
/-- **The listed readouts of the tree of the strand are listed readouts of the side**, when the closed tree of the
record fits its strings. -/
theorem detachedP_decs_mem {P : PlusData} (Cat : PlusCatalogue P) (B : KitBlocks X) (s : Bool) (ws : WordProgram) :
    ∀ t : RTree, ctreeFits B s (t.toCTree ws nm0) → ∀ k ∈ (Cat.detachedP ws t).decs, k ∈ B.decs s
  | .equality cs, h, k, hk => by
      rw [RTree.toCTree, ctreeFits] at h
      exact detachedPF_decs_mem Cat B s ws cs .unit h (by simp [GPTree.decs]) k hk
  | .crossing _ p inv c, h, k, hk => by
      rw [RTree.toCTree, ctreeFits] at h
      simp only [PlusCatalogue.detachedP, GPTree.decs] at hk
      exact detachedP_decs_mem Cat B s ws c h.2.2 k hk
  | .readout _ k' p d, h, k, hk => by
      rw [RTree.toCTree] at h
      simp only [PlusCatalogue.detachedP, PlusCatalogue.readoutP, decs_foldr_strip, List.mem_singleton] at hk
      subst hk
      exact readoutC_fits_mem B s nm0 _ _ _ _ _ h
  | .corner _, h, k, hk => by simp [PlusCatalogue.detachedP, GPTree.decs] at hk

theorem detachedPF_decs_mem {P : PlusData} (Cat : PlusCatalogue P) (B : KitBlocks X) (s : Bool) (ws : WordProgram) :
    ∀ (cs : RForest) (acc : GPTree), cforestFits B s (cs.toCForest ws nm0) → (∀ k ∈ acc.decs, k ∈ B.decs s) →
      ∀ k ∈ (Cat.detachedPF ws cs acc).decs, k ∈ B.decs s
  | .nil, acc, _, ha, k, hk => ha k hk
  | .cons t rest, acc, h, ha, k, hk => by
      rw [RForest.toCForest, cforestFits] at h
      refine detachedPF_decs_mem Cat B s ws rest _ h.2 ?_ k hk
      intro j hj
      simp only [GPTree.decs, List.mem_append] at hj
      rcases hj with hj | hj
      · exact detachedP_decs_mem Cat B s ws t h.1 j hj
      · exact ha j hj
end

variable (B : KitBlocks X) (V : KitBanks B)

mutual
/-- **The tree of the strand at the kit, read on its strings, is the closed tree of the record read on the
wires.** -/
theorem toG_detachedP (s : Bool) (ws : WordProgram) (hb : Backward ws) : ∀ t : RTree,
    ((plusCatalogue X B V).detachedP ws t).toG ((plusCatalogue X B V).plusProgram ws).word (B.label s)
      (fun k => B.wl (B.block s k)) = ctreeG B s (t.toCTree ws nm0)
  | .equality cs => by
      rw [PlusCatalogue.detachedP, RTree.toCTree, ctreeG, toG_detachedPF s ws hb cs .unit]
      rfl
  | .crossing _ p inv c => by
      rw [PlusCatalogue.detachedP, RTree.toCTree, ctreeG, GPTree.toG, toG_detachedP s ws hb c,
        PlusCatalogue.portWord_nodePort]
      congr 1
      have hw : (plusCatalogue X B V).wl = flatLetter B.wl := rfl
      cases inv <;> simp [crossWord, hw, expandW_eq_flatMap, flatMap_dualWord, dualWord_dualWord']
  | .readout _ k p d => by
      rw [PlusCatalogue.detachedP, PlusCatalogue.readoutP, RTree.toCTree, ctreeG_readoutC, toG_foldr_strip,
        absorbedNodes_min ws hb, peel_eq_absorbedNodes, List.foldr_map]
      have hw : (plusCatalogue X B V).wl = flatLetter B.wl := rfl
      congr 1
      funext x acc
      rw [PlusCatalogue.portWord_nodePort]
      simp [hw, expandW_eq_flatMap]
  | .corner _ => rfl

theorem toG_detachedPF (s : Bool) (ws : WordProgram) (hb : Backward ws) : ∀ (cs : RForest) (acc : GPTree),
    ((plusCatalogue X B V).detachedPF ws cs acc).toG ((plusCatalogue X B V).plusProgram ws).word (B.label s)
      (fun k => B.wl (B.block s k)) =
      cforestG B s (cs.toCForest ws nm0) (acc.toG ((plusCatalogue X B V).plusProgram ws).word (B.label s)
        (fun k => B.wl (B.block s k)))
  | .nil, acc => rfl
  | .cons t rest, acc => by
      rw [PlusCatalogue.detachedPF, toG_detachedPF s ws hb rest, RForest.toCForest, cforestG, GPTree.toG,
        toG_detachedP s ws hb t]
end

/-- **The tree of the strand at the kit of the route, read on its strings, is the closed tree of the record read on
the wires** (Lemma 14.22). -/
theorem toG_detachedP_route (s : Bool) (t : RTree) (ws : WordProgram) (hb : Backward ws) :
    ((plusCatalogue X (routeBlocks X) (routeBanks X)).detachedP ws t).toG
      ((plusCatalogue X (routeBlocks X) (routeBanks X)).plusProgram ws).word ((routeBlocks X).label s)
      (fun k => (routeBlocks X).wl ((routeBlocks X).block s k)) = detachedG X s t ws :=
  toG_detachedP X (routeBlocks X) (routeBanks X) s ws hb t

end Route

end SymPlGH.Paper.Section14Record
