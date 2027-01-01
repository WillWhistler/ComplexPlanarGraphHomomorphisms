module

public import SymPlGH.Paper.Section14CompositeRegroupGuard
public import SymPlGH.Paper.Section14CompositeInsertBlocksValue

/-!
# Cups placed after a regrouping keep the requested cuts open (Section 14.10, Lemma 14.43, 'A cup in a front')

Let `Off` be the differences of two gaps of the targets of the composites. A disc keeps the cuts of a list of items
open (`CutsOpen`) when a cup can be placed at every letter boundary inside an item whose offset in the item is in
`Off`. Placing the cup of a node as nested cups of its blocks keeps the cuts open: on the old items they move with
the cup, on the two new items they are ends of blocks or their mirror images (`cutsOpen_insertCups`). At a composite
with identities, every gap of the target of the identities is a gap of the target of the first node or a cut inside
one of its items at an offset in `Off` (`locate_prefix`), so a regrouping keeps a disc whose cuts are open
(`gapsOK_of_cutsOpen`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ} {wk : ℕ → Word}

/-- **The cuts inside the items are open**: a cup can be placed at every letter boundary inside an item of `T` whose
offset in the item, in letters of the datum, satisfies `Off`. -/
def CutsOpen (Cat : PlusCatalogue P) (ws : WordProgram) (Off : ℕ → Prop) (Δ : Disc Letter (Piece P))
    (T : List Item) : Prop :=
  ∀ Pf x Q, T = Pf ++ x :: Q → ∀ k, Off (Cat.flatW ((x.word ws).take k)).length →
    Δ.Placeable (plusKinds Cat ws) ((discLetters Cat ws Pf).length + (Cat.flatW ((x.word ws).take k)).length)

theorem discLetters_single (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a) {x : Item}
    (hx : x.InProgram ws) : discLetters Cat ws [x] = Cat.flatW (x.word ws) := by
  rw [discLetters, pws_ports h hwl _ (by simpa using hx)]
  simp [itemsWord]

theorem split_four {α : Type} {c₁ c₂ Pf Q : List α} {a b x : α} (h : c₁ ++ a :: b :: c₂ = Pf ++ x :: Q) :
    (∃ a₁, c₁ = Pf ++ x :: a₁) ∨ (Pf = c₁ ∧ x = a) ∨ (Pf = c₁ ++ [a] ∧ x = b) ∨
      (∃ c₃, Pf = c₁ ++ a :: b :: c₃ ∧ c₂ = c₃ ++ x :: Q) := by
  rcases List.append_eq_append_iff.mp h.symm with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · rcases a' with _ | ⟨y, a₁⟩
    · simp only [List.nil_append, List.cons.injEq] at h2
      simp only [List.append_nil] at h1
      exact Or.inr (Or.inl ⟨h1.symm, h2.1⟩)
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      exact Or.inl ⟨a₁, h1⟩
  · rcases c' with _ | ⟨y, c₄⟩
    · simp only [List.nil_append, List.cons.injEq] at h2
      simp only [List.append_nil] at h1
      exact Or.inr (Or.inl ⟨h1, h2.1.symm⟩)
    rcases c₄ with _ | ⟨z, c₃⟩
    · simp only [List.singleton_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl, -⟩ := h2
      exact Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl, h3⟩ := h2
      exact Or.inr (Or.inr (Or.inr ⟨c₃, by rw [h1], h3⟩))

/-- **The cup of a node, as nested cups of its blocks, keeps the cuts open.** -/
theorem cutsOpen_insertCups (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a) (hB : Backward ws)
    {Off : ℕ → Prop} {G : List ℕ} (hOG : ∀ x, Off x → x ∈ G)
    {Δ : Disc Letter (Piece P)} {c₁ c₂ : List Item} {p : ℕ} (hp : p < ws.length)
    (hin : ∀ it ∈ c₁ ++ c₂, it.InProgram ws)
    (hv : Δ.Valid (plusKinds Cat ws)) (hf : Disc.front (plusKinds Cat ws) Δ = discLetters Cat ws (c₁ ++ c₂))
    (hpos : Δ.Placeable (plusKinds Cat ws) (discLetters Cat ws c₁).length)
    (hX : ∀ a ∈ Cat.flatW (ws.word p), ¬ (plusKinds Cat ws).colour a)
    (hc : CutsOpen Cat ws Off Δ (c₁ ++ c₂)) :
    CutsOpen Cat ws Off (Δ.insertCups (plusKinds Cat ws) (discLetters Cat ws c₁).length (cupBlocks Cat ws p G))
      (c₁ ++ Item.node p false :: Item.node p true :: c₂) := by
  set Xs := cupBlocks Cat ws p G with hXsd
  set m := (Cat.flatW (ws.word p)).length with hm
  have hXs : Xs.flatten = Cat.flatW (ws.word p) := cupBlocks_flatten Cat ws hwl hB hp G
  have hL : Xs.flatten.length = m := by rw [hXs]
  have hXc : ∀ X ∈ Xs, ∀ w ∈ X, ¬ (plusKinds Cat ws).colour w := fun X hX' w hw =>
    hX w (by rw [← hXs]; exact List.mem_flatten.mpr ⟨X, hX', hw⟩)
  have hle : (discLetters Cat ws c₁).length ≤ (Disc.front (plusKinds Cat ws) Δ).length := by
    rw [hf, discLetters_append, List.length_append]; omega
  have PL := fun m' => Disc.placeable_insertCups Δ (discLetters Cat ws c₁).length Xs m' hXc hv hle hpos
  -- the cuts of the cup at the requested offsets are ends of blocks
  have hcut : ∀ k, Off (Cat.flatW ((ws.word p).take k)).length → 0 < (Cat.flatW ((ws.word p).take k)).length →
      (Cat.flatW ((ws.word p).take k)).length < m →
      ∃ n0, (Cat.flatW ((ws.word p).take k)).length = (Xs.take n0).flatten.length := by
    intro k hk h0 hm'
    have hmem : (Cat.flatW ((ws.word p).take k)).length ∈ wrapCuts m 0 (G ++ G.map (m + ·)) :=
      List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_append_left _ (hOG _ hk),
        by simp only [decide_eq_true_eq]; omega⟩)
    obtain ⟨n0, hn0⟩ := refsCut_cut hwl hB (p + 1) p false _ _ hp (by omega) hmem ⟨k, by simp [Item.word]⟩
    refine ⟨n0, ?_⟩
    rw [hn0, hXsd, cupBlocks, ← List.map_take, ← List.flatMap_def]
  have hmir : ∀ k, Off (Cat.flatW ((WordNode.dualWord (ws.word p)).take k)).length →
      0 < (Cat.flatW ((WordNode.dualWord (ws.word p)).take k)).length →
      (Cat.flatW ((WordNode.dualWord (ws.word p)).take k)).length < m →
      ∃ n0, m - (Cat.flatW ((WordNode.dualWord (ws.word p)).take k)).length = (Xs.take n0).flatten.length := by
    intro k hk h0 hm'
    have hkle : k ≤ (ws.word p).length := by
      by_contra hcon
      rw [List.take_of_length_le (by simp only [WordNode.dualWord, List.length_map, List.length_reverse]; omega),
        flatW_dualWord_len] at hm'
      omega
    have hd := flatW_take_dual_len (Cat := Cat) (ws.word p) hkle
    have hmem : m - (Cat.flatW ((WordNode.dualWord (ws.word p)).take k)).length ∈ wrapCuts m 0 (G ++ G.map (m + ·)) := by
      refine List.mem_append_right _ (List.mem_map.mpr ⟨m + (Cat.flatW ((WordNode.dualWord (ws.word p)).take k)).length,
        List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map.mpr ⟨_, hOG _ hk, rfl⟩), ?_⟩, by omega⟩)
      simp only [decide_eq_true_eq]; omega
    obtain ⟨n0, hn0⟩ := refsCut_cut hwl hB (p + 1) p false _ _ hp (by omega) hmem
      ⟨(ws.word p).length - k, by simp only [Item.word]; omega⟩
    refine ⟨n0, ?_⟩
    rw [hn0, hXsd, cupBlocks, ← List.map_take, ← List.flatMap_def]
  have hfx : ∀ x ∈ c₁ ++ c₂, ∀ k, (Cat.flatW ((x.word ws).take k)).length ≤ (discLetters Cat ws [x]).length := by
    intro x hx k
    rw [discLetters_single h hwl (hin x hx)]; exact flatW_take_len_le _ _
  have e1 : (discLetters Cat ws [Item.node p false]).length = m := by
    rw [discLetters_single h hwl (show (Item.node p false).InProgram ws from hp)]; rfl
  have e2 : (discLetters Cat ws [Item.node p true]).length = m := by
    rw [discLetters_single h hwl (show (Item.node p true).InProgram ws from hp)]
    simp [Item.word, flatW_dualWord_len, hm]
  have hw0 : Item.word ws (.node p false) = ws.word p := rfl
  have hw1 : Item.word ws (.node p true) = WordNode.dualWord (ws.word p) := rfl
  intro Pf x Q hT k hk
  rcases split_four hT with ⟨a₁, h1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨c₃, rfl, h3⟩
  · -- the item lies in `c₁`
    have hT0 : c₁ ++ c₂ = Pf ++ x :: (a₁ ++ c₂) := by rw [h1]; simp
    have hold := hc Pf x (a₁ ++ c₂) hT0 k hk
    refine PL _ (.inl ⟨?_, hold⟩)
    have := hfx x (by rw [h1]; simp) k
    rw [h1, discLetters_append, discLetters_cons, List.length_append, List.length_append]; omega
  · -- the first new item
    rw [hw0] at hk ⊢
    by_cases e0 : (Cat.flatW ((ws.word p).take k)).length = 0
    · rw [e0, Nat.add_zero]; exact PL _ (.inl ⟨le_refl _, hpos⟩)
    by_cases eM : (Cat.flatW ((ws.word p).take k)).length = m
    · rw [eM]; exact PL _ (.inr (.inr (.inl ⟨Xs.length, by rw [List.take_length, hL]⟩)))
    have hlt : (Cat.flatW ((ws.word p).take k)).length < m := by
      have := flatW_take_len_le (Cat := Cat) (ws.word p) k
      omega
    obtain ⟨n0, hn0⟩ := hcut k hk (Nat.pos_of_ne_zero e0) hlt
    exact PL _ (.inr (.inr (.inl ⟨n0, by rw [hn0]⟩)))
  · -- the second new item
    rw [hw1] at hk ⊢
    rw [discLetters_append, List.length_append, e1]
    set h' := (Cat.flatW ((WordNode.dualWord (ws.word p)).take k)).length with hh'
    have hle' : h' ≤ m := by
      have := flatW_take_len_le (Cat := Cat) (WordNode.dualWord (ws.word p)) k
      rw [flatW_dualWord_len] at this; omega
    by_cases e0 : h' = 0
    · rw [e0, Nat.add_zero]; exact PL _ (.inr (.inr (.inl ⟨Xs.length, by rw [List.take_length, hL]⟩)))
    by_cases eM : h' = m
    · rw [eM]
      refine PL _ (.inr (.inl ⟨by omega, ?_⟩))
      rw [hL, show (discLetters Cat ws c₁).length + m + m - 2 * m = (discLetters Cat ws c₁).length by omega]
      exact hpos
    obtain ⟨n0, hn0⟩ := hmir k hk (by omega) (by omega)
    refine PL _ (.inr (.inr (.inr ⟨n0, ?_⟩)))
    rw [hL, ← hn0]; omega
  · -- the item lies in `c₂`
    have hT0 : c₁ ++ c₂ = (c₁ ++ c₃) ++ x :: Q := by rw [h3]; simp
    have hold := hc (c₁ ++ c₃) x Q hT0 k hk
    have hlen : (discLetters Cat ws (c₁ ++ Item.node p false :: Item.node p true :: c₃)).length =
        (discLetters Cat ws c₁).length + 2 * m + (discLetters Cat ws c₃).length := by
      rw [show c₁ ++ Item.node p false :: Item.node p true :: c₃ =
          c₁ ++ [Item.node p false] ++ [Item.node p true] ++ c₃ by simp,
        discLetters_append, discLetters_append, discLetters_append, List.length_append, List.length_append,
        List.length_append, e1, e2]; omega
    rw [discLetters_append, List.length_append] at hold
    refine PL _ (.inr (.inl ⟨?_, ?_⟩))
    · rw [hlen, hL]; omega
    · rw [hlen, hL]
      rw [show (discLetters Cat ws c₁).length + 2 * m + (discLetters Cat ws c₃).length +
        (Cat.flatW ((x.word ws).take k)).length - 2 * m = (discLetters Cat ws c₁).length +
        (discLetters Cat ws c₃).length + (Cat.flatW ((x.word ws).take k)).length by omega]
      exact hold

/-! ## Locating a prefix of the word of a list of items -/

/-- **A prefix of the word of a list of items** is the whole word, or the words of some items followed by a prefix
of the word of the next item. -/
theorem locate_prefix : ∀ (T : List Item) (U V : Word), itemsWord ws T = U ++ V →
    U = itemsWord ws T ∨ ∃ Pf x Q k, T = Pf ++ x :: Q ∧ U = itemsWord ws Pf ++ (x.word ws).take k
  | [], U, V, h => by
      left
      simp only [itemsWord, List.flatMap_nil] at h ⊢
      exact (List.append_eq_nil_iff.mp h.symm).1
  | x :: T, U, V, h => by
      have hx : itemsWord ws (x :: T) = x.word ws ++ itemsWord ws T := by simp [itemsWord]
      rw [hx] at h
      rcases List.append_eq_append_iff.mp h.symm with ⟨a', h1, -⟩ | ⟨c', h1, h2⟩
      · right
        refine ⟨[], x, T, U.length, rfl, ?_⟩
        rw [h1]; simp [itemsWord]
      · rcases locate_prefix T c' V h2 with h3 | ⟨Pf, y, Q, k, h3, h4⟩
        · left; rw [hx, h1, h3]
        · right
          refine ⟨x :: Pf, y, Q, k, by rw [h3]; rfl, ?_⟩
          rw [h1, h4]; simp [itemsWord]

/-- **A regrouping keeps a disc whose cuts are open**: every gap of the target of the identities is a cut inside an
item of the target of the first node at a requested offset, or the end of the front. -/
theorem gapsOK_of_cutsOpen (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a) {Off : ℕ → Prop}
    {Δ : Disc Letter (Piece P)} {Ta Tb : List Item} (hW : itemsWord ws Tb = itemsWord ws Ta)
    (hinA : ∀ it ∈ Ta, it.InProgram ws) (hinB : ∀ it ∈ Tb, it.InProgram ws)
    (hf : Disc.front (plusKinds Cat ws) Δ = discLetters Cat ws Ta) (hc : CutsOpen Cat ws Off Δ Ta)
    (hOff : ∀ n n', Off ((discLetters Cat ws (Tb.take n)).length - (discLetters Cat ws (Ta.take n')).length)) :
    GapsOK Cat ws Δ Tb := by
  intro c₁ c₂ hT
  have hin1 : ∀ it ∈ c₁, it.InProgram ws := fun it hit => hinB it (by rw [hT]; exact List.mem_append_left _ hit)
  have hU : itemsWord ws Ta = itemsWord ws c₁ ++ itemsWord ws c₂ := by rw [← hW, hT]; simp [itemsWord]
  have hd1 : discLetters Cat ws c₁ = Cat.flatW (itemsWord ws c₁) := pws_ports h hwl _ hin1
  rcases locate_prefix Ta _ _ hU with e | ⟨Pf, x, Q, k, hTa, e⟩
  · refine Disc.placeable_end _ _ _ ?_
    rw [hf, hd1, e, discLetters, pws_ports h hwl _ hinA]
  · have hinP : ∀ it ∈ Pf, it.InProgram ws := fun it hit => hinA it (by rw [hTa]; exact List.mem_append_left _ hit)
    have hpos : (discLetters Cat ws c₁).length =
        (discLetters Cat ws Pf).length + (Cat.flatW ((x.word ws).take k)).length := by
      rw [hd1, e, flatW_append, List.length_append, discLetters, pws_ports h hwl _ hinP]
    have h1 : Tb.take c₁.length = c₁ := by rw [hT, List.take_left]
    have h2 : Ta.take Pf.length = Pf := by rw [hTa, List.take_left]
    have ho := hOff c₁.length Pf.length
    rw [h1, h2, hpos, Nat.add_sub_cancel_left] at ho
    rw [hpos]
    exact hc Pf x Q hTa k ho

/-- **The cuts of a disc that admits a cup at every requested letter boundary of the word of a list of items are
open**, when every gap of the list moved by a requested offset is requested. -/
theorem cutsOpen_of_placeAt (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a) {Off : ℕ → Prop}
    {Δ : Disc Letter (Piece P)} {W : Word} {G : List ℕ}
    (hΔ : ∀ g ∈ G, ∀ k, g = (Cat.flatW (W.take k)).length → Disc.Placeable (plusKinds Cat ws) Δ g)
    {T : List Item} (hT : itemsWord ws T = W) (hin : ∀ it ∈ T, it.InProgram ws)
    (hgap : ∀ n, ∀ o, Off o → (discLetters Cat ws (T.take n)).length + o ∈ G) :
    CutsOpen Cat ws Off Δ T := by
  intro Pf x Q hTe k hk
  have hinP : ∀ it ∈ Pf, it.InProgram ws := fun it hit => hin it (by rw [hTe]; exact List.mem_append_left _ hit)
  have h2 : T.take Pf.length = Pf := by rw [hTe, List.take_left]
  have hg := hgap Pf.length _ hk
  rw [h2] at hg
  have e3 : (x.word ws ++ itemsWord ws Q).take (min k (x.word ws).length) = (x.word ws).take k := by
    rw [List.take_append_of_le_length (Nat.min_le_right _ _)]
    rcases le_total k (x.word ws).length with hk' | hk'
    · rw [Nat.min_eq_left hk']
    · rw [Nat.min_eq_right hk', List.take_length, List.take_of_length_le hk']
  refine hΔ _ hg ((itemsWord ws Pf).length + min k (x.word ws).length) ?_
  rw [← hT, hTe, show itemsWord ws (Pf ++ x :: Q) = itemsWord ws Pf ++ (x.word ws ++ itemsWord ws Q) by
    simp [itemsWord], take_append_len rfl, e3, flatW_append, List.length_append, discLetters,
    pws_ports h hwl _ hinP]

/-! ## On the record -/

section Record

variable {K : RecordKit} (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The requested offsets**: the differences of two gaps of the targets of the composites. -/
def Record.gapOff (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (o : ℕ) : Prop :=
  ∃ b ∈ Record.gapBase Cat K r, ∃ c ∈ Record.gapBase Cat K r, o = b - c

theorem zero_mem_gapBase {r : Record} {x : ℕ} (hx : x ∈ Record.gapBase Cat K r) : 0 ∈ Record.gapBase Cat K r := by
  unfold Record.gapBase at hx ⊢
  obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hx
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  revert hm
  split
  · next a b _ =>
    intro hm
    have key : ∀ j, x ∈ Record.itemGaps Cat K r j → 0 ∈ Record.itemGaps Cat K r j := by
      intro j hj
      unfold Record.itemGaps at hj ⊢
      revert hj
      split
      · next T _ =>
        intro _
        exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by simp [discLetters, PlusCatalogue.ports,
          PlusCatalogue.pws]⟩
      · simp
    rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_append_left _ (key a hm)
    · exact List.mem_append_right _ (key b hm)
  · simp

/-- **A requested offset is kept open.** -/
theorem gapOff_mem_gapPlan {r : Record} {o : ℕ} (h : Record.gapOff Cat K r o) : o ∈ Record.gapPlan Cat K r := by
  obtain ⟨b, hb, c, hc, rfl⟩ := h
  simpa using shift_mem_gapPlan (zero_mem_gapBase hb) hb hc

/-- **A cup placed after a node keeps the cuts of its disc open** (Section 14.10, 'A cup in a front'). -/
theorem cutsOpen_placeCup {m : ℕ} {r : Record} (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    {j p a i : ℕ} (hj : j < r.exprs.length) (hn : r.exprs[j] = .placeCup p a i) (haj : a < j)
    {Sa Ta Sj Tj : List Item} (hla : r.exprLegs K a = some (Sa, Ta)) (hlj : r.exprLegs K j = some (Sj, Tj))
    {Δ : Disc Letter (Piece P)} (hΔ : (Record.partsAt Cat leg K r a).disc = some Δ)
    (hc : CutsOpen Cat r.program (Record.gapOff Cat K r) Δ Ta) :
    ∃ Δ', (Record.partsAt Cat leg K r j).disc = some Δ' ∧
      CutsOpen Cat r.program (Record.gapOff Cat K r) Δ' Tj := by
  have hL := exprLegs_eq K r j hj
  rw [hlj, hn] at hL
  simp only [ENode.legs, if_pos haj, hla, Option.bind_some] at hL
  rcases hcs : splitItems r.program i Ta with _ | c
  · rw [hcs] at hL; simp at hL
  rw [hcs] at hL
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hL
  obtain ⟨hsplit, -⟩ := splitItems_spec r.program i Ta c hcs
  have hTj : Tj = c.1 ++ Item.node p false :: Item.node p true :: c.2 := by
    rw [hL.2]; simp
  obtain ⟨Sa', Ta', hla', -, -, hina⟩ := H.typed a (by omega)
  rw [hla] at hla'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hla')
  obtain ⟨v1, -, f1, pl1⟩ := (parts_ok H hnc a (by omega) _ _ hla).1 Δ hΔ
  have hpos := pl1 c.1 c.2 hsplit
  have hp : p < r.program.length := by
    have := H.below _ (List.getElem_mem hj); rw [hn] at this; exact this
  have e1 : discLetters Cat r.program [Item.node p false] = Cat.flatW (r.program.word p) :=
    by rw [discLetters_single H.pieces H.laws.dims.wl (show (Item.node p false).InProgram r.program from hp)]; rfl
  have hX : ∀ w ∈ Cat.flatW (r.program.word p), ¬ (plusKinds Cat r.program).colour w := by
    intro w hw
    refine hnc j Sj Tj hlj w ?_
    rw [discLetters_append, hTj, show c.1 ++ Item.node p false :: Item.node p true :: c.2 =
      c.1 ++ [Item.node p false] ++ ([Item.node p true] ++ c.2) by simp, discLetters_append, discLetters_append, e1]
    simp [hw]
  refine ⟨Δ.insertCups (plusKinds Cat r.program) (discLetters Cat r.program c.1).length
    (cupBlocks Cat r.program p (Record.gapPlan Cat K r)), ?_, ?_⟩
  · rw [partsAt_eq Cat leg K r j hj, hn]
    have hlegs : (r.exprLegs K a).bind (fun la => splitItems r.program i la.2) = some c := by rw [hla]; exact hcs
    simp only [nodeParts, if_pos haj, hlegs, hΔ, Option.map_some]
  · rw [hTj]
    rw [hsplit] at hc hina f1
    exact cutsOpen_insertCups H.pieces H.laws.dims.wl H.back (fun o ho => gapOff_mem_gapPlan ho) hp
      (fun it hit => hina it (List.mem_append_right _ hit)) v1 f1 hpos hX hc

/-- **The cuts of the disc kept by a regrouping of a detached tree are open**: the disc admits a cup at every
requested letter boundary of the word of the target of the composite. -/
theorem cutsOpen_regroup {m : ℕ} {r : Record} (H : ValueHyps Cat dimE K wk m leg r) {e a b : ℕ}
    (he : e < r.exprs.length) (hn : r.exprs[e] = .mcomp a b) (hae : a < e) (hbe : b < e)
    {Sa Ta Sb Tb Se Te : List Item} (hla : r.exprLegs K a = some (Sa, Ta)) (hlb : r.exprLegs K b = some (Sb, Tb))
    (hle : r.exprLegs K e = some (Se, Te)) (hid : itemsWord r.program Tb = itemsWord r.program Sb)
    {Δ : Disc Letter (Piece P)}
    (hΔ : ∀ g ∈ Record.gapPlan Cat K r, ∀ k, g = (Cat.flatW ((itemsWord r.program Ta).take k)).length →
      Disc.Placeable (plusKinds Cat r.program) Δ g) :
    CutsOpen Cat r.program (Record.gapOff Cat K r) Δ Te := by
  have hL := exprLegs_eq K r e he
  rw [hle, hn] at hL
  simp only [ENode.legs, if_pos hae, if_pos hbe, hla, hlb, Option.bind_some] at hL
  split_ifs at hL with hw
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hL).symm
  obtain ⟨Se', Te', hle', -, -, hine⟩ := H.typed e he
  rw [hle] at hle'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hle')
  refine cutsOpen_of_placeAt H.pieces H.laws.dims.wl hΔ (by rw [hid, hw]) (fun it hit => hine it
    (List.mem_append_right _ hit)) fun n o ho => ?_
  obtain ⟨b', hb', c', hc', rfl⟩ := ho
  rcases le_total n Tb.length with hn' | hn'
  · exact shift_mem_gapPlan ((itemGaps_sub_gapBase (Cat := Cat) he hn).2 _ (mem_itemGaps hlb hn')) hb' hc'
  · rw [List.take_of_length_le hn']
    have := (itemGaps_sub_gapBase (Cat := Cat) he hn).2 _ (mem_itemGaps hlb (le_refl Tb.length))
    rw [List.take_length] at this
    exact shift_mem_gapPlan this hb' hc'

/-- **A regrouping keeps a disc whose cuts are open** (Section 14.10, 'A cup in a front'): the second regrouping of
a box, after the cups of the removed crossings, keeps its disc. -/
theorem partsAt_regroup_open {m : ℕ} {r : Record} (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    {e a b : ℕ} (he : e < r.exprs.length) (hn : r.exprs[e] = .mcomp a b) (hae : a < e) (hbe : b < e)
    {Δ : Disc Letter (Piece P)} (ha : (Record.partsAt Cat leg K r a).disc = some Δ)
    {t : Term Letter (Piece P)} (hb : (Record.partsAt Cat leg K r b).port = some t) (ht : t.atoms = 0)
    {Sa Ta Sb Tb : List Item} (hla : r.exprLegs K a = some (Sa, Ta)) (hlb : r.exprLegs K b = some (Sb, Tb))
    (hs : (r.exprLegs K e).isSome) (hid : itemsWord r.program Tb = itemsWord r.program Sb)
    (hc : CutsOpen Cat r.program (Record.gapOff Cat K r) Δ Ta) :
    Record.partsAt Cat leg K r e = discParts Δ := by
  refine partsAt_mcomp_keep leg he hn hae hbe ha hb ht hlb ?_
  obtain ⟨Sa', Ta', hla', -, -, hina⟩ := H.typed a (by omega)
  rw [hla] at hla'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hla')
  obtain ⟨Sb', Tb', hlb', -, -, hinb⟩ := H.typed b (by omega)
  rw [hlb] at hlb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hlb')
  obtain ⟨-, -, f1, -⟩ := (parts_ok H hnc a (by omega) _ _ hla).1 Δ ha
  refine gapsOK_of_cutsOpen H.pieces H.laws.dims.wl (by rw [hid, exprLegs_mcomp_word he hn hae hbe hla hlb hs])
    (fun it hit => hina it (List.mem_append_right _ hit)) (fun it hit => hinb it (List.mem_append_right _ hit)) f1 hc
    fun n n' => ?_
  have gb : ∀ n, (discLetters Cat r.program (Tb.take n)).length ∈ Record.gapBase Cat K r := by
    intro n
    rcases le_total n Tb.length with h' | h'
    · exact (itemGaps_sub_gapBase he hn).2 _ (mem_itemGaps hlb h')
    · rw [List.take_of_length_le h']
      have := (itemGaps_sub_gapBase (Cat := Cat) he hn).2 _ (mem_itemGaps hlb (le_refl Tb.length))
      rwa [List.take_length] at this
  have ga : ∀ n, (discLetters Cat r.program (Ta.take n)).length ∈ Record.gapBase Cat K r := by
    intro n
    rcases le_total n Ta.length with h' | h'
    · exact (itemGaps_sub_gapBase he hn).1 _ (mem_itemGaps hla h')
    · rw [List.take_of_length_le h']
      have := (itemGaps_sub_gapBase (Cat := Cat) he hn).1 _ (mem_itemGaps hla (le_refl Ta.length))
      rwa [List.take_length] at this
  exact ⟨_, gb n, _, ga n', rfl⟩

end Record

end SymPlGH.Paper.Section14Composite
