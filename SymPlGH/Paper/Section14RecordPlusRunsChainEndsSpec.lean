module

public import SymPlGH.Paper.Section14RecordPlusRunsChainInduction

/-!
# The ends of the ribbons of `D⁺` (Lemma 14.40, (R3); Lemma 14.47)

At a closed record, for a flattened node `X` of positive length the chain of the descending pass is its ribbon: one
path of adjacent occurrences through every occurrence of `X`, once each, with the ends of its pieces and a step at
each joint (`Record.ChainSpec`); `X` has a chain exactly when it has an occurrence. At a node of the program this is
`Record.chainEnds_spec`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-! ## The shape of the flattened program at the record -/

theorem childAt_of_slotOf {X i c : ℕ} (hi : i < Cat.n0 r.program)
    (h : (Record.slotOf Cat K r i c).map Prod.fst = some X) : childAt (Cat.flat r.program) i c = some X := by
  unfold Record.slotOf at h
  unfold childAt
  rw [tws_getD_flat Cat K r hi] at h
  cases hg : (Cat.flat r.program).getD i .empty with
  | cat a b =>
      rw [hg] at h
      rcases c with _ | _ | c
      · simpa using h
      · simpa using h
      · simp at h
  | dual a =>
      rw [hg] at h
      rcases c with _ | c
      · simpa using h
      · simp at h
  | empty => rw [hg] at h; simp at h
  | letter _ _ => rw [hg] at h; simp at h

theorem flatSlots_nodup (X : ℕ) : (Record.flatSlots Cat K r X).Nodup := by
  unfold Record.flatSlots
  refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
  · exact (List.Nodup.filter _ (by decide)).map fun a b h => by simpa using h
  · refine ((List.nodup_range).filter _).imp fun {i j} hij => ?_
    show List.Disjoint _ _
    rw [List.disjoint_left]
    intro x hx hx'
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨c', -, he⟩ := List.mem_map.mp hx'
    exact hij (Prod.mk.inj he).1.symm

theorem length_le_one_of {α : Type} : ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, a = b) → l.length ≤ 1
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: _, hn, h => by
      exfalso
      exact (List.nodup_cons.mp hn).1 (h a (by simp) b (by simp) ▸ List.mem_cons_self ..)

theorem flatSlots_le_one (hflat : Cat.FlatTops r.program) {X : ℕ} (hX : X < Cat.n0 r.program)
    (hL : 0 < Record.flen Cat K r X) (htop : ∀ q, Cat.flatAddr r.program q ≠ X) :
    (Record.flatSlots Cat K r X).length ≤ 1 := by
  refine length_le_one_of (flatSlots_nodup X) fun a ha b hb => ?_
  obtain ⟨a1, a2, a3⟩ := mem_flatSlots Cat K r ha
  obtain ⟨b1, b2, b3⟩ := mem_flatSlots Cat K r hb
  have hL' : 0 < ((Cat.flat r.program).word X).length := by
    rw [← tws_word_flat Cat K r hX]; exact hL
  obtain ⟨e1, e2⟩ := hflat.2.2 X hL' htop a.1 a.2 b.1 b.2 a1 a2 b1 b2 (childAt_of_slotOf a2 a3)
    (childAt_of_slotOf b2 b3)
  exact Prod.ext e1 e2

/-! ## Connectivity at the nodes of the program -/

theorem conn_top {root : ℕ} (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)
    {X : ℕ} (hX : X < Cat.n0 r.program) (hL : 0 < Record.flen Cat K r X) (htop : ∃ q, Cat.flatAddr r.program q = X)
    (hB : ∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) :
    Conn (Record.occAdj Cat K r X) (OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X) := by
  obtain ⟨q, rfl⟩ := htop
  have hq : q < r.program.length := hflat.2.1 q (by rw [← tws_word_flat Cat K r hX]; exact hL)
  by_cases hsh : Record.SharedLeaf K r q
  · obtain ⟨B, hB⟩ := hB
    exact absurd hB (Record.occAt_shared Cat K r hc hinv hq hsh hL B)
  · exact Record.occAdj_conn Cat K r hc hinv hq hsh hL

/-! ## The ribbon from the invariant -/

theorem chainOfF_srcs_mem {X : ℕ} {C : Chain} (h : Record.chainOfF Cat K r X = some C) {p : Piece}
    (hp : p ∈ C.1) {i c : ℕ} (hs : p.src = .slot i c) :
    (i, c) ∈ Record.flatSlots Cat K r X ∧ (Record.chainOfF Cat K r i).isSome := by
  have hm : PieceSrc.slot i c ∈ C.1.map Piece.src := List.mem_map.mpr ⟨p, hp, hs⟩
  rcases List.mem_append.mp ((chainOfF_srcs Cat K r h).subset hm) with h1 | h1
  · obtain ⟨B, -, hB⟩ := List.mem_map.mp h1; cases hB
  · obtain ⟨ic, hic, he⟩ := List.mem_map.mp h1
    cases he
    exact List.mem_filter.mp hic |>.imp id (by simp)

theorem flatMap_split2 {α β : Type} (f : α → List β) (L : List α) (k : ℕ) (hk : k + 1 < L.length) :
    L.flatMap f = (L.take k).flatMap f ++ (f L[k] ++ (f L[k + 1] ++ (L.drop (k + 2)).flatMap f)) := by
  have h := List.take_append_drop k L
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hk] at h
  calc L.flatMap f = (List.take k L ++ L[k] :: L[k + 1] :: List.drop (k + 1 + 1) L).flatMap f := by rw [h]
    _ = _ := by simp only [List.flatMap_append, List.flatMap_cons]

theorem chainSpec_of_inv (htr : Cat.TransColour) (hcov : r.Covered Cat K)
    {X : ℕ} (hX : X < Cat.n0 r.program) (hL : 0 < Record.flen Cat K r X)
    (hall : ∀ i, X < i → i < Cat.n0 r.program → 0 < Record.flen Cat K r i →
      Record.ChainInv (Cat := Cat) (K := K) (r := r) i)
    {C : Chain} (hC : Record.chainOfF Cat K r X = some C)
    (hI : SpliceInv (Record.occAdj Cat K r X) (Record.pieceBase Cat K r X)
      (OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X) [C]) :
    Record.ChainSpec Cat K r X C := by
  obtain ⟨hok, hnd, hcv⟩ := hI
  obtain ⟨⟨hh, hl, hch⟩, -⟩ := hok C (by simp)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hnd hcv
  have ends : ∀ p ∈ C.1, ∃ e : OccBlock × OccBlock, Record.pieceEnds Cat K r X p = some e ∧
      (piecePath (Record.pieceBase Cat K r X) p).head? = some e.1 ∧
      (piecePath (Record.pieceBase Cat K r X) p).getLast? = some e.2 := by
    intro p hp
    obtain ⟨src, fl⟩ := p
    cases src with
    | root B =>
        refine ⟨(B, B), ?_, ?_, ?_⟩ <;> cases fl <;> simp [Record.pieceEnds, piecePath, Record.pieceBase]
    | slot i c =>
        obtain ⟨hic, hlive⟩ := chainOfF_srcs_mem hC hp rfl
        obtain ⟨d, b, hsl, hs⟩ := slotAt_of_mem_flatSlots Cat K r hic
        obtain ⟨hXi, hlen⟩ := slotAt_len _ hs
        obtain ⟨-, hi, -⟩ := mem_flatSlots Cat K r hic
        have hLi : 0 < Record.flen Cat K r i := by simp only [Record.flen] at hL hlen ⊢; omega
        obtain ⟨Ci, hCi⟩ := Option.isSome_iff_exists.mp hlive
        obtain ⟨hoki, -, -⟩ := (hall i hXi hi hLi).1 Ci hCi
        obtain ⟨⟨hhi, hli, -⟩, -⟩ := hoki Ci (by simp)
        rw [← pathOf_eq Cat K r hCi] at hhi hli
        let sb := subBlock (Record.flen Cat K r i) d (Record.flen Cat K r X) b
        have hbase : Record.pieceBase Cat K r X (.slot i c) = (Record.pathOf Cat K r i).map sb := by
          simp only [Record.pieceBase, hsl]; rfl
        refine ⟨if fl then (sb Ci.2.2, sb Ci.2.1) else (sb Ci.2.1, sb Ci.2.2), ?_, ?_, ?_⟩
        · simp only [Record.pieceEnds, hCi, hsl, Option.bind_some, Option.map_some]
          cases fl <;> rfl
        · cases fl <;> simp [piecePath, hbase, List.head?_reverse, List.getLast?_map, List.head?_map, hhi, hli, sb]
        · cases fl <;> simp [piecePath, hbase, List.getLast?_reverse, List.getLast?_map, List.head?_map, hhi, hli, sb]
  refine ⟨⟨hh, hl, hch⟩, hnd, hcv, ends, ?_⟩
  intro k hk
  have hk0 : k < C.1.length := by omega
  obtain ⟨e, he, h1, h2⟩ := ends _ (List.getElem_mem hk0)
  obtain ⟨e', he', h1', h2'⟩ := ends _ (List.getElem_mem hk)
  have hpath : chainPath (Record.pieceBase Cat K r X) C =
      ((C.1.take k).flatMap (piecePath (Record.pieceBase Cat K r X)) ++
        piecePath (Record.pieceBase Cat K r X) C.1[k]) ++
      (piecePath (Record.pieceBase Cat K r X) C.1[k + 1] ++
        (C.1.drop (k + 2)).flatMap (piecePath (Record.pieceBase Cat K r X))) := by
    unfold chainPath
    rw [flatMap_split2 _ _ k hk]
    simp only [List.append_assoc]
  have hmem : ∀ x, x ∈ piecePath (Record.pieceBase Cat K r X) C.1[k] ∨
      x ∈ piecePath (Record.pieceBase Cat K r X) C.1[k + 1] →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X x := by
    intro x hx
    refine (hcv x).mpr ?_
    rw [hpath]
    rcases hx with hx | hx <;> simp [hx]
  have hchain := hch
  rw [hpath] at hchain
  have hj := (List.isChain_append.mp hchain).2.2 e.2 (by rw [List.getLast?_append, h2]; rfl) e'.1
    (by rw [List.head?_append, h1']; rfl)
  refine ⟨e, e', he, he', hmem _ (Or.inl (List.mem_of_getLast? h2)), hmem _ (Or.inr (List.mem_of_mem_head? h1')), hj⟩

/-- **The descending pass computes the ribbons**, given that the ports of `D⁺` enter the flattened program at the
addresses of the nodes. -/
theorem chainOfF_spec_of (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
    (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)
    (hroots : ∀ X < Cat.n0 r.program, 0 < Record.flen Cat K r X → (∀ q, Cat.flatAddr r.program q ≠ X) →
      Record.directRoots Cat K r X = [])
    {X : ℕ} (hX : X < Cat.n0 r.program) (hL : 0 < Record.flen Cat K r X) :
    (∀ C, Record.chainOfF Cat K r X = some C → Record.ChainSpec Cat K r X C) ∧
      ((∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) ↔ (Record.chainOfF Cat K r X).isSome) := by
  have hall := chainInv_all htr hcov (fun X hX hL htop hB => conn_top hc hinv hflat hX hL htop hB)
    (fun X hX hL htop => ⟨hroots X hX hL htop, flatSlots_le_one hflat hX hL htop⟩)
  have hX' := hall _ X le_rfl hX hL
  refine ⟨fun C hC => chainSpec_of_inv htr hcov hX hL
    (fun i _ hi hLi => hall _ i le_rfl hi hLi) hC (hX'.1 C hC), ⟨hX'.2, fun h => ?_⟩⟩
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨hok, -, hcv⟩ := hX'.1 C hC
  obtain ⟨⟨hh, -, -⟩, -⟩ := hok C (by simp)
  exact ⟨C.2.1, (hcv _).mpr (by simpa using List.mem_of_mem_head? hh)⟩

end SymPlGH.Paper.Section14Record
