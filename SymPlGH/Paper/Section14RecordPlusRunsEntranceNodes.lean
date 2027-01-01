module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceStrands
public import SymPlGH.Paper.Section14RecordPlusRuns
public import SymPlGH.Paper.Section14RecordPlusWords
public import SymPlGH.Paper.Section14RecordPlusCloseNodes

/-!
# The strands of the expansions of the nodes of a content

The expansion with markers of a node of the expressions (`Record.nodeTagged`) has no source letters when the node is a
box on no source, a cup, a juxtaposition, a rotation or a closing of such nodes, or a fixed scalar times one: it is a
state, with the strands of `Section14RecordPlusRunsEntranceStrands`. A box is its coupon with a marker on each of its
legs: each marker is one strand, from its end to its target letter (`strands_box`). The identities on the ports of a
list of items are a piece of identities (`passPiece_idPorts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## Identities on ports -/

theorem passPiece_idPorts : ∀ (ps : List (ℕ × Bool)) (o : ℕ), PassPiece (Cat.plusProgram ws) (Cat.idPorts ws ps) o
  | [], o => passPiece_identity _ o
  | [p], o => passPiece_identity p o
  | p :: q :: ps, o => (passPiece_identity p o).tensor (passPiece_idPorts (q :: ps) _)

theorem length_tgtL_idPorts : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    (tgtL (Cat.plusProgram ws) (Cat.idPorts ws ps) o).length =
      (ps.map fun p => (portWordAt (Cat.plusProgram ws) p).length).sum
  | [], o => by
      simp [PlusCatalogue.idPorts, tgtL, runTgt, lettersAt, portWordAt, Cat.word_emptyAddr ws]
  | [p], o => by simp [PlusCatalogue.idPorts, tgtL, runTgt, lettersAt]
  | p :: q :: ps, o => by
      have ih := length_tgtL_idPorts (q :: ps) (o + 1)
      simp only [PlusCatalogue.idPorts] at ih ⊢
      rw [tgtL_tensor, List.length_append, show leafCount (CExpr.identity (S := P.R.signature) p) = 1 from rfl, ih]
      simp [tgtL, runTgt, lettersAt]

/-! ## A box with a marker on each leg -/

section Box

variable (i : ℕ)

/-- The markers on the legs of a word from the offset `off`, as the expansion writes them. -/
abbrev markersOn (off : ℕ) (v : Word) : CExpr P.R.signature := Cat.readsAt ws (Cat.legTag ws i 0) off v

variable {Cat ws}

theorem markersOn_cons (off : ℕ) (a : Letter) (v : Word) :
    markersOn Cat ws i off (a :: v) = .tensor (Cat.legTag ws i 0 off a) (markersOn Cat ws i (off + 1) v) := rfl

theorem leafCount_markersOn : ∀ (off : ℕ) (v : Word), leafCount (markersOn Cat ws i off v) = v.length + 1
  | _, [] => rfl
  | off, a :: v => by
      rw [markersOn_cons, leafCount, leafCount_markersOn (off + 1) v,
        show leafCount (Cat.legTag ws i 0 off a) = 1 from rfl]
      simp only [List.length_cons]; omega

/-- **The facts of the markers on a word**: their ends, their source and target letters, their letters, and each
marker joining its two letters. -/
theorem markersOn_facts (hE : portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false) = []) :
    ∀ (v : Word), (∀ a ∈ v, (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1) →
      ∀ (off ob : ℕ),
      endsAt (markersOn Cat ws i off v) ob = (List.range v.length).map (fun j => (ob + j, 0)) ∧
      srcLs (Cat.plusProgram ws) (markersOn Cat ws i off v) ob = (List.range v.length).map (fun j => (ob + j, 0)) ∧
      tgtL (Cat.plusProgram ws) (markersOn Cat ws i off v) ob = (List.range v.length).map (fun j => (ob + j, 1)) ∧
      (∀ x, LetterAt (Cat.plusProgram ws) (markersOn Cat ws i off v) ob x →
        ∃ j < v.length, x = (ob + j, 0) ∨ x = (ob + j, 1)) ∧
      (∀ j < v.length, LinkedAt (Cat.plusProgram ws) (markersOn Cat ws i off v) ob (ob + j, 0) (ob + j, 1))
  | [], _, off, ob => by
      refine ⟨by simp [markersOn, PlusCatalogue.readsAt, endsAt, leavesFrom], ?_, ?_, fun x hx => ?_,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · simp [markersOn, PlusCatalogue.readsAt, srcLs, runSrc, lettersAt, hE]
      · simp [markersOn, PlusCatalogue.readsAt, tgtL, runTgt, lettersAt, hE]
      · obtain ⟨e, he, -, hx⟩ := hx
        simp only [markersOn, PlusCatalogue.readsAt, leavesFrom, List.mem_singleton] at he
        subst he
        simp [runSrc, runTgt, lettersAt, hE] at hx
  | a :: v, hv, off, ob => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := markersOn_facts hE v (fun b hb => hv b (by simp [hb])) (off + 1) (ob + 1)
      have ha := hv a (by simp)
      have hlc : leafCount (Cat.legTag ws i 0 off a) = 1 := rfl
      have hrange : ∀ (f : ℕ → ℕ × ℕ), (List.range (v.length + 1)).map f = f 0 :: (List.range v.length).map
          (fun j => f (j + 1)) := by
        intro f; rw [List.range_succ_eq_map]; simp
      rw [markersOn_cons]
      refine ⟨?_, ?_, ?_, fun x hx => ?_, fun j hj => ?_⟩
      · rw [endsAt_tensor, hlc, h1, List.length_cons, hrange]
        simp [endsAt, leavesFrom, PlusCatalogue.legTag, Nat.add_assoc, Nat.add_comm 1]
      · simp only [srcLs, runSrc, List.map_append] at h2 ⊢
        rw [hlc, h2, List.length_cons, hrange]
        simp [PlusCatalogue.legTag, runSrc, lettersAt, ha, Nat.add_assoc, Nat.add_comm 1]
      · rw [tgtL_tensor, hlc, h3, List.length_cons, hrange]
        simp [PlusCatalogue.legTag, tgtL, runTgt, lettersAt, ha, Nat.add_assoc, Nat.add_comm 1]
      · rcases letterAt_tensor.mp hx with hx | hx
        · obtain ⟨e, he, -, hx⟩ := hx
          simp only [PlusCatalogue.legTag, leavesFrom, List.mem_singleton] at he
          subst he
          simp only [runSrc, runTgt, lettersAt, ha, List.map_map, List.mem_map, List.mem_range,
            Function.comp_def] at hx
          refine ⟨0, by simp, ?_⟩
          rcases hx with ⟨k, hk, hkx⟩ | ⟨k, hk, hkx⟩
          · obtain rfl : k = 0 := by omega
            left; rw [← hkx, Nat.add_zero]
          · obtain rfl : k = 0 := by omega
            right; rw [← hkx]; simp
        · rw [hlc] at hx
          obtain ⟨j, hj, h⟩ := h4 x hx
          refine ⟨j + 1, by simp; omega, ?_⟩
          rcases h with rfl | rfl
          · left; simp; omega
          · right; simp; omega
      · rcases j with _ | j
        · refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨false, Or.inl ?_⟩)
          simp only [PlusCatalogue.legTag, RunJoins, tableCont, ha]
          refine ⟨0, ?_, ?_, ?_, ?_⟩ <;> simp
        · have := (h5 j (by simp at hj; omega)).tensor_right (f := Cat.legTag ws i 0 off a)
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

/-- The pairing of a box whose markers start at the leaf `ob`: the end of the marker `j` and the target letter `j`. -/
def boxPi (ob : ℕ) : BPt → BPt
  | .e x => .t (x.1 - ob)
  | .t j => .e (ob + j, 0)

/-- **The strands of a box on no source letters**: each marker of a leg is one strand, from its end to the letter of
the target at that leg. -/
theorem strands_box (hE : portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false) = []) (v : Word)
    (hv : ∀ a ∈ v, (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1)
    (k : Fin P.R.signature.coupons) (hin : P.R.signature.input k = [])
    (hout : (P.R.signature.output k).length = v.length) (o : ℕ) :
    Strands (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i 0) k [] v) o (boxPi (o + 2)) := by
  set wsP := Cat.plusProgram ws
  set R := markersOn Cat ws i 0 v
  obtain ⟨h1, h2, h3, h4, h5⟩ := markersOn_facts i hE v hv 0 (o + 2)
  have hc : Cat.wrapOcc ws (Cat.legTag ws i 0) k [] v =
      .comp (.identity (Cat.emptyAddr ws, false)) (.comp (.occ k) R) := rfl
  rw [hc]
  have hlc1 : leafCount (CExpr.identity (S := P.R.signature) (Cat.emptyAddr ws, false)) = 1 := rfl
  have hlc2 : leafCount (CExpr.occ (S := P.R.signature) k) = 1 := rfl
  have hends : endsAt (.comp (.identity (Cat.emptyAddr ws, false)) (.comp (.occ k) R)) o =
      (List.range v.length).map (fun j => (o + 2 + j, 0)) := by
    rw [endsAt_comp, endsAt_comp, hlc1, hlc2, h1]; simp [endsAt, leavesFrom]
  have htgt : tgtL wsP (.comp (.identity (Cat.emptyAddr ws, false)) (.comp (.occ k) R)) o =
      (List.range v.length).map (fun j => (o + 2 + j, 1)) := by
    rw [tgtL_comp, tgtL_comp, hlc1, hlc2, h3]
  have hlen : (runTgt wsP (.comp (.identity (Cat.emptyAddr ws, false)) (.comp (.occ k) R)) o).length = v.length := by
    rw [← length_tgtL, htgt]; simp
  have hlift : ∀ {x y : ℕ × ℕ}, LinkedAt wsP R (o + 2) x y →
      LinkedAt wsP (.comp (.identity (Cat.emptyAddr ws, false)) (.comp (.occ k) R)) o x y := by
    intro x y h
    have := (h.comp_right (f := CExpr.occ k)).comp_right (f := CExpr.identity (Cat.emptyAddr ws, false))
    simpa [hlc1, hlc2, Nat.add_assoc] using this
  have hletT : ∀ j < v.length, (BPt.t j).letter wsP (.comp (.identity (Cat.emptyAddr ws, false)) (.comp (.occ k) R)) o =
      (o + 2 + j, 1) := by
    intro j hj
    simp only [BPt.letter, htgt]
    rw [List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
  have hvalid : ∀ u : BPt, u.Valid wsP (.comp (.identity (Cat.emptyAddr ws, false)) (.comp (.occ k) R)) o ↔
      (∃ j < v.length, u = .e (o + 2 + j, 0)) ∨ ∃ j < v.length, u = .t j := by
    intro u
    cases u with
    | e x =>
      simp only [BPt.Valid, hends, List.mem_map, List.mem_range, BPt.e.injEq, reduceCtorEq, exists_false,
        and_false, or_false]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    | t j =>
      simp only [BPt.Valid, hlen, BPt.t.injEq, reduceCtorEq, exists_false, and_false, false_or]
      constructor
      · intro h; exact ⟨j, h, rfl⟩
      · rintro ⟨j', hj, rfl⟩; exact hj
  refine ⟨by simp [runSrc, lettersAt, hE], fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
    fun x hx => ?_⟩
  · rcases (hvalid u).mp hu with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact (hvalid _).mpr (Or.inr ⟨j, hj, by simp [boxPi]⟩)
    · exact (hvalid _).mpr (Or.inl ⟨j, hj, rfl⟩)
  · rcases (hvalid u).mp hu with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · simp [boxPi]
    · simp [boxPi]
  · rcases (hvalid u).mp hu with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · simp [boxPi]
    · simp [boxPi]
  · rcases (hvalid u).mp hu with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · simp only [boxPi, show o + 2 + j - (o + 2) = j by omega]
      rw [hletT j hj]; exact hlift (h5 j hj)
    · simp only [boxPi]
      rw [hletT j hj]; exact (hlift (h5 j hj)).symm'
  · rcases letterAt_comp.mp hx with hx | hx
    · obtain ⟨e, he, -, hx⟩ := hx
      simp only [leavesFrom, List.mem_singleton] at he
      subst he
      simp [runSrc, runTgt, lettersAt, hE] at hx
    · rcases letterAt_comp.mp hx with hx | hx
      · -- a letter of the coupon: its target letter `j` is joined to the end of the marker `j`
        obtain ⟨e, he, h1', hx⟩ := hx
        simp only [leavesFrom, List.mem_singleton] at he
        subst he
        simp only [runSrc, hin, List.length_nil, lettersAt, List.range_zero, List.map_nil, List.not_mem_nil,
          false_or, runTgt, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        rw [hout] at hj
        refine ⟨.e (o + 2 + j, 0), (hvalid _).mpr (Or.inl ⟨j, hj, rfl⟩), ?_⟩
        have hR2 : srcLs wsP R (o + 1 + leafCount (CExpr.occ (S := P.R.signature) k)) =
            (List.range v.length).map (fun j => (o + 2 + j, 0)) := by rw [hlc2]; exact h2
        have hO : tgtL wsP (CExpr.occ (S := P.R.signature) k) (o + 1) =
            (List.range (P.R.signature.output k).length).map (fun j => (o + 1, 0 + j)) := by
          simp [tgtL, runTgt, hin]
        have hz := linkedAt_zipL (ws := wsP) (f := CExpr.occ k) (g := R) (o := o + 1) (k := j)
          (by rw [hO]; simp; omega) (by rw [hR2]; simpa using hj)
        rw [hO, hR2, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simpa using hj)] at hz
        simp only [List.getElem_map, List.getElem_range] at hz
        have := hz.comp_right (f := CExpr.identity (Cat.emptyAddr ws, false))
        simpa [hlc1, BPt.letter] using this
      · rw [hlc1, hlc2, show o + 1 + 1 = o + 2 by omega] at hx
        obtain ⟨j, hj, h | h⟩ := h4 x hx
        · subst h
          exact ⟨.e (o + 2 + j, 0), (hvalid _).mpr (Or.inl ⟨j, hj, rfl⟩), Relation.EqvGen.refl _⟩
        · subst h
          exact ⟨.t j, (hvalid _).mpr (Or.inr ⟨j, hj, rfl⟩), by rw [hletT j hj]; exact Relation.EqvGen.refl _⟩

end Box

/-! ## The nodes of a content -/

section Nodes

variable {Cat ws}
variable (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))

/-- The number of letters of the datum of the string of a list of items. -/
def flatLenItems (l : List Item) : ℕ := (Cat.flatW (itemsWord ws l)).length

theorem length_tgtL_idPorts_items (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) (o : ℕ) :
    (tgtL (Cat.plusProgram ws) (Cat.idPorts ws (Cat.ports ws l)) o).length = flatLenItems (Cat := Cat) (ws := ws) l := by
  rw [length_tgtL_idPorts, flatLenItems]
  have h := congrArg List.length (Cat.pw_ports ws l hl)
  rw [List.length_map] at h
  rw [← h]
  simp only [PlusCatalogue.pw, List.length_flatMap, portW, List.length_map]

theorem flatLenItems_append (a b : List Item) :
    flatLenItems (Cat := Cat) (ws := ws) (a ++ b) = flatLenItems (Cat := Cat) (ws := ws) a +
      flatLenItems (Cat := Cat) (ws := ws) b := by
  simp [flatLenItems, itemsWord, Cat.flatW_append]

theorem length_flatW_dualWord (w : Word) : (Cat.flatW (WordNode.dualWord w)).length = (Cat.flatW w).length := by
  rw [PlusCatalogue.flatW, Cat.flatMap_wl_dualWord]
  simp [PlusCatalogue.flatW, WordNode.dualWord]

theorem length_portWordAt_flatAddr {p : ℕ} (hp : p < ws.length) (b : Bool) :
    (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, b)).length = (Cat.flatW (ws.word p)).length := by
  cases b
  · simp [portWordAt, Cat.word_flatAddr ws p hp, PlusCatalogue.flatW]
  · simp [portWordAt, Cat.word_flatAddr ws p hp, PlusCatalogue.flatW, WordNode.dualWord]

theorem splitItems_parts' : ∀ (n : ℕ) (l : List Item) (c : List Item × List Item),
    splitItems ws n l = some c → c.1 ++ c.2 = l ∧ (itemsWord ws c.1).length = n
  | n, [], c, h => by
    unfold splitItems at h
    split_ifs at h with hn
    cases h
    exact ⟨rfl, by simp [itemsWord, hn]⟩
  | n, it :: l, c, h => by
    unfold splitItems at h
    split_ifs at h with h0 h1
    · cases h; exact ⟨rfl, by simp [itemsWord, h0]⟩
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨e1, e2⟩ := splitItems_parts' _ l p hp
      refine ⟨by simp [e1], ?_⟩
      simp only [itemsWord, List.flatMap_cons, List.length_append] at e2 ⊢
      rw [e2]
      omega

/-- **The expansion of a box on no source letters.** -/
theorem nodePlus_box (i t : ℕ) (g : List ℕ) (k : Fin P.R.signature.coupons)
    (hk : Cat.fixed t (legWord ws []) (legWord ws g) = some k) :
    Cat.nodePlus ws (Cat.legTag ws) K legs env i (.fixed t [] g) =
      some (Cat.wrapOcc ws (Cat.legTag ws i 0) k [] (Cat.flatW (legWord ws g))) := by
  simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, hk, Option.map_some]
  rfl

/-- **A box on no source letters is an anchored state.** -/
theorem aState_box (i t : ℕ) (g : List ℕ) (k : Fin P.R.signature.coupons)
    (hk : Cat.fixed t (legWord ws []) (legWord ws g) = some k) :
    AState (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i 0) k [] (Cat.flatW (legWord ws g)))
      (Cat.flatW (legWord ws g)).length := by
  obtain ⟨hin, hout⟩ := Cat.fixed_words t _ _ k hk
  have hE : portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false) = [] := by
    simp [portWordAt, Cat.word_emptyAddr ws]
  have hv : ∀ a ∈ Cat.flatW (legWord ws g), (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1 := by
    intro a ha
    have hal : a ∈ Cat.letters := by
      simp only [PlusCatalogue.flatW, List.mem_flatMap] at ha
      obtain ⟨b, -, hb⟩ := ha
      exact Cat.wl_listed b a hb
    simp [portWordAt, Cat.word_leafAddr ws a hal, WordNode.dualWord]
  have hin' : P.R.signature.input k = [] := by simp [hin, legWord]
  have hout' : (P.R.signature.output k).length = (Cat.flatW (legWord ws g)).length := by
    simp [hout, PlusCatalogue.flatW]
  intro o
  have hs := strands_box i hE _ hv k hin' hout' o
  refine ⟨?_, _, hs, fun j hj => ⟨_, rfl⟩⟩
  obtain ⟨-, -, h3, -, -⟩ := markersOn_facts i hE _ hv 0 (o + 2)
  have e : runTgt (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i 0) k [] (Cat.flatW (legWord ws g))) o =
      runTgt (Cat.plusProgram ws) (markersOn Cat ws i 0 (Cat.flatW (legWord ws g))) (o + 2) := rfl
  rw [e, ← length_tgtL, h3]; simp

theorem nodePlus_cup (i p : ℕ) :
    Cat.nodePlus ws (Cat.legTag ws) K legs env i (.cup p) = some (.cup (Cat.flatAddr ws p, false)) := rfl

theorem nodePlus_juxt (i a b : ℕ) {x y : CExpr P.R.signature} (hx : env a = some x) (hy : env b = some y) :
    Cat.nodePlus ws (Cat.legTag ws) K legs env i (.juxt a b) = some (.tensor x y) := by
  simp [PlusCatalogue.nodePlus, hx, hy]

theorem nodePlus_scalar (i c a : ℕ) : Cat.nodePlus ws (Cat.legTag ws) K legs env i (.scalar c a) = env a := rfl

/-- The rotated expansion of a state whose first item is the node `p`, read as `b`. -/
def rotExpr (x : CExpr P.R.signature) (p : ℕ) (b : Bool) (rest : List Item) : CExpr P.R.signature :=
  .comp (.cup (Cat.flatAddr ws p, !b)) (.comp (.tensor (.identity (Cat.flatAddr ws p, !b))
    (.tensor x (.identity (Cat.flatAddr ws p, b)))) (.tensor (.cap (Cat.flatAddr ws p, b))
      (Cat.idPorts ws (Cat.ports ws rest ++ [(Cat.flatAddr ws p, b)]))))

theorem nodePlus_rotate (i a : ℕ) {x : CExpr P.R.signature} {p : ℕ} {b : Bool} {rest : List Item}
    (hx : env a = some x) (hl : legs a = some ([], Item.node p b :: rest)) (hw : (ws.word p).length = 1) :
    Cat.nodePlus ws (Cat.legTag ws) K legs env i (.rotate a 1) = some (rotExpr (Cat := Cat) (ws := ws) x p b rest) := by
  have hiw : ((Item.node p b).word ws).length = 1 := by
    cases b <;> simp [Item.word, hw, WordNode.dualWord]
  have hsp : splitItems ws 1 (Item.node p b :: rest) = some ([Item.node p b], rest) := by
    rw [splitItems]
    simp only [one_ne_zero, if_false, hiw, le_refl, if_true, Nat.sub_self]
    cases rest <;> simp [splitItems]
  simp only [PlusCatalogue.nodePlus, hx, hl, Option.bind_some, hsp, Option.map_some]
  rfl

/-- **The rotation of an anchored state** by its first item, the node `p` of one letter. -/
theorem aState_rot {x : CExpr P.R.signature} {p : ℕ} {b : Bool} {rest : List Item}
    (hp : p < ws.length) (hrest : ∀ it ∈ rest, it.InProgram ws)
    (hx : AState (Cat.plusProgram ws) x (flatLenItems (Cat := Cat) (ws := ws) (Item.node p b :: rest))) :
    AState (Cat.plusProgram ws) (rotExpr (Cat := Cat) (ws := ws) x p b rest)
      (flatLenItems (Cat := Cat) (ws := ws) (Item.node p b :: rest)) := by
  have hL : ∀ b', (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, b')).length = (Cat.flatW (ws.word p)).length :=
    length_portWordAt_flatAddr hp
  have hm : flatLenItems (Cat := Cat) (ws := ws) (Item.node p b :: rest) =
      (Cat.flatW (ws.word p)).length + flatLenItems (Cat := Cat) (ws := ws) rest := by
    rw [show Item.node p b :: rest = [Item.node p b] ++ rest from rfl, flatLenItems_append]
    congr 1
    cases b <;> simp [flatLenItems, itemsWord, Item.word, length_flatW_dualWord]
  have hall : ∀ it ∈ rest ++ [Item.node p b], it.InProgram ws := by
    intro it hit
    rcases List.mem_append.mp hit with h | h
    · exact hrest it h
    · simp only [List.mem_singleton] at h; subst h; exact hp
  refine hx.rot (hL b) (hL (!b)) (by omega) (fun o => passPiece_idPorts Cat ws _ o) (fun o => ?_)
  have e : Cat.ports ws rest ++ [(Cat.flatAddr ws p, b)] = Cat.ports ws (rest ++ [Item.node p b]) := by
    simp [PlusCatalogue.ports, PlusCatalogue.itemPorts]
  have e1 : flatLenItems (Cat := Cat) (ws := ws) [Item.node p b] = (Cat.flatW (ws.word p)).length := by
    cases b <;> simp [flatLenItems, itemsWord, Item.word, length_flatW_dualWord]
  rw [e, length_tgtL_idPorts_items _ hall, flatLenItems_append, hm, e1]; omega

/-- The closed expansion of a state: identities on `c1`, the cap of the node `p` against its dual, identities on
`d2`. -/
def closeExpr (x : CExpr P.R.signature) (p : ℕ) (c1 d2 : List Item) : CExpr P.R.signature :=
  .comp x (.tensor (Cat.idPorts ws (Cat.ports ws c1)) (.tensor (.cap (Cat.flatAddr ws p, true))
    (Cat.idPorts ws (Cat.ports ws d2))))

theorem nodePlus_close (i a n p : ℕ) {x : CExpr P.R.signature} {la : List Item × List Item}
    {c d : List Item × List Item} (hx : env a = some x) (hl : legs a = some la)
    (hc : splitItems ws n la.2 = some c) (hd : splitItems ws (2 * (ws.word p).length) c.2 = some d) :
    Cat.nodePlus ws (Cat.legTag ws) K legs env i (.close a n p) =
      some (closeExpr (Cat := Cat) (ws := ws) x p c.1 d.2) := by
  simp only [PlusCatalogue.nodePlus, hx, hl, Option.bind_some, hc, hd, Option.map_some]
  rfl

/-- **A closing of an anchored state.** -/
theorem aState_close {x : CExpr P.R.signature} {p : ℕ} {c1 d1 d2 : List Item} (hp : p < ws.length)
    (hc1 : ∀ it ∈ c1, it.InProgram ws) (hd2 : ∀ it ∈ d2, it.InProgram ws)
    (hd1 : flatLenItems (Cat := Cat) (ws := ws) d1 = 2 * (Cat.flatW (ws.word p)).length)
    (hx : AState (Cat.plusProgram ws) x (flatLenItems (Cat := Cat) (ws := ws) (c1 ++ d1 ++ d2))) :
    AState (Cat.plusProgram ws) (closeExpr (Cat := Cat) (ws := ws) x p c1 d2)
      (flatLenItems (Cat := Cat) (ws := ws) c1 + flatLenItems (Cat := Cat) (ws := ws) d2) :=
  hx.glue (fun o => passPiece_idPorts Cat ws _ o) (fun o => passPiece_idPorts Cat ws _ o)
    (fun o => length_tgtL_idPorts_items _ hc1 o) (fun o => length_tgtL_idPorts_items _ hd2 o)
    (by rw [flatLenItems_append, flatLenItems_append, hd1, length_portWordAt_flatAddr hp])

/-- **A closing at the junction of an anchored state and the cup of the node `p'`**: the cap of the node `p` closes
the last letters of the state against the first port of the cup. -/
theorem aState_closeCup {x : CExpr P.R.signature} {p p' n : ℕ} {c1 d2 : List Item} (hp : p < ws.length)
    (hp' : p' < ws.length) (hc1 : ∀ it ∈ c1, it.InProgram ws) (hd2 : ∀ it ∈ d2, it.InProgram ws)
    (hpp : (Cat.flatW (ws.word p')).length = (Cat.flatW (ws.word p)).length)
    (hLn : (Cat.flatW (ws.word p)).length ≤ n)
    (hnc : flatLenItems (Cat := Cat) (ws := ws) c1 = n - (Cat.flatW (ws.word p)).length)
    (hnd : flatLenItems (Cat := Cat) (ws := ws) d2 = (Cat.flatW (ws.word p)).length)
    (hx : AState (Cat.plusProgram ws) x n) :
    AState (Cat.plusProgram ws) (closeExpr (Cat := Cat) (ws := ws) (.tensor x (.cup (Cat.flatAddr ws p', false))) p c1 d2)
      (n - (Cat.flatW (ws.word p)).length + (Cat.flatW (ws.word p)).length) :=
  hx.glueCup (by rw [length_portWordAt_flatAddr hp', hpp]) (length_portWordAt_flatAddr hp true) hLn
    (fun o => passPiece_idPorts Cat ws _ o) (fun o => passPiece_idPorts Cat ws _ o)
    (fun o => by rw [length_tgtL_idPorts_items _ hc1 o, hnc])
    (fun o => by rw [length_tgtL_idPorts_items _ hd2 o, hnd])

end Nodes

end SymPlGH.Paper.Section14Record
