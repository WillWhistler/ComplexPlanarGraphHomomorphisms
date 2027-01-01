module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassShared
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf

/-!
# The shared leaves along a pass by a new crossing (Theorem 14.10, `Clearing`; Lemma 14.40)

An old letter below the node of a piece, or below the string `Y` of the pieces, lies below the node of a moved item
(`passPiece_reach`, `passY_reach`). So the grown record has the shared leaves of the record before the pass among its
old nodes (`passGrown_shared`), and the record after the pass has those of the grown record (`passRec_shared_grown`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

section Fresh

variable (hS : StageInv K letters r) (hs : PassSpot r k) (hf : r.passFresh k = true)
include hS hs hf

/-- **A letter below the node of a piece lies below the node of a moved item.** -/
theorem passPiece_reach {p q : ℕ} (hp : p ∈ r.passPn k) {c : ℕ} {o : Bool}
    (hq : (r.passGrown k).program.getD q .empty = .letter c o) (hR : ProgReach (r.passGrown k).program p q) :
    ∃ it ∈ r.passMoved k, ProgReach (r.passGrown k).program it.node q := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  have hjp : j < (intervalPieces (r.passFz k)).length := by
    unfold Record.passPn at hj; rw [length_pieceNodes] at hj; exact hj
  have hy : ((pieceNodes r.program (intervalPieces (r.passFz k)))[j]'(by rw [length_pieceNodes]; exact hjp),
      (intervalPieces (r.passFz k))[j]) ∈
      (pieceNodes r.program (intervalPieces (r.passFz k))).zip (intervalPieces (r.passFz k)) := by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp [length_pieceNodes]; exact hjp, by simp⟩
  have hxall : ∀ x ∈ intervalPieces (r.passFz k),
      x ∈ (r.passMoved k).map (fun it => (it.node, Record.sideDual r it.key it.sideCode)) := fun x hx' => by
    rwa [passPieces_items hS hs] at hx'
  have hx := hxall _ (List.getElem_mem hjp)
  obtain ⟨it, hit, hxe⟩ := List.mem_map.mp hx
  have hnode : ((intervalPieces (r.passFz k))[j]).1 = it.node := by rw [← hxe]
  have hpj : (r.passPn k)[j] = (pieceNodes r.program (intervalPieces (r.passFz k)))[j]'(by
      rw [length_pieceNodes]; exact hjp) := rfl
  rw [hpj] at hR
  rcases pieceNodes_kinds r.program _ _ hy with ⟨-, he⟩ | ⟨-, -, hd⟩
  · simp only at he; rw [he, hnode] at hR; exact ⟨it, hit, hR⟩
  · have hd' : (r.passGrown k).program.getD
        ((pieceNodes r.program (intervalPieces (r.passFz k)))[j]'(by rw [length_pieceNodes]; exact hjp)) .empty =
          .dual it.node := by
      rw [passGrown_program_fresh hS hs hf]; simp only at hd; rw [hd, hnode]
    cases hR with
    | refl => rw [hq] at hd'; cases hd'
    | catL he _ => rw [hd'] at he; cases he
    | catR he _ => rw [hd'] at he; cases he
    | dual he hR' => rw [hd'] at he; cases he; exact ⟨it, hit, hR'⟩

/-- **A letter below the string of the pieces lies below the node of a moved item.** -/
theorem passY_reach {q : ℕ} {c : ℕ} {o : Bool} (hq : (r.passGrown k).program.getD q .empty = .letter c o)
    (hR : ProgReach (r.passGrown k).program (r.passNode k) q) :
    ∃ it ∈ r.passMoved k, ProgReach (r.passGrown k).program it.node q := by
  rw [passNode_fresh hS hs hf] at hR
  rcases writePieces_reach hs.pieces_ne ⟨[], by rw [passGrown_program_fresh hS hs hf, List.append_nil]⟩ q hR with
    ⟨a, b, hab⟩ | ⟨p, hp, hpR⟩
  · rw [hq] at hab; cases hab
  · exact passPiece_reach hS hs hf hp hq hpR

theorem passMoved_itemNode {it : RItem} (hit : it ∈ r.passMoved k) : it.node ∈ Record.itemNodes (r.passGrown k) :=
  mem_itemNodes.mpr (.inl (List.mem_map.mpr ⟨it, passMoved_mem_allItems hS hs hf hit, rfl⟩))

/-- **The record after the pass has the shared leaves of the grown record.** -/
theorem passRec_shared_grown (q : ℕ) : Record.SharedLeaf K (r.passRec k) q ↔ Record.SharedLeaf K (r.passGrown k) q := by
  have hallP : ∀ it ∈ r.allItems, it ∈ (r.passRec k).allItems := by
    intro it hit
    refine (passRec_allItems_perm hS hs).mem_iff.mpr (List.mem_append_left _ ?_)
    rw [← passRel_of_key_ne (κ := r.passKey k) (p' := r.passNode k) (allItems_key_ne hS hs hf hit)]
    exact List.mem_map_of_mem hit
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun P hP hR => h2 P ?_ hR⟩
    rw [mem_itemNodes] at hP ⊢
    rcases hP with hP | ⟨κ, hκ⟩ | ⟨κ, d, hκ⟩
    · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hP
      exact .inl (List.mem_map.mpr ⟨it, hallP it hit, rfl⟩)
    · exact .inr (.inl ⟨κ, (passRec_cross_fresh hS hs hf _).mpr (.inl hκ)⟩)
    · exact .inr (.inr ⟨κ, d, (passRec_reads_fresh hS hs hf _).mpr hκ⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun P hP hR => ?_⟩
    obtain ⟨c0, o0, hlet, -, -⟩ := h1
    have hletq : (r.passGrown k).program.getD q .empty = .letter c0 o0 := hlet
    have hY : ProgReach (r.passGrown k).program (r.passNode k) q → False := fun hR' => by
      obtain ⟨it, hit, hR''⟩ := passY_reach hS hs hf hletq hR'
      exact h2 _ (passMoved_itemNode hS hs hf hit) hR''
    rw [mem_itemNodes] at hP
    rcases hP with hP | ⟨κ, hκ⟩ | ⟨κ, d, hκ⟩
    · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hP
      rcases List.mem_append.mp ((passRec_allItems_perm hS hs).mem_iff.mp hit) with hit' | hit'
      · obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit'
        rw [passRel_of_key_ne (allItems_key_ne hS hs hf hit₀)] at hR
        exact h2 _ (mem_itemNodes.mpr (.inl (List.mem_map.mpr ⟨it₀, hit₀, rfl⟩))) hR
      · rw [if_pos hf] at hit'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit'
        rcases hit' with rfl | rfl <;> exact hY hR
    · rcases (passRec_cross_fresh hS hs hf _).mp hκ with hκ' | he
      · exact h2 P (mem_itemNodes.mpr (.inr (.inl ⟨κ, hκ'⟩))) hR
      · cases he; exact hY hR
    · exact h2 P (mem_itemNodes.mpr (.inr (.inr ⟨κ, d, (passRec_reads_fresh hS hs hf _).mp hκ⟩))) hR

/-- **The grown record has the shared leaves of the record before the pass among its old nodes.** -/
theorem passGrown_shared (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hcov : Record.Covered Cat K r) {q : ℕ} (hq : q < r.program.length) :
    Record.SharedLeaf K (r.passGrown k) q ↔ Record.SharedLeaf K r q := by
  obtain ⟨⟨more, hm⟩, -⟩ := passRec_extends hS hs
  have hgrow : Record.ProgGrow r (r.passGrownP k) := ⟨⟨more, hm⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r (r.passGrownP k) := ⟨hCat, hNew, hK, hS.growInv, hcov, hgrow⟩
  rw [← E.shared hq]
  constructor
  · rintro ⟨⟨c, o, hl, hb, hpf⟩, h2⟩
    refine ⟨⟨c, o, hl, hb, fun p hp => hpf p ?_⟩, h2⟩
    rw [passGrown_exprs]
    obtain ⟨-, ⟨new, hnew⟩⟩ := passRec_extends hS hs
    rw [hnew]
    exact List.mem_flatMap.mpr (by
      obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
      exact ⟨e, List.mem_append_left _ he, hpe⟩)
  · rintro ⟨⟨c, o, hl, hb, hpf⟩, h2⟩
    refine ⟨⟨c, o, hl, hb, fun p hp hR => ?_⟩, h2⟩
    have hletq : (r.passGrown k).program.getD q .empty = .letter c o := hl
    rw [passGrown_exprs, passRec_exprs hs.fz_ne, List.flatMap_append, List.flatMap_append] at hp
    simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact hpf p (by show p ∈ r.exprs.flatMap ENode.portRoots; exact hp) hR
    · obtain ⟨it, hit, hR'⟩ := passPiece_reach hS hs hf (cupChain_portRoots _ _ _ _ _ p hp) hletq hR
      exact h2 _ (passMoved_itemNode hS hs hf hit) hR'
    · obtain ⟨it, hit, hR'⟩ := passPiece_reach hS hs hf (cupChain_portRoots _ _ _ _ _ p hp) hletq hR
      exact h2 _ (passMoved_itemNode hS hs hf hit) hR'

end Fresh

end SymPlGH.Paper.Section14Record
