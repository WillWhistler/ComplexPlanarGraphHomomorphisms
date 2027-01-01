module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergePlusCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergePay

/-!
# The shared leaves of the merge (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

A leaf of the old program is shared after the merge with the dead root closed exactly when it is shared at the
record before the merge with the program after it (`Record.mergeCloseRoot_shared_old`): the merge keeps the shared
leaves (`sharedLeaf_mergeOp_shape`), so does the close of a dead root (`sharedLeaf_rootCloseOp`), and so does the
growth of the program (`Record.ExtOK.shared`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **A leaf of the old program is shared after the merge with the dead root closed exactly when it is shared
before**, at the record before the merge with the program after it. -/
theorem Record.mergeCloseRoot_shared_old (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r₀ : Record} {i : ℕ} {vis : Bool}
    (hl : Cat.WordsListed r₀.program) (hold : Cat.OldWords r₀.program) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hS : StageInv K letters r₀) (hFs : r₀.FormsSound K Kt) (hsh : MergeContentShape r₀ i vis)
    (ht : MergeTreeShape r₀ i vis) (hSR : StageInv K letters (r₀.mergeCloseRoot ops i vis))
    (hcov : r₀.Covered Cat K) {q : ℕ} (hq : q < r₀.program.length) :
    Record.SharedLeaf K (r₀.mergeCloseRoot ops i vis) q ↔
      Record.SharedLeaf K ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) q := by
  have hext : r₀.Extends (r₀.mergeCloseRoot ops i vis) := (Record.nodeTagged_mergeCloseRoot_close Cat K ops hl hold hCat
    hK hS hFs hcov hsh hSR.typed).1
  have grow : Record.ProgGrow r₀ ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) :=
    ⟨hext.program, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r₀ ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) :=
    ⟨hCat, hNew, hK, hS.growInv, hcov, grow⟩
  rw [E.shared hq]
  by_cases hdead : ∃ ρ, r₀.mgRoot i vis = some ρ ∧ ((r₀.mgTreeX i).dropAt true (r₀.mgKzN i)).leaves = 0
  · obtain ⟨ρ, hρ, hd⟩ := hdead
    have hZ := Record.mergeCloseRoot_dead r₀ ops i vis hρ hd
    obtain ⟨g, -⟩ := Record.mergeOp_gstate hK hdim PL ops hrot M hbl hS hFs hsh
    obtain ⟨fm, hfr, -, -, -, -⟩ := Record.mergeOp_faceRot hK hdim PL ops M hbl hS hFs hsh
    obtain ⟨hIT, hsubr⟩ := Record.mergeOp_itemsOfTrees hK hdim PL ops M hbl hS hFs hsh ht
    obtain ⟨hTb, -, hkM, -⟩ := Record.mergeOp_stageTrees hK hdim PL ops M hbl hS hFs hsh ht
    obtain ⟨hvm, hvt⟩ := Record.mergeOp_vertex_kz hK hdim PL ops M hbl hS hFs hsh ht
    set Mr := r₀.mergeOp i vis ops with hMr
    set jB := (if r₀.faceIdx i < r₀.faceIdx (r₀.graph.mgKz i) then r₀.faceIdx (r₀.graph.mgKz i) - 1
      else r₀.faceIdx (r₀.graph.mgKz i)) with hjB
    set v := rankBelow (ubKeep r₀.graph i) (r₀.graph.mgKz i) with hv
    set ρ' : ℕ × ℕ × Bool := (ρ.1, ρ.2.1, r₀.itemInv ⟨ρ.1, some true, ρ.2.1⟩) with hρ'
    set pos := (itemsString r₀.program ((r₀.mgU i).map r₀.itemPair)).length with hpos
    have hlen : r₀.program.length ≤ Mr.program.length := by
      obtain ⟨more, hm⟩ := (mergeOp_extends K ops hS i vis).1
      rw [hm, List.length_append]; omega
    have hkeys : ((r₀.mgTreeX i).dropAt (r₀.mgRoot i vis).isSome (r₀.mgKzN i)).keys = [ρ.1] := by
      rw [hρ]; exact (ht.dead ρ hρ hd).1
    have hvk : ∀ w ∈ Mr.vertexTrees, w.1 = v → ∀ k ∈ w.2.keys, k = ρ'.1 := by
      intro w hw hw1 k hk'
      rw [hvt w hw hw1, hkeys] at hk'
      exact List.mem_singleton.mp hk'
    have hjBl : jB < Mr.faces.length := hfr.face
    have hrB := (Record.mergeOp_face_at hK hdim PL ops M hbl hS hFs hsh hjBl).1 rfl
    have hroot : rootItems (r₀.mgRoot i vis) = [(RItem.mk ρ.1 (some false) ρ.2.1)] := by rw [hρ]; rfl
    have hitem : (RItem.mk ρ.1 (some false) ρ.2.1) ∈ Mr.allItems := by
      refine mem_allItems_of_reading_mg (List.getElem_mem hjBl) ?_
      rw [hrB, hroot]; simp
    have hc : (ρ'.1, ρ'.2.1) ∈ Record.crossingItems Mr := by
      obtain ⟨u, hu, hiu⟩ := List.mem_flatMap.mp (hIT _ hitem)
      exact List.mem_flatMap.mpr ⟨u, hu, (RTree.ritems_node_mem u hiu).1 rfl⟩
    rw [hZ]
    exact (sharedLeaf_rootCloseOp K Mr jB pos v ρ' g.old.backward g.old.below hTb
      (fun it h => lt_of_lt_of_le (allItems_node_lt_mg hS it (hsubr it h)) hlen) hIT hvk hkM hc hfr.form
      (lt_of_lt_of_le hq hlen)).trans (sharedLeaf_mergeOp_shape K ops hS hFs hsh ht hq)
  · rw [Record.mergeCloseRoot_live r₀ ops i vis fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩]
    exact sharedLeaf_mergeOp_shape K ops hS hFs hsh ht hq

end SymPlGH.Paper.Section14Record
