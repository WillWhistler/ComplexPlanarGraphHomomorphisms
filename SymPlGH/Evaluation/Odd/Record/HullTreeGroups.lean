module

public import SymPlGH.Evaluation.Odd.Record.HullProduct
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocksFlat

/-!
# The groups of a tree state without grows are a built family

Theorem 15.20 (the groups of external positions of the individual vertices; the positions of a subtree are
consecutive).

The juxtaposition of two built families, the groups of the second moved by the length of the first, is built
(`Built.append`). The positions of the vertices of a tree state without grows (`Bend.IsFlatTreeState`) form a built
family on its word (`built_treeVertices`): a state is one group, a state inserted in a gap is a new group in that gap,
a reader keeps the positions, and juxtaposition concatenates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace HullProduct

/-- **The juxtaposition of two built families is built**, the groups of the second moved by the length of the
first. -/
theorem Built.append {n : ℕ} {ps : List (List ℕ)} (hB : Built n ps) :
    ∀ {n' : ℕ} {ps' : List (List ℕ)}, Built n' ps' → Built (n + n') (ps ++ ps'.map (List.map (· + n)))
  | _, _, .nil => by simpa using hB
  | _, _, .ins (n := n') (ps := ps') l m hl hB' => by
    have ih := Built.append hB hB'
    have h := Built.ins (n + l) m (by omega) ih
    have e1 : ps.map (List.map (gapMove (n + l) m)) = ps := by
      refine (List.map_congr_left fun q hq => ?_).trans (List.map_id _)
      refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
      have := hB.lt q hq x hx
      simp only [gapMove, id_eq]
      split_ifs <;> omega
    have e2 : (ps'.map (List.map (· + n))).map (List.map (gapMove (n + l) m)) =
        (ps'.map (List.map (gapMove l m))).map (List.map (· + n)) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun q _ => ?_
      simp only [Function.comp_apply, List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply, gapMove]
      split_ifs <;> omega
    have e3 : List.range' (n + l) m = (List.range' l m).map (· + n) := by
      rw [List.range'_eq_map_range, List.range'_eq_map_range, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply]
      omega
    rw [List.map_append, e1, e2, e3] at h
    rw [show n + (n' + m) = n + n' + m by omega, List.map_append, List.map_singleton, ← List.append_assoc]
    exact h

end HullProduct

open Bend HullProduct

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}
variable (act : G → Fin n → ℕ → ℕ)

/-- **The positions of the vertices of a tree state without grows are a built family on its word.** -/
theorem built_treeVertices {w : List (Fin n)} {t : Expr S [] w} (ht : IsFlatTreeState t) :
    ∀ ℓ : Expr.Labels G readers t, Built w.length ((treeVertices act t ℓ).map TreeVertex.positions) := by
  induction ht with
  | state k h =>
    intro ℓ
    obtain ⟨ℓ₀, he⟩ := treeVertices_cast act h (Expr.coupon k) ℓ
    rw [he]
    simp only [treeVertices, List.map_cons, List.map_nil, positions_freshVertex]
    have hb := Built.ins 0 (S.output k).length (le_refl 0) Built.nil
    simpa using hb
  | @insert l r s k h _ ih =>
    intro ℓ
    obtain ⟨ℓB, he⟩ := stepVertices_cast act (treeVertices act s ℓ.2.1) ℓ.1 h (Expr.coupon k) ℓ.2.2
    change Built _ ((stepVertices act (treeVertices act s ℓ.2.1) ℓ.1 _ ℓ.2.2).map TreeVertex.positions)
    rw [he, stepVertices_insert act _ _ k h, List.map_append, List.map_map, List.map_singleton,
      positions_freshVertex]
    have e : (TreeVertex.positions ∘ fun x : TreeVertex S G =>
        (x.transportBefore act l.length ℓB.2.1.2.2).movePositions
          fun q => if l.length ≤ q then q + (S.output k).length else q) =
        fun x => x.positions.map (gapMove l.length (S.output k).length) := by
      funext x
      simp only [Function.comp_apply, positions_movePositions, positions_transportBefore]
      rfl
    rw [e]
    have hl : l.length ≤ ((l ++ []) ++ r).length := by simp
    have h2 := Built.ins l.length (S.output k).length hl (ih ℓ.2.1)
    have hlen : ((l ++ S.output k) ++ r).length = ((l ++ []) ++ r).length + (S.output k).length := by
      simp only [List.length_append, List.length_nil]
      omega
    rw [hlen]
    simpa only [List.map_map, Function.comp_def] using h2
  | @read l r a s _ ih =>
    intro ℓ
    change Built _ (((treeVertices act s ℓ.2.1).map fun x =>
      x.readAt l.length ℓ.2.2.2.1.2.2.2.val).map TreeVertex.positions)
    rw [List.map_map]
    have e : (TreeVertex.positions ∘ fun x : TreeVertex S G => x.readAt l.length ℓ.2.2.2.1.2.2.2.val) =
        TreeVertex.positions := funext fun x => positions_readAt _ _ x
    rw [e]
    exact ih ℓ.2.1
  | @juxtapose w w' s s' _ _ ih ih' =>
    intro ℓ
    change Built (w ++ w').length ((treeVertices act s ℓ.2.1 ++ (treeVertices act s' ℓ.2.2).map fun x =>
      x.movePositions fun q => q + w.length).map TreeVertex.positions)
    rw [List.map_append, List.map_map, List.length_append]
    have e : (TreeVertex.positions ∘ fun x : TreeVertex S G => x.movePositions fun q => q + w.length) =
        fun x => x.positions.map (· + w.length) := funext fun x => positions_movePositions _ x
    rw [e]
    have hb := Built.append (ih ℓ.2.1) (ih' ℓ.2.2)
    simpa only [List.map_map, Function.comp_def] using hb

end SymPlGH.Evaluation.Odd.Record
