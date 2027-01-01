module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocksFacts
public import SymPlGH.Evaluation.Odd.Record.Bending

/-!
# The blocks of a tree state without grows

Lemma 15.18 and Theorem 15.20 (inside the perimeter every coupon is a state; its block
is the group of its external positions).

For a tree state built from states inserted in gaps, readers and juxtaposition
(`Bend.IsFlatTreeState`), the external positions of the vertices are the positions of its word,
each once, and the letter at an external output is the corresponding output letter of the
vertex's coupon.

* `stepVertices_insert`: a step through a coupon with empty input inserts a fresh vertex.
* `treeVertices_positions_flat`, `treeBlockList_positions_flat`, `treeVertices_letter_flat`.
* `treeSlots_flat`: the recorded reader slots lie below a bound kept by the reader slots and the slot actions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Bend

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}
variable (act : G → Fin n → ℕ → ℕ)

/-- A step through a coupon with empty input inserts a fresh vertex in the gap. -/
theorem stepVertices_insert (vs : List (TreeVertex S G)) (g₃ : G) {l r : List (Fin n)}
    (k : Fin S.coupons) (hk : S.input k = [])
    (ℓ : Expr.Labels G readers (Expr.tensor (Expr.tensor (Expr.id l) (Expr.coupon k)) (Expr.id r))) :
    stepVertices act vs g₃ (Expr.tensor (Expr.tensor (Expr.id l) (Expr.coupon k)) (Expr.id r)) ℓ =
      (vs.map fun x => (x.transportBefore act l.length ℓ.2.1.2.2).movePositions
          fun q => if l.length ≤ q then q + (S.output k).length else q) ++
        [freshVertex k [g₃, ℓ.1, ℓ.2.1.1, ℓ.2.1.2.1, ℓ.2.2, ℓ.2.1.2.2] l.length (S.output k).length] := by
  simp only [stepVertices, hk, ↓reduceIte]

/-- Inserting moves all positions. -/
theorem allPositions_insert (vs : List (TreeVertex S G)) (L : ℕ) (g : G) (f : ℕ → ℕ) :
    allPositions (vs.map fun x => (x.transportBefore act L g).movePositions f) =
      (allPositions vs).map f := by
  simp only [allPositions, List.flatMap_map, positions_movePositions, positions_transportBefore,
    List.map_flatMap]

open List in
/-- Inserting a block of positions permutes the full position range. -/
theorem treeBlocks_insert_perm (L R m : ℕ) (P : List ℕ) (hP : P.Perm (range (L + R))) :
    (P.map (fun q => if L ≤ q then q + m else q) ++ range' L m).Perm (range (L + m + R)) := by
  have h2 : (range (L + R)).map (fun q => if L ≤ q then q + m else q) =
      range' 0 L ++ range' (L + m) R := by
    rw [range_eq_range', ← range'_append_1 (s := 0) (m := L) (n := R), map_append,
      treeBlocks_map_range'_eq 0 0 L _ (fun i hi => by split_ifs <;> omega), Nat.zero_add,
      treeBlocks_map_range'_eq L (L + m) R _ (fun i hi => by split_ifs <;> omega)]
  have h3 := (hP.map (fun q => if L ≤ q then q + m else q)).append_right (range' L m)
  rw [h2] at h3
  refine h3.trans ?_
  rw [append_assoc, range_eq_range', show L + m + R = L + (m + R) by omega,
    ← range'_append_1 (s := 0) (m := L) (n := m + R), Nat.zero_add,
    ← range'_append_1 (s := L) (m := m) (n := R)]
  exact (perm_append_left_iff _).mpr perm_append_comm

/-- **The external positions of a tree state without grows are the positions of its word, each
once.** -/
theorem treeVertices_positions_flat {w : List (Fin n)} {t : Expr S [] w} (ht : IsFlatTreeState t) :
    ∀ ℓ : Expr.Labels G readers t, (allPositions (treeVertices act t ℓ)).Perm (List.range w.length) := by
  induction ht with
  | state k h =>
    intro ℓ
    obtain ⟨ℓ₀, he⟩ := treeVertices_cast act h (Expr.coupon k) ℓ
    rw [he]
    simp [treeVertices, allPositions, positions_freshVertex, List.range_eq_range']
  | @insert l r s k h _ ih =>
    intro ℓ
    obtain ⟨ℓB, he⟩ := stepVertices_cast act (treeVertices act s ℓ.2.1) ℓ.1 h (Expr.coupon k) ℓ.2.2
    change (allPositions (stepVertices act (treeVertices act s ℓ.2.1) ℓ.1 _ ℓ.2.2)).Perm _
    rw [he, stepVertices_insert act _ _ k h]
    rw [allPositions_append, allPositions_insert act]
    have hlen : ((l ++ []) ++ r).length = l.length + r.length := by simp
    have hlen' : ((l ++ S.output k) ++ r).length = l.length + (S.output k).length + r.length := by
      simp; omega
    have h1 := ih ℓ.2.1
    rw [hlen] at h1
    rw [hlen', show ∀ lab : List G, allPositions
        [(freshVertex k lab l.length (S.output k).length : TreeVertex S G)] =
        List.range' l.length (S.output k).length from
      fun lab => by simp [allPositions, positions_freshVertex]]
    exact treeBlocks_insert_perm l.length r.length (S.output k).length _ h1
  | @read l r a s _ ih =>
    intro ℓ
    change (allPositions ((treeVertices act s ℓ.2.1).map fun x =>
      x.readAt l.length ℓ.2.2.2.1.2.2.2.val)).Perm _
    rw [allPositions_read]
    exact ih ℓ.2.1
  | @juxtapose w w' s s' _ _ ih ih' =>
    intro ℓ
    change (allPositions (treeVertices act s ℓ.2.1 ++ (treeVertices act s' ℓ.2.2).map fun x =>
      x.movePositions fun q => q + w.length)).Perm _
    rw [allPositions_append, allPositions_move, List.length_append, List.range_add]
    refine (ih ℓ.2.1).append ?_
    have h2 := (ih' ℓ.2.2).map (fun q => q + w.length)
    refine h2.trans (List.Perm.of_eq ?_)
    exact List.map_congr_left fun q _ => Nat.add_comm q w.length

/-- **The blocks of a tree state without grows partition its word** (Section 15). -/
theorem treeBlockList_positions_flat {m : ℕ} (blockIndex : TreeVertex S G → Fin m)
    {w : List (Fin n)} {t : Expr S [] w} (ht : IsFlatTreeState t) (ℓ : Expr.Labels G readers t) :
    (Overlap.positions (treeBlockList act blockIndex t ℓ)).Perm (List.range w.length) := by
  have e : Overlap.positions (treeBlockList act blockIndex t ℓ) = allPositions (treeVertices act t ℓ) := by
    simp [Overlap.positions, treeBlockList, allPositions, List.flatMap_map]
  rw [e]
  exact treeVertices_positions_flat act ht ℓ

/-- **The letter at an external output of a tree state without grows is the output letter of the
vertex's coupon.** -/
theorem treeVertices_letter_flat {w : List (Fin n)} {t : Expr S [] w} (ht : IsFlatTreeState t) :
    ∀ (ℓ : Expr.Labels G readers t), ∀ x ∈ treeVertices act t ℓ, ∀ (j p : ℕ) (rs : List ℕ),
      x.outputs[j]? = some (some (p, rs)) → w[p]? = (S.output x.coupon)[j]? := by
  induction ht with
  | state k h =>
    intro ℓ x hx j p rs hj
    obtain ⟨ℓ₀, he⟩ := treeVertices_cast act h (Expr.coupon k) ℓ
    rw [he] at hx
    simp only [treeVertices, List.mem_singleton] at hx
    subst hx
    rw [outputs_freshVertex] at hj
    split_ifs at hj with hjm
    simp only [Option.some.injEq, Prod.mk.injEq] at hj
    obtain ⟨rfl, -⟩ := hj
    simp [freshVertex]
  | @insert l r s k h hs ih =>
    intro ℓ x hx j p rs hj
    obtain ⟨ℓB, he⟩ := stepVertices_cast act (treeVertices act s ℓ.2.1) ℓ.1 h (Expr.coupon k) ℓ.2.2
    change x ∈ stepVertices act (treeVertices act s ℓ.2.1) ℓ.1 _ ℓ.2.2 at hx
    rw [he, stepVertices_insert act _ _ k h] at hx
    rw [List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨x₀, hx₀, rfl⟩ | rfl
    · rw [outputs_movePositions] at hj
      cases hq₁ : (x₀.transportBefore act l.length ℓB.2.1.2.2).outputs[j]? with
      | none => simp [hq₁] at hj
      | some o =>
        cases o with
        | none => simp [hq₁] at hj
        | some y =>
          obtain ⟨q, rs₁⟩ := y
          obtain ⟨rs₀, hq⟩ := outputs_transportBefore act l.length ℓB.2.1.2.2 x₀ hq₁
          have hp : (if l.length ≤ q then q + (S.output k).length else q) = p := by
            simp only [hq₁, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
            exact hj.1
          have hlet := ih ℓ.2.1 x₀ hx₀ j q rs₀ hq
          have hqlt : q < l.length + r.length := by
            have := (treeVertices_positions_flat act hs ℓ.2.1).subset (mem_allPositions_of hx₀ hq)
            simp at this
            omega
          rw [← hp]
          change ((l ++ S.output k) ++ r)[_]? = (S.output x₀.coupon)[j]?
          rw [← hlet]
          by_cases hlq : l.length ≤ q
          · simp only [hlq, ite_true]
            rw [List.getElem?_append_right (show (l ++ S.output k).length ≤
                q + (S.output k).length by simp; omega),
              List.getElem?_append_right (show (l ++ []).length ≤ q by simp; omega)]
            congr 1
            simp
            omega
          · simp only [hlq, ite_false]
            have hql : q < l.length := by omega
            rw [List.getElem?_append_left (show q < (l ++ S.output k).length by simp; omega),
              List.getElem?_append_left hql,
              List.getElem?_append_left (show q < (l ++ []).length by simp; omega),
              List.getElem?_append_left hql]
    · rw [outputs_freshVertex] at hj
      split_ifs at hj with hjm
      simp only [Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, -⟩ := hj
      change ((l ++ S.output k) ++ r)[l.length + j]? = (S.output k)[j]?
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
      simp
  | @read l r a s hs ih =>
    intro ℓ x hx j p rs hj
    change x ∈ (treeVertices act s ℓ.2.1).map (fun x => x.readAt l.length ℓ.2.2.2.1.2.2.2.val) at hx
    rw [List.mem_map] at hx
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    rw [outputs_readAt] at hj
    cases hq : x₀.outputs[j]? with
    | none => simp [hq] at hj
    | some o =>
      cases o with
      | none => simp [hq] at hj
      | some y =>
        obtain ⟨q, rs₀⟩ := y
        simp only [hq, Option.map_some] at hj
        have hpq : p = q := by
          split_ifs at hj <;> simp only [Option.some.injEq, Prod.mk.injEq] at hj <;> exact hj.1.symm
        subst hpq
        exact ih ℓ.2.1 x₀ hx₀ j p rs₀ hq
  | @juxtapose w w' s s' hs hs' ih ih' =>
    intro ℓ x hx j p rs hj
    change x ∈ treeVertices act s ℓ.2.1 ++ (treeVertices act s' ℓ.2.2).map (fun x =>
      x.movePositions fun q => q + w.length) at hx
    rw [List.mem_append, List.mem_map] at hx
    rcases hx with hx | ⟨x₀, hx₀, rfl⟩
    · have hplt : p < w.length := by
        have := (treeVertices_positions_flat act hs ℓ.2.1).subset (mem_allPositions_of hx hj)
        simpa using this
      rw [List.getElem?_append_left hplt]
      exact ih ℓ.2.1 x hx j p rs hj
    · rw [outputs_movePositions] at hj
      cases hq : x₀.outputs[j]? with
      | none => simp [hq] at hj
      | some o =>
        cases o with
        | none => simp [hq] at hj
        | some y =>
          obtain ⟨q, rs₀⟩ := y
          simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
          obtain ⟨rfl, -⟩ := hj
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
          exact ih' ℓ.2.2 x₀ hx₀ j q rs₀ hq

/-- Every recorded reader slot of the vertices lies below `N`. -/
def SlotsBelow (N : ℕ) (vs : List (TreeVertex S G)) : Prop :=
  ∀ x ∈ vs, ∀ (j p : ℕ) (rs : List ℕ), x.outputs[j]? = some (some (p, rs)) → ∀ i ∈ rs, i < N

end SymPlGH.Evaluation.Odd.Record
