module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocks
public import SymPlGH.Evaluation.Odd.Record.Entry
public import SymPlGH.Evaluation.Odd.Overlap.ProductOverlap

/-!
# The blocks of a tree state partition its word

See Section 15.

For a tree state the external positions of its vertices are the positions of its word, each once,
and the letter at an external output is the corresponding output letter of the vertex's coupon.
For a cap system the caps close the positions of its word, each once, and close the input letters
of their coupons.

* `treeBlockList_positions`, `treeVertices_letter`.
* `capBlockList_positions`, `capVertices_letter`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}
variable (act : G → Fin n → ℕ → ℕ)

/-- The vertices of a cast expression are those of the expression at some labels. -/
theorem treeVertices_cast {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ' : Expr.Labels G readers (h ▸ e)) :
    ∃ ℓ : Expr.Labels G readers e, treeVertices act (h ▸ e) ℓ' = treeVertices act e ℓ := by
  subst h
  exact ⟨ℓ', rfl⟩

/-- A step through a cast coupon is a step through the coupon at some labels. -/
theorem stepVertices_cast (vs : List (TreeVertex S G)) (g : G) {l r u u' v : List (Fin n)}
    (h : u = u') (X : Expr S u v)
    (ℓ' : Expr.Labels G readers (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X)) (Expr.id r))) :
    ∃ ℓ : Expr.Labels G readers (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)),
      stepVertices act vs g (Expr.tensor (Expr.tensor (Expr.id l) (h ▸ X)) (Expr.id r)) ℓ' =
        stepVertices act vs g (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r)) ℓ := by
  subst h
  exact ⟨ℓ', rfl⟩

/-- The external positions of a list of vertices. -/
def allPositions (vs : List (TreeVertex S G)) : List ℕ := vs.flatMap TreeVertex.positions

/-- Moving positions maps the positions. -/
theorem positions_movePositions (f : ℕ → ℕ) (x : TreeVertex S G) :
    (x.movePositions f).positions = x.positions.map f := by
  simp only [TreeVertex.movePositions, TreeVertex.positions]
  induction x.outputs with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | none => simpa using ih
    | some y => simpa using ih

/-- Reading at a position keeps the positions. -/
theorem positions_readAt (p i : ℕ) (x : TreeVertex S G) :
    (x.readAt p i).positions = x.positions := by
  simp only [TreeVertex.readAt, TreeVertex.positions]
  induction x.outputs with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | none => simpa using ih
    | some y =>
      by_cases hy : y.1 = p
      · simp [hy, ih]
      · simp [hy, ih]

/-- The first components of filtered indexed outputs are the filtered first components. -/
theorem filterMap_mapIdx_fst : ∀ (os : List (Option (ℕ × List ℕ)))
    (F : ℕ → ℕ × List ℕ → ℕ × List ℕ), (∀ j y, (F j y).1 = y.1) →
    (os.mapIdx fun j o => o.map (F j)).filterMap (fun o => o.map Prod.fst) =
      os.filterMap (fun o => o.map Prod.fst)
  | [], _, _ => rfl
  | o :: os, F, hF => by
    rw [List.mapIdx_cons, List.filterMap_cons, List.filterMap_cons,
      filterMap_mapIdx_fst os (fun j => F (j + 1)) (fun j y => hF (j + 1) y)]
    cases o with
    | none => rfl
    | some y => simp [hF]

/-- Transport before a position keeps the positions. -/
theorem positions_transportBefore (L : ℕ) (g : G) (x : TreeVertex S G) :
    (x.transportBefore act L g).positions = x.positions := by
  unfold TreeVertex.transportBefore TreeVertex.positions
  refine filterMap_mapIdx_fst _ _ fun j y => ?_
  split_ifs
  · cases (S.output x.coupon)[j]? <;> rfl
  · rfl

/-- Transport before a position keeps each filled output position, changing only its readers. -/
theorem outputs_transportBefore (L : ℕ) (g : G) (x : TreeVertex S G) {j p : ℕ} {rs : List ℕ}
    (h : (x.transportBefore act L g).outputs[j]? = some (some (p, rs))) :
    ∃ rs₀, x.outputs[j]? = some (some (p, rs₀)) := by
  simp only [TreeVertex.transportBefore, List.getElem?_mapIdx] at h
  cases hj : x.outputs[j]? with
  | none => simp [hj] at h
  | some o =>
    cases o with
    | none => simp [hj] at h
    | some y =>
      obtain ⟨q, rs₀⟩ := y
      refine ⟨rs₀, ?_⟩
      simp only [hj, Option.map_some, Option.some.injEq] at h
      have hq : q = p := by
        split_ifs at h
        · split at h <;> (simp only [Prod.mk.injEq] at h; exact h.1)
        · simp only [Prod.mk.injEq] at h; exact h.1
      rw [hq]

/-- The positions of a fresh vertex are the consecutive positions from `p`. -/
theorem positions_freshVertex (k : Fin S.coupons) (labels : List G) (p m : ℕ) :
    (freshVertex k labels p m : TreeVertex S G).positions = List.range' p m := by
  simp only [freshVertex, TreeVertex.positions, List.filterMap_map]
  rw [List.range'_eq_map_range]
  induction (List.range m) with
  | nil => rfl
  | cons j js _ => simp

section ListFacts

open List

/-- Mapping consecutive positions by a shift gives consecutive positions. -/
theorem treeBlocks_map_range'_eq (s t n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f (s + i) = t + i) :
    (List.range' s n).map f = List.range' t n := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [range'_succ, map_cons, range'_succ, show f s = t by simpa using hf 0 (by omega),
      ih (s + 1) (t + 1) (fun i hi => by rw [show s + 1 + i = s + (i + 1) by omega, hf (i + 1) (by omega)]; omega)]

end ListFacts

/-- All positions of a concatenation are the concatenation of all positions. -/
theorem allPositions_append (vs vs' : List (TreeVertex S G)) :
    allPositions (vs ++ vs') = allPositions vs ++ allPositions vs' := by
  simp [allPositions]

/-- All positions of moved vertices are the mapped positions. -/
theorem allPositions_move (vs : List (TreeVertex S G)) (f : ℕ → ℕ) :
    allPositions (vs.map fun x => x.movePositions f) = (allPositions vs).map f := by
  simp only [allPositions, List.flatMap_map, positions_movePositions, List.map_flatMap]

/-- Reading at a position keeps all positions. -/
theorem allPositions_read (vs : List (TreeVertex S G)) (p i : ℕ) :
    allPositions (vs.map fun x => x.readAt p i) = allPositions vs := by
  simp only [allPositions, List.flatMap_map, positions_readAt]

/-- A filled output position is a position of the vertex. -/
theorem mem_positions_of {x : TreeVertex S G} {j p : ℕ} {rs : List ℕ}
    (h : x.outputs[j]? = some (some (p, rs))) : p ∈ x.positions := by
  unfold TreeVertex.positions
  rw [List.mem_filterMap]
  exact ⟨some (p, rs), List.mem_of_getElem? h, rfl⟩

/-- A filled output position of a vertex is among all positions. -/
theorem mem_allPositions_of {vs : List (TreeVertex S G)} {x : TreeVertex S G} (hx : x ∈ vs)
    {j p : ℕ} {rs : List ℕ} (h : x.outputs[j]? = some (some (p, rs))) : p ∈ allPositions vs :=
  List.mem_flatMap.mpr ⟨x, hx, mem_positions_of h⟩

/-- Moving positions maps the output positions. -/
theorem outputs_movePositions (f : ℕ → ℕ) (x : TreeVertex S G) (j : ℕ) :
    (x.movePositions f).outputs[j]? = x.outputs[j]?.map (Option.map fun y => (f y.1, y.2)) := by
  simp [TreeVertex.movePositions]

/-- Reading at a position appends the reader to the output there. -/
theorem outputs_readAt (L i : ℕ) (x : TreeVertex S G) (j : ℕ) :
    (x.readAt L i).outputs[j]? =
      x.outputs[j]?.map (Option.map fun y => if y.1 = L then (y.1, y.2 ++ [i]) else y) := by
  simp [TreeVertex.readAt]

/-- The outputs of a fresh vertex are the consecutive positions with no readers. -/
theorem outputs_freshVertex (k : Fin S.coupons) (labels : List G) (L m j : ℕ) :
    (freshVertex k labels L m : TreeVertex S G).outputs[j]? =
      if j < m then some (some (L + j, [])) else none := by
  split_ifs with hj <;> simp [freshVertex, hj]

/-- The caps of a cap step through a cast cap coupon. -/
theorem capVertices_cap {l r v w' : List (Fin n)} (k : Fin S.coupons) (hk : S.output k = v)
    (rest : Expr S ((l ++ v) ++ r) w')
    (ℓ : Expr.Labels G readers (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr S (S.input k) v)) (Expr.id r)) rest)) (orig : List ℕ) :
    ∃ labels : List G, capVertices (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr S (S.input k) v)) (Expr.id r)) rest) ℓ orig =
      ⟨k, labels, (orig.drop l.length).take (S.input k).length⟩ ::
        capVertices rest ℓ.2.2 (orig.take l.length ++ orig.drop (l.length + (S.input k).length)) := by
  subst hk
  exact ⟨_, rfl⟩

/-- The positions closed by the caps of a cap system are its current original positions, each
once. -/
theorem capVertices_positions {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) :
    ∀ (ℓ : Expr.Labels G readers c) (orig : List ℕ), orig.length = w.length →
      ((capVertices c ℓ orig).flatMap CapVertex.positions).Perm orig := by
  induction hc with
  | done =>
    intro ℓ orig horig
    have h0 : orig = [] := List.length_eq_zero_iff.mp (by simpa using horig)
    subst h0
    rfl
  | @cap l r k hk rest _ ih =>
    intro ℓ orig horig
    obtain ⟨labels, he⟩ := capVertices_cap k hk rest ℓ orig
    rw [he, List.flatMap_cons]
    have hlen : (orig.take l.length ++ orig.drop (l.length + (S.input k).length)).length =
        ((l ++ []) ++ r).length := by
      simp at horig ⊢; omega
    have h1 := ih ℓ.2.2 _ hlen
    refine (List.Perm.append_left _ h1).trans ?_
    change ((orig.drop l.length).take (S.input k).length ++
      (orig.take l.length ++ orig.drop (l.length + (S.input k).length))).Perm orig
    rw [← List.drop_drop]
    refine List.perm_append_comm.trans ?_
    rw [List.append_assoc]
    refine (List.Perm.append_left _ List.perm_append_comm).trans ?_
    rw [List.take_append_drop, List.take_append_drop]

/-- **The caps of a cap system partition its word** (Section 15). -/
theorem capBlockList_positions {m : ℕ} (blockIndex : CapVertex S G → Fin m) {w : List (Fin n)}
    {c : Expr S w []} (hc : IsCapSystem c) (ℓ : Expr.Labels G readers c) :
    (Overlap.positions (capBlockList blockIndex c ℓ)).Perm (List.range w.length) := by
  have e : Overlap.positions (capBlockList blockIndex c ℓ) =
      (capVertices c ℓ (List.range w.length)).flatMap CapVertex.positions := by
    simp [Overlap.positions, capBlockList, List.flatMap_map]
  rw [e]
  exact capVertices_positions hc ℓ _ (by simp)

end SymPlGH.Evaluation.Odd.Record
