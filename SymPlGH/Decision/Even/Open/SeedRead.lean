module

public import SymPlGH.Decision.Even.Open.SeedVertex
public import SymPlGH.Decision.Even.Open.StatePieces

/-!
# The readings of the faces of the seed state

See Section 42. The seed state has no fringes, so a white face listed by its darts reads the contents of the
corners `right w` against the walk (`SeedMap.reading_eq`), and the region map of the face, read on the legs of its
corners, is the product of the maps of its pairs of corners (`SeedMap.regionOf_flatMap`). The outer region is read from
the first mark, which ends the contents of the top corner of the first port (`SeedMap.outerReading_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open scoped BigOperators

namespace SeedMap

variable {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) {Kt : OpenKit} (EK : EntKit Kt)
  (vcp : V → VCoupon)

/-- The pairs of consecutive corners of a list. -/
def cornerPairs : List SM.D → List (SM.D × SM.D)
  | y :: y' :: ys => (y, y') :: cornerPairs ys
  | _ => []

/-- **The region map read on the legs of its corners** is the product of the maps of the pairs. -/
theorem regionOf_flatMap (ℓ : ℕ → ℕ) : ∀ cs : List SM.D,
    SM.regionOf EK vcp cs ((cs.flatMap (SM.legsOf EK vcp)).map ℓ) =
      ((SM.cornerPairs cs).map fun pr => SM.pairMap EK vcp pr.1 pr.2
        ((SM.legsOf EK vcp pr.1 ++ SM.legsOf EK vcp pr.2).map ℓ)).prod
  | [] => by simp [regionOf, cornerPairs]
  | [_] => by simp [regionOf, cornerPairs]
  | y :: y' :: ys => by
      simp only [regionOf, cornerPairs, List.flatMap_cons, List.map_cons, List.prod_cons, List.map_append,
        ← List.append_assoc]
      rw [List.take_left' (by simp), List.drop_left' (by simp), regionOf_flatMap ℓ ys]
      simp only [List.map_append]

/-- The legs of the contents of a corner. -/
theorem itemLegs_segOf (d : SM.D) : itemLegs (SM.segOf EK vcp d) = SM.legsOf EK vcp d := by
  unfold segOf legsOf
  split_ifs <;> simp [itemLegs, List.filterMap_append, List.filterMap_map, Function.comp_def]

/-- The legs of the segments of a list of corners are the concatenation of their legs. -/
theorem itemLegs_flatMap (cs : List SM.D) :
    itemLegs (cs.flatMap (SM.segOf EK vcp)) = cs.flatMap (SM.legsOf EK vcp) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.flatMap_cons, itemLegs] at ih ⊢
      rw [List.filterMap_append, ih]
      congr 1
      exact SM.itemLegs_segOf EK vcp c

/-- The entries of a run of darts of a face of the seed state. -/
theorem chain_eq (prev : SM.D) : ∀ L : List SM.D,
    (SM.state EK vcp).deco.chain prev L =
      (((prev :: L).dropLast.reverse).map SM.right).flatMap (SM.segOf EK vcp)
  | [] => by simp [Deco.chain]
  | w :: ws => by
      rw [Deco.chain, chain_eq w ws]
      simp only [Deco.entry, Deco.fringeLegs, OState.deco, state, List.flatMap_nil, List.map_nil, List.nil_append]
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil w ws), List.reverse_cons, List.map_append,
        List.flatMap_append]
      simp [SeedMap.S]

/-- Consing the last entry and dropping the last gives the rotation of the list. -/
theorem dropLast_cons_getLast {α : Type} (l : List α) (g : α) (h : l.getLast? = some g) :
    (g :: l).dropLast = l.rotate (l.length - 1) := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' ++ [g] := ⟨l.dropLast, (List.dropLast_append_getLast? g h).symm⟩
  rw [List.dropLast_cons_of_ne_nil (by simp), List.dropLast_concat,
    show (l' ++ [g]).length - 1 = l'.length by simp, List.rotate_append_length_eq]
  rfl

/-- **The reading of a face of the seed state**: the contents of the corners `right w`, against the walk, from the dart
before the last. -/
theorem reading_eq (ds : List SM.D) :
    (SM.state EK vcp).deco.reading ds = (SM.readCorners ds).flatMap (SM.segOf EK vcp) := by
  unfold Deco.reading readCorners
  cases h : ds.getLast? with
  | none =>
      have : ds = [] := List.getLast?_eq_none_iff.mp h
      subst this
      simp
  | some g =>
      simp only
      rw [SM.chain_eq EK vcp g ds, dropLast_cons_getLast ds g h]

/-! ### The outer reading -/

/-- The index of the top corner of `v` is its half degree. -/
theorem cornerIdx_top (v : V) : SM.cornerIdx (SM.topCorner v) = SM.half v := by
  simp only [cornerIdx, topCorner]
  have := SM.half_pos v
  omega

/-- The top corner of a vertex has odd index. -/
theorem topCorner_odd (v : V) : (SM.topCorner v).2.val % 2 = 1 := by
  simp only [topCorner]
  have := SM.half_pos v
  omega

/-- The mark of the first port is the first mark. -/
theorem markOf_port₁ : SM.markOf SM.port₁ = [markOne] := by simp [markOf]

/-- The top corner of `v` is hosted at `v`. -/
theorem topCorner_fst (v : V) : (SM.topCorner v).1 = v := rfl

/-- The seed state has the outer face as its only piece. -/
theorem state_pieces : (SM.state EK vcp).pieces = [.face SM.outer] := rfl

/-- The first mark occurs only at the first port. -/
theorem markOne_not_mem_markOf {v : V} (hv : v ≠ SM.port₁) : markOne ∉ SM.markOf v := by
  unfold markOf
  split_ifs <;> simp_all [markOne, markTwo]

/-- The contents of the top corner of the first port end with the first mark. -/
theorem segOf_top₁ : SM.segOf EK vcp (SM.topCorner SM.port₁) =
    (SM.legsOf EK vcp (SM.topCorner SM.port₁)).map Sum.inl ++ [Sum.inr markOne] := by
  simp only [segOf, legsOf, SM.topCorner_odd, ↓reduceIte, SM.cornerIdx_top, SM.topCorner_fst, SM.markOf_port₁,
    List.map_cons, List.map_nil]

/-- The first mark is read only at the top corner of the first port. -/
theorem markOne_not_mem_segOf {d : SM.D} (hd : d ≠ SM.topCorner SM.port₁) :
    Sum.inr markOne ∉ SM.segOf EK vcp d := by
  unfold segOf
  split_ifs with h₁ h₂
  · simp only [List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, false_or]
    rintro ⟨k, hk, e⟩
    cases e
    by_cases hv : d.1 = SM.port₁
    · apply hd
      obtain ⟨v, i⟩ := d
      simp only at hv h₂ ⊢
      subst hv
      simp only [cornerIdx] at h₂
      simp only [topCorner, Sigma.mk.injEq, heq_eq_eq, true_and]
      ext
      simp only
      omega
    · exact SM.markOne_not_mem_markOf hv hk
  · simp only [List.append_nil, List.mem_map, reduceCtorEq, and_false, exists_false, not_false_eq_true]
  · simp

/-- **The outer region read from the first mark**: the contents of the corners of the outer face from the corner after
the top corner of the first port, ending with it. -/
theorem outerReading_eq (hnd : (SM.readCorners SM.outer).Nodup)
    (htop : SM.topCorner SM.port₁ ∈ SM.readCorners SM.outer) :
    (SM.state EK vcp).frame.outerReading = SM.outerCorners.flatMap (SM.segOf EK vcp) := by
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem htop
  have hy₁ : SM.topCorner SM.port₁ ∉ L₁ := by
    intro h; rw [hL] at hnd
    exact (List.nodup_append.mp hnd).2.2 _ h _ List.mem_cons_self rfl
  have hrd : (SM.state EK vcp).frame.outerReading =
      afterMark ((SM.readCorners SM.outer).flatMap (SM.segOf EK vcp)) markOne := by
    simp only [Frame.outerReading, OState.frame, SM.state_pieces, Deco.pieceReading]
    rw [SM.reading_eq EK vcp SM.outer]
  have hA : Sum.inr markOne ∉ L₁.flatMap (SM.segOf EK vcp) ++
      (SM.legsOf EK vcp (SM.topCorner SM.port₁)).map Sum.inl := by
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, reduceCtorEq, and_false, exists_false, or_false,
      not_exists, not_and]
    intro y hy h
    exact SM.markOne_not_mem_segOf EK vcp (fun e => hy₁ (e ▸ hy)) h
  have e : (SM.readCorners SM.outer).flatMap (SM.segOf EK vcp) =
      (L₁.flatMap (SM.segOf EK vcp) ++ (SM.legsOf EK vcp (SM.topCorner SM.port₁)).map Sum.inl) ++
        Sum.inr markOne :: L₂.flatMap (SM.segOf EK vcp) := by
    rw [hL, List.flatMap_append, List.flatMap_cons, SM.segOf_top₁]
    simp
  rw [hrd, e, afterMark_split hA]
  have hidx : (SM.readCorners SM.outer).idxOf (SM.topCorner SM.port₁) = L₁.length := by
    rw [hL, List.idxOf_append_of_notMem hy₁, List.idxOf_cons_self, Nat.add_zero]
  unfold outerCorners
  rw [hidx, hL, show L₁ ++ SM.topCorner SM.port₁ :: L₂ = (L₁ ++ [SM.topCorner SM.port₁]) ++ L₂ by simp,
    show L₁.length + 1 = (L₁ ++ [SM.topCorner SM.port₁]).length by simp, List.rotate_append_length_eq]
  simp [List.flatMap_append, SM.segOf_top₁]

end SeedMap

end SymPlGH.Decision.Even.Open
