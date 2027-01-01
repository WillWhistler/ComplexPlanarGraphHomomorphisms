module

public import SymPlGH.Paper.Section14RecordSubdivideDenotesIff

/-!
# The invariants after the subdivision of an edge (proof of Lemma 14.11)

The subdivision of the edge of a dart `j` of an unshaded face keeps the invariants of the run (`RunInv.subdivide`),
those between the stages (`StageInv.subdivide`) and the soundness of the base-vector forms (`FormsSound.subdivide`):
the program, the expressions and the forms are unchanged, the two new trees are empty equality tensors, the readings
gain empty item lists only, the stretch on the edge of `b = right j` moves to the edge of the new dart paired with
`j`, which is shaded, and the new darts carry no stretch.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## Lists -/

theorem subItems_flatten (j : ℕ) : ∀ (l : List ℕ) (its : List (List RItem)),
    (Record.subItems j l its).flatten = its.flatten
  | [], its => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [Record.subItems]
    split_ifs <;> simp [subItems_flatten j xs ys]

theorem subItems_reverse_flatten (j : ℕ) : ∀ (l : List ℕ) (its : List (List RItem)),
    (Record.subItems j l its).reverse.flatten = its.reverse.flatten
  | [], its => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [Record.subItems]
    split_ifs <;> simp [subItems_reverse_flatten j xs ys]

theorem insAfter_cons_nat (j : ℕ) (ys : List ℕ) (x : ℕ) (l : List ℕ) :
    Subdivide.insAfter j ys (x :: l) = (if x = j then x :: ys else [x]) ++ Subdivide.insAfter j ys l := by
  simp [Subdivide.insAfter]

theorem length_subItems (j : ℕ) (ys : List ℕ) (hys : ys.length = 2) : ∀ (l : List ℕ) (its : List (List RItem)),
    its.length = l.length → (Record.subItems j l its).length = (Subdivide.insAfter j ys l).length
  | [], its, h => by
    rw [List.length_nil, List.length_eq_zero_iff] at h; subst h; rfl
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys', h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [insAfter_cons_nat]
    simp only [Record.subItems]
    split_ifs <;> simp [length_subItems j ys hys xs ys' h, hys] <;> omega

theorem mem_zip_subItems (j n : ℕ) : ∀ (l : List ℕ) (its : List (List RItem)) (x : ℕ × List RItem),
    x ∈ (Subdivide.insAfter j [n + 1, n + 3] l).zip (Record.subItems j l its) →
      x ∈ l.zip its ∨ x = (n + 1, []) ∨ x = (n + 3, [])
  | [], its, x, h => by simp [Subdivide.insAfter] at h
  | _ :: _, [], x, h => by simp [Record.subItems] at h
  | y :: ys, i :: is, x, h => by
    rw [insAfter_cons_nat] at h
    simp only [Record.subItems] at h
    split_ifs at h
    · simp only [List.cons_append, List.zip_cons_cons, List.nil_append, List.mem_cons] at h
      rcases h with h | h | h | h
      · left; simp [h]
      · right; left; exact h
      · right; right; exact h
      · rcases mem_zip_subItems j n ys is x h with h' | h'
        · left; simp [h']
        · right; exact h'
    · simp only [List.cons_append, List.zip_cons_cons, List.nil_append, List.mem_cons] at h
      rcases h with h | h
      · left; simp [h]
      · rcases mem_zip_subItems j n ys is x h with h' | h'
        · left; simp [h']
        · right; exact h'

theorem insAfter_eq_self_of_not_mem {α : Type} [DecidableEq α] (x : α) (ys : List α) :
    ∀ l : List α, x ∉ l → Subdivide.insAfter x ys l = l
  | [], _ => rfl
  | z :: l, h => by
    have hz : z ≠ x := fun e => h (by simp [e])
    simp [Subdivide.insAfter, hz] at h ⊢
    exact insAfter_eq_self_of_not_mem x ys l (by simpa using h.2)

theorem insAfter_nodup {α : Type} [DecidableEq α] (x : α) (ys L : List α) (hL : L.Nodup) (hys : ys.Nodup)
    (hd : ∀ y ∈ ys, y ∉ L) : (Subdivide.insAfter x ys L).Nodup := by
  by_cases hx : x ∈ L
  · obtain ⟨P, Q, rfl⟩ := List.append_of_mem hx
    have hP : x ∉ P := fun h => (List.nodup_middle.mp hL |> List.nodup_cons.mp).1 (List.mem_append_left _ h)
    have hQ : x ∉ Q := fun h => (List.nodup_middle.mp hL |> List.nodup_cons.mp).1 (List.mem_append_right _ h)
    have e : Subdivide.insAfter x ys (P ++ x :: Q) = (P ++ [x]) ++ ys ++ Q := by
      unfold Subdivide.insAfter
      rw [List.flatMap_append, List.flatMap_cons]
      have h1 : Subdivide.insAfter x ys P = P := insAfter_eq_self_of_not_mem x ys P hP
      have h2 : Subdivide.insAfter x ys Q = Q := insAfter_eq_self_of_not_mem x ys Q hQ
      unfold Subdivide.insAfter at h1 h2
      rw [h1, h2]; simp
    have hp : ((P ++ [x]) ++ ys ++ Q).Perm ((ys ++ (P ++ [x])) ++ Q) := List.perm_append_comm.append_right Q
    rw [e, hp.nodup_iff, List.append_assoc, List.nodup_append]
    refine ⟨hys, by simpa using hL, ?_⟩
    intro y hy z hz hyz
    subst hyz
    exact hd y hy (by simpa using hz)
  · rw [insAfter_eq_self_of_not_mem x ys L hx]; exact hL

/-! ## The record after the subdivision -/

variable {K : RecordKit} {Kt : OpenKit} {r : Record} {j c : ℕ}

theorem trees_subdivide :
    (r.subdivide j c).trees = r.vertexTrees.map Prod.snd ++ [.equality .nil, .equality .nil] ++
      r.stretches.flatMap fun s => s.2.map Prod.snd := by
  simp [Record.trees, Record.subdivide, List.flatMap_map]

theorem mem_trees_subdivide {t : RTree} (h : t ∈ (r.subdivide j c).trees) : t ∈ r.trees ∨ t = .equality .nil := by
  rw [trees_subdivide] at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at h
  unfold Record.trees
  simp only [List.mem_append]
  rcases h with (h | h | h | h) | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inr h
  · exact h.elim
  · exact .inl (.inr h)

theorem mem_trees_subdivide_of {t : RTree} (h : t ∈ r.trees) : t ∈ (r.subdivide j c).trees := by
  rw [trees_subdivide]
  unfold Record.trees at h
  simp only [List.mem_append] at h ⊢
  rcases h with h | h
  · exact .inl (.inl h)
  · exact .inr h

theorem rtrees_subdivide_flatMap (g : RTree → List ℕ) (hg : g (.equality .nil) = []) :
    (r.subdivide j c).rtrees.flatMap g = r.rtrees.flatMap g := by
  rw [rtrees_subdivide]
  simp [Record.rtrees, List.flatMap_append, hg]

theorem allItems_subdivide : (r.subdivide j c).allItems = r.allItems := by
  simp only [Record.allItems, Record.subdivide, List.flatMap_map]
  apply List.flatMap_congr
  intro f _
  exact subItems_flatten j _ _

theorem crossingKeys_subdivide : (r.subdivide j c).crossingKeys = r.crossingKeys := by
  unfold Record.crossingKeys
  rw [trees_subdivide]
  simp [Record.trees, List.flatMap_append, RTree.crossingKeys, RForest.crossingKeys]

theorem readoutKeys_subdivide : (r.subdivide j c).readoutKeys = r.readoutKeys := by
  unfold Record.readoutKeys
  rw [trees_subdivide]
  simp [Record.trees, List.flatMap_append, RTree.readoutKeys, RForest.readoutKeys]

theorem itemWord_subdivide (it : RItem) : (r.subdivide j c).itemWord it = r.itemWord it := by
  have : ((r.subdivide j c).rtrees.map (RTree.invOf it.key)).reduceOption =
      (r.rtrees.map (RTree.invOf it.key)).reduceOption := by
    rw [rtrees_subdivide]
    simp [Record.rtrees, List.reduceOption_append, RTree.invOf, RForest.invOf, List.reduceOption]
  unfold Record.itemWord
  rw [this]; rfl

theorem below_subdivide : ∀ (fuel i : ℕ), (r.subdivide j c).below fuel i = r.below fuel i
  | 0, _ => rfl
  | fuel + 1, i => by
    simp only [Record.below, Record.subdivide_exprs]
    congr 1
    apply List.flatMap_congr
    intro x _
    exact below_subdivide fuel x

theorem faces_subdivide : (r.subdivide j c).faces = r.faces.map (Record.subFace r.graph.count j) := rfl

theorem faceReading_subFace' (n : ℕ) (f : List ℕ × List (List RItem) × ℕ) :
    Record.faceReading (Record.subFace n j f) = Record.faceReading f :=
  subItems_reverse_flatten j _ _

theorem contents_subdivide : (r.subdivide j c).faces.map (fun f => f.2.2) = r.faces.map fun f => f.2.2 := by
  simp [faces_subdivide, Record.subFace]

theorem forall_faces_subdivide {P : List ℕ × List (List RItem) × ℕ → Prop}
    (h : ∀ f ∈ r.faces, P (Record.subFace r.graph.count j f)) : ∀ f ∈ (r.subdivide j c).faces, P f := by
  intro f hf
  rw [faces_subdivide, List.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  exact h g hg

/-! ## The stretches -/

theorem lookup_subdivide_key (k : ℕ) :
    (r.subdivide j c).stretches.lookup (Record.subKey r.graph.count (r.subB j) k) = r.stretches.lookup k :=
  lookup_map_key _ (subKey_injective _ _) k _

theorem stretchItems_subdivide_key (k : ℕ) :
    (r.subdivide j c).stretchItems (Record.subKey r.graph.count (r.subB j) k) = r.stretchItems k := by
  unfold Record.stretchItems
  rw [lookup_subdivide_key]

theorem stretchItems_subdivide_none (y : ℕ) (hy : ∀ k, Record.subKey r.graph.count (r.subB j) k ≠ y) :
    (r.subdivide j c).stretchItems y = [] := by
  unfold Record.stretchItems
  rw [show (r.subdivide j c).stretches.lookup y = none from lookup_map_key_none _ _ hy _]
  rfl

/-- The stretch at the dart paired with a dart of the record after the subdivision is that of the record, or
empty. -/
theorem stretchItems_right_subdivide (hbn : r.subB j < r.graph.count) (i : ℕ) (hi : i < r.graph.count) :
    (r.subdivide j c).stretchItems ((r.subdivide j c).graph.right.getD i 0) = r.stretchItems (r.graph.right.getD i 0) ∨
      (r.subdivide j c).stretchItems ((r.subdivide j c).graph.right.getD i 0) = [] := by
  rw [sub_right_getD, if_pos hi]
  by_cases h1 : i = j
  · subst h1
    left
    rw [if_pos rfl, ← subKey_b r.graph.count (r.subB i), stretchItems_subdivide_key]
    rfl
  · rw [if_neg h1]
    by_cases h2 : i = r.subB j ∧ r.graph.right.getD i 0 = j
    · rw [if_pos h2]
      right
      exact stretchItems_subdivide_none _ (subKey_ne_new _ _ 3 (by omega) (by omega))
    · rw [if_neg h2]
      by_cases h3 : r.graph.right.getD i 0 = r.subB j
      · right
        rw [h3, Record.subShift_lt hbn]
        exact stretchItems_subdivide_none _ (subKey_ne_b _ _ hbn)
      · left
        have : Record.subShift r.graph.count (r.graph.right.getD i 0) =
            Record.subKey r.graph.count (r.subB j) (r.graph.right.getD i 0) := by
          unfold Record.subKey; rw [if_neg h3]
        rw [this, stretchItems_subdivide_key]

theorem entriesStart_subdivide (hbn : r.subB j < r.graph.count)
    (hf : ∀ f ∈ r.faces, ∀ i ∈ f.1, i < r.graph.count) (h : r.EntriesStart) :
    (r.subdivide j c).EntriesStart := by
  refine forall_faces_subdivide fun f hf' => ?_
  intro x hx
  have hfil : f.1.filter (· < r.graph.count) = f.1 := List.filter_eq_self.2 (fun i hi => by simpa using hf f hf' i hi)
  simp only [Record.subFace, hfil] at hx
  rcases mem_zip_subItems j r.graph.count f.1 f.2.1 x hx with hx | rfl | rfl
  · have hi : x.1 < r.graph.count := hf f hf' _ (List.of_mem_zip hx).1
    rcases stretchItems_right_subdivide (c := c) hbn x.1 hi with e | e
    · rw [e]; exact h f hf' x hx
    · rw [e]; exact List.nil_prefix
  · show (r.subdivide j c).stretchItems ((r.subdivide j c).graph.right.getD (r.graph.count + 1) 0) <+: []
    rw [sub_right_getD, if_neg (by omega), show r.graph.count + 1 - r.graph.count = 1 by omega]
    rw [show [j, r.graph.count + 2, r.graph.count + 1, r.subB j].getD 1 0 = r.graph.count + 2 from rfl,
      stretchItems_subdivide_none _ (subKey_ne_new _ _ 2 (by omega) (by omega))]
  · show (r.subdivide j c).stretchItems ((r.subdivide j c).graph.right.getD (r.graph.count + 3) 0) <+: []
    rw [sub_right_getD, if_neg (by omega), show r.graph.count + 3 - r.graph.count = 3 by omega]
    rw [show [j, r.graph.count + 2, r.graph.count + 1, r.subB j].getD 3 0 = r.subB j from rfl,
      stretchItems_subdivide_none _ (subKey_ne_b _ _ hbn)]

theorem stretchesKeyed_subdivide
    (h : (r.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r.stretches, s.1 < r.graph.count) :
    ((r.subdivide j c).stretches.map Prod.fst).Nodup ∧
      ∀ s ∈ (r.subdivide j c).stretches, s.1 < (r.subdivide j c).graph.count := by
  refine ⟨?_, ?_⟩
  · simp only [Record.subdivide, List.map_map]
    have : (Prod.fst ∘ fun s : ℕ × List (Bool × RTree) => (Record.subKey r.graph.count (r.subB j) s.1, s.2)) =
        Record.subKey r.graph.count (r.subB j) ∘ Prod.fst := rfl
    rw [this, ← List.map_map]
    exact h.1.map (subKey_injective _ _)
  · intro s hs
    simp only [Record.subdivide, List.mem_map] at hs
    obtain ⟨s0, hs0, rfl⟩ := hs
    have := h.2 s0 hs0
    simp only [Record.subdivide_count]
    unfold Record.subKey Record.subShift
    split_ifs <;> omega

theorem stretchesShaded_subdivide (hsh : r.graph.shaded.getD j false = false)
    (hk : ∀ s ∈ r.stretches, s.1 < r.graph.count)
    (h : ∀ s ∈ r.stretches, r.graph.shaded.getD s.1 false = true) :
    ∀ s ∈ (r.subdivide j c).stretches, (r.subdivide j c).graph.shaded.getD s.1 false = true := by
  intro s hs
  simp only [Record.subdivide, List.mem_map] at hs
  obtain ⟨s0, hs0, rfl⟩ := hs
  have hlt := hk s0 hs0
  simp only
  by_cases hb : s0.1 = r.subB j
  · rw [show Record.subKey r.graph.count (r.subB j) s0.1 = r.graph.count by simp [Record.subKey, hb],
      sub_shaded_getD, if_neg (by omega), Nat.sub_self]
    show (!r.graph.shaded.getD j false) = true
    rw [hsh]; rfl
  · rw [show Record.subKey r.graph.count (r.subB j) s0.1 = s0.1 by
      simp [Record.subKey, hb, Record.subShift, hlt], sub_shaded_getD, if_pos hlt]
    exact h s0 hs0

theorem facesNodup_subdivide
    (h : (r.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r.faces, ∀ i ∈ f.1, i < r.graph.count) ∧
      ∀ f ∈ r.faces, f.2.1.length = f.1.length) :
    ((r.subdivide j c).faces.flatMap Prod.fst).Nodup ∧
      (∀ f ∈ (r.subdivide j c).faces, ∀ i ∈ f.1, i < (r.subdivide j c).graph.count) ∧
      ∀ f ∈ (r.subdivide j c).faces, f.2.1.length = f.1.length := by
  obtain ⟨h1, h2, h3⟩ := h
  have hfil : ∀ f ∈ r.faces, f.1.filter (· < r.graph.count) = f.1 := fun f hf =>
    List.filter_eq_self.2 (fun i hi => by simpa using h2 f hf i hi)
  refine ⟨?_, ?_, ?_⟩
  · have e : (r.subdivide j c).faces.flatMap Prod.fst =
        Subdivide.insAfter j [r.graph.count + 1, r.graph.count + 3] (r.faces.flatMap Prod.fst) := by
      rw [faces_subdivide, List.flatMap_map]
      unfold Subdivide.insAfter
      rw [List.flatMap_assoc]
      apply List.flatMap_congr
      intro f hf
      simp only [Record.subFace, hfil f hf]
      rfl
    rw [e]
    refine insAfter_nodup _ _ _ h1 (by simp) ?_
    intro y hy hy'
    obtain ⟨f, hf, hyf⟩ := List.mem_flatMap.1 hy'
    have := h2 f hf y hyf
    simp at hy; omega
  · refine forall_faces_subdivide fun f hf => ?_
    intro i hi
    simp only [Record.subFace, hfil f hf] at hi
    simp only [Record.subdivide_count]
    unfold Subdivide.insAfter at hi
    obtain ⟨x, hx, hix⟩ := List.mem_flatMap.1 hi
    have := h2 f hf x hx
    split_ifs at hix <;> simp at hix <;> omega
  · refine forall_faces_subdivide fun f hf => ?_
    simp only [Record.subFace, hfil f hf]
    exact length_subItems j _ (by rfl) f.1 f.2.1 (h3 f hf)

end SymPlGH.Paper.Section14Record
