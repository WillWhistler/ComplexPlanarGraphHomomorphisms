module

public import SymPlGH.Decision.Even.Open.CycleReturn
public import SymPlGH.Decision.Even.Open.Records
public import SymPlGH.Decision.Even.Open.Cut

/-!
# The record lists after a cut

Theorem 42.1 and Section 14 (the moves preserve the incidence description of the state): after a move of the
open reduction the vertices and the faces of the core are listed again (`RecInv`). This file gives
the means for every move:

* a cycle list cut open at one of its darts (`cutAt`), for the lists that merge or split;
* the vertex records of a family of vertex lists, each rooted at its first dart with a white face (`vertsOf`);
* the restriction of a family of lists to the surviving darts (`restrictLists`);
* the invariant after a cut from facts about the single new lists and the permutation of their darts
  (`RecInv.of_lists`, `RecInv.of_perm`), and the outer faces and the marked vertices after the cut read off the new
  lists (`OpenCut.outerOf_iff_of_lists`, `OpenCut.markedOf_iff_of_recInv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.PermutationSystem SymPlGH.Source.Permutation Equiv Equiv.Perm

section CutOpen

variable {α : Type} [DecidableEq α]

/-- **A list cut open at one of its entries**: the entries after `x`, then those before `x`. For a cycle list this
reads the cycle from the successor of `x` up to its predecessor. -/
def cutAt (x : α) (l : List α) : List α := l.drop (l.idxOf x + 1) ++ l.take (l.idxOf x)

/-- Rotating a list to a member `x` gives `x` followed by the rest from `x`. -/
theorem rotate_idxOf_eq {x : α} {l : List α} (hx : x ∈ l) : l.rotate (l.idxOf x) = x :: cutAt x l := by
  have lt : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hx
  rw [List.rotate_eq_drop_append_take lt.le, List.drop_eq_getElem_cons lt, List.getElem_idxOf lt]
  rfl

/-- Rotating a list past a member `x` gives the rest from `x` followed by `x`. -/
theorem rotate_idxOf_succ_eq {x : α} {l : List α} (hx : x ∈ l) :
    l.rotate (l.idxOf x + 1) = cutAt x l ++ [x] := by
  have lt : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hx
  rw [List.rotate_eq_drop_append_take lt, List.take_succ_eq_append_getElem lt, List.getElem_idxOf lt, cutAt,
    List.append_assoc]

/-- Putting `x` in front of the cut of a list at `x` gives a permutation of the list. -/
theorem perm_cutAt {x : α} {l : List α} (hx : x ∈ l) : (x :: cutAt x l).Perm l := by
  rw [← rotate_idxOf_eq hx]
  exact List.rotate_perm l _

/-- A cycle list rotated to start at a member is a cycle list. -/
theorem IsCycleList.cutAt_start {p : Perm α} {x : α} {l : List α} (h : IsCycleList p l) (hx : x ∈ l) :
    IsCycleList p (x :: cutAt x l) := by
  rw [← rotate_idxOf_eq hx]
  exact h.rotate _

/-- A cycle list rotated to end at a member is a cycle list. -/
theorem IsCycleList.cutAt_end {p : Perm α} {x : α} {l : List α} (h : IsCycleList p l) (hx : x ∈ l) :
    IsCycleList p (cutAt x l ++ [x]) := by
  rw [← rotate_idxOf_succ_eq hx]
  exact h.rotate _

/-- Every member other than `x` lies in the rest of the list from `x`. -/
theorem mem_cutAt {x y : α} {l : List α} (hy : y ∈ l) (ne : y ≠ x) (hx : x ∈ l) : y ∈ cutAt x l := by
  have := (perm_cutAt hx).mem_iff.mpr hy
  rcases List.mem_cons.mp this with h | h
  · exact absurd h ne
  · exact h

/-- Every member of the rest from `x` lies in the list. -/
theorem mem_of_mem_cutAt {x y : α} {l : List α} (hx : x ∈ l) (hy : y ∈ cutAt x l) : y ∈ l :=
  (perm_cutAt hx).mem_iff.mp (List.mem_cons_of_mem _ hy)

/-- A list split at one of its entries. -/
theorem eq_take_idxOf_append {x : α} {l : List α} (hx : x ∈ l) :
    l = l.take (l.idxOf x) ++ x :: l.drop (l.idxOf x + 1) := by
  have lt : l.idxOf x < l.length := List.idxOf_lt_length_of_mem hx
  conv_lhs => rw [← List.take_append_drop (l.idxOf x) l]
  rw [List.drop_eq_getElem_cons lt, List.getElem_idxOf lt]

/-- In a cycle list cut open at `x`, the first entry is the successor of `x`. -/
theorem IsCycleList.cutAt_eq_cons {p : Perm α} {x : α} {l : List α} (h : IsCycleList p l) (hx : x ∈ l)
    (moved : p x ≠ x) : cutAt x l = p x :: (cutAt x l).tail := by
  have start := h.cutAt_start hx
  cases hc : cutAt x l with
  | nil =>
    rw [hc] at start
    exact absurd (List.mem_singleton.mp (start.apply_mem List.mem_cons_self)) moved
  | cons y t =>
    rw [hc] at start
    have step := start.pow_head 1 (by simp)
    rw [pow_one] at step
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at step
    rw [step]
    rfl

end CutOpen

section Roots

variable {α : Type}

/-- A list rotated to start at its first entry satisfying `P`. -/
def rerootAt (P : α → Bool) (l : List α) : List α := l.rotate (l.findIdx P)

/-- The record of a vertex from its list: the first dart and the others. -/
def toVert : List α → Option (α × List α)
  | [] => none
  | r :: rest => some (r, rest)

/-- A list reads as a vertex exactly when it is that vertex as head and tail. -/
theorem toVert_eq_some {l : List α} {v : α × List α} : toVert l = some v ↔ l = v.1 :: v.2 := by
  cases l <;> cases v <;> simp [toVert]

/-- **The vertex records of a family of vertex lists**: each list is rotated to start at its first dart satisfying
`P`, and empty lists are dropped. -/
def vertsOf (P : α → Bool) (ls : List (List α)) : List (α × List α) :=
  ls.filterMap fun l => toVert (rerootAt P l)

/-- Every vertex of the listed lists is a rerooting of one of them. -/
theorem mem_vertsOf {P : α → Bool} {ls : List (List α)} {v : α × List α} (hv : v ∈ vertsOf P ls) :
    ∃ l ∈ ls, v.1 :: v.2 = rerootAt P l := by
  obtain ⟨l, hl, h⟩ := List.mem_filterMap.mp hv
  exact ⟨l, hl, (toVert_eq_some.mp h).symm⟩

/-- A list whose rerooting reads as no vertex is empty. -/
theorem rerootAt_eq_nil {P : α → Bool} {l : List α} (h : toVert (rerootAt P l) = none) : l = [] := by
  cases hr : rerootAt P l with
  | nil => exact List.rotate_eq_nil_iff.mp hr
  | cons r rest =>
    rw [hr] at h
    simp [toVert] at h

/-- The darts of the vertices of the listed lists are a permutation of all their darts. -/
theorem flatMap_vertsOf (P : α → Bool) (ls : List (List α)) :
    ((vertsOf P ls).flatMap fun v => v.1 :: v.2).Perm ls.flatten := by
  induction ls with
  | nil => simp [vertsOf]
  | cons l ls ih =>
    rcases h : toVert (rerootAt P l) with _ | v
    · have empty := rerootAt_eq_nil h
      simp only [vertsOf, List.filterMap_cons, List.flatten_cons, empty, List.nil_append]
      exact ih
    · simp only [vertsOf, List.filterMap_cons, h, List.flatMap_cons, List.flatten_cons]
      refine List.Perm.append ?_ ih
      rw [← toVert_eq_some.mp h]
      exact List.rotate_perm l _

/-- The head of a rerooted list satisfies the predicate when some member does. -/
theorem rerootAt_head {P : α → Bool} {l : List α} {v : α × List α} (h : toVert (rerootAt P l) = some v)
    (ex : ∃ x ∈ l, P x = true) : P v.1 = true := by
  have lt : l.findIdx P < l.length := List.findIdx_lt_length_of_exists ex
  have eq := toVert_eq_some.mp h
  unfold rerootAt at eq
  rw [List.rotate_eq_drop_append_take lt.le, List.drop_eq_getElem_cons lt, List.cons_append,
    List.cons.injEq] at eq
  rw [← eq.1]
  exact List.findIdx_getElem (w := lt)

end Roots

section Restrict

variable {E D : Type}

/-- **A list restricted to the surviving darts**, as a family of at most one list: empty when no dart survives. -/
def nonemptyPull (f : E ↪ D) (L : List D) : List (List E) :=
  if pullList f L = [] then [] else [pullList f L]

/-- Flattening the nonempty pullback is the pullback. -/
theorem flatten_nonemptyPull (f : E ↪ D) (L : List D) : (nonemptyPull f L).flatten = pullList f L := by
  unfold nonemptyPull
  split_ifs with h
  · rw [h]
    rfl
  · simp

/-- A list lies in the nonempty pullback exactly when it is the pullback and is nonempty. -/
theorem mem_nonemptyPull {f : E ↪ D} {L : List D} {L' : List E} :
    L' ∈ nonemptyPull f L ↔ L' = pullList f L ∧ pullList f L ≠ [] := by
  unfold nonemptyPull
  split_ifs with h <;> simp [h]

/-- **A family of lists restricted to the surviving darts**: every list restricted, the empty ones dropped. -/
def restrictLists (f : E ↪ D) (Ls : List (List D)) : List (List E) := Ls.flatMap (nonemptyPull f)

/-- A restricted list is the nonempty pull-back of a listed list. -/
theorem mem_restrictLists {f : E ↪ D} {Ls : List (List D)} {L' : List E} :
    L' ∈ restrictLists f Ls ↔ ∃ L ∈ Ls, L' = pullList f L ∧ pullList f L ≠ [] := by
  simp only [restrictLists, List.mem_flatMap, mem_nonemptyPull]

/-- If each list's images flatten to a permutation of its pullback, so does the whole family. -/
theorem flatten_flatMap_perm_of_each {f : E ↪ D} {Ls : List (List D)} {g : List D → List (List E)}
    (each : ∀ L ∈ Ls, (g L).flatten.Perm (pullList f L)) :
    (Ls.flatMap g).flatten.Perm (pullList f Ls.flatten) := by
  induction Ls with
  | nil => simp [pullList]
  | cons L Ls ih =>
    rw [List.flatMap_cons, List.flatten_append, List.flatten_cons, pullList_append]
    exact (each L List.mem_cons_self).append (ih fun L' h => each L' (List.mem_cons_of_mem _ h))

/-- Restricting a family of lists flattens to a permutation of the pullback of its flattening. -/
theorem flatten_restrictLists (f : E ↪ D) (Ls : List (List D)) :
    (restrictLists f Ls).flatten.Perm (pullList f Ls.flatten) :=
  flatten_flatMap_perm_of_each fun L _ => by rw [flatten_nonemptyPull]

/-- A dart is outer-listed after restriction exactly when its image is outer-listed before. -/
theorem outerListed_restrictLists {f : E ↪ D} {Ls : List (List D)} {e : E} :
    OuterListed (restrictLists f Ls) e ↔ OuterListed Ls (f e) := by
  constructor
  · rintro ⟨L', hL', he⟩
    obtain ⟨L, hL, rfl, -⟩ := mem_restrictLists.mp hL'
    exact ⟨L, hL, (mem_pullList f).mp he⟩
  · rintro ⟨L, hL, he⟩
    have mem : e ∈ pullList f L := (mem_pullList f).mpr he
    exact ⟨pullList f L, mem_restrictLists.mpr ⟨L, hL, rfl, List.ne_nil_of_mem mem⟩, mem⟩

variable [DecidableEq D]

omit [DecidableEq D] in
/-- The lists of a family whose concatenation has no repeated dart are distinct when they are not empty. -/
theorem nodup_of_flatten_nodup {Ls : List (List D)} (h : Ls.flatten.Nodup) (ne : ∀ L ∈ Ls, L ≠ []) : Ls.Nodup := by
  have pw := (List.nodup_flatten.mp h).2
  refine pw.imp_of_mem fun {L₁ L₂} h₁ _ dis eq => ?_
  rw [← eq] at dis
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L₁ (ne L₁ h₁)
  exact dis hx hx

omit [DecidableEq D] in
/-- In a family whose concatenation has no repeated dart, a dart lies on one list only. -/
theorem eq_of_mem_of_flatten_nodup {Ls : List (List D)} (h : Ls.flatten.Nodup) {L₁ L₂ : List D} {x : D}
    (h₁ : L₁ ∈ Ls) (h₂ : L₂ ∈ Ls) (x₁ : x ∈ L₁) (x₂ : x ∈ L₂) : L₁ = L₂ := by
  induction Ls with
  | nil => simp at h₁
  | cons L Ls ih =>
    rw [List.flatten_cons, List.nodup_append] at h
    obtain ⟨-, ndRest, apart⟩ := h
    rcases List.mem_cons.mp h₁ with e₁ | h₁' <;> rcases List.mem_cons.mp h₂ with e₂ | h₂'
    · rw [e₁, e₂]
    · rw [e₁] at x₁
      exact (apart x x₁ x (List.mem_flatten.mpr ⟨L₂, h₂', x₂⟩) rfl).elim
    · rw [e₂] at x₂
      exact (apart x x₂ x (List.mem_flatten.mpr ⟨L₁, h₁', x₁⟩) rfl).elim
    · exact ih ndRest h₁' h₂'

/-- Cutting a list open at a removed dart does not change its surviving darts, up to order. -/
theorem pullList_cutAt_perm (f : E ↪ D) {x : D} {l : List D} (hx : x ∈ l) (out : ∀ e, f e ≠ x) :
    (pullList f (cutAt x l)).Perm (pullList f l) := by
  have turned := (perm_cutAt hx).filterMap (Function.partialInv f)
  change (pullList f (x :: cutAt x l)).Perm (pullList f l) at turned
  rwa [pullList_cons_out f out] at turned

/-- If two distinct lists of a family jointly map to a permutation of their pullbacks and the
    others individually, so does the whole family. -/
theorem flatten_flatMap_perm_of_pair {f : E ↪ D} {Ls : List (List D)} {g : List D → List (List E)}
    {O₁ O₂ : List D} (nd : Ls.Nodup) (h₁ : O₁ ∈ Ls) (h₂ : O₂ ∈ Ls) (ne : O₁ ≠ O₂)
    (pair : ((g O₁).flatten ++ (g O₂).flatten).Perm (pullList f O₁ ++ pullList f O₂))
    (rest : ∀ L ∈ Ls, L ≠ O₁ → L ≠ O₂ → (g L).flatten.Perm (pullList f L)) :
    (Ls.flatMap g).flatten.Perm (pullList f Ls.flatten) := by
  have h₂' : O₂ ∈ Ls.erase O₁ := (List.mem_erase_of_ne ne.symm).mpr h₂
  have split : Ls.Perm (O₁ :: O₂ :: (Ls.erase O₁).erase O₂) :=
    (List.perm_cons_erase h₁).trans (List.Perm.cons _ (List.perm_cons_erase h₂'))
  have restMem : ∀ L ∈ (Ls.erase O₁).erase O₂, L ∈ Ls ∧ L ≠ O₁ ∧ L ≠ O₂ := by
    intro L hL
    obtain ⟨ne₂, hL₁⟩ := ((nd.erase O₁).mem_erase_iff).mp hL
    obtain ⟨ne₁, hL₀⟩ := (nd.mem_erase_iff).mp hL₁
    exact ⟨hL₀, ne₁, ne₂⟩
  have lhs := (split.flatMap_right g).flatten
  have rhs : (pullList f Ls.flatten).Perm (pullList f (O₁ :: O₂ :: (Ls.erase O₁).erase O₂).flatten) :=
    split.flatten.filterMap _
  refine lhs.trans (List.Perm.trans ?_ rhs.symm)
  simp only [List.flatMap_cons, List.flatten_append, List.flatten_cons, pullList_append, ← List.append_assoc]
  exact pair.append (flatten_flatMap_perm_of_each fun L hL =>
    rest L (restMem L hL).1 (restMem L hL).2.1 (restMem L hL).2.2)

end Restrict

section Transfer

variable {E : Type}

/-- **The record invariant from the single lists**: vertex lists that are cycles of the inverse rotation, face lists
that are cycles of the face walk of the colour of their family, and no dart repeated or missed in either family; the
vertex records are rooted at a dart with a white face. -/
theorem RecInv.of_lists (T : PermutationSystem E) (C' : T.CheckerboardColouring) {vl bl wl ol : List (List E)}
    (vc : ∀ l ∈ vl, IsCycleList T.left⁻¹ l)
    (bc : ∀ L ∈ bl, IsCycleList (facePerm T) L ∧ ∀ e ∈ L, C'.faceColour e = true)
    (wc : ∀ L ∈ wl, IsCycleList (facePerm T) L ∧ ∀ e ∈ L, C'.faceColour e = false)
    (oc : ∀ L ∈ ol, IsCycleList (facePerm T) L ∧ ∀ e ∈ L, C'.faceColour e = false)
    (vn : vl.flatten.Nodup) (vcov : ∀ e, e ∈ vl.flatten)
    (fn : (bl ++ wl ++ ol).flatten.Nodup) (fcov : ∀ e, e ∈ (bl ++ wl ++ ol).flatten) :
    RecInv T C' (vertsOf (fun e => !C'.faceColour e) vl) bl wl ol where
  vertCycle v hv := by
    obtain ⟨l, hl, eq⟩ := mem_vertsOf hv
    rw [eq]
    exact (vc l hl).rotate _
  rootBlack v hv := by
    obtain ⟨l, hl, h⟩ := List.mem_filterMap.mp hv
    have white : ∃ x ∈ l, (!C'.faceColour x) = true := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l (vc l hl).ne_nil
      by_cases c : C'.faceColour x = false
      · exact ⟨x, hx, by simp [c]⟩
      · refine ⟨T.left⁻¹ x, (vc l hl).apply_mem hx, ?_⟩
        have flip := C'.colour_at_next_vertex (T.left⁻¹ x)
        have back : T.left (T.left⁻¹ x) = x := by simp
        rw [back] at flip
        cases hc : C'.faceColour (T.left⁻¹ x) <;> simp_all
    have root := rerootAt_head h white
    rw [C'.colour_at_next_vertex]
    simpa using root
  blackCycle := bc
  whiteCycle := wc
  outerCycle := oc
  vertNodup := (flatMap_vertsOf _ vl).nodup_iff.mpr vn
  vertCover e := (flatMap_vertsOf _ vl).mem_iff.mpr (vcov e)
  faceNodup := fn
  face_cover := fcov

variable {D : Type} [Fintype D] {S : PermutationSystem D} {C : S.CheckerboardColouring}

/-- The vertex lists of a family of vertex records. -/
def vertLists (verts : List (D × List D)) : List (List D) := verts.map fun v => v.1 :: v.2

/-- The vertex records after a cut: every vertex list rooted at its first dart with a white face. -/
def OpenCut.rootVerts (K : OpenCut S C) (vl : List (List K.Dart)) : List (K.Dart × List K.Dart) :=
  vertsOf (fun e => !K.colouring.faceColour e) vl

/-- **The record invariant after a cut**: new vertex lists that are cycles of the inverse rotation after the cut, new
face lists that are cycles of the face walk after the cut with the colour of their family at the original addresses,
and the darts of the new lists a permutation of the surviving darts of the old ones. -/
theorem RecInv.of_perm {verts : List (D × List D)} {blacks whites outers : List (List D)}
    (R : RecInv S C verts blacks whites outers) (K : OpenCut S C) {vl bl wl ol : List (List K.Dart)}
    (vc : ∀ l ∈ vl, IsCycleList K.map.left⁻¹ l)
    (bc : ∀ L ∈ bl, IsCycleList (facePerm K.map) L ∧ ∀ e ∈ L, C.faceColour (K.flag e) = true)
    (wc : ∀ L ∈ wl, IsCycleList (facePerm K.map) L ∧ ∀ e ∈ L, C.faceColour (K.flag e) = false)
    (oc : ∀ L ∈ ol, IsCycleList (facePerm K.map) L ∧ ∀ e ∈ L, C.faceColour (K.flag e) = false)
    (vp : vl.flatten.Perm (pullList K.flag (vertLists verts).flatten))
    (fp : (bl ++ wl ++ ol).flatten.Perm (pullList K.flag (blacks ++ whites ++ outers).flatten)) :
    RecInv K.map K.colouring (K.rootVerts vl) bl wl ol := by
  have colour : ∀ (c : Bool) (L : List K.Dart), (∀ e ∈ L, C.faceColour (K.flag e) = c) →
      ∀ e ∈ L, K.colouring.faceColour e = c := fun c L h e he => (K.faceColour e).trans (h e he)
  refine RecInv.of_lists K.map K.colouring vc (fun L hL => ⟨(bc L hL).1, colour _ L (bc L hL).2⟩)
    (fun L hL => ⟨(wc L hL).1, colour _ L (wc L hL).2⟩) (fun L hL => ⟨(oc L hL).1, colour _ L (oc L hL).2⟩)
    (vp.nodup_iff.mpr (pullList_nodup _ R.vertNodup)) (fun e => vp.mem_iff.mpr ((mem_pullList _).mpr (R.vertCover _)))
    (fp.nodup_iff.mpr (pullList_nodup _ R.faceNodup)) (fun e => fp.mem_iff.mpr ((mem_pullList _).mpr (R.face_cover _)))

/-- **The marked vertices after a cut, read off the new records**: a surviving dart lies at a vertex with an original
mark exactly when its new vertex list holds a dart with an original mark. -/
theorem OpenCut.markedOf_iff_of_recInv (K : OpenCut S C) {verts' : List (K.Dart × List K.Dart)}
    {bl wl ol : List (List K.Dart)} (R' : RecInv K.map K.colouring verts' bl wl ol) (marked : D → Prop)
    (e : K.Dart) :
    K.MarkedOf marked e ↔ ∃ v ∈ verts', e ∈ v.1 :: v.2 ∧ ∃ f ∈ v.1 :: v.2, marked (K.flag f) := by
  constructor
  · rintro ⟨f, same, mf⟩
    obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp (R'.vertCover e)
    exact ⟨v, hv, he, f, (R'.vertCycle v hv).mem_of_sameCycle he (Perm.sameCycle_inv.mpr same), mf⟩
  · rintro ⟨v, hv, he, f, hf, mf⟩
    exact ⟨f, Perm.sameCycle_inv.mp ((R'.vertCycle v hv).sameCycle_of_mem he hf), mf⟩

/-- **The outer faces after a cut, read off the new records**: when every new outer list holds a dart with an
original outer address and every such surviving dart lies on a new outer list, a surviving dart lies on a face with
an original outer dart exactly when it lies on a new outer list. -/
theorem OpenCut.outerOf_iff_of_lists (K : OpenCut S C) {verts' : List (K.Dart × List K.Dart)}
    {bl wl ol : List (List K.Dart)} (R' : RecInv K.map K.colouring verts' bl wl ol) {outer : D → Prop}
    (o₁ : ∀ L ∈ ol, ∃ f ∈ L, outer (K.flag f)) (o₂ : ∀ f, outer (K.flag f) → OuterListed ol f) (e : K.Dart) :
    K.outerOf outer e ↔ OuterListed ol e := by
  constructor
  · rintro ⟨f, same, hf⟩
    obtain ⟨L, hL, hfL⟩ := o₂ f hf
    exact ⟨L, hL, (R'.outerCycle L hL).1.mem_of_sameCycle hfL same.symm⟩
  · rintro ⟨L, hL, he⟩
    obtain ⟨f, hf, of⟩ := o₁ L hL
    exact ⟨f, (R'.outerCycle L hL).1.sameCycle_of_mem he hf, of⟩

/-- **The vertex lists restrict** when the rotation after the cut is the first return of the old rotation. -/
theorem restrict_vertLists {verts : List (D × List D)} {blacks whites outers : List (List D)}
    (R : RecInv S C verts blacks whites outers) (K : OpenCut S C)
    (ret : FirstReturnOnEmbedding S.left K.map.left K.flag) :
    ∀ l ∈ restrictLists K.flag (vertLists verts), IsCycleList K.map.left⁻¹ l := by
  intro l hl
  obtain ⟨L, hL, rfl, ne⟩ := mem_restrictLists.mp hl
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hL
  exact (R.vertCycle v hv).pull_firstReturn (firstReturn_inv ret) ne

/-- **The face lists restrict** when the face walk after the cut is the first return of the old face walk; each new
list keeps the colour of its old list. -/
theorem restrict_faceLists (K : OpenCut S C) (ret : FirstReturnOnEmbedding (facePerm S) (facePerm K.map) K.flag)
    {Ls : List (List D)} {c : Bool} (h : ∀ L ∈ Ls, IsCycleList (facePerm S) L ∧ ∀ x ∈ L, C.faceColour x = c) :
    ∀ L' ∈ restrictLists K.flag Ls, IsCycleList (facePerm K.map) L' ∧ ∀ e ∈ L', C.faceColour (K.flag e) = c := by
  intro L' hL'
  obtain ⟨L, hL, rfl, ne⟩ := mem_restrictLists.mp hL'
  exact ⟨(h L hL).1.pull_firstReturn ret ne, fun e he => (h L hL).2 _ ((mem_pullList _).mp he)⟩

/-- **The record invariant after a cut that merges and splits nothing**: when the rotation and the face walk after
the cut are the first returns of the old ones, the restricted lists are the records of the new map. -/
theorem RecInv.restrict {verts : List (D × List D)} {blacks whites outers : List (List D)}
    (R : RecInv S C verts blacks whites outers) (K : OpenCut S C)
    (vret : FirstReturnOnEmbedding S.left K.map.left K.flag)
    (fret : FirstReturnOnEmbedding (facePerm S) (facePerm K.map) K.flag) :
    RecInv K.map K.colouring (K.rootVerts (restrictLists K.flag (vertLists verts))) (restrictLists K.flag blacks)
      (restrictLists K.flag whites) (restrictLists K.flag outers) := by
  refine R.of_perm K (restrict_vertLists R K vret) (restrict_faceLists K fret R.blackCycle)
    (restrict_faceLists K fret R.whiteCycle) (restrict_faceLists K fret R.outerCycle)
    (flatten_restrictLists _ _) ?_
  have := flatten_restrictLists K.flag (blacks ++ whites ++ outers)
  simpa only [restrictLists, List.flatMap_append] using this

/-- After a cut that merges and splits nothing, the outer lists are the restricted old ones. -/
theorem OpenCut.outerOf_iff_restrict (K : OpenCut S C) {verts' : List (K.Dart × List K.Dart)}
    {bl wl : List (List K.Dart)} {outers : List (List D)}
    (R' : RecInv K.map K.colouring verts' bl wl (restrictLists K.flag outers)) {outer : D → Prop}
    (hout : ∀ x, outer x ↔ OuterListed outers x) (e : K.Dart) :
    K.outerOf outer e ↔ OuterListed (restrictLists K.flag outers) e := by
  refine K.outerOf_iff_of_lists R' (fun L' hL' => ?_) (fun f hf => outerListed_restrictLists.mpr ((hout _).mp hf)) e
  obtain ⟨L, hL, rfl, ne⟩ := mem_restrictLists.mp hL'
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ ne
  exact ⟨f, hf, (hout _).mpr ⟨L, hL, (mem_pullList _).mp hf⟩⟩

/-! ### The old records -/

variable {verts : List (D × List D)} {blacks whites outers : List (List D)}

omit [Fintype D] in
/-- Every listed vertex is a cycle of the inverse rotation. -/
theorem RecInv.vertList_cycle (R : RecInv S C verts blacks whites outers) :
    ∀ V ∈ vertLists verts, IsCycleList S.left⁻¹ V := by
  intro V hV
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hV
  exact R.vertCycle v hv

omit [Fintype D] in
/-- Every listed face is a cycle of the face walk. -/
theorem RecInv.face_cycle (R : RecInv S C verts blacks whites outers) :
    ∀ L ∈ blacks ++ whites ++ outers, IsCycleList (facePerm S) L := by
  intro L hL
  rcases List.mem_append.mp hL with h | h
  · rcases List.mem_append.mp h with h | h
    · exact (R.blackCycle L h).1
    · exact (R.whiteCycle L h).1
  · exact (R.outerCycle L h).1

omit [Fintype D] in
/-- The listed vertices are distinct lists. -/
theorem RecInv.vertLists_nodup (R : RecInv S C verts blacks whites outers) : (vertLists verts).Nodup :=
  nodup_of_flatten_nodup R.vertNodup fun V hV => (R.vertList_cycle V hV).ne_nil

omit [Fintype D] in
/-- The listed faces are distinct lists. -/
theorem RecInv.faces_nodup (R : RecInv S C verts blacks whites outers) : (blacks ++ whites ++ outers).Nodup :=
  nodup_of_flatten_nodup R.faceNodup fun L hL => (R.face_cycle L hL).ne_nil

omit [Fintype D] in
/-- The darts of the new face families, for families given by one function on the old lists. -/
theorem flatten_flatMap_families {E : Type} (g : List D → List (List E)) :
    (blacks.flatMap g ++ whites.flatMap g ++ outers.flatMap g).flatten =
      ((blacks ++ whites ++ outers).flatMap g).flatten := by
  rw [List.flatMap_append, List.flatMap_append]

end Transfer

end SymPlGH.Decision.Even.Open
