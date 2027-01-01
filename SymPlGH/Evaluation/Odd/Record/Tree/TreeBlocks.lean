module

public import SymPlGH.Evaluation.Odd.Record.Expression

/-!
# The blocks of a tree state and of a cap system

See Section 15.

The vertices of a tree state (`IsTreeState`) are its coupons: the states, and the coupons attached
at one letter. Reading the expression from the inside out, every vertex receives the positions of
its output letters in the current word; a coupon attached at a letter makes that output of its
parent internal and shifts the later positions; a reader on a letter is recorded on the output at
that position; juxtaposition shifts the positions of the right factor. A coupon attached at `L`
with label `g` transports the recorded reader slots of every output at a position before `L` by
the slot permutation `g` (`act g a`, Lemma 13.27: the coupon's loop carries the line of `R` past
the letters before it and back, twisted by `α_g`). The external outputs of a vertex are the
outputs that stay letters of the final word.

* `TreeVertex`: a coupon, the labels of the step that introduced it, and for each output either
  `none` (internal) or its position in the word with the slots of the readers applied to it.
* `treeVertices`, `treeBlockList`: the vertices of a tree state and its blocks: for every vertex
  the block index given by `blockIndex` and the positions of its external outputs, in the order
  of its outputs.
* `treePassers`, `passParity`, `treeOutputKeysP`, `treeBlockListP`: for every output the vertices whose
  slot lines passed it, the sum of their parities, and the keys (piece, twist, parity) of the outputs;
  `passersTwist_treeVertices`, `outputTwist_eq_passers`: the passers of an output are exactly the vertices
  whose labels multiply its twist.
* `CapVertex`, `capVertices`, `capBlockList`: the caps of a cap system with the two positions of
  the original word they close.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **A vertex of a tree state**: its coupon, the labels of the step that introduced it (the
coupon's own label last), for each output `none` if it is internal, and otherwise its position
in the word and the slots of the readers applied to it, in order; for a coupon attached at a
letter, the position of that letter (`grownAt`); and for each output the labels of the coupons
attached at later positions, which twist it (`twists`, in order). -/
structure TreeVertex (S : CouponSignature n) (G : Type) where
  coupon : Fin S.coupons
  labels : List G
  outputs : List (Option (ℕ × List ℕ))
  grownAt : Option ℕ
  twists : List (List G)

namespace TreeVertex

/-- Move the positions of the external outputs: `x ↦ f x`. -/
def movePositions (f : ℕ → ℕ) (v : TreeVertex S G) : TreeVertex S G :=
  { v with outputs := v.outputs.map fun o => o.map fun x => (f x.1, x.2), grownAt := v.grownAt.map f }

/-- Make the external output at position `p` internal. -/
def closeAt (p : ℕ) (v : TreeVertex S G) : TreeVertex S G :=
  { v with outputs := v.outputs.map fun o => o.bind fun x => if x.1 = p then none else some x }

/-- Transport the recorded reader slots of every external output at a position before `L` by
`act g a`, `a` the output letter, and record the twist `g` on it. -/
def transportBefore (act : G → Fin n → ℕ → ℕ) (L : ℕ) (g : G) (v : TreeVertex S G) :
    TreeVertex S G :=
  { v with
    outputs := v.outputs.mapIdx fun j o => o.map fun x =>
      if x.1 < L then
        match (S.output v.coupon)[j]? with
        | some a => (x.1, x.2.map (act g a))
        | none => x
      else x
    twists := v.twists.mapIdx fun j tw =>
      match v.outputs[j]? with
      | some (some x) => if x.1 < L then tw ++ [g] else tw
      | _ => tw }

/-- Record a reader with slot `i` on the external output at position `p`. -/
def readAt (p i : ℕ) (v : TreeVertex S G) : TreeVertex S G :=
  { v with outputs := v.outputs.map fun o => o.map fun x => if x.1 = p then (x.1, x.2 ++ [i]) else x }

/-- The positions of the external outputs, in the order of the outputs. -/
def positions (v : TreeVertex S G) : List ℕ := v.outputs.filterMap fun o => o.map Prod.fst

end TreeVertex

/-- A fresh vertex with its outputs at the positions `p, p + 1, …, p + m - 1`. -/
def freshVertex (k : Fin S.coupons) (labels : List G) (p m : ℕ) : TreeVertex S G :=
  ⟨k, labels, (List.range m).map fun j => some (p + j, []), none, List.replicate m []⟩

/-- **The product of the twists** of an output, in the order of application, the latest on the
left. -/
def twistProd [Monoid G] (tw : List G) : G := tw.foldl (fun acc g => g * acc) 1

/-- The accumulated twist of the output `j` of a vertex. -/
def TreeVertex.outputTwist [Monoid G] (v : TreeVertex S G) (j : ℕ) : G := twistProd (v.twists.getD j [])

/-- The piece and the accumulated twist at the output `j` of a vertex, on a word of pieces `U`. -/
def treeOutputKeys [Monoid G] {p : ℕ} (U : List (Fin p)) (x : TreeVertex S G) (j : ℕ) :
    Option (Fin p × G) :=
  ((x.outputs[j]?).bind fun o => o.bind fun y => U[y.1]?).map fun a => (a, x.outputTwist j)

/-- A fresh vertex grown at the letter at position `p`, its outputs at `p, …, p + m - 1`. -/
def grownVertex (k : Fin S.coupons) (labels : List G) (p m : ℕ) : TreeVertex S G :=
  { freshVertex k labels p m with grownAt := some p }

/-- **The step of a tree state at one position**: a coupon with one input attached at the letter at
position `p` (the recorded slots before `p` are transported by its label, the letter becomes
internal, the later positions move by the length `m` of the output minus one, a fresh vertex grown
at `p` takes the positions `p, …, p + m - 1`), a coupon with empty input inserted in the gap before
position `p` (the slots before `p` are transported by its label, the positions from `p` on move
by `m`, a fresh vertex takes the positions `p, …, p + m - 1`), or a reader at position `p`. Other
expressions leave the vertices unchanged. -/
def stepVertices (act : G → Fin n → ℕ → ℕ) (vs : List (TreeVertex S G)) (g₃ : G) :
    ∀ {v w : List (Fin n)} (B : Expr S v w), Expr.Labels G readers B → List (TreeVertex S G)
  | _, _, .tensor (.tensor (.id l) (.coupon k)) (.id _), ℓ =>
      if S.input k = [] then
        (vs.map fun x => (x.transportBefore act l.length ℓ.2.1.2.2).movePositions
            fun q => if l.length ≤ q then q + (S.output k).length else q) ++
          [freshVertex k [g₃, ℓ.1, ℓ.2.1.1, ℓ.2.1.2.1, ℓ.2.2, ℓ.2.1.2.2] l.length (S.output k).length]
      else
        (vs.map fun x => ((x.transportBefore act l.length ℓ.2.1.2.2).closeAt l.length).movePositions
            fun q => if l.length < q then q + (S.output k).length - 1 else q) ++
          [grownVertex k [g₃, ℓ.1, ℓ.2.1.1, ℓ.2.1.2.1, ℓ.2.2, ℓ.2.1.2.2] l.length (S.output k).length]
  | _, _, .tensor (.tensor (.id l) (.read _)) (.id _), ℓ =>
      vs.map fun x => x.readAt l.length ℓ.2.1.2.2.2.val
  | _, _, _, _ => vs

/-- **The vertices of a tree state**, read from the inside out: a state is a fresh vertex at
positions `0, …`, juxtaposition shifts the vertices of the right factor by the length of the left
word, and a composite applies `stepVertices`. -/
def treeVertices (act : G → Fin n → ℕ → ℕ) : ∀ {u v : List (Fin n)} (e : Expr S u v),
    Expr.Labels G readers e → List (TreeVertex S G)
  | _, _, .coupon k, g => [freshVertex k [g] 0 (S.output k).length]
  | _, _, .tensor (v := v) s s', ℓ =>
      treeVertices act s ℓ.2.1 ++
        (treeVertices act s' ℓ.2.2).map fun x => x.movePositions fun q => q + v.length
  | _, _, .comp s B, ℓ => stepVertices act (treeVertices act s ℓ.2.1) ℓ.1 B ℓ.2.2
  | _, _, _, _ => []

/-- **The blocks of a tree state** (Section 15): for every vertex its block index
and the positions of its external outputs. -/
def treeBlockList (act : G → Fin n → ℕ → ℕ) {m : ℕ} (blockIndex : TreeVertex S G → Fin m)
    {w : List (Fin n)} (t : Expr S [] w) (ℓ : Expr.Labels G readers t) : List (Fin m × List ℕ) :=
  (treeVertices act t ℓ).map fun x => (blockIndex x, x.positions)

/-! ### The parities passed to the outputs -/

/-- **The passers of a step**: for every vertex and output, the indices (in the final list of vertices) of the
coupons whose slot lines passed that output. A coupon attached at `L` passes exactly the outputs at positions
before `L` (the outputs whose twist it multiplies, `transportBefore`); its own outputs are not passed yet. -/
def stepPassers (vs : List (TreeVertex S G)) (ps : List (List (List ℕ))) :
    ∀ {v w : List (Fin n)} (B : Expr S v w), Expr.Labels G readers B → List (List (List ℕ))
  | _, _, .tensor (.tensor (.id l) (.coupon k)) (.id _), _ =>
      List.zipWith (fun (x : TreeVertex S G) (pss : List (List ℕ)) => pss.mapIdx fun j pj =>
        match x.outputs[j]? with
        | some (some y) => if y.1 < l.length then pj ++ [vs.length] else pj
        | _ => pj) vs ps ++ [List.replicate (S.output k).length []]
  | _, _, _, _ => ps

/-- **The passers of a tree state**, by the recursion of `treeVertices`: a juxtaposition passes nothing (the
passers of the right factor are shifted by the number of vertices of the left one), a step records its own index
on the outputs before its position. -/
def treePassers (act : G → Fin n → ℕ → ℕ) : ∀ {u v : List (Fin n)} (e : Expr S u v),
    Expr.Labels G readers e → List (List (List ℕ))
  | _, _, .coupon k, _ => [List.replicate (S.output k).length []]
  | _, _, .tensor s s', ℓ =>
      treePassers act s ℓ.2.1 ++
        (treePassers act s' ℓ.2.2).map fun pss => pss.map fun pj => pj.map (· + (treeVertices act s ℓ.2.1).length)
  | _, _, .comp s B, ℓ => stepPassers (treeVertices act s ℓ.2.1) (treePassers act s ℓ.2.1) B ℓ.2.2
  | _, _, _, _ => []

/-- **The accumulated parity of an output** (Section 15): the sum of the parities `ep` of the coupons
whose slot lines passed the output `j` of the vertex at index `i`, each read at its own index (the parity of a coupon
is read at the component reached at its gap, Lemma 15.24). -/
def passParity (ep : ℕ → TreeVertex S G → ZMod 2) (vs : List (TreeVertex S G)) (ps : List (List (List ℕ)))
    (i j : ℕ) : ZMod 2 :=
  (((ps.getD i []).getD j []).map fun k => (vs[k]?).elim 0 (ep k)).sum

/-- The keys of the output `j` of the vertex `x` at index `i`, on the word `U`: the piece, the accumulated twist
and the accumulated parity. -/
def treeOutputKeysP [Monoid G] {p : ℕ} (ep : ℕ → TreeVertex S G → ZMod 2) (U : List (Fin p))
    (vs : List (TreeVertex S G)) (ps : List (List (List ℕ))) (i : ℕ) (x : TreeVertex S G) (j : ℕ) :
    Option (Fin p × G × ZMod 2) :=
  ((x.outputs[j]?).bind fun o => o.bind fun y => U[y.1]?).map fun a => (a, x.outputTwist j, passParity ep vs ps i j)

/-- **The blocks of a tree state with the vertex index** (Section 15): for every vertex the block index given
by `blockIndexP` at its index and the positions of its external outputs. -/
def treeBlockListP (act : G → Fin n → ℕ → ℕ) {m : ℕ} (blockIndexP : ℕ → TreeVertex S G → Fin m)
    {w : List (Fin n)} (t : Expr S [] w) (ℓ : Expr.Labels G readers t) : List (Fin m × List ℕ) :=
  (treeVertices act t ℓ).mapIdx fun i x => (blockIndexP i x, x.positions)

/-- The label of the coupon of a vertex: the last of the labels of its step. -/
def TreeVertex.passLabel [One G] (v : TreeVertex S G) : G := v.labels.getLastD 1

/-- The label of the coupon of the vertex at index `k` of `vs` (`1` past the end). -/
def vertexLabel [One G] (vs : List (TreeVertex S G)) (k : ℕ) : G := (vs[k]?).elim 1 TreeVertex.passLabel

/-- **The passers of every output are the vertices whose labels twist it**: the passer lists have one entry per
vertex, their indices are indices of vertices, and for every vertex `i` and output `j` the twists of `j` are the
labels of the passers of `j`, in order. -/
structure PassersTwist [One G] (vs : List (TreeVertex S G)) (ps : List (List (List ℕ))) : Prop where
  length : ps.length = vs.length
  bound : ∀ pss ∈ ps, ∀ pj ∈ pss, ∀ k ∈ pj, k < vs.length
  twists : ∀ (i : ℕ) (hi : i < vs.length) (j : ℕ),
    vs[i].twists[j]? = ((ps.getD i [])[j]?).map (List.map (vertexLabel vs))

/-- The vertex label at an index of the first list in a concatenation is its label there. -/
theorem vertexLabel_append_left [One G] (vs ws : List (TreeVertex S G)) {k : ℕ} (hk : k < vs.length) :
    vertexLabel (vs ++ ws) k = vertexLabel vs k := by
  simp [vertexLabel, List.getElem?_append_left hk]

/-- Mapping vertices keeps the vertex labels. -/
theorem vertexLabel_map [One G] (f : TreeVertex S G → TreeVertex S G) (hf : ∀ x, (f x).labels = x.labels)
    (vs : List (TreeVertex S G)) (k : ℕ) : vertexLabel (vs.map f) k = vertexLabel vs k := by
  simp only [vertexLabel, List.getElem?_map]
  cases vs[k]? <;> simp [TreeVertex.passLabel, hf]

/-- A map preserving the twists and the labels of every vertex. -/
theorem PassersTwist.map [One G] {vs : List (TreeVertex S G)} {ps : List (List (List ℕ))} (h : PassersTwist vs ps)
    (f : TreeVertex S G → TreeVertex S G) (hft : ∀ x, (f x).twists = x.twists) (hfl : ∀ x, (f x).labels = x.labels) :
    PassersTwist (vs.map f) ps := by
  refine ⟨by simpa using h.length, by simpa using h.bound, fun i hi j => ?_⟩
  rw [List.length_map] at hi
  have hl : vertexLabel (vs.map f) = vertexLabel vs := funext (vertexLabel_map f hfl vs)
  simp only [List.getElem_map, hft, hl]
  exact h.twists i hi j

/-- **Juxtaposition**: the vertices and passers of the right factor follow those of the left one, the passer
indices shifted by the number of vertices of the left factor. -/
theorem PassersTwist.append [One G] {vs ws : List (TreeVertex S G)} {ps qs : List (List (List ℕ))}
    (h : PassersTwist vs ps) (h' : PassersTwist ws qs) (f : TreeVertex S G → TreeVertex S G)
    (hft : ∀ x, (f x).twists = x.twists) (hfl : ∀ x, (f x).labels = x.labels) :
    PassersTwist (vs ++ ws.map f) (ps ++ qs.map fun pss => pss.map fun pj => pj.map (· + vs.length)) := by
  have hw := h'.map f hft hfl
  refine ⟨by simp [h.length, h'.length], ?_, fun i hi j => ?_⟩
  · intro pss hpss pj hpj k hk
    rcases List.mem_append.mp hpss with hp | hp
    · have := h.bound pss hp pj hpj k hk
      simp only [List.length_append, List.length_map]; omega
    · obtain ⟨pss₀, hp₀, rfl⟩ := List.mem_map.mp hp
      obtain ⟨pj₀, hpj₀, rfl⟩ := List.mem_map.mp hpj
      obtain ⟨k₀, hk₀, rfl⟩ := List.mem_map.mp hk
      have := h'.bound pss₀ hp₀ pj₀ hpj₀ k₀ hk₀
      simp only [List.length_append, List.length_map]; omega
  · by_cases hiv : i < vs.length
    · rw [List.getElem_append_left hiv, h.twists i hiv j]
      have hpi : i < ps.length := h.length ▸ hiv
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hpi]
      cases hq : (ps[i]?.getD [])[j]? with
      | none => rfl
      | some pj =>
        simp only [Option.map_some]
        congr 1
        refine List.map_congr_left fun k hk => (vertexLabel_append_left _ _ ?_).symm
        have hmem : (ps[i]?.getD []) ∈ ps := by
          rw [List.getElem?_eq_getElem hpi]; exact List.getElem_mem hpi
        exact h.bound _ hmem pj (List.mem_of_getElem? hq) k hk
    · have hi' : i - vs.length < ws.length := by simp at hi; omega
      rw [List.getElem_append_right (by omega)]
      have e := hw.twists (i - vs.length) (by simpa using hi') j
      simp only [List.getElem_map] at e ⊢
      rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [h.length]; omega), h.length, List.getElem?_map]
      cases hq : qs[i - vs.length]? with
      | none => simp
      | some pss =>
        simp only [Option.map_some, Option.getD_some, List.getElem?_map]
        cases pss[j]? with
        | none => rfl
        | some pj =>
          simp only [Option.map_some, List.map_map]
          congr 1
          refine List.map_congr_left fun k _ => ?_
          simp only [Function.comp_apply, vertexLabel, List.getElem?_append_right (Nat.le_add_left _ _),
            Nat.add_sub_cancel]

/-- **A coupon attached at `L` with label `g`**: the twist `g` is recorded on the outputs before `L`, the new vertex
`vs.length` on their passers, and the fresh vertex `y` (with label `g`) has neither. -/
theorem PassersTwist.step [Monoid G] {vs : List (TreeVertex S G)} {ps : List (List (List ℕ))}
    (h : PassersTwist vs ps) (act : G → Fin n → ℕ → ℕ) (L : ℕ) (g : G) (f : TreeVertex S G → TreeVertex S G)
    (hft : ∀ x, (f x).twists = (x.transportBefore act L g).twists) (hfl : ∀ x, (f x).labels = x.labels)
    (y : TreeVertex S G) (m : ℕ) (hy : y.twists = List.replicate m []) (hyl : y.passLabel = g) :
    PassersTwist (vs.map f ++ [y])
      (List.zipWith (fun (x : TreeVertex S G) (pss : List (List ℕ)) => pss.mapIdx fun j pj =>
        match x.outputs[j]? with
        | some (some z) => if z.1 < L then pj ++ [vs.length] else pj
        | _ => pj) vs ps ++ [List.replicate m []]) := by
  have hlab : ∀ k < vs.length, vertexLabel (vs.map f ++ [y]) k = vertexLabel vs k := fun k hk => by
    rw [vertexLabel_append_left _ _ (by simpa using hk), vertexLabel_map f hfl]
  have hnew : vertexLabel (vs.map f ++ [y]) vs.length = g := by
    simp [vertexLabel, hyl]
  refine ⟨by simp [h.length], ?_, fun i hi j => ?_⟩
  · intro pss hpss pj hpj k hk
    simp only [List.length_append, List.length_map, List.length_singleton]
    rcases List.mem_append.mp hpss with hp | hp
    · obtain ⟨i, hi1, hi2, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.getElem_zipWith] at hpj
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hpj
      simp only [List.getElem_mapIdx] at hk
      have hb := h.bound _ (List.getElem_mem (l := ps) (by simp at hi1; exact hi1.2)) _ (List.getElem_mem (by simpa using hj))
      split at hk
      · split_ifs at hk
        · rcases List.mem_append.mp hk with hk | hk
          · have := hb k hk; omega
          · simp at hk; omega
        · have := hb k hk; omega
      · have := hb k hk; omega
    · simp at hp; subst hp; simp at hpj; rcases hpj with ⟨-, rfl⟩; simp at hk
  · simp only [List.length_append, List.length_map, List.length_singleton] at hi
    by_cases hiv : i < vs.length
    · have hpi : i < ps.length := h.length ▸ hiv
      rw [List.getElem_append_left (by simpa using hiv), List.getElem_map, hft]
      have e := h.twists i hiv j
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpi, Option.getD_some] at e
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [h.length, hiv]),
        List.getElem?_zipWith, List.getElem?_eq_getElem hiv, List.getElem?_eq_getElem hpi]
      simp only [Option.getD_some, TreeVertex.transportBefore, List.getElem?_mapIdx, e]
      cases hq : ps[i][j]? with
      | none => rfl
      | some pj =>
        have hb : ∀ k ∈ pj, k < vs.length := h.bound _ (List.getElem_mem hpi) pj (List.mem_of_getElem? hq)
        have hpj : pj.map (vertexLabel (vs.map f ++ [y])) = pj.map (vertexLabel vs) :=
          List.map_congr_left fun k hk => hlab k (hb k hk)
        refine congrArg some ?_
        rcases vs[i].outputs[j]? with _ | _ | z
        · exact hpj.symm
        · exact hpj.symm
        · dsimp only
          split_ifs <;> simp [hpj, hnew]
    · obtain rfl : i = vs.length := by omega
      rw [List.getElem_append_right (by simp), List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [h.length])]
      simp only [List.length_map, Nat.sub_self, List.getElem_cons_zero, List.length_zipWith, h.length,
        Nat.min_self, List.getElem?_cons_zero, Option.getD_some, hy, List.getElem?_replicate]
      split_ifs <;> simp

/-- **A cap of a cap system**: its coupon, the labels of its step (the coupon's label last), and
the positions of the original word it closes. -/
structure CapVertex (S : CouponSignature n) (G : Type) where
  coupon : Fin S.coupons
  labels : List G
  positions : List ℕ

/-- **The caps of a cap system** (for Lemma 15.23), with `orig` the original positions of the letters of
the current word: a cap coupon at position `p` closes the original positions of the letters
`p, …` it consumes, and the rest continues on the remaining word. -/
def capVertices : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e → List ℕ →
    List (CapVertex S G)
  | _, _, .comp (.tensor (.tensor (.id l) (.coupon k)) (.id _)) rest, ℓ, orig =>
      ⟨k, [ℓ.1, ℓ.2.1.1, ℓ.2.1.2.1.1, ℓ.2.1.2.1.2.1, ℓ.2.1.2.2, ℓ.2.1.2.1.2.2],
          (orig.drop l.length).take (S.input k).length⟩ ::
        capVertices rest ℓ.2.2 (orig.take l.length ++ orig.drop (l.length + (S.input k).length))
  | _, _, _, _, _ => []

/-- **The blocks of a cap system**: for every cap its block index and the two positions of the
original word it closes. -/
def capBlockList {m : ℕ} (blockIndex : CapVertex S G → Fin m) {w : List (Fin n)}
    (c : Expr S w []) (ℓ : Expr.Labels G readers c) : List (Fin m × List ℕ) :=
  (capVertices c ℓ (List.range w.length)).map fun x => (blockIndex x, x.positions)

end SymPlGH.Evaluation.Odd.Record
