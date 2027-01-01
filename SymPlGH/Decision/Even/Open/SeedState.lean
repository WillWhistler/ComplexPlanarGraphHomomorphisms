module

public import SymPlGH.Decision.Even.Open.SeedKit
public import SymPlGH.Decision.Even.Open.SeedHost
public import SymPlGH.Decision.Even.Open.SeedMap
public import SymPlGH.Decision.Even.Open.FreshNames

/-!
# The seed state of the open reduction

Lemma 14.21 (the entrance at a fixed colouring: start with `B_{f,j}` for `j ≡ m mod h`; for
`m > 1` the carry is contracted against `J_j`, placing the first output at the next `R → L` incidence and crossing the
residual output past the next corner stem; thus each `R → L` edge receives `H_{xy}^2` from `E`), Section 14
(the description of the state follows at the entrance by expanding the contraction in coordinates) and Theorem 42.1
(a physical leg is split off there and run through that corner to the boundary).

**The seed state** (`SeedMap.state`) of a seed map at a kit, its entrance coupons and a vertex coupon for every vertex:

* the corner of the dart `(v, i)` is black for even `i`, white for odd `i`; the white corners `c_1, …, c_m` of a vertex
  are the darts `(v, 1), (v, 3), …, (v, 2m - 1)`, the black corners `b_i = (v, 2i)` lie between `c_i` and `c_{i+1}`;
* the root tree of `v` is a COPY vertex with the strips `S_1, …, S_{m-1}` and the decoder of its vertex coupon (and the
  leaf of its mark at a port): the strip `S_i` on the stem of `b_i` is the strip of the dual of the string of grade
  `g_i`, the grades `g_m = g` (the grade of the coupon), `g_{i} = p(g_{i+1})`;
* the white corner `c_1` holds the first side of `S_1`, the corner `c_i` the second side of `S_{i-1}` and the first side
  of `S_i`, the corner `c_m` the second side of `S_{m-1}` and the decoder legs (and the mark);
* the old content of `c_1` is the identity of its legs, of `c_i` the junction of grade `g_i`, of `c_m` the vertex coupon
  contracted with the junction of grade `g` (`SeedMap.content`); every white face reads its corners in pairs, the
  corner of a vertex of `R` and the corner of a vertex of `L` across an `R → L` edge, and the pair carries the edge
  coupon contracted with the contents of its two corners (`SeedMap.pairMap`); the region map of a face is the product
  of its pairs (`regionOf`);
* the letter of a leg is read off its dart and its position; past the names of the darts every letter recurs, so every
  letter has fresh names (`SeedMap.supply_ltr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open scoped BigOperators

namespace SeedMap

variable {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V)

section Dec

variable (Kt : OpenKit) (vcp : V → VCoupon)

/-- The legs of the decoder of a vertex. -/
def decLegs (v : V) : List ℕ :=
  (List.range (Kt.decWord (SM.shore v) (vcp v).dec).length).map fun j => SM.nm (SM.root v) j

end Dec

variable {Kt : OpenKit} (EK : EntKit Kt) (vcp : V → VCoupon)

/-- **The grade of the white corner `i` of a vertex** (`1 ≤ i ≤ m`): `p^{m - i}` of the grade of its coupon. -/
def gr (v : V) (i : ℕ) : ℕ := (predGrade EK.N)^[SM.half v - i] (vcp v).grade

/-- The string of the strip on the black corner `b_i` of a vertex. -/
def stripWord (v : V) (i : ℕ) : Word := EK.str (SM.shore v) (SM.gr EK vcp v i)

/-- **The dart of the black corner `b_i`** of a vertex, `(v, 2i)` (read modulo the degree). -/
def stripDart (v : V) (i : ℕ) : SM.D :=
  ⟨v, ⟨(2 * i) % (2 * SM.half v), Nat.mod_lt _ (by have := SM.half_pos v; omega)⟩⟩

/-- The legs of the first side of the strip on `b_i` (on the string). -/
def stripA (v : V) (i : ℕ) : List ℕ :=
  (List.range (SM.stripWord EK vcp v i).length).map fun j => SM.nm (SM.stripDart v i) j

/-- The legs of the second side of the strip on `b_i` (on the dual string). -/
def stripB (v : V) (i : ℕ) : List ℕ :=
  (List.range (SM.stripWord EK vcp v i).length).map fun j =>
    SM.nm (SM.stripDart v i) ((SM.stripWord EK vcp v i).length + j)

/-- The corner name of the black corner `b_i` of a vertex. -/
def leafName (v : V) (i : ℕ) : ℕ := SM.cnm (SM.stripDart v i)

/-- The mark of a vertex: the first mark at the first port, the second at the second port. -/
def markOf (v : V) : List ℕ :=
  if v = SM.port₁ then [markOne] else if v = SM.port₂ then [markTwo] else []

/-- **The root tree of a vertex**: a COPY vertex with the strips on the black corners `b_1, …, b_{m-1}`, the decoder of
the vertex coupon and the leaf of its mark. -/
def tree (v : V) : CTree :=
  .copy (CForest.ofList (((List.range (SM.half v - 1)).map fun i =>
      CTree.strip (WordNode.dualWord (SM.stripWord EK vcp v (i + 1))) (SM.stripA EK vcp v (i + 1))
        (SM.stripB EK vcp v (i + 1)) (.leaf (SM.leafName v (i + 1)))) ++
    [CTree.decoder (vcp v).dec (SM.decLegs Kt vcp v)] ++ (SM.markOf v).map CTree.leaf))

/-- **The legs of the white corner `c_i` of a vertex** (`1 ≤ i ≤ m`), in contour order. -/
def cornerLegs (v : V) (i : ℕ) : List ℕ :=
  (if i = 1 then [] else SM.stripB EK vcp v (i - 1)) ++
    (if i = SM.half v then SM.decLegs Kt vcp v else SM.stripA EK vcp v i)

/-- **The contents of the white corner `c_i`** of a vertex, at its legs `l` and the assignment `w` of the string of
grade one at its incidence: at `c_m` the vertex coupon (contracted with the junction of its grade when `m > 1`), at
`c_1` (when `m > 1`) the identity, between them the junction of the grade of the corner. -/
def content (v : V) (i : ℕ) (l w : List ℕ) : ℂ :=
  if i = SM.half v then
    if i = 1 then (vcp v).B (w.reverse ++ l)
    else sumOver Kt.dim (EK.str (SM.shore v) (vcp v).grade) fun t =>
      (vcp v).B (t.reverse ++ l.drop (SM.stripB EK vcp v (i - 1)).length) *
        EK.jn (SM.shore v) (vcp v).grade (t ++ (w.reverse ++ l.take (SM.stripB EK vcp v (i - 1)).length))
  else if i = 1 then (if w = l then 1 else 0)
  else EK.jn (SM.shore v) (SM.gr EK vcp v i)
    (l.drop (SM.stripB EK vcp v (i - 1)).length ++ (w.reverse ++ l.take (SM.stripB EK vcp v (i - 1)).length))

/-- The index `i` of the white corner `c_i = (v, 2i - 1)` of a dart (the dart `(v, 2i - 1)`). -/
def cornerIdx (d : SM.D) : ℕ := (d.2.val + 1) / 2

/-- **The contents of the corner of a dart** (a white corner). -/
def segOf (d : SM.D) : List Item :=
  if d.2.val % 2 = 1 then
    (SM.cornerLegs EK vcp d.1 (SM.cornerIdx d)).map Sum.inl ++
      (if SM.cornerIdx d = SM.half d.1 then (SM.markOf d.1).map Sum.inr else [])
  else []

/-- The legs of the corner of a dart. -/
def legsOf (d : SM.D) : List ℕ := if d.2.val % 2 = 1 then SM.cornerLegs EK vcp d.1 (SM.cornerIdx d) else []

/-- **The map of a pair** of white corners across an `R → L` edge, the corner `y` of the vertex of `R` first: the edge
coupon contracted with the contents of the two corners at their incidences. -/
def pairMap (y y' : SM.D) (l : List ℕ) : ℂ :=
  sumOver Kt.dim (EK.str true 1 ++ EK.str false 1) fun w =>
    EK.edge w * SM.content EK vcp y.1 (SM.cornerIdx y) (l.take (SM.legsOf EK vcp y).length)
        (w.take (EK.str true 1).length) *
      SM.content EK vcp y'.1 (SM.cornerIdx y') (l.drop (SM.legsOf EK vcp y).length)
        (w.drop (EK.str true 1).length)

/-- **The region map of a list of corners read in pairs.** -/
def regionOf : List SM.D → List ℕ → ℂ
  | y :: y' :: ys, l =>
      SM.pairMap EK vcp y y' (l.take ((SM.legsOf EK vcp y).length + (SM.legsOf EK vcp y').length)) *
        regionOf ys (l.drop ((SM.legsOf EK vcp y).length + (SM.legsOf EK vcp y').length))
  | _, _ => 1

/-- The letters of the names at a dart, by position: the decoder legs at a root, the two sides of the strip at a
black corner, the string of grade one at a white corner (the names of its incidence, summed inside the region). -/
def letterAt (d : SM.D) (j : ℕ) : Letter :=
  if d.2.val = 0 then (Kt.decWord (SM.shore d.1) (vcp d.1).dec).getD j default
  else if d.2.val % 2 = 0 then
    (SM.stripWord EK vcp d.1 (d.2.val / 2) ++ WordNode.dualWord (SM.stripWord EK vcp d.1 (d.2.val / 2))).getD j default
  else (EK.str (SM.shore d.1) 1).getD j default

/-- **The letter of a leg**; past the names of the darts every letter recurs, so every letter has fresh names. -/
def ltr (n : ℕ) : Letter :=
  if h : (Nat.unpair n).1 < Fintype.card SM.D then
    SM.letterAt EK vcp ((Fintype.equivFin SM.D).symm ⟨(Nat.unpair n).1, h⟩) (Nat.unpair n).2
  else (((Nat.unpair n).1 - Fintype.card SM.D) / 2, decide (((Nat.unpair n).1 - Fintype.card SM.D) % 2 = 1))

/-- **Every letter has fresh names in the seed state.** -/
theorem supply_ltr : Supply (SM.ltr EK vcp) := by
  intro w a
  obtain ⟨x, b⟩ := a
  refine ⟨Nat.pair (Fintype.card SM.D + (2 * x + b.toNat)) (w.foldr max 0 + 1), fun hw => ?_, ?_⟩
  · have h1 := le_foldr_max_of_mem hw
    have h2 := Nat.right_le_pair (Fintype.card SM.D + (2 * x + b.toNat)) (w.foldr max 0 + 1)
    omega
  · unfold ltr
    simp only [Nat.unpair_pair, show ¬Fintype.card SM.D + (2 * x + b.toNat) < Fintype.card SM.D by omega,
      ↓reduceDIte, Nat.add_sub_cancel_left]
    cases b
    · simp only [Bool.toNat_false, Prod.mk.injEq, decide_eq_false_iff_not]
      exact ⟨by omega, by omega⟩
    · simp only [Bool.toNat_true, Prod.mk.injEq, decide_eq_true_eq]
      exact ⟨by omega, by omega⟩

/-- **The seed state.** -/
def state : OState SM.D where
  S := SM.S
  C := SM.C
  verts := (Finset.univ.toList : List V).map fun v => ⟨SM.root v, SM.rest v, SM.tree EK vcp v⟩
  blacks := SM.blacks
  whites := SM.whites.map fun ds => ⟨ds, SM.regionOf EK vcp (SM.readCorners ds)⟩
  pieces := [.face SM.outer]
  outerMap := SM.regionOf EK vcp SM.outerCorners
  cname := SM.cnm
  seg := SM.segOf EK vcp
  fringes := fun _ => []
  ltr := SM.ltr EK vcp
  legs := (Finset.univ.toList : List V).flatMap fun v => (SM.tree EK vcp v).legs
  corners := SM.blacks.flatten.map fun e => SM.cnm (SM.right e)

end SeedMap

end SymPlGH.Decision.Even.Open
