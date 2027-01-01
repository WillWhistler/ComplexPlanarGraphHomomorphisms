module

public import SymPlGH.Paper.FacesForVerticesPlane
public import SymPlGH.Problem.Reverse.ReverseFacePublicEvenQuery
public import SymPlGH.Statement.PlaneGraphSelectiveSubdivision
public import SymPlGH.Hardness.Sorted.PlanarClassQuotient
public import SymPlGH.Paper.Example.Euler

/-!
# The face instance is plane and of linear size

For a plane Eulerian multigraph `G`, the face instance `G•` of faces for vertices
(Section 16, the reverse construction) is plane and has size linear in that of
`G`:
* it has at most `2|E|` pieces, at most `3p` arm edges per piece, and at most
  `N - 1` leaves at each vertex (`faceInstance_size`);
* for the shading read from a checkerboard colouring of a rotation system of `G`,
  the face instance is plane (`partitionFunction_twinned_eq_of_plane'`).

Planarity is read from the plane drawing of the face fans with their radial
sleeves: replicating the arms, subdividing extra copies of sleeve edges into
leaves and contracting the sleeves gives the face instance.
-/

@[expose] public section

noncomputable section


namespace SymPlGH.Paper.FacesForVertices

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.ProjectingSpider
open scoped BigOperators Classical

/-! ## The face instance as a multigraph, and its size -/

section Size

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : MultiGraph V E} (S : Shading G)

namespace Shading

/-- The face instance as a multigraph: arms and leaf edges run from the vertices
of `G` to the right vertices. -/
def faceInstanceGraph (p N : ℕ) :
    MultiGraph (V ⊕ (S.Piece ⊕ S.Leaf p N)) (S.Arm p ⊕ S.Leaf p N) where
  src e := .inl ((S.faceInstance p N).left e)
  dst e := .inr ((S.faceInstance p N).right e)

omit [Fintype V] [DecidableEq V] in
/-- At most `2|E|` pieces: a face with `k` corners has `2k - 3 < 2k` pieces. -/
theorem pieceCount_le : S.pieceCount ≤ 2 * Fintype.card E := by
  rw [pieceCount_eq, Fintype.card_congr S.step, Fintype.card_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  rw [Fintype.card_fin]
  omega

omit [Fintype V] [DecidableEq V] in
theorem copies_le {p : ℕ} (hp : 0 < p) (s : ReverseFaceStar V) (j : Fin 3) : s.copies p j ≤ p := by
  unfold ReverseFaceStar.copies
  split_ifs <;> omega

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- At most `3p` arm edges per piece. -/
theorem armCount_le {p : ℕ} (hp : 0 < p) : Fintype.card (S.Arm p) ≤ 3 * p * S.pieceCount := by
  rw [Fintype.card_sigma, pieceCount, ← Finset.card_univ, Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Fintype.card_sigma, Fin.sum_univ_three]
  simp only [Fintype.card_fin, mul_one]
  have h0 := copies_le hp (S.piece x) 0
  have h1 := copies_le hp (S.piece x) 1
  have h2 := copies_le hp (S.piece x) 2
  omega

omit [Fintype V] in
theorem leafCount_lt {p N : ℕ} (hN : 0 < N) (v : V) : S.leafCount p N v < N :=
  Nat.mod_lt _ hN

/-- At most `N - 1` leaves at each vertex. -/
theorem leafTotal_le {p N : ℕ} (hN : 0 < N) : S.leafTotal p N ≤ (N - 1) * Fintype.card V := by
  rw [leafTotal, Fintype.card_sigma, ← Finset.card_univ, Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have := S.leafCount_lt (p := p) hN v
  simp only [Fintype.card_fin, mul_one]
  omega

/-- **The face instance has linear size**: at most `(N + 2)(|V| + |E|)` vertices
and at most `(6p + N)(|V| + |E|)` edge occurrences. -/
theorem faceInstance_size {p N : ℕ} (hp : 0 < p) (hN : 0 < N) :
    Fintype.card (V ⊕ (S.Piece ⊕ S.Leaf p N)) ≤ (N + 2) * (Fintype.card V + Fintype.card E) ∧
      Fintype.card (S.Arm p ⊕ S.Leaf p N) ≤ (6 * p + N) * (Fintype.card V + Fintype.card E) := by
  have h1 := S.pieceCount_le
  have h2 := S.armCount_le hp
  have h3 := S.leafTotal_le (p := p) hN
  simp only [Fintype.card_sum]
  change Fintype.card V + (S.pieceCount + S.leafTotal p N) ≤ _ ∧ Fintype.card (S.Arm p) +
    S.leafTotal p N ≤ _
  constructor
  · rcases N with _ | N
    · omega
    · simp only [Nat.add_sub_cancel] at h3
      nlinarith
  · rcases N with _ | N
    · omega
    · simp only [Nat.add_sub_cancel] at h3
      have : 3 * p * S.pieceCount ≤ 6 * p * Fintype.card E := by nlinarith
      nlinarith

end Shading

end Size

/-! ## The pieces of a fan and the columns of the fan graph -/

section Fan

variable {V : Type}

/-- The piece at position `n` of the fan of the root `c` with further corners
`a 0, …, a (L-1)`: triangles at even positions, doubled spokes at odd positions,
and the last doubled spoke at the end. -/
def fanStarAt (c : V) (a : ℕ → V) (L n : ℕ) : ReverseFaceStar V :=
  if n + 2 = 2 * L then ⟨true, ![c, a (L - 1), a (L - 1)]⟩
  else if n % 2 = 0 then ⟨false, ![c, a (n / 2), a (n / 2 + 1)]⟩
  else ⟨true, ![c, a (n / 2), a (n / 2)]⟩

/-- The corners after the root, extended to all of `ℕ`. -/
def extendCorners (c : V) {L : ℕ} (a : Fin L → V) (k : ℕ) : V :=
  if h : k < L then a ⟨k, h⟩ else c

theorem extendCorners_succ (c : V) {L : ℕ} (a : Fin (L + 1) → V) (k : ℕ) :
    extendCorners c (fun i : Fin L => a i.succ) k = extendCorners c a (k + 1) := by
  unfold extendCorners
  by_cases hk : k < L
  · simp only [hk, show k + 1 < L + 1 by omega, ↓reduceDIte]; rfl
  · simp only [hk, show ¬ (k + 1 < L + 1) by omega, ↓reduceDIte]

/-- The fan of a root and a list of further corners, piece by piece. -/
theorem reverseFaceFan_ofFn (c : V) :
    ∀ (L : ℕ) (a : Fin L → V), reverseFaceFan c (List.ofFn a) =
      List.ofFn (fun n : Fin (2 * L - 1) => fanStarAt c (extendCorners c a) L n)
  | 0, a => by simp [reverseFaceFan]
  | 1, a => by
    rw [List.ofFn_succ, List.ofFn_zero]
    simp [reverseFaceFan, fanStarAt, extendCorners]
  | L + 2, a => by
    have ih := reverseFaceFan_ofFn c (L + 1) (fun i : Fin (L + 1) => a i.succ)
    rw [List.ofFn_succ (f := fun i : Fin (L + 1) => a i.succ)] at ih
    rw [List.ofFn_succ (f := a), List.ofFn_succ (f := fun i : Fin (L + 1) => a i.succ)]
    simp only [reverseFaceFan]
    rw [ih]
    conv_rhs => rw [List.ofFn_congr (show 2 * (L + 2) - 1 = (2 * (L + 1) - 1) + 1 + 1 by omega),
      List.ofFn_succ, List.ofFn_succ]
    simp only [Fin.val_cast, Fin.val_zero, Fin.val_succ]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg List.ofFn (funext fun n => ?_)))
    · simp [fanStarAt, extendCorners]
    · unfold fanStarAt
      split_ifs with h1 h2 <;> first | omega | simp_all [extendCorners]
    · simp only [fanStarAt, extendCorners_succ]
      have h2 : ((n : ℕ) + 1 + 1) / 2 = (n : ℕ) / 2 + 1 := by omega
      split_ifs with g1 g2 g3 g4 g5 g6 <;> try omega
      · rw [show L + 2 - 1 = L + 1 - 1 + 1 by omega]
      · rw [h2]
      · rw [h2]

/-- The position of a column of the fan graph in the fan list. -/
def columnIndex {L : ℕ} : ReverseFanColumn L → ℕ
  | .inl j => if j.val + 1 = L then 2 * L - 2 else 2 * j.val + 1
  | .inr j => 2 * j.val

theorem columnIndex_lt {L : ℕ} (col : ReverseFanColumn L) : columnIndex col < 2 * L - 1 := by
  rcases col with j | j
  · have := j.isLt; simp only [columnIndex]; split_ifs <;> omega
  · have := j.isLt; simp only [columnIndex]; omega

theorem columnIndex_injective {L : ℕ} :
    Function.Injective fun col : ReverseFanColumn L => (⟨columnIndex col, columnIndex_lt col⟩ :
      Fin (2 * L - 1)) := by
  rintro (i | i) (j | j) h <;> have hi := i.isLt <;> have hj := j.isLt <;>
    simp only [Fin.mk.injEq, columnIndex] at h
  · congr 1; ext; split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · congr 1; ext; omega

/-- Columns of the fan graph and positions of the fan list. -/
def columnEquiv (L : ℕ) : ReverseFanColumn L ≃ Fin (2 * L - 1) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨columnIndex_injective, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩)

theorem columnEquiv_val {L : ℕ} (col : ReverseFanColumn L) :
    (columnEquiv L col : ℕ) = columnIndex col := rfl

/-- The corners of the closed walk of a root and a list of further corners. -/
theorem walkCorner_ofFn (c : V) {L : ℕ} (a : Fin L → V) (n : ℕ) :
    walkCorner c (List.ofFn a) n = if n = 0 then c else extendCorners c a (n - 1) := by
  unfold walkCorner extendCorners
  rw [List.getD_eq_getElem?_getD]
  rcases n with _ | n
  · simp
  · simp only [List.cons_append, List.getElem?_cons_succ, Nat.add_sub_cancel]
    by_cases h : n < L
    · rw [List.getElem?_append_left (by simpa using h)]
      simp [h]
    · simp only [h, ↓reduceDIte]
      by_cases h' : n = L
      · subst h'
        rw [List.getElem?_append_right (by simp)]
        simp
      · rw [List.getElem?_eq_none (by simp; omega)]
        simp

/-- The piece at the position of a column has the corners of the column. -/
theorem fanStarAt_columnIndex_corner (c : V) {L : ℕ} (a : Fin L → V) (col : ReverseFanColumn L)
    (k : Fin 3) :
    (fanStarAt c (extendCorners c a) L (columnIndex col)).corner k =
      walkCorner c (List.ofFn a) (col.corner k) := by
  rw [walkCorner_ofFn]
  rcases col with j | j
  · have hj := j.isLt
    have hs : fanStarAt c (extendCorners c a) L (columnIndex (.inl j : ReverseFanColumn L)) =
        ⟨true, ![c, extendCorners c a j, extendCorners c a j]⟩ := by
      by_cases h : (j : ℕ) + 1 = L
      · have hidx : columnIndex (Sum.inl j : ReverseFanColumn L) = 2 * L - 2 := by
          simp [columnIndex, h]
        rw [hidx]
        unfold fanStarAt
        rw [ite_eq_left (by omega), show L - 1 = (j : ℕ) by omega]
      · have hidx : columnIndex (Sum.inl j : ReverseFanColumn L) = 2 * j + 1 := by
          simp [columnIndex, h]
        rw [hidx]
        unfold fanStarAt
        rw [ite_eq_right (by
            omega), ite_eq_right (by omega), show (2 * (j : ℕ) + 1) / 2 = j by omega]
    rw [hs]
    fin_cases k <;> simp [ReverseFanColumn.corner]
  · have hj := j.isLt
    have hs : fanStarAt c (extendCorners c a) L (columnIndex (.inr j : ReverseFanColumn L)) =
        ⟨false, ![c, extendCorners c a j, extendCorners c a (j + 1)]⟩ := by
      have hidx : columnIndex (Sum.inr j : ReverseFanColumn L) = 2 * j := rfl
      rw [hidx]
      unfold fanStarAt
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show 2 * (j : ℕ) / 2 = j by omega]
    rw [hs]
    fin_cases k <;> simp [ReverseFanColumn.corner, ReverseFanColumn.cell]

end Fan

/-! ## The shading read from the black face orbits -/

section BlackShading

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

variable {V E W E' : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype W] [Fintype E']
  [DecidableEq E'] {G : PlanarCounting.Statement.MultiGraph V E} {K : PlanarHom.MultiGraph W E'}
  (R : RotationRows K) (black : Dart E' → Bool)
  (stable : ∀ a, black ((R.rotation * reversePerm E') a) = black a)
  (contrasts : ∀ a, black (reversePerm E' a) = !black a)
  (ev : V ≃ W) (ee : E ≃ E')
  (hsrc : ∀ e, K.src (ee e) = ev (G.src e)) (hdst : ∀ e, K.dst (ee e) = ev (G.dst e))

/-- The vertex of `G` at which a black visit arrives. -/
def blackArrival (v : DisplacedBlackVisit (R.rotation * reversePerm E') black) : V :=
  ev.symm (reverseBlackFaceArrival (R := R) black stable v)

/-- The number of corners after the root of a black face. -/
abbrev blackTail (o : DisplacedBlackOrbit (R.rotation * reversePerm E') black) : ℕ :=
  displacedBlackVisitTail (R.rotation * reversePerm E') black o

/-- The black dart of a visit. -/
abbrev visitDart (v : DisplacedBlackVisit (R.rotation * reversePerm E') black) : Dart E' :=
  (displacedBlackVisitRead (R.rotation * reversePerm E') black stable v).val

omit [Fintype W] [Fintype E'] in
theorem visitDart_succ (o : DisplacedBlackOrbit (R.rotation * reversePerm E') black) (i : ℕ)
    (h1 : i + 1 < blackTail R black o + 1) (h0 : i < blackTail R black o + 1) :
    visitDart R black stable ⟨o, ⟨i + 1, h1⟩⟩ =
      (R.rotation * reversePerm E') (visitDart R black stable ⟨o, ⟨i, h0⟩⟩) := by
  simp only [visitDart, displacedBlackVisitRead, Function.iterate_succ_apply']

omit [Fintype W] in
theorem visitDart_zero (o : DisplacedBlackOrbit (R.rotation * reversePerm E') black) :
    visitDart R black stable ⟨o, 0⟩ =
      (R.rotation * reversePerm E') (visitDart R black stable ⟨o, Fin.last _⟩) := by
  simp only [visitDart, displacedBlackVisitRead, Fin.val_zero, Function.iterate_zero, id_eq,
    Fin.val_last]
  rw [← Function.iterate_succ_apply' (f := ⇑(R.rotation * reversePerm E')), Nat.succ_eq_add_one,
    displacedBlackVisitTail_succ, Function.iterate_minimalPeriod]

omit [Fintype W] [Fintype E'] in
theorem dartPair_face (d : Dart E') :
    (K.dartPair ((R.rotation * reversePerm E') d)).1 = (K.dartPair (reversePerm E' d)).1 := by
  rw [Equiv.Perm.mul_apply, RotationRows.rotation_host]

theorem finRotate_symm_val {L : ℕ} (i : Fin (L + 1)) :
    (((finRotate (L + 1)).symm i : Fin (L + 1)) : ℕ) = if (i : ℕ) = 0 then L else i - 1 := by
  set x := (finRotate (L + 1)).symm i with hx
  have hi : finRotate (L + 1) x = i := by rw [hx, Equiv.apply_symm_apply]
  have hc := coe_finRotate x
  rw [hi] at hc
  have := x.isLt
  split_ifs at hc with h
  · rw [ite_eq_left hc, h, Fin.val_last]
  · have hne : (x : ℕ) < L := by
      have : x ≠ Fin.last L := h
      exact Fin.val_lt_last this
    rw [ite_eq_right (by omega)]; omega

omit [Fintype V] [DecidableEq V] [Fintype W] [Fintype E'] in
theorem black_walk_corner (o : DisplacedBlackOrbit (R.rotation * reversePerm E') black) (j : ℕ)
    (hj : j < blackTail R black o + 1) :
    walkCorner (blackArrival R black stable ev ⟨o, 0⟩)
      (List.ofFn fun i : Fin (blackTail R black o) => blackArrival R black stable ev
        ⟨o, i.succ⟩) j =
      blackArrival R black stable ev ⟨o, ⟨j, hj⟩⟩ := by
  rw [walkCorner_ofFn]
  rcases j with _ | j
  · rfl
  · rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
    unfold extendCorners
    rw [dite_eq_left (show j < blackTail R black o by omega)]
    rfl

omit [Fintype V] [DecidableEq V] [Fintype W] [Fintype E'] in
theorem blackWalkCorner_last (o : DisplacedBlackOrbit (R.rotation * reversePerm E') black) :
    walkCorner (blackArrival R black stable ev ⟨o, 0⟩)
      (List.ofFn fun i : Fin (blackTail R black o) => blackArrival R black stable ev ⟨o, i.succ⟩)
      (blackTail R black o + 1) = blackArrival R black stable ev ⟨o, 0⟩ := by
  rw [walkCorner_ofFn, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
  unfold extendCorners
  rw [dite_eq_right (lt_irrefl _)]

omit [Fintype V] [DecidableEq V] [Fintype W] [Fintype E'] in
theorem blackArrival_eq (v : DisplacedBlackVisit (R.rotation * reversePerm E') black) :
    blackArrival R black stable ev v =
      ev.symm (K.dartPair (reversePerm E' (visitDart R black stable v))).1 := rfl

omit [Fintype V] [DecidableEq V] [Fintype W] in
/-- The step before a visit runs from the start of its black dart to its arrival. -/
theorem visit_corners (v : DisplacedBlackVisit (R.rotation * reversePerm E') black) :
    walkCorner (blackArrival R black stable ev ⟨v.1, 0⟩)
        (List.ofFn fun i : Fin (blackTail R black v.1) =>
          blackArrival R black stable ev ⟨v.1, i.succ⟩)
        ((finRotate _).symm v.2 : Fin (blackTail R black v.1 + 1)) =
      ev.symm (K.dartPair (visitDart R black stable v)).1 ∧
    walkCorner (blackArrival R black stable ev ⟨v.1, 0⟩)
        (List.ofFn fun i : Fin (blackTail R black v.1) =>
          blackArrival R black stable ev ⟨v.1, i.succ⟩)
        (((finRotate _).symm v.2 : Fin (blackTail R black v.1 + 1)) + 1) =
      ev.symm (K.dartPair (reversePerm E' (visitDart R black stable v))).1 := by
  obtain ⟨o, ⟨n, hn⟩⟩ := v
  rw [finRotate_symm_val]
  rcases n with _ | n
  · simp only [ite_true]
    rw [black_walk_corner R black stable ev o _ (Nat.lt_succ_self _), blackWalkCorner_last,
      blackArrival_eq, blackArrival_eq]
    refine ⟨?_, rfl⟩
    rw [show (⟨0, hn⟩ : Fin (blackTail R black o + 1)) = 0 from rfl, visitDart_zero, dartPair_face]
    rfl
  · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [black_walk_corner R black stable ev o n (by unfold blackTail at *; omega),
      black_walk_corner R black stable ev o (n + 1) hn, blackArrival_eq, blackArrival_eq]
    refine ⟨?_, rfl⟩
    rw [visitDart_succ R black stable o n hn (by unfold blackTail at *; omega), dartPair_face]

omit [Fintype V] [DecidableEq V] [Fintype E] [Fintype W] [Fintype E'] [DecidableEq E'] in
include hsrc hdst in
theorem joins_of_dart (e : E) (d : Dart E') (hd : d.1 = ee e) :
    Joins G e (ev.symm (K.dartPair d).1) (ev.symm (K.dartPair (reversePerm E' d)).1) := by
  obtain ⟨e', b⟩ := d
  simp only at hd
  subst hd
  cases b
  · right
    simp [PlanarHom.MultiGraph.dartPair, reversePerm, hsrc, hdst]
  · left
    simp [PlanarHom.MultiGraph.dartPair, reversePerm, hsrc, hdst]

/-- **The shading of the black faces**: the visits of each black face orbit,
read at their arrival vertices, with each edge occurrence at the visit of its
black dart. -/
def blackShading : Shading G where
  F := DisplacedBlackOrbit (R.rotation * reversePerm E') black
  root o := blackArrival R black stable ev ⟨o, 0⟩
  tail o := List.ofFn fun i : Fin (blackTail R black o) =>
    blackArrival R black stable ev ⟨o, i.succ⟩
  step := ee.trans (((reverseBlackEdgeEquiv black contrasts).symm.trans
      (displacedBlackVisitEquiv (R.rotation * reversePerm E') black stable).symm).trans
      (Equiv.sigmaCongrRight fun o => (finRotate _).symm.trans (finCongr (by simp))))
  joins e := by
    let v := (displacedBlackVisitEquiv (R.rotation * reversePerm E') black stable).symm
      ((reverseBlackEdgeEquiv black contrasts).symm (ee e))
    have hd : (visitDart R black stable v).1 = ee e := by
      have h1 : displacedBlackVisitRead (R.rotation * reversePerm E') black stable v =
          (reverseBlackEdgeEquiv black contrasts).symm (ee e) :=
        (displacedBlackVisitEquiv (R.rotation * reversePerm E') black stable).apply_symm_apply _
      have h2 := (reverseBlackEdgeEquiv black contrasts).apply_symm_apply (ee e)
      rw [← h1] at h2
      exact h2
    obtain ⟨c1, c2⟩ := visit_corners R black stable ev v
    have J := joins_of_dart ev ee hsrc hdst e _ hd
    rw [← c1, ← c2] at J
    exact J

end BlackShading

/-! ## The face instance of the black shading and the fan graph -/

section BlackInstance

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

variable {V E W E' : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype W] [Fintype E']
  [DecidableEq E'] {G : PlanarCounting.Statement.MultiGraph V E} {K : PlanarHom.MultiGraph W E'}
  (R : RotationRows K) (black : Dart E' → Bool)
  (stable : ∀ a, black ((R.rotation * reversePerm E') a) = black a)
  (contrasts : ∀ a, black (reversePerm E' a) = !black a)
  (ev : V ≃ W) (ee : E ≃ E')
  (hsrc : ∀ e, K.src (ee e) = ev (G.src e)) (hdst : ∀ e, K.dst (ee e) = ev (G.dst e))

local notation "Sb" => blackShading R black stable contrasts ev ee hsrc hdst

omit [Fintype E] [Fintype V] [DecidableEq V] [Fintype W] in
theorem blackShading_fan_length (o : (Sb).F) :
    ((Sb).fan o).length = 2 * blackTail R black o - 1 := by
  simp [Shading.fan, blackShading, length_reverseFaceFan]

/-- The pieces of the black shading are the columns of the fan graphs. -/
def pieceColumn : (Sb).Piece ≃ ReverseFaceColumn (displacedBlackVisitTail
    (R.rotation * reversePerm E') black) :=
  Equiv.sigmaCongrRight fun o => (finCongr (blackShading_fan_length R black stable contrasts ev ee
    hsrc hdst o)).trans (columnEquiv _).symm

omit [Fintype E] [Fintype V] [DecidableEq V] [Fintype W] in
theorem blackShading_fan (o : (Sb).F) :
    (Sb).fan o = List.ofFn (fun n : Fin (2 * blackTail R black o - 1) =>
      fanStarAt (blackArrival R black stable ev ⟨o, 0⟩)
        (extendCorners (blackArrival R black stable ev ⟨o, 0⟩)
          (fun i : Fin (blackTail R black o) => blackArrival R black stable ev ⟨o, i.succ⟩))
        (blackTail R black o) n) :=
  reverseFaceFan_ofFn _ _ _

omit [Fintype E] [Fintype V] [DecidableEq V] [Fintype W] in
/-- The corners of a piece are the arrivals at the corners of its column. -/
theorem piece_corner (x : (Sb).Piece) (k : Fin 3) :
    ((Sb).piece x).corner k = ev.symm (reverseBlackFaceArrival (R := R) black stable
      ⟨(pieceColumn R black stable contrasts ev ee hsrc hdst x).1,
        ((pieceColumn R black stable contrasts ev ee hsrc hdst x).2).corner k⟩) := by
  obtain ⟨o, i⟩ := x
  set col := (columnEquiv (blackTail R black o)).symm
    (finCongr (blackShading_fan_length R black stable contrasts ev ee hsrc hdst o) i) with hcol
  have hidx : columnIndex col = (i : ℕ) := by
    rw [← columnEquiv_val, hcol, Equiv.apply_symm_apply]
    rfl
  have hp : (Sb).piece ⟨o, i⟩ = fanStarAt (blackArrival R black stable ev ⟨o, 0⟩)
      (extendCorners (blackArrival R black stable ev ⟨o, 0⟩)
        (fun i : Fin (blackTail R black o) => blackArrival R black stable ev ⟨o, i.succ⟩))
      (blackTail R black o) (columnIndex col) := by
    rw [hidx]
    unfold Shading.piece
    rw [List.getElem_of_eq (blackShading_fan R black stable contrasts ev ee hsrc hdst o),
      List.getElem_ofFn]
  change ((Sb).piece ⟨o, i⟩).corner k = ev.symm (reverseBlackFaceArrival (R := R) black stable
      ⟨o, col.corner k⟩)
  rw [hp, fanStarAt_columnIndex_corner, black_walk_corner R black stable ev o _ (col.corner k).isLt]
  rfl

end BlackInstance

/-! ## Leaves of the face instance at vertices with a visit -/

section BlackLeaves

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

variable {V E W E' : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype W] [Fintype E']
  [DecidableEq E'] {G : PlanarCounting.Statement.MultiGraph V E} {K : PlanarHom.MultiGraph W E'}
  (R : RotationRows K) (black : Dart E' → Bool)
  (stable : ∀ a, black ((R.rotation * reversePerm E') a) = black a)
  (contrasts : ∀ a, black (reversePerm E' a) = !black a)
  (ev : V ≃ W) (ee : E ≃ E')
  (hsrc : ∀ e, K.src (ee e) = ev (G.src e)) (hdst : ∀ e, K.dst (ee e) = ev (G.dst e))

local notation "Sb" => blackShading R black stable contrasts ev ee hsrc hdst

omit [Fintype E] [Fintype V] [DecidableEq V] [Fintype W] in
theorem walkCorner_isArrival (o : (Sb).F) {j : ℕ} (hj : j ≤ blackTail R black o + 1) :
    ∃ a, walkCorner ((Sb).root o) ((Sb).tail o) j = blackArrival R black stable ev a := by
  rcases Nat.lt_or_ge j (blackTail R black o + 1) with h | h
  · exact ⟨_, black_walk_corner R black stable ev o j h⟩
  · have : j = blackTail R black o + 1 := le_antisymm hj h
    subst this
    exact ⟨_, blackWalkCorner_last R black stable ev o⟩

omit [Fintype V] [Fintype W] in
/-- A vertex reached by no black visit has no leaves. -/
theorem leafCount_eq_zero_of_not_arrival (v : V)
    (h : ¬ ∃ a, reverseBlackFaceArrival (R := R) black stable a = ev v) (p N : ℕ) :
    (Sb).leafCount p N v = 0 := by
  have hnot : ∀ a, blackArrival R black stable ev a ≠ v := by
    intro a ha
    exact h ⟨a, by rw [← ha]; simp [blackArrival]⟩
  have hdeg : SymPlGH.Paper.Example.degree G v = 0 := by
    have hcorner : ∀ e, G.src e ≠ v ∧ G.dst e ≠ v := by
      intro e
      have hj := (Sb).joins e
      obtain ⟨a1, h1⟩ := walkCorner_isArrival R black stable contrasts ev ee hsrc hdst
        ((Sb).step e).1 (j := ((Sb).step e).2) (by
            have := ((Sb).step e).2.isLt; simp [blackShading] at this ⊢; omega)
      obtain ⟨a2, h2⟩ := walkCorner_isArrival R black stable contrasts ev ee hsrc hdst
        ((Sb).step e).1 (j := ((Sb).step e).2 + 1)
        (by have := ((Sb).step e).2.isLt; simp [blackShading] at this ⊢; omega)
      rw [h1, h2] at hj
      rcases hj with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact ⟨hs ▸ hnot a1, hd ▸ hnot a2⟩
      · exact ⟨hs ▸ hnot a2, hd ▸ hnot a1⟩
    unfold SymPlGH.Paper.Example.degree
    rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e _ => (hcorner e).1),
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e _ => (hcorner e).2)]
  have harm : (Sb).armDegree p v = 0 := by
    unfold Shading.armDegree
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right]
    intro hx
    rw [piece_corner] at hx
    exact hnot _ hx
  unfold Shading.leafCount
  rw [hdeg, harm]
  simp

omit [Fintype V] [Fintype W] in
theorem exists_arrival_of_leaf {p N : ℕ} (l : (Sb).Leaf p N) :
    ∃ a, reverseBlackFaceArrival (R := R) black stable a = ev l.1 := by
  by_contra h
  have hpos := Fin.pos l.2
  rw [leafCount_eq_zero_of_not_arrival R black stable contrasts ev ee hsrc hdst l.1 h] at hpos
  exact lt_irrefl 0 hpos

/-- The chosen visit arriving at a vertex that has one. -/
def chosenVisit {w : W}
    (h : ∃ a, reverseBlackFaceArrival (R := R) black stable a = w) :
    DisplacedBlackVisit (R.rotation * reversePerm E') black :=
  Classical.choose h

omit [Fintype W] [Fintype E'] in
theorem chosenVisit_spec {w : W} (h : ∃ a, reverseBlackFaceArrival (R := R) black stable a = w) :
    reverseBlackFaceArrival (R := R) black stable (chosenVisit R black stable h) = w :=
  Classical.choose_spec h

omit [Fintype W] [Fintype E'] in
theorem chosenVisit_congr {w w' : W} (hw : w = w')
    (h : ∃ a, reverseBlackFaceArrival (R := R) black stable a = w)
    (h' : ∃ a, reverseBlackFaceArrival (R := R) black stable a = w') :
    chosenVisit R black stable h = chosenVisit R black stable h' := by
  subst hw; rfl

/-- The number of leaves carried by the sleeve of a visit: all the leaves of its
vertex at the chosen visit, none at the others. -/
def visitLeaves (p N : ℕ) (a : DisplacedBlackVisit (R.rotation * reversePerm E') black) : ℕ :=
  if chosenVisit R black stable (w := reverseBlackFaceArrival (R := R) black stable a)
    ⟨a, rfl⟩ = a then
    (Sb).leafCount p N (ev.symm (reverseBlackFaceArrival (R := R) black stable a)) else 0

omit [Fintype V] [Fintype W] in
theorem visitLeaves_le (p N : ℕ) (a : DisplacedBlackVisit (R.rotation * reversePerm E') black) :
    visitLeaves R black stable contrasts ev ee hsrc hdst p N a ≤
      (Sb).leafCount p N (ev.symm (reverseBlackFaceArrival (R := R) black stable a)) := by
  unfold visitLeaves; split_ifs <;> omega

/-- The visit carrying the leaves of a vertex. -/
def leafVisit {p N : ℕ} (l : (Sb).Leaf p N) : DisplacedBlackVisit
    (R.rotation * reversePerm E') black :=
  chosenVisit R black stable (exists_arrival_of_leaf R black stable contrasts ev ee hsrc hdst l)

omit [Fintype V] [Fintype W] in
theorem leafVisit_arrival {p N : ℕ} (l : (Sb).Leaf p N) :
    reverseBlackFaceArrival (R := R) black stable
      (leafVisit R black stable contrasts ev ee hsrc hdst l) =
      ev l.1 :=
  chosenVisit_spec R black stable _

omit [Fintype V] [Fintype W] in
theorem visitLeaves_leafVisit {p N : ℕ} (l : (Sb).Leaf p N) :
    visitLeaves R black stable contrasts ev ee hsrc hdst p N
      (leafVisit R black stable contrasts ev ee hsrc hdst l) =
      (Sb).leafCount p N l.1 := by
  unfold visitLeaves
  rw [ite_eq_left, leafVisit_arrival, Equiv.symm_apply_apply]
  exact chosenVisit_congr R black stable (leafVisit_arrival R black stable contrasts ev ee
    hsrc hdst l) _ _

end BlackLeaves

/-! ## The face instance from the fans and their sleeves -/

section BlackPlane

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

variable {V E W E' : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype W] [Fintype E']
  [DecidableEq E'] {G : PlanarCounting.Statement.MultiGraph V E} {K : PlanarHom.MultiGraph W E'}
  (R : RotationRows K) (black : Dart E' → Bool)
  (stable : ∀ a, black ((R.rotation * reversePerm E') a) = black a)
  (contrasts : ∀ a, black (reversePerm E' a) = !black a)
  (ev : V ≃ W) (ee : E ≃ E')
  (hsrc : ∀ e, K.src (ee e) = ev (G.src e)) (hdst : ∀ e, K.dst (ee e) = ev (G.dst e)) (p N : ℕ)

local notation "Sb" => blackShading R black stable contrasts ev ee hsrc hdst
local notation "tl" => displacedBlackVisitTail (R.rotation * reversePerm E') black
local notation "arr" => reverseBlackFaceArrival (R := R) black stable
local notation "pc" => pieceColumn R black stable contrasts ev ee hsrc hdst

/-- The copy counts: each sleeve edge at the vertex once, plus the leaves of the
vertex at its chosen visit; each arm with its number of parallel copies. -/
def assemblyCount : ReverseFaceEdge tl → ℕ
  | .inl (a, false) => 1 + visitLeaves R black stable contrasts ev ee hsrc hdst p N a
  | .inl (_, true) => 1
  | .inr (c, leg) => ((Sb).piece ((pc).symm c)).copies p leg

/-- The extra copies of sleeve edges, which become leaves. -/
def leafSelected : (Σ e : ReverseFaceEdge tl,
    Fin (assemblyCount R black stable contrasts ev ee hsrc hdst p N e)) → Bool
  | ⟨.inl (_, false), k⟩ => decide ((k : ℕ) ≠ 0)
  | _ => false

local notation "sel" => leafSelected R black stable contrasts ev ee hsrc hdst p N

/-- The replicated assembly graph with its extra sleeve copies subdivided. -/
abbrev leafAssembly :=
  (fromPlanarHomGraph ((reverseFaceAssemblyGraph tl arr).replicateOccurrences
    (assemblyCount R black stable contrasts ev ee hsrc hdst p N))).subdivideSelected sel

/-- The leaf of a selected copy. -/
def leafOf : PlanarCounting.Statement.SelectedEdge sel → (Sb).Leaf p N
  | ⟨⟨.inl (a, false), k⟩, hs⟩ => ⟨ev.symm (arr a), ⟨(k : ℕ) - 1, by
      have hk := k.isLt
      have hk0 : (k : ℕ) ≠ 0 := by simpa [leafSelected] using hs
      have := visitLeaves_le R black stable contrasts ev ee hsrc hdst p N a
      simp only [assemblyCount] at hk
      omega⟩⟩
  | ⟨⟨.inl (_, true), _⟩, hs⟩ => absurd hs (by simp [leafSelected])
  | ⟨⟨.inr _, _⟩, hs⟩ => absurd hs (by simp [leafSelected])

/-- The contraction of the sleeves. -/
def sleeveQuotient : ReverseFaceVertex (V := W) tl ⊕ PlanarCounting.Statement.SelectedEdge sel →
    V ⊕ ((Sb).Piece ⊕ (Sb).Leaf p N)
  | .inl (.inl (.inl w)) => .inl (ev.symm w)
  | .inl (.inl (.inr a)) => .inl (ev.symm (arr a))
  | .inl (.inr (.inl a)) => .inl (ev.symm (arr a))
  | .inl (.inr (.inr c)) => .inr (.inl ((pc).symm c))
  | .inr s => .inr (.inr (leafOf R black stable contrasts ev ee hsrc hdst p N s))

/-- The sleeve edges, contracted. -/
def IsSleeveEdge : PlanarCounting.Statement.UnselectedEdge sel ⊕
    (PlanarCounting.Statement.SelectedEdge sel × Bool) → Prop
  | .inl ⟨⟨.inl _, k⟩, _⟩ => (k : ℕ) = 0
  | _ => False

omit [Fintype V] [Fintype W] in
theorem arm_count (x : (Sb).Piece) (j : Fin 3) :
    ((Sb).piece x).copies p j =
      assemblyCount R black stable contrasts ev ee hsrc hdst p N (.inr ((pc) x, j)) := by
  simp only [assemblyCount, Equiv.symm_apply_apply]

/-- The kept edges: the arm copies and the halves of the extra copies at the
vertex. -/
def keptEdge : (Sb).Arm p ⊕ (Sb).Leaf p N → PlanarCounting.Statement.UnselectedEdge sel ⊕
    (PlanarCounting.Statement.SelectedEdge sel × Bool)
  | .inl ⟨x, j, k⟩ => .inl ⟨⟨.inr ((pc) x, j),
      Fin.cast (arm_count R black stable contrasts ev ee hsrc hdst p N x j) k⟩, rfl⟩
  | .inr l => .inr (⟨⟨.inl (leafVisit R black stable contrasts ev ee hsrc hdst l, false),
      ⟨l.2 + 1, by
        simp only [assemblyCount, visitLeaves_leafVisit]
        have := l.2.isLt
        omega⟩⟩, by simp [leafSelected]⟩, false)

end BlackPlane

/-! ## Planarity of the face instance -/

section BlackPlaneProof

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

variable {V E W E' : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype W] [Fintype E']
  [DecidableEq E'] {G : PlanarCounting.Statement.MultiGraph V E} {K : PlanarHom.MultiGraph W E'}
  (R : RotationRows K) (black : Dart E' → Bool)
  (stable : ∀ a, black ((R.rotation * reversePerm E') a) = black a)
  (contrasts : ∀ a, black (reversePerm E' a) = !black a)
  (ev : V ≃ W) (ee : E ≃ E')
  (hsrc : ∀ e, K.src (ee e) = ev (G.src e)) (hdst : ∀ e, K.dst (ee e) = ev (G.dst e)) (p N : ℕ)

local notation "Sb" => blackShading R black stable contrasts ev ee hsrc hdst
local notation "tl" => displacedBlackVisitTail (R.rotation * reversePerm E') black
local notation "arr" => reverseBlackFaceArrival (R := R) black stable
local notation "pc" => pieceColumn R black stable contrasts ev ee hsrc hdst
local notation "LA" => toPlanarHomGraph (leafAssembly R black stable contrasts ev ee hsrc hdst p N)
local notation "q" => sleeveQuotient R black stable contrasts ev ee hsrc hdst p N
local notation "SE" => IsSleeveEdge R black stable contrasts ev ee hsrc hdst p N

omit [Fintype V] in
theorem leafAssembly_planar
    (zero : (SymPlGH.Bridge.RotationContour.rotationSystem R).planarEulerMeasure = 0)
    : (LA).Planar :=
  toPlanarHomGraph_planar (PlanarCounting.Statement.MultiGraph.IsPlane.subdivideSelected
    (fromPlanarHomGraph_isPlane (Planar.replicateOccurrences
      (SymPlGH.ProjectingSpider.ReverseFaceComponent.assembly_planar R black stable zero
        contrasts) _)) _)

omit [Fintype V] [Fintype W] in
/-- The rim and the middle of a sleeve are joined to the arrival vertex by sleeve
edges. -/
theorem sleeve_joined (a : DisplacedBlackVisit (R.rotation * reversePerm E') black) :
    Relation.EqvGen ((LA).SJoin SE) (.inl (.inl (.inr a))) (.inl (.inl (.inl (arr a)))) ∧
      Relation.EqvGen ((LA).SJoin SE) (.inl (.inr (.inl a))) (.inl (.inl (.inl (arr a)))) := by
  have h1 : (LA).SJoin SE (.inl (.inl (.inr a))) (.inl (.inr (.inl a))) :=
    ⟨.inl ⟨⟨.inl (a, true), ⟨0, by simp [assemblyCount]⟩⟩, rfl⟩, rfl, rfl, rfl⟩
  have h0 : (LA).SJoin SE (.inl (.inl (.inl (arr a)))) (.inl (.inr (.inl a))) :=
    ⟨.inl ⟨⟨.inl (a, false), ⟨0, by simp [assemblyCount]⟩⟩, by simp [leafSelected]⟩, rfl, rfl, rfl⟩
  have m : Relation.EqvGen ((LA).SJoin SE) (.inl (.inr (.inl a))) (.inl (.inl (.inl (arr a)))) :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h0)
  exact ⟨Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1) m, m⟩

omit [Fintype V] [Fintype W] in
theorem to_arrival (u) (x : V) (hu : q u = .inl x) :
    Relation.EqvGen ((LA).SJoin SE) u (.inl (.inl (.inl (ev x)))) := by
  rcases u with ((w | a) | (a | c)) | s
  · simp only [sleeveQuotient, Sum.inl.injEq] at hu
    rw [← hu, Equiv.apply_symm_apply]
    exact Relation.EqvGen.refl _
  · simp only [sleeveQuotient, Sum.inl.injEq] at hu
    rw [← hu, Equiv.apply_symm_apply]
    exact (sleeve_joined R black stable contrasts ev ee hsrc hdst p N a).1
  · simp only [sleeveQuotient, Sum.inl.injEq] at hu
    rw [← hu, Equiv.apply_symm_apply]
    exact (sleeve_joined R black stable contrasts ev ee hsrc hdst p N a).2
  · simp [sleeveQuotient] at hu
  · simp [sleeveQuotient] at hu

omit [Fintype V] [Fintype W] in
theorem visit_chosen_of_selected (a : DisplacedBlackVisit (R.rotation * reversePerm E') black)
    (k : Fin (assemblyCount R black stable contrasts ev ee hsrc hdst p N (.inl (a, false))))
    (hk : (k : ℕ) ≠ 0) :
    chosenVisit R black stable (w := arr a) ⟨a, rfl⟩ = a := by
  have hk' : (k : ℕ) < 1 + visitLeaves R black stable contrasts ev ee hsrc hdst p N a := k.isLt
  by_contra h
  have h0 : visitLeaves R black stable contrasts ev ee hsrc hdst p N a = 0 := by
    unfold visitLeaves
    rw [ite_eq_right h]
  omega

omit [Fintype V] [Fintype W] in
theorem leafOf_injective : Function.Injective
    (leafOf R black stable contrasts ev ee hsrc hdst p N) := by
  rintro ⟨⟨(⟨a, _ | _⟩ | c), k⟩, hs⟩ ⟨⟨(⟨a', _ | _⟩ | c'), k'⟩, hs'⟩ h <;>
    simp [leafSelected] at hs hs'
  simp only [leafOf, Sigma.mk.inj_iff] at h
  obtain ⟨h1, h2⟩ := h
  have ha : arr a = arr a' := ev.symm.injective h1
  have hc := visit_chosen_of_selected R black stable contrasts ev ee hsrc hdst p N a k hs
  have hc' := visit_chosen_of_selected R black stable contrasts ev ee hsrc hdst p N a' k' hs'
  have haa : a = a' := by
    rw [← hc, ← hc']
    exact chosenVisit_congr R black stable ha _ _
  subst haa
  have hkk : (k : ℕ) = k' := by
    have := (Fin.heq_ext_iff (by rw [h1])).mp h2
    simp only at this
    omega
  have : k = k' := Fin.ext hkk
  subst this
  rfl

omit [Fintype V] [Fintype W] in
theorem sameClass_of_inr (u v) (y) (hu : q u = .inr y) (hv : q v = .inr y) : u = v := by
  have h := hu.trans hv.symm
  rcases u with ((w | a) | (a | c)) | s <;> rcases v with ((w' | a') | (a' | c')) | s' <;>
    simp only [sleeveQuotient, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at hu h
  · rw [(pc).symm.injective h]
  · rw [leafOf_injective R black stable contrasts ev ee hsrc hdst p N h]

omit [Fintype V] [Fintype W] in
theorem sleeveQuotient_eq_iff (u v) :
    q u = q v ↔ Relation.EqvGen ((LA).SJoin SE) u v := by
  constructor
  · intro h
    rcases hq : q u with x | y
    · exact Relation.EqvGen.trans _ _ _ (to_arrival R black stable contrasts ev ee hsrc
        hdst p N u x hq)
        (Relation.EqvGen.symm _ _ (to_arrival R black stable contrasts ev ee hsrc hdst p
          N v x (h ▸ hq)))
    · rw [sameClass_of_inr R black stable contrasts ev ee hsrc hdst p N u v y hq (h ▸ hq)]
      exact Relation.EqvGen.refl _
  · intro h
    induction h with
    | rel x y hj =>
      obtain ⟨e, he, rfl, rfl⟩ := hj
      rcases e with ⟨⟨(⟨a, _ | _⟩ | c), k⟩, hk⟩ | ⟨s, b⟩ <;> simp [IsSleeveEdge] at he <;> rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end BlackPlaneProof

section BlackPlaneFinal

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

variable {V E W E' : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype W] [Fintype E']
  [DecidableEq E'] {G : PlanarCounting.Statement.MultiGraph V E} {K : PlanarHom.MultiGraph W E'}
  (R : RotationRows K) (black : Dart E' → Bool)
  (stable : ∀ a, black ((R.rotation * reversePerm E') a) = black a)
  (contrasts : ∀ a, black (reversePerm E' a) = !black a)
  (ev : V ≃ W) (ee : E ≃ E')
  (hsrc : ∀ e, K.src (ee e) = ev (G.src e)) (hdst : ∀ e, K.dst (ee e) = ev (G.dst e)) (p N : ℕ)

local notation "Sb" => blackShading R black stable contrasts ev ee hsrc hdst
local notation "arr" => reverseBlackFaceArrival (R := R) black stable
local notation "pc" => pieceColumn R black stable contrasts ev ee hsrc hdst
local notation "LA" => toPlanarHomGraph (leafAssembly R black stable contrasts ev ee hsrc hdst p N)
local notation "q" => sleeveQuotient R black stable contrasts ev ee hsrc hdst p N
local notation "keep" => keptEdge R black stable contrasts ev ee hsrc hdst p N
local notation "sel" => leafSelected R black stable contrasts ev ee hsrc hdst p N

omit [Fintype V] [Fintype W] in
theorem leafOf_kept (l : (Sb).Leaf p N) :
    leafOf R black stable contrasts ev ee hsrc hdst p N
      ⟨⟨.inl (leafVisit R black stable contrasts ev ee hsrc hdst l, false),
        ⟨l.2 + 1, by
          simp only [assemblyCount, visitLeaves_leafVisit]
          have := l.2.isLt
          omega⟩⟩, by simp [leafSelected]⟩ = l := by
  obtain ⟨v, i⟩ := l
  have hv : ev.symm (arr (leafVisit R black stable contrasts ev ee hsrc hdst ⟨v, i⟩)) = v := by
    rw [leafVisit_arrival, Equiv.symm_apply_apply]
  simp only [leafOf]
  refine Sigma.ext hv ?_
  refine (Fin.heq_ext_iff (congrArg ((Sb).leafCount p N) hv)).mpr ?_
  simp

omit [Fintype V] [Fintype W] in
theorem sleeveQuotient_surjective : Function.Surjective q := by
  rintro (x | (y | l))
  · exact ⟨.inl (.inl (.inl (ev x))), by simp [sleeveQuotient]⟩
  · exact ⟨.inl (.inr (.inr ((pc) y))), by simp [sleeveQuotient]⟩
  · refine ⟨.inr ⟨⟨.inl (leafVisit R black stable contrasts ev ee hsrc hdst l, false),
      ⟨l.2 + 1, ?_⟩⟩, by simp [leafSelected]⟩, ?_⟩
    · simp only [assemblyCount, visitLeaves_leafVisit]
      have := l.2.isLt
      omega
    · simp only [sleeveQuotient]
      rw [leafOf_kept]

/-- Reading an arm back from a kept edge. -/
def armOfEdge : PlanarCounting.Statement.UnselectedEdge sel ⊕
    (PlanarCounting.Statement.SelectedEdge sel × Bool) → Option ((Sb).Piece × Fin 3 × ℕ)
  | .inl ⟨⟨.inr (c, j), k⟩, _⟩ => some ((pc).symm c, j, k)
  | _ => none

/-- Reading a leaf back from a kept edge. -/
def leafOfEdge : PlanarCounting.Statement.UnselectedEdge sel ⊕
    (PlanarCounting.Statement.SelectedEdge sel × Bool) → Option (W × ℕ)
  | .inr (⟨⟨.inl (a, _), k⟩, _⟩, _) => some (arr a, k)
  | _ => none

omit [Fintype V] [Fintype W] in
theorem keptEdge_injective : Function.Injective keep := by
  rintro (⟨x, j, k⟩ | l) (⟨x', j', k'⟩ | l') h
  · have h1 := congrArg (armOfEdge R black stable contrasts ev ee hsrc hdst p N) h
    simp only [armOfEdge, keptEdge, Equiv.symm_apply_apply, Option.some.injEq, Prod.mk.injEq,
      Fin.val_cast] at h1
    obtain ⟨hx, hj, hk⟩ := h1
    subst hx; subst hj
    rw [Fin.ext hk]
  · simp [keptEdge] at h
  · simp [keptEdge] at h
  · have h1 := congrArg (leafOfEdge R black stable contrasts ev ee hsrc hdst p N) h
    simp only [leafOfEdge, keptEdge, Option.some.injEq, Prod.mk.injEq,
      leafVisit_arrival, Nat.add_right_cancel_iff] at h1
    obtain ⟨hv, hi⟩ := h1
    obtain ⟨v, i⟩ := l
    obtain ⟨v', i'⟩ := l'
    simp only at hv hi
    have hvv : v = v' := ev.injective hv
    subst hvv
    rw [Fin.ext hi]

omit [Fintype V] [Fintype W] in
theorem keptEdge_not_sleeve (f) : ¬ IsSleeveEdge R black stable contrasts ev ee hsrc hdst p
    N (keep f) := by
  rcases f with ⟨x, j, k⟩ | l <;> simp [keptEdge, IsSleeveEdge]

/-- The face instance is the quotient of the leaf assembly by its sleeves. -/
def faceInstanceIncidence :
    IncidenceEquiv ((LA).quotientGraph q keep) (toPlanarHomGraph ((Sb).faceInstanceGraph p N)) where
  vertex := Equiv.refl _
  edge := Equiv.refl _
  src_eq f := by
    rcases f with ⟨⟨o, i⟩, j, k⟩ | l
    · change Sum.inl (((Sb).piece ⟨o, i⟩).corner j) = q (Sum.inl (Sum.inl (Sum.inr ⟨o, _⟩)))
      simp only [sleeveQuotient]
      rw [piece_corner]
      rfl
    · change Sum.inl l.1 = q (Sum.inl (Sum.inl (Sum.inl (arr _))))
      simp only [sleeveQuotient]
      rw [leafVisit_arrival, Equiv.symm_apply_apply]
  dst_eq f := by
    rcases f with ⟨x, j, k⟩ | l
    · change Sum.inr (Sum.inl x) = q (Sum.inl (Sum.inr (Sum.inr ((pc) x))))
      simp [sleeveQuotient]
    · change Sum.inr (Sum.inr l) = q (Sum.inr _)
      simp only [sleeveQuotient]
      rw [leafOf_kept]

omit [Fintype V] in
/-- **The face instance of the black shading is plane.** -/
theorem faceInstanceGraph_isPlane
    (zero : (SymPlGH.Bridge.RotationContour.rotationSystem R).planarEulerMeasure = 0) :
    ((Sb).faceInstanceGraph p N).IsPlane := by
  have hQ := PlanarHom.MultiGraph.planar_quotient_of_classes _ (LA)
    (leafAssembly_planar R black stable contrasts ev ee hsrc hdst p N zero)
    (IsSleeveEdge R black stable contrasts ev ee hsrc hdst p N) le_rfl q
    (sleeveQuotient_surjective R black stable contrasts ev ee hsrc hdst p N)
    (sleeveQuotient_eq_iff R black stable contrasts ev ee hsrc hdst p N) keep
    (keptEdge_injective R black stable contrasts ev ee hsrc hdst p N)
    (keptEdge_not_sleeve R black stable contrasts ev ee hsrc hdst p N)
  exact fromPlanarHomGraph_isPlane
    ((faceInstanceIncidence R black stable contrasts ev ee hsrc hdst p N).planar_iff.mp hQ)

end BlackPlaneFinal

/-! ## Plane Eulerian graphs -/

section PlaneInstance

open PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

omit [DecidableEq V] in
theorem finiteCode_isPlane {G : PlanarCounting.Statement.MultiGraph V E} (hplane : G.IsPlane) :
    (G.finiteCode.toGraph G.finiteCode_valid).IsPlane := by
  rw [G.finiteCode_toGraph]
  exact hplane.relabel _ _

theorem finiteCode_evenDegree {G : PlanarCounting.Statement.MultiGraph V E}
    (heven : ∀ v, Even (degree G v)) :
    SymPlGH.GHStatement.GraphCode.EvenDegree G.finiteCode G.finiteCode_valid := by
  intro v
  obtain ⟨w, rfl⟩ := (Fintype.equivFin V).surjective v
  have hdeg := degree_of_eq (G' := G.finiteCode.toGraph G.finiteCode_valid)
    (ev := Fintype.equivFin V) (ee := G.finiteCodeEdgeEquiv) G.finiteCode_toGraph w
  have hw := heven w
  rw [← hdeg] at hw
  exact hw

theorem finiteCode_checkerboard {G : PlanarCounting.Statement.MultiGraph V E} (hplane : G.IsPlane)
    (heven : ∀ v, Even (degree G v)) :
    (∀ a, G.finiteCode.computedTypedBlack G.finiteCode_valid
        (((G.finiteCode.computedCheckerboardRows G.finiteCode_valid).rotation *
          reversePerm (Fin G.finiteCode.toPlanarHomMixedCode.edges.length)) a) =
        G.finiteCode.computedTypedBlack G.finiteCode_valid a) ∧
    ∀ a, G.finiteCode.computedTypedBlack G.finiteCode_valid
        (reversePerm (Fin G.finiteCode.toPlanarHomMixedCode.edges.length) a) =
        !G.finiteCode.computedTypedBlack G.finiteCode_valid a := by
  have sound := PlanarCounting.Statement.publicComputedCheckerboardBit_sound
    ⟨G.finiteCode, G.finiteCode_valid, finiteCode_isPlane hplane⟩ G.finiteCode_valid
    (finiteCode_evenDegree heven)
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [Equiv.Perm.mul_apply]
    exact sound.1 a
  · exact sound.2 a

/-- **A shading with a plane face instance.** Every plane multigraph with all
degrees even has a shading, read from the checkerboard colouring of a rotation
system of the graph, whose face instance is plane for all copy numbers. -/
theorem exists_shading_faceInstanceGraph_isPlane {G : PlanarCounting.Statement.MultiGraph V E}
    (hplane : G.IsPlane) (heven : ∀ v, Even (degree G v)) :
    ∃ S : Shading G, ∀ p N, (S.faceInstanceGraph p N).IsPlane :=
  ⟨blackShading (G.finiteCode.computedCheckerboardRows G.finiteCode_valid)
      (G.finiteCode.computedTypedBlack G.finiteCode_valid) (finiteCode_checkerboard hplane heven).1
      (finiteCode_checkerboard hplane heven).2 (vnum V) (enum G) (mixedGraph_src G _)
      (mixedGraph_dst G _),
    fun p N => faceInstanceGraph_isPlane _ _ _ _ _ _ _ _ p N
      (G.finiteCode.computedCheckerboardRows_planarEulerMeasure G.finiteCode_valid
        (finiteCode_isPlane hplane))⟩

/-- **Faces for vertices on plane Eulerian graphs, with a plane face instance of
linear size** (Section 16, the reverse construction). For a symmetric complex
Hadamard matrix `H` with a torsion dual, phases `θ` whose squares are `N`-th roots
of unity, and a plane multigraph `G` with all degrees even, there is a shading of
`G` whose face instance `G•` is plane, has at most `(N + 2)(|V| + |E|)` vertices
and `(6p + N)(|V| + |E|)` edge occurrences, and satisfies
`Z_D(G) = m^{-(s+t)/2} κ^{f+t} Z_B(G•)`. -/
theorem partitionFunction_twinned_eq_of_plane' {m q : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
    (T : TorsionDual H) (cls : Fin q → Fin m) (θ : Fin q → ℂ) {N : ℕ} (hN : 0 < N)
    (hθ : ∀ x, (θ x ^ 2) ^ N = 1) {G : PlanarCounting.Statement.MultiGraph V E}
    (hplane : G.IsPlane) (heven : ∀ v, Even (degree G v)) :
    ∃ S : Shading G,
      partitionFunction G (twinned H cls θ) =
        (sqrtOrder m)⁻¹ ^ (S.pieceCount + S.leafTotal T.p N) *
          T.κ ^ (S.faceCount + S.leafTotal T.p N) *
            bipartiteValue (S.faceInstance T.p N) (dualBipartite T cls θ) ∧
      (S.faceInstanceGraph T.p N).IsPlane ∧
      Fintype.card (V ⊕ (S.Piece ⊕ S.Leaf T.p N)) ≤ (N + 2) * (Fintype.card V + Fintype.card E) ∧
      Fintype.card (S.Arm T.p ⊕ S.Leaf T.p N) ≤ (6 * T.p + N) *
        (Fintype.card V + Fintype.card E) := by
  obtain ⟨S, hS⟩ := exists_shading_faceInstanceGraph_isPlane hplane heven
  exact ⟨S, partitionFunction_twinned_eq T cls θ hN hθ heven S, hS T.p N,
    S.faceInstance_size T.p_pos hN⟩

end PlaneInstance

end SymPlGH.Paper.FacesForVertices
