module

public import SymPlGH.Even.Direct.Table.TableTransfer
public import SymPlGH.Even.Direct.PacketBlocks
public import SymPlGH.Problem.Marked.MarkedProbeChoiRead
public import SymPlGH.Problem.NativePacket.NativePacketMate

/-!
# Old letters of the replay table from actual packets

See Theorem 14.1. A packet is an occupied cut of a word
of physical ports with an isometric chart and two passages natural for COPY, each the
compression by the chart of a placed crossing (`NativePacketPassage.read`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

section Algebra

/-- **The star of a field from a conjugation** (Theorem 14.1): a ring endomorphism `conj` of a field
`K` that is complex conjugation under an embedding `K → ℂ` is an involution, and makes `K` a
star ring with `embed (star z) = star (embed z)`. -/
@[instance_reducible]
def starOfConj {K : Type} [Field K] (embed : K →+* ℂ) (conj : K →+* K)
    (compatible : ∀ z, embed (conj z) = star (embed z)) : StarRing K where
  star := conj
  star_involutive z := embed.injective (by rw [compatible, compatible, star_star])
  star_mul a b := by rw [map_mul, mul_comm]
  star_add := map_add conj

variable {K : Type} [CommRing K] [StarRing K]

/-- **The mates of a magic array form a magic array** (Theorem 14.1): the blocks of the genuine
mate of a passage through `X^∨` are `h^∨_{j i}(a, b) = h_{i j}(b, a)`. -/
theorem MagicBlocks.mate {d n : ℕ} {h : ℕ → ℕ → ℕ → ℕ → K} (M : MagicBlocks (fun _ => d) [0] n (fun _ => h)) :
    MagicBlocks (fun _ => d) [0] n (fun _ => fun j i a b => h i j b a) where
  idempotent x hx j i hj hi a b ha hb := by
    rw [← M.idempotent x hx i j hi hj b a hb ha]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  selfAdjoint x hx j i a b := M.selfAdjoint x hx i j b a
  orthogonal x hx j k i hj hk hi ne a b ha hb := by
    have e := M.rowOrthogonal x hx i k j hi hk hj b a hb ha
    rw [ite_eq_right (Ne.symm ne)] at e
    rw [← e]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  rowOrthogonal x hx j i k hj hi hk a b ha hb := by
    by_cases same : i = k
    · subst same
      rw [ite_eq_left rfl, ← M.idempotent x hx i j hi hj b a hb ha]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    · rw [ite_eq_right same, ← M.orthogonal x hx k i j hk hi hj (Ne.symm same) b a hb ha]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  column x hx i hi a b ha hb := by
    rw [M.row x hx i hi b a hb ha]
    simp only [eq_comm]
  row x hx j hj a b ha hb := by
    rw [M.column x hx j hj b a hb ha]
    simp only [eq_comm]

/-- The magic laws of a table hold letter by letter. -/
theorem MagicBlocks.ofLetter {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}
    (M : ∀ x : Letter, x.1 ∈ letters → MagicBlocks (fun _ => dim x.1) [0] n (fun _ => h x)) :
    MagicBlocks dim letters n h where
  idempotent x hx := (M x hx).idempotent (0, false) (by simp)
  selfAdjoint x hx := (M x hx).selfAdjoint (0, false) (by simp)
  orthogonal x hx := (M x hx).orthogonal (0, false) (by simp)
  rowOrthogonal x hx := (M x hx).rowOrthogonal (0, false) (by simp)
  column x hx := (M x hx).column (0, false) (by simp)
  row x hx := (M x hx).row (0, false) (by simp)

end Algebra

section Operator

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {A : NativePacketCut R embed u p X}
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}

/-- **The entries of a packet passage** (Theorem 14.1): the block `(j, i)` of the passage at
`(a, b)` is the compression by the chart of the placed crossing, the strand entering with colour
`i` before the cut and leaving with colour `j` after it, divided by the field scale. -/
theorem NativePacketPassage.operator_apply (W : NativePacketPassage A side colour) (a b : X) (j i : I) :
    W.operator (a, j) (i, b) = (embed (W.scale : P.field.K))⁻¹ *
      ∑ y : Fin n → Fin l ⊕ Fin r, ∑ z : Fin n → Fin l ⊕ Fin r, star (A.chart y a) *
        embed (W.placed.table (Fin.append y (fun _ => colour j)) (Fin.append (fun _ => colour i) z)) *
          A.chart z b := by
  set H := physicalPinChart (singleHostNumbering colour)
  have isoH : Hᴴ * H = 1 := physicalPinChart_isometry _
  have hs : ∀ k, singleHostNumbering colour k = fun _ => colour k := fun _ => rfl
  have iso1 := orderedProductChart_isometry A.chart H A.isometry isoH
  have iso2 := orderedProductChart_isometry H A.chart isoH A.isometry
  have hc : embed (W.scale : P.field.K) ≠ 0 := (map_ne_zero embed).2 W.scale.ne_zero
  have key : (orderedProductChart A.chart H)ᴴ * W.placed.table.map embed * orderedProductChart H A.chart =
      embed (W.scale : P.field.K) • W.operator := by
    rw [W.read, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc _ = ((orderedProductChart A.chart H)ᴴ * orderedProductChart A.chart H) * W.operator *
          ((orderedProductChart H A.chart)ᴴ * orderedProductChart H A.chart) := by
            simp only [Matrix.mul_assoc]; rfl
      _ = _ := by rw [iso1, iso2, Matrix.one_mul, Matrix.mul_one]
  have e := congrFun (congrFun key (a, j)) (i, b)
  rw [Matrix.smul_apply, smul_eq_mul] at e
  rw [eq_inv_mul_iff_mul_eq₀ hc, ← e]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← (Fin.appendEquiv n 1).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (fun _ => colour j)]
  · rw [← (Fin.appendEquiv 1 n).sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single (fun _ => colour i)]
    · refine Finset.sum_congr rfl fun z _ => ?_
      simp [orderedProductChart, H, physicalPinChart, hs, Matrix.kroneckerMap_apply]
      exact Or.inl (Or.inl rfl)
    · intro w _ hw
      refine Finset.sum_eq_zero fun z _ => ?_
      have : ¬ (w = fun _ => colour i) := hw
      simp [orderedProductChart, H, physicalPinChart, hs, Matrix.kroneckerMap_apply, this]
    · simp
  · intro w _ hw
    refine Finset.sum_eq_zero fun Z _ => ?_
    have : ¬ (w = fun _ => colour j) := hw
    simp [orderedProductChart, H, physicalPinChart, hs, Matrix.kroneckerMap_apply, this]
  · simp

end Operator

section Recast

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- A placed operator read on words of equal lengths with the same letters. -/
def recastOperator {a b c d : ℕ} {input : Fin a → Bool} {output : Fin b → Bool}
    {input' : Fin c → Bool} {output' : Fin d → Bool} {g : Fin a → R.PortCurrent} {h : Fin b → R.PortCurrent}
    {g' : Fin c → R.PortCurrent} {h' : Fin d → R.PortCurrent}
    (G : MarkedRectangularOperator R input output g h) (m : c = a) (k : d = b)
    (w : input ∘ Fin.cast m = input') (z : output ∘ Fin.cast k = output')
    (p : g ∘ Fin.cast m = g') (q : h ∘ Fin.cast k = h') : MarkedRectangularOperator R input' output' g' h' := by
  subst c d
  exact G.castWordsAndCurrents w z p q

/-- The table of a recast operator is the table of the operator at recast indices. -/
theorem recastOperator_table {a b c d : ℕ} {input : Fin a → Bool} {output : Fin b → Bool}
    {input' : Fin c → Bool} {output' : Fin d → Bool} {g : Fin a → R.PortCurrent} {h : Fin b → R.PortCurrent}
    {g' : Fin c → R.PortCurrent} {h' : Fin d → R.PortCurrent}
    (G : MarkedRectangularOperator R input output g h) (m : c = a) (k : d = b)
    (w : input ∘ Fin.cast m = input') (z : output ∘ Fin.cast k = output')
    (p : g ∘ Fin.cast m = g') (q : h ∘ Fin.cast k = h') (y : Fin d → Fin l ⊕ Fin r) (x : Fin c → Fin l ⊕ Fin r) :
    (recastOperator G m k w z p q).table y x = G.table (y ∘ Fin.cast k.symm) (x ∘ Fin.cast m.symm) := by
  subst c d input' output' g' h'
  rfl

end Recast

section Field

variable {n q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {K' : Type} [Field K'] [StarRing K'] {φ : K' →+* ℂ} (ι : P.field.K →+* K') {X : Type} [Fintype X] [DecidableEq X]
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {A : NativePacketCut R embed u p X}
  {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}

/-- **A passage entry over a field** (Theorem 14.1): the compression of the placed
crossing, read in the field `K'` through `ι`, by coordinates `E` of the cut in `K'`, divided by the
field scale of the passage. -/
def passageEntry (W : NativePacketPassage A side colour) (E : X → (Fin n → Fin q ⊕ Fin q) → K')
    (j i : Fin q) (a b : X) : K' :=
  (ι W.scale)⁻¹ * ∑ y : Fin n → Fin q ⊕ Fin q, ∑ z : Fin n → Fin q ⊕ Fin q, star (E a y) *
    ι (W.placed.table (Fin.append y (fun _ => colour j)) (Fin.append (fun _ => colour i) z)) * E b z

/-- Under an embedding compatible with `ι`, a passage entry maps to the operator entry. -/
theorem map_passageEntry (starMap : ∀ z, φ (star z) = star (φ z)) (hι : ∀ z, φ (ι z) = embed z)
    (W : NativePacketPassage A side colour)
    (E : X → (Fin n → Fin q ⊕ Fin q) → K') (read : ∀ a y, φ (E a y) = A.chart y a)
    (j i : Fin q) (a b : X) : φ (passageEntry ι W E j i a b) = W.operator (a, j) (i, b) := by
  rw [NativePacketPassage.operator_apply W, passageEntry]
  simp only [map_mul, map_inv₀, map_sum, starMap, read, hι]

/-- The passage entries numbered as table blocks (zero outside the ranges). -/
def numberedEntry (eX : X ≃ Fin d) (W : NativePacketPassage A side colour)
    (E : X → (Fin n → Fin q ⊕ Fin q) → K') (j i a b : ℕ) : K' :=
  if h : a < d ∧ b < d ∧ j < q ∧ i < q then
    passageEntry ι W E ⟨j, h.2.2.1⟩ ⟨i, h.2.2.2⟩ (eX.symm ⟨a, h.1⟩) (eX.symm ⟨b, h.2.1⟩)
  else 0

/-- Under an embedding compatible with `ι`, a numbered entry maps to the block of the reindexed
passage. -/
theorem map_numberedEntry (starMap : ∀ z, φ (star z) = star (φ z)) (hι : ∀ z, φ (ι z) = embed z)
    (eX : X ≃ Fin d)
    (W : NativePacketPassage A side colour) (E : X → (Fin n → Fin q ⊕ Fin q) → K')
    (read : ∀ a y, φ (E a y) = A.chart y a) (j i a b : ℕ) :
    φ (numberedEntry ι eX W E j i a b) = natBlock (reindexPassage eX (Equiv.refl (Fin q)) W.operator) j i a b := by
  unfold numberedEntry natBlock
  split_ifs with h
  · rw [map_passageEntry ι starMap hι W E read]
    rfl
  · exact map_zero φ

/-- **The magic laws of a packet letter over the field** (Theorem 14.1). -/
theorem magic_numberedEntry (starMap : ∀ z, φ (star z) = star (φ z)) (hι : ∀ z, φ (ι z) = embed z)
    (eX : X ≃ Fin d)
    (W : NativePacketPassage A side colour) (E : X → (Fin n → Fin q ⊕ Fin q) → K')
    (read : ∀ a y, φ (E a y) = A.chart y a) :
    MagicBlocks (fun _ => d) [0] q (fun _ => numberedEntry ι eX W E) := by
  apply MagicBlocks.of_map (φ := φ) φ.injective starMap
  have M := magicBlocks_of_passages (dim := fun _ => d) (letters := [0]) (Equiv.refl (Fin q)) (fun _ => X)
    (fun _ => eX) (fun _ => W.operator) (fun _ _ => W.blocks)
  convert M using 1
  funext x j i a b
  exact map_numberedEntry ι starMap hι eX W E read j i a b

omit [StarRing K'] [Fintype X] [DecidableEq X] in
/-- The coordinates of a letter on colourings given as lists: zero off the range of indices and
off the length of the physical word. -/
def listChart (eX : X ≃ Fin d) (E : X → (Fin n → Fin q ⊕ Fin q) → K') (a : ℕ) (c : List (Fin q ⊕ Fin q)) :
    K' :=
  if h : a < d ∧ c.length = n then E (eX.symm ⟨a, h.1⟩) (fun k => c.get (Fin.cast h.2.symm k)) else 0

omit [StarRing K'] [Fintype X] [DecidableEq X] in
/-- The list chart at a list of entries is the chart at the corresponding index. -/
theorem listChart_ofFn (eX : X ≃ Fin d) (E : X → (Fin n → Fin q ⊕ Fin q) → K') {a : ℕ} (ha : a < d)
    (y : Fin n → Fin q ⊕ Fin q) : listChart eX E a (List.ofFn y) = E (eX.symm ⟨a, ha⟩) y := by
  unfold listChart
  split_ifs with h
  · congr 1
    funext k
    simp
  · exact absurd ⟨ha, List.length_ofFn⟩ h

/-- **The crossing of a packet letter** (Theorem 14.1): on the physical word `w` of the cut, the
numbered blocks are a nonzero field multiple of the compression of an actual placed crossing,
the strand entering before the word with colour `i` and leaving after it with colour `j`. -/
theorem crossing_numberedEntry (eX : X ≃ Fin d) (W : NativePacketPassage A side colour)
    (E : X → (Fin n → Fin q ⊕ Fin q) → K') (w : List Bool) (hw : w.length = n)
    (hu : ∀ k, u k = w.get (Fin.cast hw.symm k)) (pc : Fin w.length → R.PortCurrent)
    (hp : ∀ k, p k = pc (Fin.cast hw.symm k)) (sc : Fin q → Fin q ⊕ Fin q) (hcol : ∀ j, colour j = sc j) :
    ∃ c : K', c ≠ 0 ∧
      ∃ G : MarkedRectangularOperator R (Fin.cons side w.get) (Fin.snoc w.get side) (Fin.cons 0 pc) (Fin.snoc pc 0),
      ∀ (j i : Fin q) a b, a < d → b < d →
        numberedEntry ι eX W E j i a b = c * ∑ y : Fin w.length → Fin q ⊕ Fin q, ∑ z : Fin w.length → Fin q ⊕ Fin q,
          star (listChart eX E a (List.ofFn y)) * ι (G.table (Fin.snoc y (sc j)) (Fin.cons (sc i) z)) *
            listChart eX E b (List.ofFn z) := by
  subst hw
  obtain rfl : u = w.get := funext fun k => hu k
  obtain rfl : p = pc := funext fun k => hp k
  have inCurrent : Fin.append (0 : Fin 1 → R.PortCurrent) p ∘ Fin.cast (Nat.add_comm w.length 1) =
      Fin.cons 0 p := by
    funext k
    rw [Fin.append_left_eq_cons]
    simp
  have outCurrent : Fin.append p (0 : Fin 1 → R.PortCurrent) ∘ Fin.cast rfl = Fin.snoc p 0 := by
    funext k
    rw [Fin.append_right_eq_snoc]
    rfl
  have input : Fin.append (fun _ : Fin 1 => side) w.get ∘ Fin.cast (Nat.add_comm w.length 1) =
      Fin.cons side w.get := by
    funext k
    rw [Fin.append_left_eq_cons]
    simp
  have output : Fin.append w.get (fun _ : Fin 1 => side) ∘ Fin.cast rfl = Fin.snoc w.get side := by
    funext k
    rw [Fin.append_right_eq_snoc]
    rfl
  refine ⟨(ι W.scale)⁻¹, inv_ne_zero ((map_ne_zero ι).2 W.scale.ne_zero),
    recastOperator W.placed (Nat.add_comm w.length 1) rfl input output inCurrent outCurrent, ?_⟩
  intro j i a b ha hb
  simp only [numberedEntry, ha, hb, j.isLt, i.isLt, and_self, ↓reduceDIte, passageEntry]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [listChart_ofFn eX E ha, listChart_ofFn eX E hb, recastOperator_table]
  congr 3
  congr 1
  · rw [Fin.append_right_eq_snoc, hcol]
    rfl
  · rw [Fin.append_left_eq_cons, hcol]

/-- **The coordinates of a packet letter are orthonormal** (Theorem 14.1). -/
theorem isometry_listChart (starMap : ∀ z, φ (star z) = star (φ z)) (eX : X ≃ Fin d)
    (E : X → (Fin n → Fin q ⊕ Fin q) → K') (read : ∀ a y, φ (E a y) = A.chart y a)
    (w : List Bool) (hw : w.length = n) :
    ∀ a b, a < d → b < d → ∑ c : Fin w.length → Fin q ⊕ Fin q,
      star (listChart eX E a (List.ofFn c)) * listChart eX E b (List.ofFn c) = if a = b then 1 else 0 := by
  subst hw
  intro a b ha hb
  apply φ.injective
  simp only [listChart_ofFn eX E ha, listChart_ofFn eX E hb, map_sum, map_mul, starMap, read]
  have e := congrFun (congrFun A.isometry (eX.symm ⟨a, ha⟩)) (eX.symm ⟨b, hb⟩)
  rw [Matrix.mul_apply] at e
  simp only [Matrix.conjTranspose_apply] at e
  rw [e, Matrix.one_apply]
  by_cases same : a = b
  · subst same
    simp
  · have : eX.symm ⟨a, ha⟩ ≠ eX.symm ⟨b, hb⟩ := fun h => same (congrArg Fin.val (eX.symm.injective h))
    simp [same, this]

/-- **The range projection of a packet letter is placed** (Theorem 14.1): the projector of the cut
is a nonzero field multiple of the sum of the coordinate projections. -/
theorem projection_listChart (starMap : ∀ z, φ (star z) = star (φ z)) (hι : ∀ z, φ (ι z) = embed z)
    (eX : X ≃ Fin d)
    (E : X → (Fin n → Fin q ⊕ Fin q) → K') (read : ∀ a y, φ (E a y) = A.chart y a)
    (w : List Bool) (hw : w.length = n) (hu : ∀ k, u k = w.get (Fin.cast hw.symm k))
    (pc : Fin w.length → R.PortCurrent) (hp : ∀ k, p k = pc (Fin.cast hw.symm k)) :
    ∃ c : K', c ≠ 0 ∧ ∃ G : MarkedRectangularOperator R w.get w.get pc pc,
      ∀ y z, ι (G.table y z) = c * ∑ a : Fin d, listChart eX E a (List.ofFn y) * star (listChart eX E a (List.ofFn z)) := by
  subst hw
  obtain rfl : u = w.get := funext fun k => hu k
  obtain rfl : p = pc := funext fun k => hp k
  refine ⟨ι A.projectorScale, (map_ne_zero ι).2 A.projectorScale.ne_zero, A.projector, fun y z => ?_⟩
  apply φ.injective
  have e := congrFun (congrFun A.projectorRead y) z
  rw [Matrix.map_apply] at e
  rw [hι, e, map_mul, hι]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, map_mul, map_sum]
  congr 1
  rw [← eX.symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [listChart_ofFn eX E a.isLt, listChart_ofFn eX E a.isLt, starMap, read, read]

omit [Fintype X] [DecidableEq X] in
/-- The coordinates of the genuine dual of a cut: the conjugate coordinates on the reversed
colouring (Theorem 14.1). -/
def dualChart (E : X → (Fin n → Fin q ⊕ Fin q) → K') : X → (Fin n → Fin q ⊕ Fin q) → K' :=
  fun a y => star (E a (y ∘ Fin.rev))

/-- The dual chart is read by the chart of the dual. -/
theorem dualChart_read (starMap : ∀ z, φ (star z) = star (φ z))
    (E : X → (Fin n → Fin q ⊕ Fin q) → K') (read : ∀ a y, φ (E a y) = A.chart y a) :
    ∀ a y, φ (dualChart E a y) = A.dual.chart y a := by
  intro a y
  rw [dualChart, starMap, read]
  rfl

/-- **The blocks of the dual letter are the mates** (Theorem 14.1): the passage `W.mate` through the
genuine dual cut has the block `h_{i j}(b, a)` at output `j`, input `i`, entry `(a, b)`. -/
theorem numberedEntry_mate (starMap : ∀ z, φ (star z) = star (φ z)) (hι : ∀ z, φ (ι z) = embed z)
    (eX : X ≃ Fin d)
    (W : NativePacketPassage A side colour) (E : X → (Fin n → Fin q ⊕ Fin q) → K')
    (read : ∀ a y, φ (E a y) = A.chart y a) (j i a b : ℕ) :
    numberedEntry ι eX W.mate (dualChart E) j i a b = numberedEntry ι eX W E i j b a := by
  apply φ.injective
  rw [map_numberedEntry ι starMap hι eX W.mate _ (dualChart_read starMap E read),
    map_numberedEntry ι starMap hι eX W E read]
  unfold natBlock
  by_cases h : a < d ∧ b < d ∧ j < q ∧ i < q
  · have h' : b < d ∧ a < d ∧ i < q ∧ j < q := ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h')]
    rfl
  · have h' : ¬ (b < d ∧ a < d ∧ i < q ∧ j < q) := fun h' => h ⟨h'.2.1, h'.1, h'.2.2.2, h'.2.2.1⟩
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]

omit [Fintype X] [DecidableEq X] in
/-- The list coordinates of the dual letter read the conjugate coordinates of the letter on the
reversed colouring. -/
theorem listChart_dualChart (eX : X ≃ Fin d) (E : X → (Fin n → Fin q ⊕ Fin q) → K') (a : ℕ)
    (c : List (Fin q ⊕ Fin q)) : listChart eX (dualChart E) a c = star (listChart eX E a c.reverse) := by
  unfold listChart
  by_cases h : a < d ∧ c.length = n
  · have h' : a < d ∧ c.reverse.length = n := by simpa using h
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h')]
    unfold dualChart
    congr 2
    funext k
    simp only [Function.comp_apply, List.get_eq_getElem, Fin.val_cast, Fin.val_rev, List.getElem_reverse]
    congr 1
    omega
  · have h' : ¬ (a < d ∧ c.reverse.length = n) := by simpa using h
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h'), star_zero]

end Field

end SymPlGH.Record.Direct
