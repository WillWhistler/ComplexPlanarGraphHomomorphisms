module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3BlockSize

/-!
# Explicit local indices for the XZZ capped Fig. 3 block

The recursive graph uses finite sum types for every copied
vertex and edge. These equivalences give fixed arithmetic positions for
old and newly appended device records. They are the local numbering
needed by a source-paid graph-word printer.
-/

@[expose] public section

namespace SymPlGH.Bridge

def xzzPUnitFinOne : PUnit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := PUnit.unit
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; exact (Fin.eq_zero x).symm

/-- Number the internal vertices of an `n+1`-device main chain. The
new seam occupies the first two positions, then the prior internal
vertices, then the ten newly copied Fig. 3 vertices. -/
def xzzFig3MainInternalIndex :
    (n : ℕ) → XZZFig3MainInternal n ≃ Fin (10 + 12 * n)
  | 0 => Equiv.refl _
  | n + 1 =>
      (Equiv.sumCongr (Equiv.refl (Fin 2))
        (Equiv.sumCongr (xzzFig3MainInternalIndex n)
          (Equiv.refl (Fin 10)))).trans
      ((Equiv.sumCongr (Equiv.refl (Fin 2)) finSumFinEquiv).trans
        (finSumFinEquiv.trans (finCongr (by omega))))

/-- The two vertices at the old/new seam have indices zero and one
inside the successor's internal-vertex block. -/
theorem xzzFig3MainInternalIndex_succ_seam (n : ℕ)
    (port : Fin 2) :
    (xzzFig3MainInternalIndex (n + 1) (.inl port)).val = port.val := by
  change ((finSumFinEquiv : Fin 2 ⊕ Fin ((10 + 12 * n) + 10) ≃
    Fin (2 + ((10 + 12 * n) + 10))) (Sum.inl port)).val = port.val
  simp

/-- Prior internal vertices follow the two seam vertices, retaining
their relative order. -/
theorem xzzFig3MainInternalIndex_succ_old (n : ℕ)
    (old : XZZFig3MainInternal n) :
    (xzzFig3MainInternalIndex (n + 1) (.inr (.inl old))).val =
      2 + (xzzFig3MainInternalIndex n old).val := by
  change ((finSumFinEquiv : Fin 2 ⊕ Fin ((10 + 12 * n) + 10) ≃
    Fin (2 + ((10 + 12 * n) + 10)))
      (Sum.inr ((finSumFinEquiv :
        Fin (10 + 12 * n) ⊕ Fin 10 ≃ Fin ((10 + 12 * n) + 10))
        (Sum.inl (xzzFig3MainInternalIndex n old))))).val = _
  simp

/-- New Fig. 3 internal vertices form the final contiguous ten
positions of the successor internal block. -/
theorem xzzFig3MainInternalIndex_succ_new (n : ℕ)
    (new : Fin 10) :
    (xzzFig3MainInternalIndex (n + 1) (.inr (.inr new))).val =
      2 + (10 + 12 * n) + new.val := by
  change ((finSumFinEquiv : Fin 2 ⊕ Fin ((10 + 12 * n) + 10) ≃
    Fin (2 + ((10 + 12 * n) + 10)))
      (Sum.inr ((finSumFinEquiv :
        Fin (10 + 12 * n) ⊕ Fin 10 ≃ Fin ((10 + 12 * n) + 10))
        (Sum.inr new)))).val = _
  simp [Nat.add_assoc]

/-- Number the base anchor edge first, then the eighteen edges of
each appended Fig. 3 device in literal append order. -/
def xzzFig3MainEdgeIndex :
    (n : ℕ) → XZZFig3MainEdges n ≃ Fin (19 + 18 * n)
  | 0 =>
      (Equiv.sumCongr xzzPUnitFinOne (Equiv.refl (Fin 18))).trans
        (finSumFinEquiv.trans (finCongr (by omega)))
  | n + 1 =>
      (Equiv.sumCongr (xzzFig3MainEdgeIndex n)
        (Equiv.refl (Fin 18))).trans
      (finSumFinEquiv.trans (finCongr (by omega)))

/-- Old chain edges retain their numeric positions when another Fig. 3
device is appended. -/
theorem xzzFig3MainEdgeIndex_succ_old (n : ℕ)
    (edge : XZZFig3MainEdges n) :
    (xzzFig3MainEdgeIndex (n + 1) (.inl edge)).val =
      (xzzFig3MainEdgeIndex n edge).val := by
  change ((finSumFinEquiv : Fin (19 + 18 * n) ⊕ Fin 18 ≃
    Fin ((19 + 18 * n) + 18))
    (Sum.inl ((xzzFig3MainEdgeIndex n) edge))).val =
      (xzzFig3MainEdgeIndex n edge).val
  simp

/-- The eighteen new edges occupy one contiguous suffix in their
original Fig. 3 order. -/
theorem xzzFig3MainEdgeIndex_succ_new (n : ℕ)
    (edge : Fin 18) :
    (xzzFig3MainEdgeIndex (n + 1) (.inr edge)).val =
      19 + 18 * n + edge.val := by
  change (finSumFinEquiv (Sum.inr edge) :
    Fin ((19 + 18 * n) + 18)).val =
      19 + 18 * n + edge.val
  simp

/-- Each capped block has two exposed terminals, four named main
corners, all main internal vertices, and two cap hubs. -/
def xzzFig3SBlockVertexIndex (n : ℕ) :
    (Bool ⊕ XZZCapInternal (XZZFig3MainInternal n)) ≃
      Fin (18 + 12 * n) :=
  (Equiv.sumCongr finTwoEquiv.symm
    (Equiv.sumCongr
      (Equiv.sumCongr
        (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin 2)) |>.trans finProdFinEquiv)
        (xzzFig3MainInternalIndex n) |>.trans finSumFinEquiv)
      finTwoEquiv.symm |>.trans finSumFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- The capped block's edges are the main-chain edges, four cap
spokes, and one edge on each terminal track. -/
def xzzFig3SBlockEdgeIndex (n : ℕ) :
    XZZCapEdges (XZZFig3MainEdges n) ≃ Fin (25 + 18 * n) :=
  (Equiv.sumCongr (xzzFig3MainEdgeIndex n)
    (Equiv.sumCongr
      (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin 2)) |>.trans finProdFinEquiv)
      finTwoEquiv.symm |>.trans finSumFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- The terminal on `side` of the `S` block has index `side`. -/
theorem xzzFig3SBlockVertexIndex_terminal (n : ℕ) (side : Bool) :
    (xzzFig3SBlockVertexIndex n (.inl side)).val =
      (finTwoEquiv.symm side).val := by
  change ((finSumFinEquiv : Fin 2 ⊕ Fin ((4 + (10 + 12 * n)) + 2) ≃
    Fin (2 + ((4 + (10 + 12 * n)) + 2)))
    (Sum.inl (finTwoEquiv.symm side))).val = _
  simp

/-- The corner vertex `(side, port)` of the `S` block has index `2 + 2 * side + port`. -/
theorem xzzFig3SBlockVertexIndex_corner (n : ℕ)
    (side : Bool) (port : Fin 2) :
    (xzzFig3SBlockVertexIndex n
      (.inr (.inl (.inl (side, port))))).val =
      2 + 2 * (finTwoEquiv.symm side).val + port.val := by
  change ((finSumFinEquiv : Fin 2 ⊕ Fin ((4 + (10 + 12 * n)) + 2) ≃
    Fin (2 + ((4 + (10 + 12 * n)) + 2)))
    (Sum.inr ((finSumFinEquiv :
      Fin (4 + (10 + 12 * n)) ⊕ Fin 2 ≃
        Fin ((4 + (10 + 12 * n)) + 2))
      (Sum.inl ((finSumFinEquiv :
        Fin 4 ⊕ Fin (10 + 12 * n) ≃ Fin (4 + (10 + 12 * n)))
        (Sum.inl (finProdFinEquiv (finTwoEquiv.symm side, port)))))))).val = _
  simp only [finSumFinEquiv_apply_right,
    finSumFinEquiv_apply_left, Fin.val_natAdd, Fin.val_castAdd]
  rw [finProdFinEquiv_apply_val]
  dsimp
  omega

/-- An internal vertex of the `S` block has index `6` plus its internal index. -/
theorem xzzFig3SBlockVertexIndex_internal (n : ℕ)
    (inner : XZZFig3MainInternal n) :
    (xzzFig3SBlockVertexIndex n
      (.inr (.inl (.inr inner)))).val =
      6 + (xzzFig3MainInternalIndex n inner).val := by
  change ((finSumFinEquiv : Fin 2 ⊕ Fin ((4 + (10 + 12 * n)) + 2) ≃
    Fin (2 + ((4 + (10 + 12 * n)) + 2)))
    (Sum.inr ((finSumFinEquiv :
      Fin (4 + (10 + 12 * n)) ⊕ Fin 2 ≃
        Fin ((4 + (10 + 12 * n)) + 2))
      (Sum.inl ((finSumFinEquiv :
        Fin 4 ⊕ Fin (10 + 12 * n) ≃ Fin (4 + (10 + 12 * n)))
        (Sum.inr (xzzFig3MainInternalIndex n inner))))))).val = _
  simp
  omega

/-- The hub vertex on `side` of the `S` block has index `16 + 12 n + side`. -/
theorem xzzFig3SBlockVertexIndex_hub (n : ℕ) (side : Bool) :
    (xzzFig3SBlockVertexIndex n (.inr (.inr side))).val =
      16 + 12 * n + (finTwoEquiv.symm side).val := by
  change ((finSumFinEquiv : Fin 2 ⊕ Fin ((4 + (10 + 12 * n)) + 2) ≃
    Fin (2 + ((4 + (10 + 12 * n)) + 2)))
    (Sum.inr ((finSumFinEquiv :
      Fin (4 + (10 + 12 * n)) ⊕ Fin 2 ≃
        Fin ((4 + (10 + 12 * n)) + 2))
      (Sum.inr (finTwoEquiv.symm side))))).val = _
  simp [Nat.add_assoc]
  omega

/-- A main edge of the `S` block keeps its main block index. -/
theorem xzzFig3SBlockEdgeIndex_main (n : ℕ)
    (edge : XZZFig3MainEdges n) :
    (xzzFig3SBlockEdgeIndex n (.inl edge)).val =
      (xzzFig3MainEdgeIndex n edge).val := by
  change ((finSumFinEquiv : Fin (19 + 18 * n) ⊕ Fin (4 + 2) ≃
    Fin ((19 + 18 * n) + (4 + 2)))
    (Sum.inl (xzzFig3MainEdgeIndex n edge))).val = _
  simp

/-- The spoke edge `(side, port)` of the `S` block has index `19 + 18 n + 2 * side + port`. -/
theorem xzzFig3SBlockEdgeIndex_spoke (n : ℕ)
    (side : Bool) (port : Fin 2) :
    (xzzFig3SBlockEdgeIndex n (.inr (.inl (side, port)))).val =
      (19 + 18 * n) + 2 * (finTwoEquiv.symm side).val + port.val := by
  change ((finSumFinEquiv : Fin (19 + 18 * n) ⊕ Fin (4 + 2) ≃
    Fin ((19 + 18 * n) + (4 + 2)))
    (Sum.inr ((finSumFinEquiv : Fin 4 ⊕ Fin 2 ≃ Fin (4 + 2))
      (Sum.inl (finProdFinEquiv (finTwoEquiv.symm side, port)))))).val = _
  simp only [finSumFinEquiv_apply_right,
    finSumFinEquiv_apply_left, Fin.val_natAdd, Fin.val_castAdd]
  rw [finProdFinEquiv_apply_val]
  dsimp
  omega

/-- The track edge on `side` of the `S` block has index `23 + 18 n + side`. -/
theorem xzzFig3SBlockEdgeIndex_track (n : ℕ) (side : Bool) :
    (xzzFig3SBlockEdgeIndex n (.inr (.inr side))).val =
      23 + 18 * n + (finTwoEquiv.symm side).val := by
  change ((finSumFinEquiv : Fin (19 + 18 * n) ⊕ Fin (4 + 2) ≃
    Fin ((19 + 18 * n) + (4 + 2)))
    (Sum.inr ((finSumFinEquiv : Fin 4 ⊕ Fin 2 ≃ Fin (4 + 2))
      (Sum.inr (finTwoEquiv.symm side))))).val = _
  simp only [finSumFinEquiv_apply_right,
    Fin.val_natAdd]
  omega

end SymPlGH.Bridge
