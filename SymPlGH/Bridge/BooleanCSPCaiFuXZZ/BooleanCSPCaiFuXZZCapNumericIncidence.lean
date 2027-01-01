module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZCapNumericSemantics
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3SBlockAllVertexAvoidance

/-! The exact incidence interpretation of the paid XZZ cap writer. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.Complexity

/-- Old four-block vertices, with its four corners first. -/
def xzzFourBlockNumericCode {I F : Type} {n m : ℕ}
    (block : XZZFourBlock I F)
    (vertex : ((Bool × Fin 2) ⊕ I) ≃ Fin n)
    (edge : F ≃ Fin m) : GraphCode where
  vertices := n
  edges := List.ofFn fun ordinal : Fin m =>
    let e := edge.symm ordinal
    ((vertex (block.src e)).val, (vertex (block.dst e)).val)

/-- Put the two new terminals before the old graph and the two hubs
after it. -/
def xzzFourCapNumericVertexIndex {I : Type} {n : ℕ}
    (vertex : ((Bool × Fin 2) ⊕ I) ≃ Fin n) :
    (Bool ⊕ XZZCapInternal I) ≃ Fin (n + 4) :=
  ((Equiv.sumCongr finTwoEquiv.symm
      ((Equiv.sumCongr vertex finTwoEquiv.symm).trans finSumFinEquiv)).trans
    finSumFinEquiv).trans (finCongr (by omega))

/-- Old edges first, then four spokes and two terminal edges. -/
def xzzFourCapNumericEdgeIndex {F : Type} {m : ℕ}
    (edge : F ≃ Fin m) : XZZCapEdges F ≃ Fin (m + 6) :=
  ((Equiv.sumCongr edge
      ((Equiv.sumCongr
        ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin 2))).trans
          finProdFinEquiv)
        finTwoEquiv.symm).trans finSumFinEquiv)).trans
    finSumFinEquiv).trans (finCongr (by omega))

/-- The terminals of the capped block are numbered first. -/
theorem xzzFourCapNumericVertexIndex_terminal {I : Type} {n : ℕ}
    (vertex : ((Bool × Fin 2) ⊕ I) ≃ Fin n) (side : Bool) :
    (xzzFourCapNumericVertexIndex vertex (.inl side)).val =
      (finTwoEquiv.symm side).val := by
  simp [xzzFourCapNumericVertexIndex]

/-- The old vertices of the capped block are numbered after the two terminals. -/
theorem xzzFourCapNumericVertexIndex_old {I : Type} {n : ℕ}
    (vertex : ((Bool × Fin 2) ⊕ I) ≃ Fin n)
    (old : (Bool × Fin 2) ⊕ I) :
    (xzzFourCapNumericVertexIndex vertex (.inr (.inl old))).val =
      2 + (vertex old).val := by
  simp [xzzFourCapNumericVertexIndex]
  omega

/-- The hubs of the capped block are numbered last. -/
theorem xzzFourCapNumericVertexIndex_hub {I : Type} {n : ℕ}
    (vertex : ((Bool × Fin 2) ⊕ I) ≃ Fin n) (side : Bool) :
    (xzzFourCapNumericVertexIndex vertex (.inr (.inr side))).val =
      n + 2 + (finTwoEquiv.symm side).val := by
  simp [xzzFourCapNumericVertexIndex]
  omega

/-- The old edges of the capped block keep their numbers. -/
theorem xzzFourCapNumericEdgeIndex_old {F : Type} {m : ℕ}
    (edge : F ≃ Fin m) (old : F) :
    (xzzFourCapNumericEdgeIndex edge (.inl old)).val =
      (edge old).val := by
  simp [xzzFourCapNumericEdgeIndex]

/-- The spokes of the capped block are numbered after the old edges. -/
theorem xzzFourCapNumericEdgeIndex_spoke {F : Type} {m : ℕ}
    (edge : F ≃ Fin m) (side : Bool) (port : Fin 2) :
    (xzzFourCapNumericEdgeIndex edge (.inr (.inl (side, port)))).val =
      m + 2 * (finTwoEquiv.symm side).val + port.val := by
  change ((finSumFinEquiv : Fin m ⊕ Fin (4 + 2) ≃
    Fin (m + (4 + 2)))
      (Sum.inr ((finSumFinEquiv : Fin 4 ⊕ Fin 2 ≃ Fin (4 + 2))
        (Sum.inl (finProdFinEquiv
          (finTwoEquiv.symm side, port)))))).val = _
  simp only [finSumFinEquiv_apply_right,
    finSumFinEquiv_apply_left, Fin.val_natAdd, Fin.val_castAdd]
  rw [finProdFinEquiv_apply_val]
  dsimp
  omega

/-- The tracks of the capped block are numbered after the spokes. -/
theorem xzzFourCapNumericEdgeIndex_track {F : Type} {m : ℕ}
    (edge : F ≃ Fin m) (side : Bool) :
    (xzzFourCapNumericEdgeIndex edge (.inr (.inr side))).val =
      m + 4 + (finTwoEquiv.symm side).val := by
  change ((finSumFinEquiv : Fin m ⊕ Fin (4 + 2) ≃
    Fin (m + (4 + 2)))
      (Sum.inr ((finSumFinEquiv : Fin 4 ⊕ Fin 2 ≃ Fin (4 + 2))
        (Sum.inr (finTwoEquiv.symm side))))).val = _
  simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]
  omega

/-- The literal capped graph with the explicit local order. -/
def xzzFourCapNumericSemanticCode {I F : Type} {n m : ℕ}
    (block : XZZFourBlock I F)
    (vertex : ((Bool × Fin 2) ⊕ I) ≃ Fin n)
    (edge : F ≃ Fin m) : GraphCode where
  vertices := n + 4
  edges := List.ofFn fun ordinal : Fin (m + 6) =>
    let e := (xzzFourCapNumericEdgeIndex edge).symm ordinal
    ((xzzFourCapNumericVertexIndex vertex ((xzzFourCap block).src e)).val,
      (xzzFourCapNumericVertexIndex vertex ((xzzFourCap block).dst e)).val)

/-- The numeric endpoint pair of an edge of a four-terminal block. -/
def xzzFourBlockNumericPair {I F : Type} {n : ℕ}
    (block : XZZFourBlock I F)
    (vertex : ((Bool × Fin 2) ⊕ I) ≃ Fin n) (e : F) : ℕ × ℕ :=
  ((vertex (block.src e)).val, (vertex (block.dst e)).val)

/-- The numeric endpoint pair of an edge of the cap. -/
def xzzFourCapNumericPair {I F : Type} {n : ℕ}
    (block : XZZFourBlock I F)
    (vertex : ((Bool × Fin 2) ⊕ I) ≃ Fin n)
    (e : XZZCapEdges F) : ℕ × ℕ :=
  ((xzzFourCapNumericVertexIndex vertex ((xzzFourCap block).src e)).val,
    (xzzFourCapNumericVertexIndex vertex ((xzzFourCap block).dst e)).val)

/-- The endpoints of an old edge of the capped block are the shifted old endpoints. -/
theorem xzzFourCapNumericPair_old {I F : Type} {n : ℕ}
    (block : XZZFourBlock I F)
    (vertex : ((Bool × Fin 2) ⊕ I) ≃ Fin n) (e : F) :
    xzzFourCapNumericPair block vertex (.inl e) =
      xzzCapShiftedEdge (xzzFourBlockNumericPair block vertex e) := by
  simp [xzzFourCapNumericPair, xzzFourBlockNumericPair,
    xzzFourCap, xzzCapShiftedEdge,
    xzzFourCapNumericVertexIndex_old]
  omega

/-- If the four corner vertices are numbered `2 * side + port`, the spoke at `(side, port)` of the
    capped block joins vertex `2 + 2 * side + port` to cap vertex `n + 2 + [port = 1]`. -/
theorem xzzFourCapNumericPair_spoke {I F : Type} {n : ℕ}
    (block : XZZFourBlock I F)
    (vertex : ((Bool × Fin 2) ⊕ I) ≃ Fin n)
    (hcorner : ∀ side port,
      (vertex (.inl (side, port))).val =
        2 * (finTwoEquiv.symm side).val + port.val)
    (side : Bool) (port : Fin 2) :
    xzzFourCapNumericPair block vertex (.inr (.inl (side, port))) =
      (2 + 2 * (finTwoEquiv.symm side).val + port.val,
        n + 2 + (finTwoEquiv.symm (port = 1)).val) := by
  simp [xzzFourCapNumericPair, xzzFourCap,
    xzzFourCapNumericVertexIndex_old,
    xzzFourCapNumericVertexIndex_hub,
    hcorner]
  omega

/-- The track on `side` of the capped block joins vertex `side` to cap vertex `n + 2 + side`. -/
theorem xzzFourCapNumericPair_track {I F : Type} {n : ℕ}
    (block : XZZFourBlock I F)
    (vertex : ((Bool × Fin 2) ⊕ I) ≃ Fin n)
    (side : Bool) :
    xzzFourCapNumericPair block vertex (.inr (.inr side)) =
      ((finTwoEquiv.symm side).val,
        n + 2 + (finTwoEquiv.symm side).val) := by
  simp [xzzFourCapNumericPair, xzzFourCap,
    xzzFourCapNumericVertexIndex_terminal,
    xzzFourCapNumericVertexIndex_hub]

/-- The old graph's edge list is the exact first segment of the
semantic cap list, with both endpoints shifted by two. -/
theorem xzzFourCapNumericSemanticPair_main {I F : Type} {n m : ℕ}
    (block : XZZFourBlock I F)
    (vertex : ((Bool × Fin 2) ⊕ I) ≃ Fin n)
    (edge : F ≃ Fin m) (ordinal : Fin m) :
    xzzFourCapNumericPair block vertex
        ((xzzFourCapNumericEdgeIndex edge).symm
          (Fin.castAdd 6 ordinal)) =
      xzzCapShiftedEdge
        (xzzFourBlockNumericPair block vertex (edge.symm ordinal)) := by
  have hindex :
      xzzFourCapNumericEdgeIndex edge (.inl (edge.symm ordinal)) =
        Fin.castAdd 6 ordinal := by
    apply Fin.ext
    simp [xzzFourCapNumericEdgeIndex_old]
  rw [← hindex, Equiv.symm_apply_apply]
  exact xzzFourCapNumericPair_old block vertex _

private def xzzCapSuffixOrigin {F : Type} :
    Fin 6 → XZZCapEdges F :=
  ![.inr (.inl (false, 0)), .inr (.inl (false, 1)),
    .inr (.inl (true, 0)), .inr (.inl (true, 1)),
    .inr (.inr false), .inr (.inr true)]

def xzzCapSuffixPair (n : ℕ) : Fin 6 → ℕ × ℕ :=
  ![(2, n + 2), (3, n + 3), (4, n + 2),
    (5, n + 3), (0, n + 2), (1, n + 3)]

private theorem xzzCapSuffixPair_list (n : ℕ) :
    List.ofFn (xzzCapSuffixPair n) = xzzCapSuffix n := rfl

private theorem xzzCapSuffixOrigin_index {F : Type} {m : ℕ}
    (edge : F ≃ Fin m) (ordinal : Fin 6) :
    xzzFourCapNumericEdgeIndex edge (xzzCapSuffixOrigin ordinal) =
      Fin.natAdd m ordinal := by
  have hfalse : finTwoEquiv.symm false = (0 : Fin 2) := by decide
  have htrue : finTwoEquiv.symm true = (1 : Fin 2) := by decide
  apply Fin.ext
  fin_cases ordinal <;>
    simp [xzzCapSuffixOrigin, xzzFourCapNumericEdgeIndex_spoke,
      xzzFourCapNumericEdgeIndex_track, hfalse, htrue]

/-- The six suffix records are exactly the four literal spokes and
two terminal tracks of `xzzFourCap` in the semantic edge order. -/
theorem xzzFourCapNumericSemanticPair_suffix {I F : Type} {n m : ℕ}
    (block : XZZFourBlock I F)
    (vertex : ((Bool × Fin 2) ⊕ I) ≃ Fin n)
    (edge : F ≃ Fin m)
    (hcorner : ∀ side port,
      (vertex (.inl (side, port))).val =
        2 * (finTwoEquiv.symm side).val + port.val)
    (ordinal : Fin 6) :
    xzzFourCapNumericPair block vertex
        ((xzzFourCapNumericEdgeIndex edge).symm
          (Fin.natAdd m ordinal)) =
      xzzCapSuffixPair n ordinal := by
  rw [← xzzCapSuffixOrigin_index edge ordinal,
    Equiv.symm_apply_apply]
  fin_cases ordinal <;>
    simp [xzzCapSuffixOrigin, xzzCapSuffixPair,
      xzzFourCapNumericPair_spoke, xzzFourCapNumericPair_track,
      hcorner, finTwoEquiv]

/-- The standard-TM2 cap operation and the literal `xzzFourCap`
incidence graph have identical ordered endpoint lists, including all
six cap-edge occurrences. -/
theorem xzzCapNumericGraphCode_eq_semantic {I F : Type} {n m : ℕ}
    (block : XZZFourBlock I F)
    (vertex : ((Bool × Fin 2) ⊕ I) ≃ Fin n)
    (edge : F ≃ Fin m)
    (hcorner : ∀ side port,
      (vertex (.inl (side, port))).val =
        2 * (finTwoEquiv.symm side).val + port.val) :
    xzzCapNumericGraphCode (xzzFourBlockNumericCode block vertex edge) =
      xzzFourCapNumericSemanticCode block vertex edge := by
  unfold xzzCapNumericGraphCode xzzFourBlockNumericCode
    xzzFourCapNumericSemanticCode
  congr 1
  change (List.ofFn (fun ordinal : Fin m =>
        xzzFourBlockNumericPair block vertex (edge.symm ordinal))).map
        xzzCapShiftedEdge ++ xzzCapSuffix n =
      List.ofFn (fun ordinal : Fin (m + 6) =>
        xzzFourCapNumericPair block vertex
          ((xzzFourCapNumericEdgeIndex edge).symm ordinal))
  rw [← List.ofFn_comp', ← xzzCapSuffixPair_list,
    ← List.ofFn_fin_append]
  congr 1
  funext ordinal
  refine Fin.addCases (fun i => ?_) (fun j => ?_) ordinal
  · simpa only [Fin.append_left] using
      (xzzFourCapNumericSemanticPair_main block vertex edge i).symm
  · simpa only [Fin.append_right] using
      (xzzFourCapNumericSemanticPair_suffix block vertex edge hcorner j).symm

/-- Every recursively assembled Fig. 3 chain may be capped by the
paid printer, with exact equality of the semantic endpoint list. -/
theorem xzzFig3CapNumericCode_eq_semantic (n : ℕ) :
    xzzCapNumericGraphCode (xzzFig3MainNumericCode n) =
      xzzFourCapNumericSemanticCode (xzzFig3MainPart n)
        (xzzFig3MainVertexIndex n) (xzzFig3MainEdgeIndex n) := by
  simpa only [xzzFourBlockNumericCode, xzzFig3MainNumericCode] using
    xzzCapNumericGraphCode_eq_semantic (xzzFig3MainPart n)
      (xzzFig3MainVertexIndex n) (xzzFig3MainEdgeIndex n)
      (xzzFig3MainVertexIndex_corner n)

/-- The capped block has six more edges than the block. -/
@[simp] theorem xzzFourCapNumericSemanticCode_edgeCount
    {I F : Type} {n m : ℕ}
    (block : XZZFourBlock I F)
    (vertex : ((Bool × Fin 2) ⊕ I) ≃ Fin n)
    (edge : F ≃ Fin m) :
    (xzzFourCapNumericSemanticCode block vertex edge).edges.length = m + 6 := by
  simp [xzzFourCapNumericSemanticCode]

/-- The cap printer's ordinal of every physical Fig. 3 block vertex
agrees with the local ordinal used by the global replacement query. -/
theorem xzzFig3CapNumericVertexIndex_val (n : ℕ)
    (v : Bool ⊕ XZZCapInternal (XZZFig3MainInternal n)) :
    (xzzFourCapNumericVertexIndex (xzzFig3MainVertexIndex n) v).val =
      (xzzFig3SBlockVertexIndex n v).val := by
  rcases v with side | old
  · rw [xzzFourCapNumericVertexIndex_terminal,
      xzzFig3SBlockVertexIndex_terminal]
  · rcases old with old | side
    · rw [xzzFourCapNumericVertexIndex_old,
        xzzFig3CapVertexIndex_old]
    · rw [xzzFourCapNumericVertexIndex_hub,
        xzzFig3SBlockVertexIndex_hub]
      omega

/-- The same literal agreement holds for every old and cap edge
occurrence; no reordering is hidden in the paid printer. -/
theorem xzzFig3CapNumericEdgeIndex_val (n : ℕ)
    (e : XZZCapEdges (XZZFig3MainEdges n)) :
    (xzzFourCapNumericEdgeIndex (xzzFig3MainEdgeIndex n) e).val =
      (xzzFig3SBlockEdgeIndex n e).val := by
  rcases e with old | cap
  · rw [xzzFourCapNumericEdgeIndex_old,
      xzzFig3SBlockEdgeIndex_main]
  · rcases cap with pair | side
    · rcases pair with ⟨side, port⟩
      rw [xzzFourCapNumericEdgeIndex_spoke,
        xzzFig3SBlockEdgeIndex_spoke]
    · rw [xzzFourCapNumericEdgeIndex_track,
        xzzFig3SBlockEdgeIndex_track]
      omega

end SymPlGH.Bridge
