module

public import SymPlGH.Hardness.Sorted.AtomAccess
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuScaledUnarySubstitution
public import SymPlGH.Bridge.Gadget.GadgetFiniteQuery
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity
public import SymPlGH.Bridge.Palette.PaletteLabelTableInclusion
public import SymPlGH.Bridge.Palette.PaletteLabelTableProgram
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Access for a palette from access for its rescaled palette

See Section 28. The planar compiler draws every atom of the Pump
palette up to a nonzero power of the fibre width. Rescaling the
signatures of a palette by nonzero constants does not change the
complexity of its plane Holant problem: every unscaled signature is the
one-vertex gadget (corolla) of its rescaled signature, up to the inverse
constant, so the fixed gadget substitution evaluates the palette with
both lists by one query to the rescaled palette and an exact scalar
correction, and the unscaled palette is a sub-palette of that palette.

* `scaledSignature`, `scaledPalette`: the rescaled palette;
* `atomPaletteAccess_of_scaled`: access for the rescaled palette gives
  access for the palette.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted

open SymPlGH SymPlGH.Statement SymPlGH.Bridge SymPlGH.Reduction.Exact
open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- A signature with its table multiplied by a constant. -/
def scaledSignature {K : Type} [Mul K] (c : K) (σ : Statement.Signature K d) :
    Statement.Signature K d where
  arity := σ.arity
  table x := c * σ.table x

/-- The palette with every signature of the side `s` at index `i`
multiplied by `c s i`. -/
def scaledPalette {K : Type} [Mul K] (pal : Palette K d)
    (c : (s : Bool) → Fin (paletteSide pal s).length → K) : Palette K d where
  left := List.ofFn fun i => scaledSignature (c false i) ((paletteSide pal false).get i)
  right := List.ofFn fun i => scaledSignature (c true i) ((paletteSide pal true).get i)

/-- Each side of the rescaled palette is the rescaled side. -/
theorem paletteSide_scaledPalette {K : Type} [Mul K] (pal : Palette K d)
    (c : (s : Bool) → Fin (paletteSide pal s).length → K) (s : Bool) :
    paletteSide (scaledPalette pal c) s =
      List.ofFn fun i => scaledSignature (c s i) ((paletteSide pal s).get i) := by
  cases s <;> rfl

/-- Each side of an extended palette is the old side followed by the new signatures. -/
theorem paletteSide_extend {K : Type} (pal : Palette K d) (L R : List (Statement.Signature K d))
    (s : Bool) :
    paletteSide (pal.extend L R) s = paletteSide pal s ++ paletteSide (Palette.mk L R) s := by
  cases s <;> rfl

/-- The closed decoder of a palette at a label whose signature is `σ`. -/
theorem closedPaletteSignature_of_get {K : Type} [Zero K] (pal : Palette K d) (arity : ℕ)
    (s : Bool) (n : ℕ) (hn : n < (paletteSide pal s).length) (σ : Statement.Signature K d)
    (hσ : (paletteSide pal s).get ⟨n, hn⟩ = σ) (harity : σ.arity = arity)
    (ports : Fin arity → Fin d) :
    closedPaletteSignature pal arity (s, n) (ports ∘ Fin.revPerm) =
      σ.table (ports ∘ Fin.cast harity) := by
  subst hσ
  cases s <;>
  · simp only [paletteSide, Bool.false_eq_true, ↓reduceIte] at hn harity ⊢
    unfold closedPaletteSignature
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [dite_eq_left_of_eq_true (eq_true hn), dite_eq_left_of_eq_true (eq_true harity.symm)]
    congr 1
    funext port
    simp

/-- Equal signatures have equal tables under casts of the ports. -/
theorem table_cast_congr {K : Type} {X Y : Statement.Signature K d} (h : X = Y) {arity : ℕ}
    (hx : X.arity = arity) (hy : Y.arity = arity) (ports : Fin arity → Fin d) :
    X.table (ports ∘ Fin.cast hx) = Y.table (ports ∘ Fin.cast hy) := by
  subst h
  rfl

/-- **The substitution family** adjoining the unscaled signatures to the
rescaled palette: each new signature is the corolla of its rescaled
signature, with the scalar `c s i`. -/
def scaledSubstitution (P : Presentation d)
    (c : (s : Bool) → Fin (paletteSide P.palette s).length → P.K) (hc : ∀ s i, c s i ≠ 0) :
    FixedPaletteSubstitution (P.withPalette (scaledPalette P.palette c))
      P.palette.left P.palette.right where
  realization := by
    intro arity label hvalid hforeign
    obtain ⟨s, n⟩ := label
    have hvalid' : ∃ index : Fin (paletteSide ((scaledPalette P.palette c).extend P.palette.left
        P.palette.right) s).length, index.val = n ∧ ((paletteSide ((scaledPalette P.palette c).extend
          P.palette.left P.palette.right) s).get index).arity = arity := hvalid
    clear hvalid
    have hlen : (paletteSide (scaledPalette P.palette c) s).length =
        (paletteSide P.palette s).length := by
      rw [paletteSide_scaledPalette, List.length_ofFn]
    have hge : (paletteSide P.palette s).length ≤ n := by
      have : (paletteSide (scaledPalette P.palette c) s).length ≤ n := hforeign
      omega
    have hext := paletteSide_extend (scaledPalette P.palette c) P.palette.left P.palette.right s
    have hPs : paletteSide (Palette.mk P.palette.left P.palette.right) s =
        paletteSide P.palette s := by cases s <;> rfl
    have hlt : n < (paletteSide P.palette s).length + (paletteSide P.palette s).length := by
      obtain ⟨index, hindex, -⟩ := hvalid'
      have h1 := index.isLt
      have h2 : (paletteSide ((scaledPalette P.palette c).extend P.palette.left
          P.palette.right) s).length = (paletteSide P.palette s).length +
            (paletteSide P.palette s).length := by
        rw [hext, List.length_append, hlen, hPs]
      omega
    let j : Fin (paletteSide P.palette s).length := ⟨n - (paletteSide P.palette s).length, by omega⟩
    -- the signature of the label in the extended palette is the unscaled one
    have hn : n < (paletteSide ((scaledPalette P.palette c).extend P.palette.left
        P.palette.right) s).length := by
      rw [hext, List.length_append, hlen, hPs]; exact hlt
    have hget : (paletteSide ((scaledPalette P.palette c).extend P.palette.left
        P.palette.right) s).get ⟨n, hn⟩ = (paletteSide P.palette s).get j := by
      simp only [List.get_eq_getElem]
      rw [getElem_congr_coll hext, List.getElem_append_right (by rw [hlen]; exact hge)]
      simp only [hlen]
      exact getElem_congr_coll hPs
    have harity : ((paletteSide P.palette s).get j).arity = arity := by
      obtain ⟨index, hindex, harity⟩ := hvalid'
      have hidx : index = ⟨n, hn⟩ := Fin.ext hindex
      subst hidx
      rw [hget] at harity
      exact harity
    -- the corolla of the rescaled signature
    have hj : j.val < (paletteSide (scaledPalette P.palette c) s).length := by
      rw [hlen]; exact j.isLt
    have hsget : (paletteSide (scaledPalette P.palette c) s).get ⟨j.val, hj⟩ =
        scaledSignature (c s j) ((paletteSide P.palette s).get j) := by
      simp only [List.get_eq_getElem]
      rw [getElem_congr_coll (paletteSide_scaledPalette P.palette c s)]
      simp
    have harity' : ((paletteSide (scaledPalette P.palette c) s).get ⟨j.val, hj⟩).arity = arity := by
      rw [hsget]; exact harity
    exact AdjoinedGadgetRealization.ofScaledActualBoundary
      (P.withPalette (scaledPalette P.palette c)) P.palette.left P.palette.right arity (s, n)
      (PaletteFormalBoundary.paletteCorollaBoundaryAtArity (scaledPalette P.palette c) s ⟨j.val, hj⟩ arity harity')
      (c s j) (hc s j) (by
        intro ports
        have e1 := congrFun (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
          (scaledPalette P.palette c) s ⟨j.val, hj⟩ arity harity') ports
        have e2 := table_cast_congr hsget harity' harity ports
        have e3 := closedPaletteSignature_of_get _ arity s n hn _ hget harity ports
        exact e1.trans (e2.trans (congrArg (c s j * ·) e3.symm)))

/-- The costed one-query substitution removing the adjoined unscaled
signatures. -/
def scaledSubstitutionQuery (P : Presentation d)
    (c : (s : Bool) → Fin (paletteSide P.palette s).length → P.K) (hc : ∀ s i, c s i ≠ 0) :
    StructuredFiniteQuery
      (planeInputBitEncoding ((P.withPalette (scaledPalette P.palette c)).extend
        P.palette.left P.palette.right))
      (planeInputBitEncoding (P.withPalette (scaledPalette P.palette c)))
      (valueBitEncoding (P.withPalette (scaledPalette P.palette c)))
      (valueBitEncoding (P.withPalette (scaledPalette P.palette c)))
      (planarHolantTarget ((P.withPalette (scaledPalette P.palette c)).extend
        P.palette.left P.palette.right))
      (planarHolantTarget (P.withPalette (scaledPalette P.palette c))) where
  toFiniteQuery := gadgetFiniteQuery _ _ _ (scaledSubstitution P c hc)
  queryProgram := gadgetFiniteQueryQueriesProgram _ _ _ (scaledSubstitution P c hc)
  recoveryProgram := gadgetFiniteQueryRecoveryProgram _ _ _ (scaledSubstitution P c hc)
  queryProgram_run := gadgetFiniteQueryQueriesProgram_run _ _ _ (scaledSubstitution P c hc)
  recoveryProgram_run := gadgetFiniteQueryRecoveryProgram_run _ _ _ (scaledSubstitution P c hc)

/-- The costed relabelling of plane inputs into a palette containing every
signature of the source palette. -/
def paletteRelabelQuery (P : Presentation d) (target : Palette P.K d)
    (labels : PaletteLabelTable P.palette target) :
    StructuredFiniteQuery (planeInputBitEncoding P) (planeInputBitEncoding (P.withPalette target))
      (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget P)
      (planarHolantTarget (P.withPalette target)) :=
  (show ProgramRecovery _ _ _ _ _ _ from
    { transformProgram := paletteLabelOfficialProgram P target labels
      recoverProgram := projectSecond (planeInputBitEncoding P) (valueBitEncoding P)
      correct := fun input => by
        rw [projectSecond_run]
        exact labels.mapPlaneInput_value P target input }).toStructuredFiniteQuery 0

/-- **Rescaling a palette by nonzero constants** (Theorem 28.6): access for the
rescaled palette gives access for the palette. -/
theorem atomPaletteAccess_of_scaled {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (P : Presentation d) (c : (s : Bool) → Fin (paletteSide P.palette s).length → P.K)
    (hc : ∀ s i, c s i ≠ 0)
    (access : AtomPaletteAccess host (P.withPalette (scaledPalette P.palette c))) :
    AtomPaletteAccess host P := by
  obtain ⟨A⟩ := access
  have hleft : ∀ σ ∈ P.palette.left, σ ∈ (scaledPalette P.palette c).left ++ P.palette.left :=
    fun σ hσ => List.mem_append_right _ hσ
  have hright : ∀ σ ∈ P.palette.right, σ ∈ (scaledPalette P.palette c).right ++ P.palette.right :=
    fun σ hσ => List.mem_append_right _ hσ
  let target := (scaledPalette P.palette c).extend P.palette.left P.palette.right
  let R := paletteRelabelQuery P target (PaletteLabelTable.ofInclusion P.palette target hleft hright)
  exact ⟨A.comp ((scaledSubstitutionQuery P c hc).comp R)⟩

end SymPlGH.Hardness.Sorted
