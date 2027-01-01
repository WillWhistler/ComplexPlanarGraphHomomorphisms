module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryVertexParityComplete
public import SymPlGH.Algorithm.Pfaffian.OrientationParityCharacter

/-!
# Exact wire-sign normalization for an occupation mask

The canonical wire edge is selected precisely when its physical
occupation is zero. Thus the product of selected wire signs is the
total edge-sign character times the character on occupied edges.
This proves the normalization used by the costed phase printer, without
asserting any Pfaffian contraction identity.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Core
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Statement
open scoped Classical

/-- One bit per physical edge, occupied exactly off the selected
canonical wire mask. -/
def ordinaryOccupationOfWireMask {e : ℕ}
    (wireMask : Finset (Fin e)) : Fin e → ZMod 2 :=
  fun edge => if edge ∈ wireMask then 0 else 1

/-- The occupied-edge mask pairing is the sum off the wire mask. -/
theorem ordinaryWireMask_edgeMaskPhase
    {e : ℕ} (bits : Fin e → ZMod 2)
    (wireMask : Finset (Fin e)) :
    edgeMaskPhase bits (ordinaryOccupationOfWireMask wireMask) =
      ∑ edge ∈ Finset.univ.filter (fun edge => edge ∉ wireMask),
        bits edge := by
  simp [edgeMaskPhase, ordinaryOccupationOfWireMask,
    Finset.sum_ite]

/-- In the binary field, the sign on selected wires equals the
total sign plus the sign on occupied edges. -/
theorem ordinaryWireMask_phase_split
    {e : ℕ} (bits : Fin e → ZMod 2)
    (wireMask : Finset (Fin e)) :
    (∑ edge ∈ wireMask, bits edge) =
      (∑ edge : Fin e, bits edge) +
        edgeMaskPhase bits
          (ordinaryOccupationOfWireMask wireMask) := by
  have hpartition := Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ) (p := fun edge : Fin e => edge ∈ wireMask)
    bits
  have hselected :
      Finset.univ.filter (fun edge : Fin e => edge ∈ wireMask) =
        wireMask := by ext edge; simp
  rw [hselected] at hpartition
  rw [ordinaryWireMask_edgeMaskPhase]
  have hself :
      (∑ edge ∈ Finset.univ.filter
        (fun edge : Fin e => edge ∉ wireMask), bits edge) +
      (∑ edge ∈ Finset.univ.filter
        (fun edge : Fin e => edge ∉ wireMask), bits edge) = 0 :=
    CharTwo.add_self_eq_zero _
  calc
    (∑ edge ∈ wireMask, bits edge) =
        ((∑ edge ∈ wireMask, bits edge) +
          (∑ edge ∈ Finset.univ.filter
            (fun edge : Fin e => edge ∉ wireMask), bits edge)) +
          (∑ edge ∈ Finset.univ.filter
            (fun edge : Fin e => edge ∉ wireMask), bits edge) := by
              rw [add_assoc, hself, add_zero]
    _ = _ := by rw [← hpartition]

/-- Exact `±1` weight for one binary edge-sign bit. -/
def ordinarySignedWireWeight
    {K : Type} [Neg K] [Zero K] [One K]
    (bit : ZMod 2) : K :=
  if zmod2FlipBool bit then -1 else 1

private theorem boolFlipBit_foldl_xor_aux
    (initial : Bool) (bits : List Bool) :
    boolFlipBit (bits.foldl Bool.xor initial) =
      boolFlipBit initial + (bits.map boolFlipBit).sum := by
  induction bits generalizing initial with
  | nil => simp
  | cons bit rest ih =>
      rw [List.foldl_cons, ih, SymPlGH.Bridge.boolFlipBit_xor]
      simp only [List.map_cons, List.sum_cons]
      abel

/-- The printed global phase differs from the affine phase by the
sum of every printed edge sign. -/
theorem planeInputOrdinaryPfaffianPhase_totalSign
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (input : PlaneInput P) :
    boolFlipBit
      ((planeInputOrdinaryPfaffianPhaseProgram tables).run input) =
      boolFlipBit
        ((planeInputOrdinaryAffinePhaseProgram tables).run input) +
      ∑ edge : Fin input.val.edgeCount,
        ordinaryListVector input.val
          ((planeInputOrdinaryAffineMaskProgram tables).run input)
          edge := by
  let signed := (planeInputOrdinaryAffineMaskProgram tables).run input
  have hlength :=
    planeInputOrdinaryAffineMaskProgram_length tables input
  have hlist : signed = List.ofFn
      (fun edge : Fin input.val.edgeCount =>
        signed[edge.val]?.getD false) := by
    apply List.ext_getElem
    · simp only [List.length_ofFn]
      exact hlength
    · intro index hfirst hsecond
      simp [List.getElem_ofFn,
        List.getElem?_eq_getElem hfirst]
  rw [planeInputOrdinaryPfaffianPhaseProgram_run,
    SymPlGH.Bridge.boolFlipBit_xor,
    boolFlipBit_foldl_xor_aux]
  simp only [boolFlipBit_false, zero_add]
  change boolFlipBit
      ((planeInputOrdinaryAffinePhaseProgram tables).run input) +
        (signed.map boolFlipBit).sum =
    boolFlipBit
      ((planeInputOrdinaryAffinePhaseProgram tables).run input) +
      ∑ edge : Fin input.val.edgeCount,
        boolFlipBit (signed[edge.val]?.getD false)
  conv_lhs => rw [hlist, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply]

end SymPlGH.Bridge.Gaussian
