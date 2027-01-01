module

public import SymPlGH.Hardness.Sorted.CyclesRealize
public import SymPlGH.Hardness.Sorted.AtomAccess
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuScaledUnarySubstitution
public import SymPlGH.Bridge.Gadget.GadgetFiniteQuery
public import SymPlGH.Bridge.ReversedPortPaletteDecoder

/-!
# Adjoining realized members to an exact palette

Signatures realized, up to a nonzero scalar, by one-shore actual
gadgets over a palette are adjoined as left signatures by the fixed
gadget substitution: one plane query to the original palette and an
exact scalar correction. Access to the host for the original palette
then gives access for the extended palette.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open SymPlGH SymPlGH.Statement SymPlGH.Bridge SymPlGH.Bridge.PaletteFormalBoundary
open SymPlGH.Reduction.Exact
open PlanarHom.Boolean (Cube)

variable {d : ℕ}

/-- The foreign labels of a left extension are exactly the new left labels. -/
theorem leftExtension_foreign {K : Type} (palette : Palette K d) (newLeft : List (Statement.Signature K d))
    (arity : ℕ) (label : Bool × ℕ)
    (hvalid : PaletteLabelValid (palette.extend newLeft []) arity label)
    (hforeign : IsForeignLabel palette label) :
    label.1 = false ∧ palette.left.length ≤ label.2 ∧
      label.2 - palette.left.length < newLeft.length ∧
      ∀ hlt : label.2 - palette.left.length < newLeft.length, arity = (newLeft.get ⟨label.2 - palette.left.length, hlt⟩).arity := by
  rcases label with ⟨side, number⟩
  obtain ⟨index, hindex, harity⟩ := hvalid
  cases side with
  | true =>
    have hlt : index.val < palette.right.length := by
      simpa [paletteSide, Palette.extend] using index.isLt
    have hge : palette.right.length ≤ number := by
      simpa [IsForeignLabel, paletteSide] using hforeign
    simp only at hindex
    omega
  | false =>
    have hlt : index.val < palette.left.length + newLeft.length := by
      simpa [paletteSide, Palette.extend] using index.isLt
    have hge : palette.left.length ≤ number := by
      simpa [IsForeignLabel, paletteSide] using hforeign
    simp only at hindex
    refine ⟨rfl, hge, by omega, fun _ => ?_⟩
    rw [← harity]
    show ((palette.left ++ newLeft).get ⟨index.val, by simpa using hlt⟩).arity = _
    rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_right (by simp; omega)]
    simp [hindex]

/-- The decoder of a new left label, with the substitution's port
reversal, reads the new signature in its own port order. -/
theorem leftExtension_decoder {K : Type} [Field K] (palette : Palette K d)
    (newLeft : List (Statement.Signature K d)) (j : Fin newLeft.length) (number : ℕ)
    (hnum : number = palette.left.length + j.val)
    (ports : Fin (newLeft.get j).arity → Fin d) :
    closedPaletteSignature (palette.extend newLeft []) (newLeft.get j).arity
        (false, number) (ports ∘ Fin.revPerm) =
      (newLeft.get j).table ports := by
  subst hnum
  let label : Fin (palette.extend newLeft []).left.length :=
    ⟨palette.left.length + j.val, by simp [Palette.extend]⟩
  have hget : (palette.extend newLeft []).left.get label = newLeft.get j := by
    simp [label, Palette.extend, List.get_eq_getElem, List.getElem_append_right]
  have key := closedPaletteSignature_valid_left (palette.extend newLeft []) label
  rw [hget] at key
  rw [show palette.left.length + j.val = label.val from rfl, key]
  congr 1
  funext i
  simp [Function.comp_def]

/-- **The substitution family** of a left extension by one-shore actual
gadgets. -/
def leftMemberSubstitution (Q : Presentation d) (newLeft : List (Statement.Signature Q.K d))
    (actual : ∀ j : Fin newLeft.length,
      PaletteFormalBoundary Q.palette (fun _ : Fin (newLeft.get j).arity => true))
    (scalar : Fin newLeft.length → Q.K) (hscalar : ∀ j, scalar j ≠ 0)
    (htable : ∀ j ports, (actual j).sourceValue ports = scalar j * (newLeft.get j).table ports) :
    FixedPaletteSubstitution Q newLeft [] where
  realization := by
    intro arity label hvalid hforeign
    obtain ⟨hside, hge, hlt, harity'⟩ := leftExtension_foreign Q.palette newLeft arity label hvalid hforeign
    have harity := harity' hlt
    rcases label with ⟨side, number⟩
    simp only at hside hge hlt harity
    subst hside harity
    let j : Fin newLeft.length := ⟨number - Q.palette.left.length, hlt⟩
    have hnum : number = Q.palette.left.length + j.val := by simp [j]; omega
    exact AdjoinedGadgetRealization.ofScaledActualBoundary Q newLeft []
      (newLeft.get j).arity (false, number)
      (actual j) (scalar j) (hscalar j) (by
        intro ports
        rw [htable j ports]
        congr 1
        exact (leftExtension_decoder Q.palette newLeft j number hnum ports).symm)

/-- The costed one-query substitution of a left extension. -/
def leftMemberStructuredFiniteQuery (Q : Presentation d) (newLeft : List (Statement.Signature Q.K d))
    (family : FixedPaletteSubstitution Q newLeft []) :
    StructuredFiniteQuery (planeInputBitEncoding (Q.extend newLeft []))
      (planeInputBitEncoding Q) (valueBitEncoding Q) (valueBitEncoding Q)
      (planarHolantTarget (Q.extend newLeft [])) (planarHolantTarget Q) where
  toFiniteQuery := gadgetFiniteQuery Q newLeft [] family
  queryProgram := gadgetFiniteQueryQueriesProgram Q newLeft [] family
  recoveryProgram := gadgetFiniteQueryRecoveryProgram Q newLeft [] family
  queryProgram_run := gadgetFiniteQueryQueriesProgram_run Q newLeft [] family
  recoveryProgram_run := gadgetFiniteQueryRecoveryProgram_run Q newLeft [] family

variable {e : ℕ}

/-- **Access for realized members.** If the host has access for a palette
with the identity binary on the right, it has access for the palette
extended on the left by signatures that are, through an injective
embedding, realized tensors. -/
theorem atomPaletteAccess_extend_realized {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (Q : Presentation d) (emb : Q.K →+* ℂ) (cube : Fin d ≃ Cube e)
    (newLeft : List (Statement.Signature Q.K d))
    (hreal : ∀ σ ∈ newLeft, ∃ f : Tensor e, Realized cube emb Q.palette σ.arity f ∧
      ∀ a, emb (σ.table a) = toB cube σ.arity f a)
    (access : AtomPaletteAccess host Q) : AtomPaletteAccess host (Q.extend newLeft []) := by
  classical
  have hdata : ∀ j : Fin newLeft.length, ∃ c : Q.K, c ≠ 0 ∧
      ∃ D : PaletteFormalBoundary Q.palette (fun _ : Fin (newLeft.get j).arity => true),
        ∀ ports, D.sourceValue ports = c * (newLeft.get j).table ports := by
    intro j
    obtain ⟨f, ⟨c, hc, v, hv, hval⟩, htab⟩ := hreal (newLeft.get j) (List.get_mem _ _)
    obtain ⟨D, rfl⟩ : v ∈ Set.range (sourceValue (first := Q.palette)
        (colour := fun _ : Fin (newLeft.get j).arity => true)) := by
      rw [range_sourceValue]; exact hv
    refine ⟨c, hc, D, fun ports => emb.injective ?_⟩
    rw [hval, map_mul, htab]
  choose scalar hscalar actual htable using hdata
  obtain ⟨A⟩ := access
  exact ⟨A.comp (leftMemberStructuredFiniteQuery Q newLeft
    (leftMemberSubstitution Q newLeft actual scalar hscalar htable))⟩

end SymPlGH.Hardness.Sorted.Cycles
