module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55RegularChordPhysical
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma53OriginalBoundedQuery
/-!
# Selected normalized four-port row as a physical chord parent

The selected normalized row is a named right corolla in its fixed
extension. Existing equality caps and parity interpolation resources
lift through that extension without changing their values.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Reduction.Exact
open SymPlGH.Core.CaiFu

noncomputable section

/-- A right-label append leaves the actual diagrams of a fixed
interpolation resource record unchanged. -/
def CaiFuLemma53InterpolationResources.extendRight
    (Q : Presentation 2) (sig : Statement.Signature Q.K 2)
    (resources : CaiFuLemma53InterpolationResources Q) :
    CaiFuLemma53InterpolationResources (Q.extend [] [sig]) where
  parity := resources.parity.extend [] [sig]
  wire := resources.wire.extend [] [sig]
  cap := resources.cap.extend [] [sig]
  scale := resources.scale
  ratio := resources.ratio
  scaleNonzero := resources.scaleNonzero
  ratioNonzero := resources.ratioNonzero
  ratioFourth := resources.ratioFourth
  parityValue := by
    exact (PaletteFormalBoundary.extend_sourceValue
      resources.parity [] [sig]).trans resources.parityValue
  wireValue := by
    intro u v
    exact (congrFun (PaletteFormalBoundary.extend_sourceValue
      resources.wire [] [sig]) ![u,v]).trans (resources.wireValue u v)
  capValue := by
    intro u v
    exact (congrFun (PaletteFormalBoundary.extend_sourceValue
      resources.cap [] [sig]) ![u,v]).trans (resources.capValue u v)

def appendedFourLabel
    (Q : Presentation 2) (table : (Fin 4 → Fin 2) → Q.K) :
    Fin (Q.extend [] [caiFuFourTableSignature table]).palette.right.length :=
  ⟨Q.palette.right.length, by
    simp [Presentation.extend, Palette.extend]⟩

theorem appendedFourLabel_get
    (Q : Presentation 2) (table : (Fin 4 → Fin 2) → Q.K) :
    (Q.extend [] [caiFuFourTableSignature table]).palette.right.get
      (appendedFourLabel Q table) =
      caiFuFourTableSignature table := by
  simp [appendedFourLabel, Presentation.extend, Palette.extend,
    List.get_eq_getElem, List.getElem_append_right]

/-- The normalized selected row is an actual named right corolla in
the fixed one-symbol extension; its source value is the normalized
table on every ordered port assignment. -/
def caiFuAppendedFourCorolla
    (Q : Presentation 2) (table : (Fin 4 → Fin 2) → Q.K) :
    PaletteFormalBoundary (Q.extend [] [caiFuFourTableSignature table]).palette
      (fun _ : Fin 4 => false) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity
    (Q.extend [] [caiFuFourTableSignature table]).palette true
    (appendedFourLabel Q table) 4 (by
      change ((Q.extend [] [caiFuFourTableSignature table]).palette.right.get
        (appendedFourLabel Q table)).arity = 4
      rw [appendedFourLabel_get]
      rfl)

/-- The appended four-port corolla has the given table as its value. -/
@[simp] theorem caiFuAppendedFourCorolla_value
    (Q : Presentation 2) (table : (Fin 4 → Fin 2) → Q.K) :
    (caiFuAppendedFourCorolla Q table).sourceValue = table := by
  funext bits
  let sig := caiFuFourTableSignature table
  let label := appendedFourLabel Q table
  have harity : ((Q.extend [] [sig]).palette.right.get label).arity = 4 := by
    rw [appendedFourLabel_get]
    rfl
  have hvalue :
      (caiFuAppendedFourCorolla Q table).sourceValue bits =
        ((Q.extend [] [sig]).palette.right.get label).table
          (bits ∘ Fin.cast harity) := by
    simpa [caiFuAppendedFourCorolla, sig, label, paletteSide] using
      congrFun (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
        (Q.extend [] [sig]).palette true label 4 harity) bits
  have hget : (Q.extend [] [sig]).palette.right.get label = sig := by
    exact appendedFourLabel_get Q table
  have htable :
      ((Q.extend [] [sig]).palette.right.get label).table
          (bits ∘ Fin.cast harity) = table bits := by
    have h := caiFuLemma53MarkedSignature_cast _ _ hget bits
    change ((Q.extend [] [sig]).palette.right.get label).table
      (bits ∘ Fin.cast (congrArg Statement.Signature.arity hget)) =
        sig.table bits
    exact h
  exact hvalue.trans htable

/-- The named presentation after the two ordered mate rows and the
vacuum-normalized selected row. Keeping it opaque avoids expanding
all of the bounded parity labels in later query types. -/
def caiFuLemma53SelectedPresentation
    (P : Presentation 2) (maxArity : ℕ)
    (table raw : (Fin 4 → Fin 2) → P.K) : Presentation 2 :=
  (caiFuLemma53TwoMatesPresentation P maxArity table).extend []
    [caiFuFourTableSignature (caiFuFourNormalizeVacuum raw)]

/-- The selected normalized four-port row is a literal physical
corolla of the three-label extension. -/
def caiFuLemma53SelectedCorolla
    (P : Presentation 2) (maxArity : ℕ)
    (table raw : (Fin 4 → Fin 2) → P.K) :
    PaletteFormalBoundary
      (caiFuLemma53SelectedPresentation P maxArity table raw).palette
      (fun _ : Fin 4 => false) :=
  caiFuAppendedFourCorolla
    (caiFuLemma53TwoMatesPresentation P maxArity table)
    (caiFuFourNormalizeVacuum raw)

set_option maxHeartbeats 900000 in
/-- The selected corolla has the values of the vacuum-normalised table. -/
@[simp] theorem caiFuLemma53SelectedCorolla_value
    (P : Presentation 2) (maxArity : ℕ)
    (table raw : (Fin 4 → Fin 2) → P.K) :
    (caiFuLemma53SelectedCorolla P maxArity table raw).sourceValue =
      caiFuFourNormalizeVacuum raw :=
  caiFuAppendedFourCorolla_value _ _

end

end SymPlGH.Bridge
