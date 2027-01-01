module

public import SymPlGH.Problem.PoleBridgeFieldValue
public import SymPlGH.Problem.Source.SourceTypedPairedGram
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch

/-!
# Typed payment for the pole bridge

The inverse label is paid by finite product interpolation on
the row-to-column domain. The marked label uses the original
edge and writes the original unary on the ordered source.
Substitution preserves the two roots and the other labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases PlanarHom.TypedGadgetAppend
open SymPlGH.Reduction.Exact

variable {K : Type} [Field K] [Algebra ℚ K]
variable {q b u dt dimension : ℕ}

/-- The marked cofacial bridge can be added to a paid typed language,
with its new interaction permitted only on the designated row domain. -/
def poleBridgeAppendStructuredFiniteQuery
    {Q W : Type} {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W}
    {oracle : Q → W}
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (mark : Fin u) (rowTag colTag : Fin dt)
    (placed : B original rowTag colTag) (markPlaced : T mark rowTag)
    [DecidablePred (· ∈ D rowTag)] [DecidablePred (· ∈ D colTag)]
    (k : ℕ)
    (available : DomainProductQuery basis M U (fun _ => 1) D B T qbits wbits oracle) :
    DomainProductQuery basis
      (appendOne M (poleBridgeFieldValue (M original) (fun i j => (M original i j)⁻¹)
        (U mark) (D rowTag) (D colTag) k))
      U (fun _ => 1) D (appendOne B (fun x y => x = rowTag ∧ y = rowTag))
      T qbits wbits oracle := by
  classical
  let V : Matrix (Fin q) (Fin q) K := fun i j => (M original i j)⁻¹
  let H := poleBridgeFieldValue (M original) V (U mark) (D rowTag) (D colTag) k
  let cross : Fin dt → Fin dt → Prop := fun x y => x = rowTag ∧ y = colTag
  let row : Fin dt → Fin dt → Prop := fun x y => x = rowTag ∧ y = rowTag
  let M₁ := appendOne M V
  let B₁ := appendOne B cross
  let a := Fin.castAdd 1 original
  let markTable := SymPlGH.TypedSourceMark.sourcePower (M₁ a) (U mark) k
  let M₂ := appendOne M₁ markTable
  let B₂ := appendOne B₁ cross
  let orig₂ := Fin.castAdd 1 a
  let inv₂ := Fin.castAdd 1 (Fin.last b)
  let mark₂ := Fin.last (b + 1)
  let M₃ := appendOne M₂ H
  let B₃ := appendOne B₂ row
  have payInverse := domainBinaryAppendProductStructuredFiniteQuery basis M U (fun _ => 1)
    D B T cross V original
    (fun _ _ h => by obtain ⟨rfl, rfl⟩ := h; exact placed)
    (fun i j h => by simp [V, h])
    (SymPlGH.inverse_hasProductMaps (fun p : Fin q × Fin q => M original p.1 p.2))
  have payMark := SymPlGH.TypedSourceMark.appendStructuredFiniteQuery basis M₁ U D
    (fun _ => 1) B₁ T cross a mark k (fun _ _ h => by
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simpa only [B₁, a, appendOne_old] using placed, markPlaced⟩)
  have origTable : M₂ orig₂ = M original := by
    simp only [M₂, orig₂, M₁, a, appendOne_old]
  have invTable : M₂ inv₂ = V := by
    simp only [M₂, inv₂, M₁, appendOne_old, appendOne_aux]
  have markedTable : M₂ mark₂ = SymPlGH.TypedSourceMark.sourcePower (M₂ orig₂) (U mark) k := by
    rw [origTable]
    simp only [M₂, mark₂, markTable, M₁, a, appendOne_old, appendOne_aux]
  have oldPlaced : B₂ orig₂ rowTag colTag := by
    simpa only [B₂, orig₂, B₁, a, appendOne_old] using placed
  have inversePlaced : B₂ inv₂ rowTag colTag := by
    simp only [B₂, inv₂, B₁, appendOne_old, appendOne_aux, cross, and_self]
  have markedPlaced : B₂ mark₂ rowTag colTag := by
    simp only [B₂, mark₂, appendOne_aux, cross, and_self]
  have edgePayment : ∀ x y, row x y → ∀ e : Fin 8,
      B₂ (poleBridgeLabels orig₂ inv₂ mark₂ e)
        (TwoTerminal.extend x y (poleBridgeTags rowTag colTag) (poleBridgeGraph.src e))
        (TwoTerminal.extend x y (poleBridgeTags rowTag colTag) (poleBridgeGraph.dst e)) := by
    intro x y h e
    obtain ⟨rfl, rfl⟩ := h
    fin_cases e
    · exact oldPlaced
    · exact inversePlaced
    · exact inversePlaced
    · exact oldPlaced
    · exact markedPlaced
    · exact inversePlaced
    · exact inversePlaced
    · exact markedPlaced
  have same (x y : Fin q) :
      coloredDomainInteraction poleBridgeGraph (poleBridgeLabels orig₂ inv₂ mark₂)
        (poleBridgeTags rowTag colTag) M₂ D x y = H x y := by
    rw [poleBridgeGraph_value M₂ D rowTag colTag orig₂ inv₂ mark₂ (U mark) k
      markedTable, origTable, invTable]
  have payBridge := coloredAppendStructuredFiniteQuery_on_domains basis
    poleBridgeGraph (poleBridgeLabels orig₂ inv₂ mark₂)
    (poleBridgeTags rowTag colTag) poleBridgeGraph_planar M₂ U D B₂ T
    row rowTag edgePayment H (fun _ _ _ i _ j _ => same i j)
  let into : Fin (b + 1) → Fin (b + 1 + 1 + 1) :=
    appendOne (fun i : Fin b => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 i)))
      (Fin.last (b + 1 + 1))
  have policy (l : Fin (b + 1)) (x y : Fin dt) :
      appendOne B row l x y → B₃ (into l) x y := by
    refine Fin.lastCases ?_ ?_ l
    · simp only [into, B₃, appendOne_aux]
      exact id
    · intro i
      rw [show i.castSucc = Fin.castAdd 1 i from Fin.ext rfl]
      simp only [into, B₃, B₂, B₁, appendOne_old]
      exact id
  have tables : M₃ ∘ into = appendOne M H := by
    funext l
    refine Fin.lastCases ?_ ?_ l
    · simp only [Function.comp_apply, into, M₃, appendOne_aux]
    · intro i
      rw [show i.castSucc = Fin.castAdd 1 i from Fin.ext rfl]
      simp only [Function.comp_apply, into, M₃, M₂, M₁, appendOne_old]
  have relabel := domainBinaryRelabelStructuredFiniteQuery basis into M₃ U
    (fun _ => 1) D (appendOne B row) B₃ T policy
  rw [tables] at relabel
  exact available.comp (payInverse.comp (payMark.comp (payBridge.comp relabel)))

end SymPlGH.TwoSorted
