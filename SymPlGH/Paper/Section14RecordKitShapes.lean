module

public import SymPlGH.Paper.Section14RecordKitRoute
public import SymPlGH.Paper.Section14RecordPlusDatumFlat

/-!
# The strings of the maps `β` and `φ_ψ` of the kit at the matrix of the datum

The map `β` of a string `W` of wire types past a displacement wire `w` goes from `W w` to `N W`, its inverse from
`w W` to `W N`, where `N` is the wire of the current transported by the spelled string (`transportWire`); the map
`φ_ψ` of a detached tree on the wire `w` starts on `w`. Each of these strings is one letter longer than `W`, or one
letter long (`transportSrc_length`, `transportTgt_length`, `detachedSrc_length`): they are bounded by the record.

Section 14.10 and the proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record (flatWord)
open scoped Classical

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

/-- The current of a displacement wire: the letter of its string `[(N, true)]`. -/
def kitWireCurrent (w : ℕ) : ℕ := ((B.wl w).headD (0, false)).1

/-- **The wire of the transported current**: the bank wire type whose base vector lies on the current transported by
the spelled string `W` past the current of the wire `w`, in its own orientation; the wire `w` itself if there is none. -/
def transportWire (W : Word) (w : ℕ) : Letter :=
  if h : ∃ b ∈ V.banks false ++ V.banks true, (routeExtraction X).vacLetter (V.vacOf b) =
      trW (routeTr (routeKeyData X (routeTyping X))) (flatWord B.wl W) (kitWireCurrent X B w) then
    (h.choose, false)
  else (w, false)

/-- The source of the map `β` of `W` past the wire `w` (`inv = false`: `W w`) and of its inverse (`inv = true`:
`w W`). -/
def transportSrc (W : Word) (w : ℕ) (inv : Bool) : Word := if inv then [(w, false)] ++ W else W ++ [(w, false)]

/-- The target of the map `β` (`N W`) and of its inverse (`W N`). -/
def transportTgt (W : Word) (w : ℕ) (inv : Bool) : Word :=
  if inv then W ++ [transportWire X B V W w] else [transportWire X B V W w] ++ W

/-- The source of the map `φ_ψ` of a detached tree on the wire `w`. -/
def detachedSrc (w : ℕ) : Word := [(w, false)]

theorem transportSrc_length (W : Word) (w : ℕ) (inv : Bool) : (transportSrc W w inv).length = W.length + 1 := by
  cases inv <;> simp [transportSrc]

theorem transportTgt_length (W : Word) (w : ℕ) (inv : Bool) :
    (transportTgt X B V W w inv).length = W.length + 1 := by
  cases inv <;> simp [transportTgt]

theorem detachedSrc_length (w : ℕ) : (detachedSrc w).length = 1 := rfl

end Route

end SymPlGH.Paper.Section14RecordKit
