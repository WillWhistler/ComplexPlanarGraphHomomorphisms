module

public import SymPlGH.Even.Direct.Route.RouteFlowInputsNone
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPositions
public import SymPlGH.Even.Direct.NodesLiveRoute

/-!
# The coupon nodes of the route have no transports

Lemmas 14.23 and 14.34 (the transports are tables of the owner recipes), Lemma 14.13. An expression is free of
transports when it has no offset of a transport from any offset (`TrFree`). The read layers of the strand starts are
free of transports (`trFree_readLayer`, `trFree_withReads`), and so is the expression of a coupon node not of list
`1`: an occurrence, a decoder beside the identity of its leg, or an identity (`trFree_nodeExpr_coupon`). At the
respelled terminal state of the route no coupon node is of list `1` (`routeDeco_coupon`), so the expression of every
coupon node with its read layers is free of transports (`routeCoupon_trFree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Free

variable {n : ℕ} {S : CouponSignature n} (trLabel : ℕ)

/-- **An expression free of transports**: no offset of a transport from any offset. -/
def TrFree (c : CExpr S) : Prop := ∀ off, trOffsets trLabel c off = []

variable {trLabel}

/-- A composite of transport-free expressions is transport free. -/
theorem trFree_comp {f g : CExpr S} (hf : TrFree trLabel f) (hg : TrFree trLabel g) : TrFree trLabel (.comp f g) :=
  fun off => by simp only [trOffsets, hf off, hg _, List.append_nil]

/-- A tensor of transport-free expressions is transport free. -/
theorem trFree_tensor {f g : CExpr S} (hf : TrFree trLabel f) (hg : TrFree trLabel g) :
    TrFree trLabel (.tensor f g) :=
  fun off => by simp only [trOffsets, hf off, hg _, List.append_nil]

/-- An identity is transport free. -/
theorem trFree_identity (q : ℕ × Bool) : TrFree trLabel (.identity q : CExpr S) := fun _ => rfl
/-- A read is transport free. -/
theorem trFree_read (a : Fin n) : TrFree trLabel (.read a : CExpr S) := fun _ => rfl
/-- A selection is transport free. -/
theorem trFree_select (ls : List (Fin n)) : TrFree trLabel (.select ls : CExpr S) := fun _ => rfl
/-- An occurrence is transport free. -/
theorem trFree_occ (k : Fin S.coupons) : TrFree trLabel (.occ k : CExpr S) := fun _ => rfl

/-- A read piece is transport free. -/
theorem trFree_readPiece (a : Fin n) (u : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    TrFree trLabel (readPiece (S := S) a u) :=
  trFree_tensor (trFree_identity _) (trFree_tensor (trFree_comp (trFree_identity _) (trFree_read a))
    (trFree_identity _))

/-- A read layer over a transport-free piece is transport free. -/
theorem trFree_readLayer (e0 : ℕ) (addr : ℕ → ℕ) (q0 : ℕ × Bool) {piece : CExpr S} (hp : TrFree trLabel piece) :
    ∀ row : List (ℕ × Bool), TrFree trLabel (readLayer e0 addr q0 piece row)
  | [] => trFree_identity _
  | q :: row => trFree_tensor (by split_ifs; exacts [hp, trFree_identity _]) (trFree_readLayer e0 addr q0 hp row)

/-- **The read layers of the strand starts add no transport.** -/
theorem trFree_withReads (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) : ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) {c : CExpr S}, TrFree trLabel c →
      TrFree trLabel (withReads letter endOf e0 addr row pieces c)
  | [], _, hc => hc
  | st :: pieces, c, hc => by
      unfold withReads
      rw [List.foldl_cons]
      refine trFree_withReads letter endOf e0 addr row pieces ?_
      split_ifs
      · exact trFree_comp hc (trFree_readLayer e0 addr _ (trFree_readPiece _ _) row)
      · exact hc

/-- An occurrence expression is transport free. -/
theorem trFree_occExpr (k : Fin S.coupons) : TrFree trLabel (occExpr k) :=
  trFree_comp (trFree_select _) (trFree_comp (trFree_occ k) (trFree_select _))

/-- **The expression of a coupon node not of list `1` is free of transports.** -/
theorem trFree_nodeExpr_coupon {K : Type} [Field K] [StarRing K] (NT : NodeTables S) (T : ReplayTable K)
    (ws₀ ws : WordProgram) (addr ra : ℕ → ℕ) {l : ℕ} (row : List (ℕ × Bool)) (hl : NT.listOne l = false) :
    TrFree trLabel (nodeExpr NT T ws₀ ws addr ra (.inl l, row)) := by
  simp only [nodeExpr, hl, Bool.false_eq_true, ↓reduceIte]
  split
  · exact trFree_occExpr _
  · exact trFree_identity _

end Free

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The coupon nodes of the respelled terminal state of the route, with their read layers, are free of
transports** (Lemma 14.34): they are not of list `1` (`routeDeco_coupon`). -/
theorem routeCoupon_trFree {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p) (trLabel : ℕ)
    (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
    (capOf : MacroState → ℕ → CExpr (routeRd X).signature) {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2)
    {l : ℕ} (hl : v.1 = .inl l) :
    TrFree trLabel (nodeExprReadsC (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) progOf addrOf raOf
      capOf (respellState p) v) := by
  obtain ⟨k, row⟩ := v
  obtain rfl : k = .inl l := hl
  exact trFree_withReads _ _ _ _ _ _ (trFree_nodeExpr_coupon (routeTableSide X).NT (routeTable X (routeTyping X))
    (respellState p).1.1 (compressWords progOf addrOf (respellState p)) (addrOf (respellState p))
    (raOf (respellState p)) row (routeDeco_coupon X hT _ hv l rfl))

end Route

end SymPlGH.Record.Direct
