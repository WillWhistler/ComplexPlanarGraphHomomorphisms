module

public import SymPlGH.Even.Direct.Elim.ElimTyping
public import SymPlGH.Even.Direct.Elim.ElimAssembly

/-!
# The values of the closure of the elimination typed with members at the lifts

Lemmas 13.25 and 14.37 (every key so generated is typed by the propagation rules), on the instrumented elimination of
Lemmas 14.23, 14.34 and 14.37.

Every value of the closure of an elimination of ranked nodes in order is typed at the lifts of the turn coordinates of
its word node with its members read at the twists of the leaves (`typedTurns_closeNodesM`). Read in `G ⋊ H` at leaves
whose twists are those of their occurrences, the members have those twists (`AccTerm.eval_monoidHom`), so every value
of the closure with its members in `G ⋊ H` is typed at the same lifts (`typedSelLM_closeNodesM`), at the root lift for
the leaves at the twists of their occurrences from the root (`typedSelLM_closeNodesM_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Close

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {wp : CExpr R₀.signature → List ℕ} {st : ℕ × ℕ → H × Fin R₀.letters} {P : DecoProgram}
  {segs : ℕ → List (ℕ × Bool)} {e0 : ℕ} {addr : ℕ → ℕ} {ent rd : ℕ × Bool → List Bool} {rankOf : ℕ → ℕ}
  {rr : ℕ × Bool → ℕ → ℕ} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)

/-- **Every value of the closure of the elimination is typed with its members at the lifts** Lemma 14.37:
for an elimination of ranked nodes in order, every row eliminated, at every right lift, every reading of the leaves in
`G ⋊ H` whose twists are those of their occurrences, and every value of the frames, at which the start variables of the
closure are the start readers of their labels, the value of every word node with its members in `G ⋊ H` is typed at
the lifts of its turn coordinates. -/
theorem typedSelLM_closeNodesM (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hseg : ∀ q, segsLetters X.letterOf P (portSegsW segs q) = portWordLetters X ws addr q)
    (empty : ws.word e0 = [])
    (mE : ∀ e b, ∀ i < (segs e).length,
      (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
    (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
    (entLen : ∀ q, (ent q).length = (segs q.1).length)
    (k : ℕ) (nodes : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks)))
    (hN : NInv ent rd rankOf rr segs (nodes.map (mapSnd Prod.fst)))
    (hS : ∀ s ∈ nodes, StOK T X ws wp st (fun h => (pv h).right) P segs addr ent rr s)
    (hrows : ∀ s ∈ eliminateM segs ent e0 addr k nodes, s.1 = [])
    {ρ : H} {leafM frM : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H}
    (hleaf : LeafAt T X ws (closeNodesM e0 (eliminateM segs ent e0 addr k nodes)).1.1 ρ (fun j => (leafM j).right))
    (hrd : ReadsAt T X ws st (closeNodesM e0 (eliminateM segs ent e0 addr k nodes)).2
      (closeNodesM e0 (eliminateM segs ent e0 addr k nodes)).1.1 ρ) :
    ∀ t ∈ (closeNodesM e0 (eliminateM segs ent e0 addr k nodes)).1.2.2.1,
      TypedSelLM hτ st pv P (lo := X.letterOf) (t.2.map fun a => a.eval leafM frM)
        (slotLift T X ws wp (closeNodesM e0 (eliminateM segs ent e0 addr k nodes)).1 ρ t.1) := by
  intro t ht
  rw [typedSelLM_iff_typedSelLH hτ st pv P]
  have e : (t.2.map fun a => (a.eval leafM frM).right) =
      t.2.map fun a => a.eval (fun j => (leafM j).right) (fun j => (frM j).right) := by
    congr 1
    funext a
    exact AccTerm.eval_monoidHom (SemidirectProduct.rightHom) leafM frM a
  rw [e]
  exact typedTurns_closeNodesM hmate hseg empty mE mR entLen k nodes hN hS hrows (fr := fun j => (frM j).right) hleaf
    hrd t ht

/-- **At the root lift every value of the closure is typed with its members at the lifts**, for leaves in `G ⋊ H`
whose twists are those of their occurrences from the root lift. -/
theorem typedSelLM_closeNodesM_root (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hseg : ∀ q, segsLetters X.letterOf P (portSegsW segs q) = portWordLetters X ws addr q)
    (empty : ws.word e0 = [])
    (mE : ∀ e b, ∀ i < (segs e).length,
      (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
    (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
    (entLen : ∀ q, (ent q).length = (segs q.1).length)
    (k : ℕ) (nodes : List (List (ℕ × Bool) × (NodeW R₀ × StartMarks)))
    (hN : NInv ent rd rankOf rr segs (nodes.map (mapSnd Prod.fst)))
    (hS : ∀ s ∈ nodes, StOK T X ws wp st (fun h => (pv h).right) P segs addr ent rr s)
    (hrows : ∀ s ∈ eliminateM segs ent e0 addr k nodes, s.1 = [])
    {leafM frM : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H}
    (hlt : ∀ j, (leafM j).right =
      liftLeafTwist T (outPC T X ws) (closeNodesM e0 (eliminateM segs ent e0 addr k nodes)).1.1 j)
    (hrd : ReadsAt T X ws st (closeNodesM e0 (eliminateM segs ent e0 addr k nodes)).2
      (closeNodesM e0 (eliminateM segs ent e0 addr k nodes)).1.1 1) :
    ∀ t ∈ (closeNodesM e0 (eliminateM segs ent e0 addr k nodes)).1.2.2.1,
      TypedSelLM hτ st pv P (lo := X.letterOf) (t.2.map fun a => a.eval leafM frM)
        (slotLift T X ws wp (closeNodesM e0 (eliminateM segs ent e0 addr k nodes)).1 1 t.1) := by
  have hf : (fun j => (leafM j).right) =
      liftLeafTwist T (outPC T X ws) (closeNodesM e0 (eliminateM segs ent e0 addr k nodes)).1.1 := funext hlt
  have hleaf : LeafAt T X ws (closeNodesM e0 (eliminateM segs ent e0 addr k nodes)).1.1 1
      (fun j => (leafM j).right) := by
    rw [hf]
    exact leafAt_liftLeafTwist T X ws _
  exact typedSelLM_closeNodesM hτ pv hmate hseg empty mE mR entLen k nodes hN hS hrows hleaf hrd

end Close

end SymPlGH.Record.Direct
