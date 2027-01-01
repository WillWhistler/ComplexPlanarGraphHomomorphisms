module

public import SymPlGH.Paper.Section14PlusC1CupDataRefs

/-!
# The number of leaves of a written-out local tensor in a port, read from its tokens (Lemma 14.36)

The written-out local tensor `flatten t` of a local tensor `t` in a port has as many leaves as the sum, over the tokens
of a symbolic local tensor spelling `t`, of the leaves of each token (`portTokLeaves`): a local tensor has the leaves of
its expression, a cup `[] → X X^∨` those of the nested cups of `X` (`cupLeaves`), an identity on a string `w` the
leaves `max 1 |w|` of the identity on its ports, and the tokens of the composites none.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The number of leaves of the nested cups of a string of `n` letters. -/
def cupLeaves (n : ℕ) : ℕ := if n = 0 then 1 else 3 * n - 2

theorem leafCount_idPorts_max : ∀ ps : List (ℕ × Bool), leafCount (Cat.idPorts ws ps) = max 1 ps.length
  | [] => rfl
  | [_] => rfl
  | p :: q :: ps => by
      rw [PlusCatalogue.idPorts.eq_3 _ _ p (q :: ps) (by simp), leafCount, leafCount_idPorts_max (q :: ps)]
      simp [leafCount]; omega

theorem leafCount_cupPorts : ∀ ps : List (ℕ × Bool), leafCount (Cat.cupPorts ws ps) = cupLeaves ps.length
  | [] => rfl
  | [_] => rfl
  | p :: q :: ps => by
      rw [PlusCatalogue.cupPorts.eq_3 _ _ p (q :: ps) (by simp)]
      simp only [leafCount, leafCount_cupPorts (q :: ps), cupLeaves, List.length_cons]
      simp; omega

/-- **The leaves of a token of a symbolic local tensor in a port.** -/
def portTokLeaves (t : DTok P) : ℕ :=
  if t.1 = 9 then
    match t.2.2.1 with
    | some a => if pieceKindCode a.kind = 0 then leafCount (a.expr.getD (.identity (0, false)))
        else cupLeaves (sWLen Cat ws a.tgt / 2)
    | none => 0
  else if t.1 = 10 then max 1 (sWLen Cat ws (t.2.1.headD []))
  else 0

theorem length_leafPorts (w : Word) : (leafPorts Cat ws w).length = w.length := by simp [leafPorts]

/-- **The leaves of the written-out local tensor in a port are the sum of the leaves of the tokens** of a symbolic
local tensor spelling it. -/
theorem leafCount_flatten_rel : ∀ (st : STerm P) (t : Term Letter (Piece P)),
    TermRel (spellW Cat ws) (LocalRep Cat ws) st t →
      leafCount (flatten Cat ws t) = ((Term.stoks st).map (portTokLeaves Cat ws)).sum
  | .atom sp, .atom p, h => by
      obtain ⟨⟨_, _, htgt, _, _⟩, hloc, hcup⟩ := h
      simp only [Term.stoks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, portTokLeaves,
        flatten, ↓reduceIte]
      by_cases hk : sp.kind = .local
      · rw [hk, hloc hk]; rfl
      · have hc : pieceKindCode sp.kind ≠ 0 := by cases h' : sp.kind <;> simp_all [pieceKindCode]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
        obtain ⟨X, rfl⟩ := hcup hk
        have hl : sWLen Cat ws sp.tgt = 2 * X.length := by
          rw [sWLen, htgt]; simp [plusKinds, WordNode.dualWord]; omega
        rw [hl, Nat.mul_div_cancel_left _ (by decide)]
        simp [plusKinds, leafCount_cupPorts, length_leafPorts]
  | .ident w, .ident w', h => by
      simp only [TermRel] at h
      subst h
      simp [Term.stoks, portTokLeaves, flatten, leafCount_idPorts_max, length_leafPorts, sWLen]
  | .comp f g, .comp f' g', h => by
      simp only [Term.stoks, List.map_cons, List.map_append, List.sum_cons, List.sum_append, flatten, leafCount,
        leafCount_flatten_rel f f' h.1, leafCount_flatten_rel g g' h.2]
      simp [portTokLeaves]
  | .tensor f g, .tensor f' g', h => by
      simp only [Term.stoks, List.map_cons, List.map_append, List.sum_cons, List.sum_append, flatten, leafCount,
        leafCount_flatten_rel f f' h.1, leafCount_flatten_rel g g' h.2]
      simp [portTokLeaves]
  | .atom _, .ident _, h | .atom _, .comp _ _, h | .atom _, .tensor _ _, h => h.elim
  | .ident _, .atom _, h | .ident _, .comp _ _, h | .ident _, .tensor _ _, h => h.elim
  | .comp _ _, .atom _, h | .comp _ _, .ident _, h | .comp _ _, .tensor _ _, h => h.elim
  | .tensor _ _, .atom _, h | .tensor _ _, .ident _, h | .tensor _ _, .comp _ _, h => h.elim

end SymPlGH.Paper.Section14Composite
