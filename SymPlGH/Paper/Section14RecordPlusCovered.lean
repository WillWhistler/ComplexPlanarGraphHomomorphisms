module

public import SymPlGH.Paper.Section14RecordPlusExpand

/-!
# A record covered by the catalogue

The expansion of a record looks up local tensors in the catalogue: the coupon of every fixed tensor between its words,
the map `β` of a single wire, the inclusion of the displacement wire of a map `β` or `φ_ψ` and the adjoint of an
inclusion, the equality tensors and the listed readouts of the side of a detached tree. A record is **covered**
(`Record.Covered`) when the nodes of the program that its expressions name are nodes of its program, every lookup
succeeds and the maps of the kit have the shapes the expansion reads: `β` from
`W M` to `N W` (from `M W` to `W N` for its inverse) with single displacement wires `M`, `N` (for a single wire a
current `(M, false)` of a bank and its transport `trW`), or the inverse at a wire of the dual current `(N, true)` of a
bank, from `N^∨ W` to `W M^∨` with `N` the transport of `M` past `W`; `φ_ψ` from one displacement
wire; a readout leaf with `d` absorbed crossings on a string `X^∨ Z X` written `cat (cat _ Z) X`, down to the dual
of the wire of its listed readout.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

namespace PlusCatalogue

/-- **A covered readout leaf** of the side `s` with the listed readout `k` and `d` absorbed crossings on the node `p`. -/
def ReadoutCovered (s : Bool) (k : ℕ) : ℕ → ℕ → Prop
  | 0, p => (Cat.readout s k).isSome ∧ ws.word p = [((Cat.readoutWire s k).1, !(Cat.readoutWire s k).2)]
  | d + 1, p => ∃ x z, readoutSplit ws p = some (x, z) ∧ x < ws.length ∧
      ws.word p = WordNode.dualWord (ws.word x) ++ ws.word z ++ ws.word x ∧ ReadoutCovered s k d z

theorem readoutCovered_zero (s : Bool) (k p : ℕ) :
    ReadoutCovered Cat ws s k 0 p ↔
      (Cat.readout s k).isSome ∧ ws.word p = [((Cat.readoutWire s k).1, !(Cat.readoutWire s k).2)] := by
  rw [ReadoutCovered.eq_1]

theorem readoutCovered_succ (s : Bool) (k d p : ℕ) :
    ReadoutCovered Cat ws s k (d + 1) p ↔ ∃ x z, readoutSplit ws p = some (x, z) ∧ x < ws.length ∧
      ws.word p = WordNode.dualWord (ws.word x) ++ ws.word z ++ ws.word x ∧ ReadoutCovered Cat ws s k d z := by
  rw [ReadoutCovered.eq_2]

mutual
/-- **A covered tree** of the side `s`: no corner leaf, an equality tensor with at least one further leg (and the
equality tensor of three legs when it has several), covered readout leaves. -/
def TreeCovered (s : Bool) : RTree → Prop
  | .equality cs => ForestCovered s cs
  | .crossing _ p _ c => p < ws.length ∧ TreeCovered s c
  | .readout _ k p d => p < ws.length ∧ Cat.ReadoutCovered ws s k d p
  | .corner _ => False

/-- A covered forest of further legs. -/
def ForestCovered (s : Bool) : RForest → Prop
  | .nil => False
  | .cons t .nil => TreeCovered s t
  | .cons t rest => (Cat.eqDup s).isSome ∧ TreeCovered s t ∧ ForestCovered s rest
end

/-- **The transports keep the bank currents**: the transport of a current of a bank past every string is a current of
a bank, and the current is a letter of the catalogue. -/
def BankClosed : Prop := ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M) ∧ (M, false) ∈ Cat.letters

theorem bank_trF {ws : WordProgram} (hcl : Cat.BankClosed) :
    ∀ (D : List (ℕ × Bool)) (M : ℕ), Cat.bank M → Cat.bank (Cat.trF ws D M)
  | [], _, hM => hM
  | a :: L, M, hM => (hcl _ _ (bank_trF hcl L M hM)).1

/-- **The letters of the wire types are old letters.** -/
def WiresOld : Prop := ∀ (a : Letter), ∀ x ∈ Cat.wl a, x.1 ∈ Cat.oldNames

/-- **A covered node** of the expressions. -/
def NodeCovered (K : RecordKit) : ENode → Prop
  | .fixed t s g => (Cat.fixed t (legWord ws s) (legWord ws g)).isSome
  | .fixedMap t s g => (Cat.fixed t (legWord ws s) (legWord ws g)).isSome
  | .transport p w inv =>
      let V := K.transport (ws.word p) w inv
      p < ws.length ∧ ((∃ M nn, Cat.wl (K.wire w) = [(M, false)] ∧ Cat.bank M ∧
        (if inv then V.src = K.wire w :: ws.word p ∧ V.tgt = ws.word p ++ [nn]
          else V.src = ws.word p ++ [K.wire w] ∧ V.tgt = nn :: ws.word p) ∧
        Cat.wl nn = [(Cat.trW (if inv then WordNode.dualWord (Cat.flatW (ws.word p)) else Cat.flatW (ws.word p)) M,
          false)]) ∨
        ∃ N nn, inv = true ∧ (Cat.inclusion (Cat.side (K.wire w)) (K.wire w)).isSome ∧ Cat.wl (K.wire w) = [(N, true)] ∧
          Cat.bank (Cat.trW (WordNode.dualWord (Cat.flatW (ws.word p))) N) ∧
          Cat.trW (Cat.flatW (ws.word p)) (Cat.trW (WordNode.dualWord (Cat.flatW (ws.word p))) N) = N ∧
          V.src = K.wire w :: ws.word p ∧ V.tgt = ws.word p ++ [nn] ∧
          Cat.wl nn = [(Cat.trW (WordNode.dualWord (Cat.flatW (ws.word p))) N, true)])
  | .detached t w =>
      ∃ m, (K.detached t ws w).src = [m] ∧ (Cat.inclusion (Cat.side m) m).isSome ∧
        (Cat.eqOne (Cat.side m)).isSome ∧ (Cat.eqTwo (Cat.side m)).isSome ∧ Cat.TreeCovered ws (Cat.side m) t
  | .cup p => p < ws.length
  | .ident p => p < ws.length
  | .placeCup p _ _ => p < ws.length
  | .close _ _ p => p < ws.length
  | .rotMap _ _ _ _ => Cat.BankClosed ∧ Cat.WiresOld
  | _ => True

end PlusCatalogue

/-- **A record covered by the catalogue**: every node of its expressions is covered. -/
def Record.Covered (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) : Prop :=
  ∀ e ∈ r.exprs, Cat.NodeCovered r.program K e

end SymPlGH.Paper.Section14Record
