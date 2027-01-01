module

public import SymPlGH.Paper.Section14PlusDiscTextGeometrySound
public import SymPlGH.Paper.Section14PlusWrapOwnProgram
public import SymPlGH.Paper.Section14PlusDiscFamilyProgram
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# The key of the bijection `a_o` of a wrap, as a program (Lemma 14.36)

The catalogue of the fold of Lemma 14.36 has, for a disc of Rule 2, the key of the bijection `a_o` at the occurrence of
its wrap (`aoKey`). The entry of a disc carries the key of that occurrence, read at its position from the list of the
keys (`discKeyAt`); the program reads it off the entry (`wrapKeyProgram`, `plusWrapP`), and the empty key where the
entry has none.

* `wrapKeyProgram`, `wrapKeyProgram_run`: from any program of the optional key of an entry;
* `plusWrapP`, `plusWrapP_run`: at the entries of the discs of `D⁺`;
* `plusWrapP_discKeyAt`: at the entry of a wrap of the pruned family of the disc of a node standing in `D⁺`, by a
  string that is not empty, with the keys of the node (`Record.wrapKeys`), the program prints the key of the
  bijection `a_o` at an occurrence on the path of its node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct (finTypeBits)

section Generic

variable (Sl : Type) [Fintype Sl] {I E : Type} {eI : BitEncoding I} {eE : BitEncoding E}
  (wkP : Program (E × I) (Option OccKey) (prodBitEncoding eE eI) (optionBitEncoding OccB))

/-- **The key of the bijection `a_o`** at the optional occurrence key of an entry, empty where it has none. -/
def wrapKeyProgram : Program (E × I) (List (WKey × (Bool × ℕ × Sl))) (prodBitEncoding eE eI)
    (listBitEncoding (prodBitEncoding wKeyB (prodBitEncoding BB (prodBitEncoding NB (finTypeBits Sl))))) :=
  (optionGetD _ []).comp ((mapOptionProgram (occAoKeyP Sl) (0, [], 0)).comp wkP)

theorem wrapKeyProgram_run (y : E × I) :
    (wrapKeyProgram Sl wkP).run y = ((wkP.run y).map aoKey).getD [] := by
  simp only [wrapKeyProgram, Program.comp_run, mapOptionProgram_run, optionGetD_run]
  cases wkP.run y <;> simp [occAoKeyP_run]

end Generic

section Plus

variable (Sl : Type) [Fintype Sl] {P : PlusData} {I : Type} {eI : BitEncoding I}

/-- The optional occurrence key of the entry of a disc. -/
def plusEntryKeyP : Program (DiscEntry P × I) (Option OccKey) (prodBitEncoding (discEntryBits P) eI)
    (optionBitEncoding OccB) :=
  let e := projectFirst (discEntryBits P) eI
  let t1 := (projectSecond _ _).comp e
  let t2 := (projectSecond _ _).comp t1
  let t3 := (projectSecond _ _).comp t2
  (projectSecond _ _).comp t3

theorem plusEntryKeyP_run (e : DiscEntry P) (x : I) : (plusEntryKeyP (eI := eI)).run (e, x) = e.2.2.2.2 := by
  simp [plusEntryKeyP, Program.comp_run, projectFirst_run, projectSecond_run]

/-- **The key of the bijection `a_o` of the entry of a disc of `D⁺`**: that at its occurrence key. -/
def plusWrapP : Program (DiscEntry P × I) (List (WKey × (Bool × ℕ × Sl))) (prodBitEncoding (discEntryBits P) eI)
    (listBitEncoding (prodBitEncoding wKeyB (prodBitEncoding BB (prodBitEncoding NB (finTypeBits Sl))))) :=
  wrapKeyProgram Sl (plusEntryKeyP (eI := eI))

theorem plusWrapP_run (e : DiscEntry P) (x : I) :
    (plusWrapP Sl (eI := eI)).run (e, x) = (e.2.2.2.2.map aoKey).getD [] := by
  rw [plusWrapP, wrapKeyProgram_run, plusEntryKeyP_run]

variable (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
  (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
  (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
  (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)
  (hwt : r.WellTyped K) (hlin : r.ExprsLinear) (hs : ExprsTgtShape r.exprs)

include hf ha hb htr hcov hc hinv hflat hwt hlin hs in
/-- **At a wrap by a string that is not empty** of the pruned family of the disc of a node standing in `D⁺`, the entry
of the disc with the keys of the node carries an occurrence on the path of its node, and the program prints the key of
the bijection `a_o` there. -/
theorem plusWrapP_discKeyAt {i o : ℕ} (hn : WrapNodeAt Cat K r i o) {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt Cat leg K r i = some Δ) (leaf : Disc Letter (Piece P) → Bool)
    {e : Disc Letter (Piece P) × List Step} (he : e ∈ discPrunedFamily leaf Δ) {S : Word} (hS : e.1.str = some S)
    (hne : S ≠ []) (x : I) :
    ∃ k, discKeyAt (Record.wrapKeys Cat K r leg i o) e.2 = some k ∧
      k.1 < (Record.ribbonDiagram Cat K r).nNodes ∧ k.2 ∈ (Record.ribbonDiagram Cat K r).path k.1 ∧
      (plusWrapP Sl (eI := eI)).run (discEntryOf (Record.wrapKeys Cat K r leg i o) e, x) = aoKey k := by
  obtain ⟨k, hk, h1, h2⟩ := Record.wrapKeys_find_sound Cat K r leg wl hf ha hb htr hcov hc hinv hflat hwt hlin hs
    hn hΔ leaf he hS hne
  have hd : discKeyAt (Record.wrapKeys Cat K r leg i o) e.2 = some k := by
    simp only [discKeyAt, hk, Option.map_some]
  refine ⟨k, hd, h1, h2, ?_⟩
  rw [plusWrapP_run]
  simp only [discEntryOf, hd, Option.map_some, Option.getD_some]

end Plus

end SymPlGH.Paper.Section14Composite
