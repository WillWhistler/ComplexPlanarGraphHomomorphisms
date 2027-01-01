module

public import SymPlGH.Even.Direct.TD.TDEntry
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntrySizes

/-!
# The caps of the walk at the lifts, uniform over the tuples

Lemma 14.37 (the bounds of the walk are taken in the size of its
environment), at the typed datum.

The cap of the program of an entry at the lifts is the cap of the walk fold at two constants `K0`, `K1` fixed once for
the typed and the untyped datum (`tdCapK0`, `tdCapK1`): `K1` the size of the empty explicit token and one, and `K0`
that and the longest output word of an untyped coupon. At every environment `e` the bounds of the tokens of the walk are taken in the
size of `e` (`tdCapLW`, `tdCapJB`, `tdCapΩ`): the turn terms of the oracle, read off the table of `e`, have small tokens
and at most `tdCapΩ e` tokens; the nodes of the typed program are at most the size of `e`; so the hypotheses `hLW`,
`hJB`, `hKn` of the walk facts hold at `K0`, `K1` (`tdWalkCaps`), and the caps `Cw`, `ew` of the entry are the walk
fold caps at `K0` (`tdCapCw`, `tdCapEw`, by definition the equations `hCw`, `hew`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  SmallToks ntok WRes wgRsBits)

section Caps

variable {L : ExactFieldPresentation} (RT R₀ : RecordDatum L)

/-- **The constant `K1` of the caps**: the size of the empty explicit token, and one. -/
def tdCapK1 : ℕ := (EvenProg.tokBits RT).size (EvenProg.litTok []) + 1

/-- **The constant `K0` of the caps**: `K1` and the longest output word of an untyped coupon. -/
def tdCapK0 : ℕ :=
  tdCapK1 RT + Finset.univ.sup fun k : Fin R₀.signature.coupons => (R₀.signature.output k).length

/-- The outputs of a coupon are at most the cap bound of the walk. -/
theorem output_length_le_tdCapK0 (k : Fin R₀.signature.coupons) : (R₀.signature.output k).length ≤ tdCapK0 RT R₀ :=
  (Finset.le_sup (f := fun k : Fin R₀.signature.coupons => (R₀.signature.output k).length)
    (Finset.mem_univ k)).trans (Nat.le_add_left _ _)

end Caps

section Env

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Fintype H] [DecidableEq H] (d : ℕ)

local notation "EL" => WEnvL Tb Gl R₀ H d

/-- **The nodes of the references of the tokens of the walk at an environment**: below `2 ^ (size + K1)`. -/
def tdCapJB (e : EL) : ℕ := 2 ^ ((wenvLBits Tb LB Gl R₀ H d).size e + tdCapK1 RT) - 1

/-- **The tokens of a turn term at an environment**: at most its size and one. -/
def tdCapΩ (e : EL) : ℕ := (wenvLBits Tb LB Gl R₀ H d).size e + 1

/-- The base of the environment is at most its size. -/
theorem base_size_le_envL (e : EL) : (EvenProg.tdBaseBits Tb LB Gl).size e.2.2 ≤ (wenvLBits Tb LB Gl R₀ H d).size e :=
  (EvenProg.size_snd_le (prodBitEncoding (listBitEncoding (EvenProg.lrecBits RT H)) (liftTableBits H))
    (EvenProg.tdBaseBits Tb LB Gl)
    e.2).trans (EvenProg.size_snd_le _ _ e)

/-- The table of the turn terms of the environment is at most its size. -/
theorem orTab_size_le_envL (e : EL) : (EvenProg.otabBits RT).size e.2.2.2.2.1 ≤ (wenvLBits Tb LB Gl R₀ H d).size e :=
  ((EvenProg.size_fst_le _ _ e.2.2.2.2).trans ((EvenProg.size_snd_le _ _ e.2.2.2).trans
    (EvenProg.size_snd_le _ _ e.2.2))).trans (base_size_le_envL Tb LB Gl R₀ H d e)

/-- The typed program of the context of the environment has at most its size nodes. -/
theorem prog_length_le_envL (e : EL) {P : DecoProgram} {lens : List ℕ} {vals : List RT.Perms}
    (hctx : e.2.2.1.1.1 = (P, lens, vals)) : P.length ≤ (wenvLBits Tb LB Gl R₀ H d).size e := by
  have h1 := length_le_listBitEncodingSize decoNodeBits e.2.2.1.1.1.1
  have h2 : decoProgramBits.size e.2.2.1.1.1.1 ≤ (EvenProg.dctxBits RT).size e.2.2.1.1.1 :=
    EvenProg.size_fst_le _ _ _
  have h3 : (EvenProg.dctxBits RT).size e.2.2.1.1.1 ≤ (EvenProg.rctxBits Tb LB).size e.2.2.1.1 :=
    EvenProg.size_fst_le _ _ _
  have h4 := EvenProg.size_fst_le (EvenProg.rctxBits Tb LB)
    (listBitEncoding (EvenProg.tabBits Tb LB (EvenProg.restKeyCard RT Gl.length))) e.2.2.1
  have h5 : (prodBitEncoding (EvenProg.rctxBits Tb LB)
      (listBitEncoding (EvenProg.tabBits Tb LB (EvenProg.restKeyCard RT Gl.length)))).size e.2.2.1 ≤
        (EvenProg.tdBaseBits Tb LB Gl).size e.2.2 := EvenProg.size_fst_le _ _ _
  have h6 := base_size_le_envL Tb LB Gl R₀ H d e
  have hP : e.2.2.1.1.1.1 = P := by rw [hctx]
  rw [← hP]
  exact h1.trans (le_trans (le_of_eq rfl) (h2.trans (h3.trans (h4.trans (h5.trans h6)))))

end Env

section Fold

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (R₀ : RecordDatum L) (H : Type) [Fintype H] [DecidableEq H] (CL eL CI eI : ℕ)

end Fold

end SymPlGH.Record.Direct
