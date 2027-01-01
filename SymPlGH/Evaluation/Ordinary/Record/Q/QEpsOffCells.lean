module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsCellsSplit
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsCellProgram
public import SymPlGH.Evaluation.Ordinary.Record.Q.QOffCells

/-!
# The offsets of the codes at the sectors of their legs of `A`

Section 17 (at products), Lemma 17.27 (Clifford summands: the fixed changes of the sector), Lemma 17.26.

At fixed sectors of the legs of `A` the offsets of the sectors of a coupon are those of its shifted port laws
(`δKR`, from `atomδE` at the legs of its words). The offset cell of a code at a sequence of sectors (`offCellR`) is the
offset cell at these offsets, the forward sectors of a reflected code read with the halves exchanged. The sectors of
a code are read through `qSecK` entries, the largest number of legs of `A` of a kind (`count_le_qSecK`), so at the
sector vector of a code they are its sectors (`secRead_ofFn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp

namespace Ribbon

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]

variable [NeZero T.letters] {G : Type} [CommGroup G] [DecidableEq G] {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (nb : Fin T.letters → ℕ) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (uC : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)
  (δcup : Fin T.letters → ℕ → Fin 2)

/-- **The offsets of the positions of a coupon at its edge and line bits and a sequence of sectors of its legs.** -/
def δKR (r : ℕ → Fin 2) (k : Fin (withReaders T.signature).coupons) (u : Fin 2 × Fin 2) :
    Fin ((withReaders T.signature).output k).length ⊕ Fin ((withReaders T.signature).input k).length → Fin 2 :=
  atomδE ρ rS roleOf hcoup (fun _ => u) (k, qNoRefs) (legOut (ρ.letter .even) ((withReaders T.signature).output k) r)
    (legIn (ρ.letter .even) ((withReaders T.signature).output k) ((withReaders T.signature).input k) r)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
