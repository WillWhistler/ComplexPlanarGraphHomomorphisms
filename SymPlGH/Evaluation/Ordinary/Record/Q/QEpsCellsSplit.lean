module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsBitCells
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitCellsSplit

/-!
# The bit tables of the split at the sectors of the legs of `A` have the forms of the cells

Lemma 17.27, Clifford summands (the corner twists of `A`), Lemma 17.26.

At the sector vectors of the legs of `A` read at the legs of the words (`legOut`, `legIn` of the sequence of the
sectors), the bit parts of the bit split of the parts of the family at the sector vectors (`qSplitEpsAtomsL`) are the
phase bit parts of the shifted port laws, so their tables have the local forms of the cells of the coupons at the
sectors (`qLocalForm_qBitTableKε`, the hypothesis `hBs` at the sectors).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

namespace Ribbon

section Atoms

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Kc : KronCoords T.letters J₀} (C : QCoordsK Kc)
  (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2) (hA : C.μx (ρ.letter .even) = 2)
  (hXo : ∀ o, C.μx (ρ.letter (.odd o)) = 2) (hL : ∀ r b, C.μx (ρ.letter (.line r b)) = 1)
  (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0)
  (offK : Fin (withReaders T.signature).coupons → J₀ → J₀ → Fin 2)
  (nb : Fin T.letters → ℕ) (bx : ∀ x, Fin (C.μx x) ≃ (Fin (nb x) → ZMod 2))
  (hnb : ∀ x, nb x = if C.μx x = 2 then 1 else 0)
  (hbxv : ∀ x (t : Fin (C.μx x)) (k : Fin (nb x)), bx x t k = fin2 t.val)
  {K : Type} [Field K] (κ : K →+* ℂ) (ι : K) (hκι : κ ι = Complex.I)
  {D : ℕ} [NeZero D] (uC : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)

/-- **The sector vectors of the legs of `A` of an atom.** -/
abbrev SecAtom (a : RefAtom (withReaders T.signature)) : Type :=
  Fin (((withReaders T.signature).output a.1 ++ (withReaders T.signature).input a.1).count (ρ.letter .even)) → Fin 2

/-- The sectors at the output positions of an atom read at the legs of a sector vector. -/
abbrev tOε (a : RefAtom (withReaders T.signature)) (e : SecAtom ρ a) : ℕ → Fin 2 :=
  legOut (ρ.letter .even) ((withReaders T.signature).output a.1) (epsRaw e)

/-- The sectors at the input positions of an atom read at the legs of a sector vector. -/
abbrev tIε (a : RefAtom (withReaders T.signature)) (e : SecAtom ρ a) : ℕ → Fin 2 :=
  legIn (ρ.letter .even) ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1) (epsRaw e)

/-- Off the letter `A`, the output signs of an atom vanish. -/
theorem ht_oε (a : RefAtom (withReaders T.signature)) (e : SecAtom ρ a) (m : ℕ)
    (hm : m < ((withReaders T.signature).output a.1).length)
    (h : ((withReaders T.signature).output a.1)[m] ≠ ρ.letter .even) : tOε ρ a e m = 0 :=
  legOut_of_ne _ _ _ m hm h

/-- Off the letter `A`, the input signs of an atom vanish. -/
theorem ht_iε (a : RefAtom (withReaders T.signature)) (e : SecAtom ρ a) (m : ℕ)
    (hm : m < ((withReaders T.signature).input a.1).length)
    (h : ((withReaders T.signature).input a.1)[m] ≠ ρ.letter .even) : tIε ρ a e m = 0 :=
  legIn_of_ne _ _ _ _ m hm h

/-- The linear part of an atom depends only on its sign data. -/
theorem atomLinE_congr (uE uE' : RefAtom (withReaders T.signature) → Fin 2 × Fin 2)
    (k : Fin (withReaders T.signature).coupons) (r r' : TagRefs) (h : uE (k, r) = uE' (k, r'))
    (tO tI : ℕ → Fin 2) (o : Fin 2) :
    atomLinE ρ rS roleOf hcoup uE (k, r) tO tI o = atomLinE ρ rS roleOf hcoup uE' (k, r') tO tI o := by
  unfold atomLinE atomδE atomShiftE
  rw [h]
  rfl

end Atoms

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
