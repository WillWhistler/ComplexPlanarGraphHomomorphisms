module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueCodeZero
public import SymPlGH.Evaluation.Ordinary.ClassLineChargeDual
public import SymPlGH.Evaluation.Ordinary.ClassEvenLineCharge
public import SymPlGH.Evaluation.Ordinary.ClassChargeGroup

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code charges of the compiled lines of an ordinary sheet

Lemmas 17.6, 17.7, 17.8 and 17.9. Every line letter `(r, o)` of the compiled expression is
created by a state of the code alphabet, read at the representative `d = r + N` of its residue
(`lineLetterPass`):

* if all moments `W_C(d)` vanish, the empty state, with the trivial charge;
* for even `d`, the even line `evenLineT d` on one strand, with its charge `evenLineCharge`;
* for odd `d` and `o = false`, the odd line `lineT r₀ d` of the pair read through the reference
  residue `r₀`, with its charge `lineCharge`;
* for odd `d` and `o = true`, the dual odd line `jᵛ W(d)`, which is `dualLineT r₀ e` at the
  conjugate representative `e = d (2h - 1)` (`dualRep`, with `W(e) = conj W(d)`,
  `liftMoment_dualRep`), with its charge `dualLineCharge` at `e`.

A field is the state `g` at an incoming end and the costate `conj(g)*` at an outgoing end
Lemma 17.9, so the dual letter of weight `W(d)` carries the dual line of `conj W(d)`, read at
`e`. The charge of a letter (`codeLineCharge`) is the code charge of its own state.
With the pairwise commutation of these charges (Lemma 17.8) they generate an abelian charge group
(`ClassChargeGroup`), and the code-natural presentation of the values gives the zero case of the
value identity for this charge (`hzero_codeLineCharge`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary SymPlGH.Geometry PlanarCounting.Statement SymPlGH.GHStatement
open Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1)
  (scale : Lf.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M)

/-- A state of a word of the code alphabet of a lift with a code charge. -/
structure LetterPass where
  /-- The word of the state. -/
  word : Word Unit
  /-- The state. -/
  state : cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) word → ℂ
  /-- Its code charge. -/
  charge : Equiv.Perm (codeAtomsOf (liftCodeModel Lf frt)).A
  /-- The code pair passes the state with that charge. -/
  passes : StatePasses (triangleDataOfLift Lf hdiag) (codeAtomsOf (liftCodeModel Lf frt)) state charge

variable {N : ℕ} {r₀ : ℕ}

/-- The conjugate representative `e = d (2h - 1)` of a residue `d`: `W(e) = conj W(d)`. -/
def dualRep (d : ℕ) : ℕ := d * (2 * Lf.period - 1)

/-- **The moments at the conjugate representative are the conjugate moments.** -/
theorem liftMoment_dualRep (a : Fin Lf.order) (d : ℕ) :
    liftMoment Lf a (dualRep Lf d) = star (liftMoment Lf a d) := by
  unfold liftMoment
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · have hu := phase_unit Lf x d
    have hp : Lf.rowPhase x ^ dualRep Lf d * Lf.rowPhase x ^ d = 1 := by
      have hh := Lf.toPeriodicLift.rowPhase_pow_period x
      have hpos := Lf.toPeriodicLift.period_pos
      rw [← pow_add, dualRep, show d * (2 * Lf.period - 1) + d = Lf.period * (2 * d) by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]; ring,
        pow_mul, hh, one_pow]
    have hne : Lf.rowPhase x ^ d ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hp; exact zero_ne_one hp
    exact mul_right_cancel₀ hne (hp.trans hu.symm)
  · simp

/-- The dual representative of an odd degree is odd. -/
theorem odd_dualRep {d : ℕ} (hd : Odd d) : Odd (dualRep Lf d) := by
  have hpos := Lf.toPeriodicLift.period_pos
  refine hd.mul ?_
  rcases Nat.exists_eq_add_of_lt hpos with ⟨m, hm⟩
  exact ⟨Lf.period - 1, by omega⟩

/-- The dual representative of a degree with a nonzero lift moment has a nonzero lift moment. -/
theorem dualRep_live {d : ℕ} (hW : ∃ a, liftMoment Lf a d ≠ 0) :
    ∃ a, liftMoment Lf a (dualRep Lf d) ≠ 0 := by
  obtain ⟨a, ha⟩ := hW
  exact ⟨a, by rw [liftMoment_dualRep]; exact star_ne_zero.mpr ha⟩

/-- **The state and code charge of a line letter** (for Lemma 17.8), at the representative
`d = r + N` of its residue; a dual odd letter at the conjugate representative `dualRep d`. -/
def lineLetterPass (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period)
    (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) (ℓ : LineLetter N) : LetterPass Lf hdiag frt :=
  if hW : ∃ a, liftMoment Lf a ((ℓ.1 : ℕ) + N) ≠ 0 then
    if hd : Even ((ℓ.1 : ℕ) + N) then
      { word := .letter ()
        state := evenLineT Lf ((ℓ.1 : ℕ) + N)
        charge := evenLineCharge Lf hdiag scale frt hd (by omega) hW
        passes := statePasses_of_blocks _ _
          (Classical.choose_spec (evenLineCharge_spec Lf hdiag scale frt hd (by omega) hW)) }
    else if ℓ.2 then
      { word := pair
        state := dualLineT Lf r₀ (dualRep Lf ((ℓ.1 : ℕ) + N))
        charge := dualLineCharge Lf hdiag scale frt hr₀
          (odd_dualRep Lf (Nat.not_even_iff_odd.mp hd)) hrh₀ hW₀ (dualRep_live Lf hW)
        passes := statePasses_of_pairBlocks _ _ (Classical.choose_spec
          (dualLineCharge_spec Lf hdiag scale frt hr₀ (odd_dualRep Lf (Nat.not_even_iff_odd.mp hd))
            hrh₀ hW₀ (dualRep_live Lf hW))) }
    else
      { word := pair
        state := lineT Lf r₀ ((ℓ.1 : ℕ) + N)
        charge := lineCharge Lf hdiag scale frt hr₀ (Nat.not_even_iff_odd.mp hd) hrh₀ hW₀ hW
        passes := statePasses_of_pairBlocks _ _ (Classical.choose_spec
          (lineCharge_spec Lf hdiag scale frt hr₀ (Nat.not_even_iff_odd.mp hd) hrh₀ hW₀ hW)) }
  else
    { word := .empty
      state := fun _ => 1
      charge := 1
      passes := statePasses_empty _ _ }

/-- **The code charge of a line letter**: the code charge of its state. -/
def codeLineCharge (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period)
    (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) (ℓ : LineLetter N) : Equiv.Perm (codeAtomsOf (liftCodeModel Lf frt)).A :=
  (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).charge

end SymPlGH.Evaluation.Ordinary.TypedRecord
