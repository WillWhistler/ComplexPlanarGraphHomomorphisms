module

public import SymPlGH.Evaluation.Odd.Fine.CarrierLetter
public import SymPlGH.Evaluation.Odd.Structure.LiteralBraids

/-!
# The opened code as copies of the reference (Section 15)

Lemma 15.16 (the merges `γ_(i,k)` into the `k`-th factors give
`K`-bimodule isomorphisms from `F_R(K_i)` to the sum of `s_i` copies of `R`, under which the product, unit and
passages of `K_i` are the coordinate COPY, its unit and the exchange of copies, and every passage of
`K_i` through a word `Y` is the identity of the copies) and Lemma 13.19 (opened
points: on `F(D_s)` the merges `β_i = m(I ⊗ γ_i)` together identify it unitarily with `n_s` copies of
`K`).

In the coordinates of the merges the opened code is the opening of a carrier passed literally by
every code (`CodeFamily.copiesCarrier`). Its compressed passage is the literal exchange
(`compPass_copiesCarrier`), and a central element of the reference passes it
(`passesCarrier_copies`). So at every component of a slot resolution the copies form an opened
letter with the coordinate COPY (`copiesLetterData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The copies**: a carrier passed literally by every code of the family. -/
def copiesCarrier (Y : Type) [Fintype Y] [DecidableEq Y] : F.Carrier Y where
  pass s := coordinateCodeExchange (D := F.X s) (X := Y)
  unitary _ := literal_unitary
  magic _ := literal_magic
  braid _ _ := probeHalfBraid_self_literal_literal _

variable {F} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The cable blocks of the copies carrier are diagonal identities. -/
theorem cableBlocks_literal {N : ℕ} (sort : Fin N → σ) (a c : F.Tup sort) :
    cableBlocks (fun i => (F.copiesCarrier Y).pass (sort i)) a c =
      if a = c then (1 : Matrix Y Y ℂ) else 0 := by
  induction N with
  | zero =>
    have : a = c := funext fun i => i.elim0
    subst this
    simp [cableBlocks]
  | succ N ih =>
    rw [cableBlocks_succ]
    have e := ih (fun i : Fin N => sort i.succ) (fun i : Fin N => a i.succ) (fun i : Fin N => c i.succ)
    change passageBlock (coordinateCodeExchange (D := F.X (sort 0)) (X := Y)) (a 0) (c 0) * _ = _
    rw [e, coordinateCodeExchange_block]
    by_cases h0 : a 0 = c 0
    · by_cases hs : (fun i : Fin N => a i.succ) = fun i : Fin N => c i.succ
      · have : a = c := funext fun i => Fin.cases h0 (fun j => congrFun hs j) i
        simp [this]
      · have : a ≠ c := fun h => hs (by subst h; rfl)
        simp [hs, this]
    · have : a ≠ c := fun h => h0 (by subst h; rfl)
      simp [h0, this]

/-- **The compressed passage of the copies is the literal exchange.** -/
theorem compPass_copiesCarrier {N : ℕ} (sort : Fin N → σ) {k : ℕ} (ι : Matrix (F.Tup sort) (Fin k) ℂ)
    (iso : ιᴴ * ι = 1) :
    F.compPass (F.copiesCarrier Y) sort ι = coordinateCodeExchange (D := Fin k) (X := Y) := by
  ext ⟨y', v⟩ ⟨u, y⟩
  rw [compPass_apply]
  simp only [cableBlocks_literal]
  have hiso := congrFun (congrFun iso v) u
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hiso
  simp only [coordinateCodeExchange, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    id, Matrix.one_apply, Prod.mk.injEq]
  by_cases hy : y' = y
  · subst hy
    simp only [and_true]
    calc ∑ c, ∑ a, star (ι a v) * (if a = c then (1 : Matrix Y Y ℂ) else 0) y' y' * ι c u
        = ∑ c, star (ι c v) * ι c u := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
          simp
      _ = _ := by rw [hiso, Matrix.one_apply]
  · simp only [hy, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ => ?_
    split_ifs <;> simp [hy]

end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section General

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}

/-- **A central element of the reference passes the literal exchange**: its right action through
the literal passage is its left action. -/
theorem passesCarrier_literal (laws : SpecialDaggerFrobeniusMatrix m η 1) {z : Matrix X X ℂ}
    (central : ∀ T ∈ regularAlg m laws, z * T = T * z) :
    PassesCarrier m η (coordinateCodeExchange (D := X) (X := Y)) z := by
  have hz : z = frobRight m (z * η) := eq_frobRight_of_comm laws z fun a =>
    central _ (frobeniusLeftAction_intertwines m a laws.assoc)
  unfold PassesCarrier openedRight
  rw [← hz, literal_adjoint, coordinateCodeExchange_carrierNatural, Matrix.mul_assoc,
    ← literal_adjoint, literal_unitary.1, Matrix.mul_one]

end General

section Letter

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) (Y : Type) [Fintype Y] [DecidableEq Y]

include hV in
/-- **Every component passes the copies.** -/
theorem copies_passes :
    PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (F.copiesCarrier Y) sort R.ι) (V * Vᴴ) := by
  rw [CodeFamily.compPass_copiesCarrier _ _ R.iso]
  exact passesCarrier_literal R.specialDaggerFrobenius hV.central

/-- **The opened code at a component in the coordinates of the merges** (Lemma 15.16): the copies
of the reference with the coordinate COPY. -/
def copiesLetterData : OpenedLetterData R.specialDaggerFrobenius R.unitValue_eq_leftTrace hV hp :=
  carrierLetterData R (F.copiesCarrier Y) hV hp (fun _ => carrierMagic_literal)
    (fun _ => carrierRowUnit_literal) (copies_passes R hV Y)

/-- The passage of the copies-letter data is the coordinate exchange. -/
theorem copiesLetterData_c :
    (copiesLetterData R hV hp Y).c = coordinateCodeExchange (D := Fin k) (X := Y) :=
  CodeFamily.compPass_copiesCarrier _ _ R.iso

end Letter

end SymPlGH.Evaluation.Odd.Fine
