module

public import SymPlGH.Evaluation.Ordinary.ClassWordStatePlace
public import SymPlGH.Evaluation.Ordinary.ClassStarCodePass

@[expose] public section

attribute [local simp] Function.swap

/-!
# The channel of the passage of a state of any word

Lemma 17.7, for a state of an arbitrary word of strands and an
arbitrary vector passed literally by the strand.

* `cableKraus_identity_of_passed`: if the strand passes a vector `u` of the word literally,
  `c (x ⊗ u) = u ⊗ x`, then `Σ_z conj(u_z) W_z = (u* t) I`, so the identity is among the Kraus
  operators of the passage of `t` as soon as `u* t ≠ 0` (as `(u* ⊗ I) W = (u* t) I`, the identity is
  in the span of the `W_i`). The unit vector of the word (`cableKraus_identity`) is the
  case `u = η`; the cup of a pair (`cable_cup`) is another.
* `wordChannelPlace`: the channel `Φ(X) = Σ_z W_z X W_z*` of the passage of a state of any word is
  placed, by gluing the placed passage with its conjugate along the contiguous arc of the word.
* `wordChannel_mem`: it is an anchored expectation of the library, given the identity among its
  Kraus operators.
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Passed

variable {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] {c : Y × Fin n → Fin n × Y → ℂ}
  (h : CableLaws c)
include h

end Passed

section PairCup

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

end PairCup

section Gluing

open SymPlGH.TwoSorted (operatorContour)

variable {n : ℕ} {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)
local notation "Ast" => (Word.letter () : Word Unit)

/-- The ports of the rotated passage: the outputs on the word go to the seam, the output strand
and the input strand to the two pins. -/
theorem wordPorts_out {k : ℕ} (hk : 1 + (1 + k) = 2 + k) (q : Fin 2 → Fin n) (z : Fin k → Fin n)
    (j : Fin (k + 1)) :
    ((Fin.append q z ∘ Fin.cast hk) ∘ (finAddFlip : Fin (1 + k + 1) ≃ Fin (1 + (1 + k))))
      (Fin.natAdd 1 j) = Fin.append z (fun _ : Fin 1 => q 0) j := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have e : (finAddFlip : Fin (1 + k + 1) ≃ Fin (1 + (1 + k))) (Fin.natAdd 1 (Fin.last k)) =
        Fin.castAdd (1 + k) (0 : Fin 1) := by
      rw [show (Fin.natAdd 1 (Fin.last k) : Fin (1 + k + 1)) = Fin.natAdd (1 + k) (0 : Fin 1) from
        Fin.ext rfl, finAddFlip_apply_natAdd]
    simp only [Function.comp_apply, e]
    rw [show (Fin.last k) = Fin.natAdd k (0 : Fin 1) from rfl, Fin.append_right]
    have : (Fin.cast hk (Fin.castAdd (1 + k) (0 : Fin 1)) : Fin (2 + k)) = Fin.castAdd k (0 : Fin 2) :=
      Fin.ext rfl
    rw [this, Fin.append_left]
  · have e : (finAddFlip : Fin (1 + k + 1) ≃ Fin (1 + (1 + k))) (Fin.natAdd 1 (Fin.castSucc j)) =
        Fin.natAdd 1 (⟨1 + j.val, by omega⟩ : Fin (1 + k)) := by
      rw [show (Fin.natAdd 1 (Fin.castSucc j) : Fin (1 + k + 1)) =
        Fin.castAdd 1 (⟨1 + j.val, by omega⟩ : Fin (1 + k)) from Fin.ext rfl, finAddFlip_apply_castAdd]
    simp only [Function.comp_apply, e]
    rw [show (Fin.castSucc j : Fin (k + 1)) = Fin.castAdd 1 j from rfl, Fin.append_left]
    have : (Fin.cast hk (Fin.natAdd 1 (⟨1 + j.val, by omega⟩ : Fin (1 + k))) : Fin (2 + k)) =
        Fin.natAdd 2 j := by
      ext; simp; omega
    rw [this, Fin.append_right]

/-- The input port of the word channel at the reversed position `i.rev` reads `q 1`. -/
theorem wordPorts_in {k : ℕ} (hk : 1 + (1 + k) = 2 + k) (q : Fin 2 → Fin n) (z : Fin k → Fin n)
    (i : Fin 1) :
    ((Fin.append q z ∘ Fin.cast hk) ∘ (finAddFlip : Fin (1 + k + 1) ≃ Fin (1 + (1 + k))))
      (Fin.castAdd (k + 1) i.rev) = q 1 := by
  have e : (finAddFlip : Fin (1 + k + 1) ≃ Fin (1 + (1 + k))) (Fin.castAdd (k + 1) i.rev) =
      Fin.natAdd 1 (⟨0, by omega⟩ : Fin (1 + k)) := by
    rw [show (Fin.castAdd (k + 1) i.rev : Fin (1 + k + 1)) =
      Fin.castAdd 1 (⟨0, by omega⟩ : Fin (1 + k)) from Fin.ext (by simp),
      finAddFlip_apply_castAdd]
  simp only [Function.comp_apply, e]
  have : (Fin.cast hk (Fin.natAdd 1 (⟨0, by omega⟩ : Fin (1 + k))) : Fin (2 + k)) =
      Fin.castAdd k (1 : Fin 2) := Fin.ext rfl
  rw [this, Fin.append_left]

/-- A placed table read at its ports. -/
theorem placed_apply {a b : ℕ} {A : Matrix (Fin b → Fin n) (Fin a → Fin n) ℂ} (F : PR A)
    (u : Fin b → Fin n) (v : Fin a → Fin n) : F.table u v = F.scale * A u v := by
  have h := congrArg (fun M : Matrix (Fin b → Fin n) (Fin a → Fin n) ℂ => M u v) F.read
  exact h

/-- The flat ports of a word followed by a strand. -/
theorem rectOf_word_apply {Z : Word Unit} (M : Matrix (Index (fun _ : Unit => n) (.tensor Z Ast))
    (Index (fun _ : Unit => n) Ast) ℂ) (z : Fin (wlen Z) → Fin n) (y x : Fin n) :
    rectOf n M (Fin.append z (fun _ : Fin 1 => y)) (fun _ => x) = M ((flat n Z).symm z, y) x := by
  have e : (flat n (.tensor Z Ast)).symm (Fin.append z (fun _ : Fin 1 => y)) = ((flat n Z).symm z, y) :=
    (Equiv.symm_apply_eq _).2 (by
      show Fin.append z _ = Fin.append (flat n Z ((flat n Z).symm z)) ((Equiv.funUnique (Fin 1) (Fin n)).symm y)
      rw [Equiv.apply_symm_apply]
      rfl)
  have e2 : (flat n Ast).symm (fun _ : Fin 1 => x) = x := rfl
  exact congrArg₂ (fun a b => M a b) e e2

/-- **The channel of the passage of a state of any word is placed**: glue the placed passage with
its conjugate along the contiguous arc of the word. -/
def wordChannelPlace {Z : Word Unit}
    (c : Index (fun _ : Unit => n) Z × Fin n → Fin n × Index (fun _ : Unit => n) Z → ℂ)
    (t : Index (fun _ : Unit => n) Z → ℂ)
    (F : PR (rectOf n (X := Ast) (Y := .tensor Z Ast) (Matrix.of (cableW c t))))
    (G : PR ((rectOf n (X := Ast) (Y := .tensor Z Ast) (Matrix.of (cableW c t))).map star)) :
    PR ((cableChannel c t).submatrix (finTwoArrowEquiv (Fin n)) (finTwoArrowEquiv (Fin n))) := by
  have hk : 1 + (1 + wlen Z) = 2 + wlen Z := by omega
  let first := ordinaryRectangularTensor (a := 1) (b := wlen Z + 1) F.table
  let second := ordinaryRectangularTensor (a := 1) (b := wlen Z + 1) G.table
  let front (p : Fin (2 + wlen Z) → Fin n) :=
    first ((p ∘ Fin.cast hk) ∘ (finAddFlip : Fin (1 + wlen Z + 1) ≃ Fin (1 + (1 + wlen Z))))
  let back (p : Fin (2 + wlen Z) → Fin n) :=
    second ((p ∘ Fin.cast hk) ∘ (finAddFlip : Fin (1 + wlen Z + 1) ≃ Fin (1 + (1 + wlen Z))))
  have frontActual : front ∈ Lib.values (2 + wlen Z) :=
    Lib.cast hk (Lib.rotateBlocks (a := 1 + wlen Z) (b := 1) F.actual)
  have backActual : back ∈ Lib.values (2 + wlen Z) :=
    Lib.cast hk (Lib.rotateBlocks (a := 1 + wlen Z) (b := 1) G.actual)
  let glued := boundarySeamContraction (a := 2) (b := wlen Z) (c := 2) front back
  have gluedActual : glued ∈ Lib.values 4 :=
    Lib.joinSeam (a := 2) (b := wlen Z) (c := 2) frontActual backActual
  let result (p : Fin 4 → Fin n) :=
    glued ((p ∘ (finAddFlip : Fin (1 + 3) ≃ Fin (3 + 1))) ∘ Fin.rev)
  have actual : result ∈ Lib.values 4 :=
    Lib.rotateBlocks (a := 1) (b := 3) (Lib.reflect gluedActual)
  refine ⟨ordinaryRectangularTable (a := 2) (b := 2) result,
    Lib.rectangular_of_boundary (a := 2) (b := 2) result actual,
    F.scale * G.scale, mul_ne_zero F.nonzero G.nonzero, ?_⟩
  ext y x
  let p := (operatorContour x y ∘ (finAddFlip : Fin (1 + 3) ≃ Fin (3 + 1))) ∘ Fin.rev
  change glued p = (F.scale * G.scale) * cableChannel c t (y 0, y 1) (x 0, x 1)
  have qf : (fun i : Fin 2 => p (Fin.castAdd 2 i)) = ![y 0, x 0] := by
    funext i; fin_cases i <;> rfl
  have qb : (fun i : Fin 2 => p (Fin.natAdd 2 i.rev)) = ![y 1, x 1] := by
    funext i; fin_cases i <;> rfl
  have hfront : ∀ (q : Fin 2 → Fin n) (z : Fin (wlen Z) → Fin n),
      front (Fin.append q z) = F.scale * cableW c t ((flat n Z).symm z, q 0) (q 1) := by
    intro q z
    calc front (Fin.append q z) = F.table (Fin.append z (fun _ : Fin 1 => q 0)) (fun _ => q 1) := by
          show F.table _ _ = _
          congr 1
          · funext j; exact wordPorts_out hk q z j
          · funext i; exact wordPorts_in hk q z i
      _ = F.scale * rectOf n (X := Ast) (Y := .tensor Z Ast) (Matrix.of (cableW c t))
            (Fin.append z (fun _ : Fin 1 => q 0)) (fun _ => q 1) := placed_apply F _ _
      _ = _ := congrArg _ (rectOf_word_apply _ z (q 0) (q 1))
  have hback : ∀ (q : Fin 2 → Fin n) (z : Fin (wlen Z) → Fin n),
      back (Fin.append q z) = G.scale * star (cableW c t ((flat n Z).symm z, q 0) (q 1)) := by
    intro q z
    calc back (Fin.append q z) = G.table (Fin.append z (fun _ : Fin 1 => q 0)) (fun _ => q 1) := by
          show G.table _ _ = _
          congr 1
          · funext j; exact wordPorts_out hk q z j
          · funext i; exact wordPorts_in hk q z i
      _ = G.scale * star (rectOf n (X := Ast) (Y := .tensor Z Ast) (Matrix.of (cableW c t))
            (Fin.append z (fun _ : Fin 1 => q 0)) (fun _ => q 1)) := placed_apply G _ _
      _ = _ := congrArg (fun w => G.scale * star w) (rectOf_word_apply _ z (q 0) (q 1))
  have summand (z : Fin (wlen Z) → Fin n) :
      front (Fin.append (fun i => p (Fin.castAdd 2 i)) z) *
        back (Fin.append (fun i : Fin 2 => p (Fin.natAdd 2 i.rev)) z) =
        (F.scale * G.scale) *
          (cableW c t ((flat n Z).symm z, y 0) (x 0) *
            star (cableW c t ((flat n Z).symm z, y 1) (x 1))) := by
    rw [qf, qb, hfront, hback]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  change ∑ z : Fin (wlen Z) → Fin n, front (Fin.append (fun i => p (Fin.castAdd 2 i)) z) *
    back (Fin.append (fun i : Fin 2 => p (Fin.natAdd 2 i.rev)) z) = _
  simp_rw [summand]
  rw [← Finset.mul_sum, cableChannel_apply]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Fintype.sum_equiv (flat n Z).symm _ _ (fun _ => rfl)

end Gluing

section Expectation

variable {n : ℕ} {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)
local notation "Ast" => (Word.letter () : Word Unit)

end Expectation

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

end Lift

end SymPlGH.Evaluation.Ordinary
