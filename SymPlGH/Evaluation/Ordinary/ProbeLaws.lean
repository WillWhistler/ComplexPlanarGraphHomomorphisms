module

public import SymPlGH.Evaluation.Ordinary.ProbePasses
public import SymPlGH.Evaluation.Ordinary.ClassEvenLineCharge
public import SymPlGH.Evaluation.Ordinary.ClassLineChargeDual

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transport laws of the placed states of an ordinary sheet

Lemma 17.8, with its code charges. For a placed
unit state of one strand (`letterState_probeLaws`) or of the even pair (`pairState_probeLaws`) in the
class library of an ordinary sheet, the blocks of its passage satisfy the transport laws: they
permute the code atoms and `W_y* W_z = Σ_a W_y* P_a W_z` lies in the code, both by maximality of the
code (the returns through the pinching are anchored expectations). So every such state moves the
aggregate probe by its transport (`letterState_probeMoves`, `pairState_probeMoves`); in particular
the even lines, the odd lines and the dual odd lines.
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The code atoms of an ordinary sheet. -/
abbrev liftAtoms (frt : OrdinaryFRT M) : CodeAtoms (Fin L.order) := codeAtomsOf (liftCodeModel L frt)

/-- **The transport laws of a placed unit state of the even pair.** -/
theorem pairState_probeLaws (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {t : Fin L.order × Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => t x : Matrix (Fin L.order × Fin L.order) Unit ℂ)))) :
    KrausProbeLaws (liftAtoms L frt) (cableBlock (wordCable (triangleDataOfLift L hdiag)
      (codePK (liftAtoms L frt)) pair) t) := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  have hstar : ∀ m f, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m :=
    fun _ _ hf => classLibrary_star L scale hf
  obtain ⟨F0⟩ := exists_placed_read_state (triangleDataOfLift L hdiag)
    (Matrix.of fun x _ => t x) L.order_pos hstar
    (unit_mem L) (wire_mem L) (copy_mem L) (four_mem L) hT
    (stateWDiagram (triangleDataOfLift L hdiag) (Matrix.of fun x _ => t x))
  have F := F0.congr (by rw [read_stateWDiagram])
  obtain ⟨FK⟩ := code_pk_place L (liftCodeModel L frt)
  have fin4 := pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos
    ((ordinaryFRT_map_iff M ι).mpr frt) 4
  have mR := returnPinch_mem (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
    hstar ht F FK fin4
  have kR := returnPinch_kraus_mem_code L hdiag (liftCodeModel L frt) ht mR
  refine ⟨stateBlock_unital _ ht, stateBlock_isometry _ ht, fun y z => ?_,
    stateCharge_spec_of_placed L hdiag scale frt ht hT⟩
  have e : (stateBlock (triangleDataOfLift L hdiag) t y)ᴴ *
      stateBlock (triangleDataOfLift L hdiag) t z =
      ∑ a, returnKraus (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt))
        t (y, (a, z)) := by
    simp only [returnKraus]
    rw [← Matrix.mul_sum, ← Finset.sum_mul, (codeAtomsOf (liftCodeModel L frt)).total,
      Matrix.one_mul]
  change (stateBlock (triangleDataOfLift L hdiag) t y)ᴴ *
      stateBlock (triangleDataOfLift L hdiag) t z ∈ _
  rw [e]
  exact Submodule.sum_mem _ fun a _ => kR (y, (a, z))

/-- **The transport laws of a placed unit state of one strand.** -/
theorem letterState_probeLaws (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {t : Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := .letter ())
        (Matrix.of fun x _ => t x : Matrix (Fin L.order) Unit ℂ)))) :
    KrausProbeLaws (liftAtoms L frt) (cableBlock (wordCable (triangleDataOfLift L hdiag)
      (codePK (liftAtoms L frt)) (.letter ())) t) := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  have hstar : ∀ m f, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m :=
    fun _ _ hf => classLibrary_star L scale hf
  let tv : Matrix (Fin L.order) Unit ℂ := Matrix.of fun x _ => t x
  obtain ⟨F0⟩ := exists_placed_read_wordState (triangleDataOfLift L hdiag) (.letter ()) tv
    L.order_pos hstar (unit_mem L) (wire_mem L) (copy_mem L) (four_mem L)
    hT (wordStateWDiagram (triangleDataOfLift L hdiag) (.letter ()) tv)
  have hcab : (wordCableS (triangleDataOfLift L hdiag) (.letter ()) tv (.letter ()) :
      Matrix (Index (fun _ : Unit => L.order) (.letter ()) × Fin L.order)
        (Fin L.order × Index (fun _ : Unit => L.order) (.letter ())) ℂ) =
      wordCable (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
        (.letter ()) :=
    wordCableS_eq _ _ _ _ (.letter ())
  have F := F0.congr (by rw [read_wordStateWDiagram, hcab]; rfl :
    rectOf L.order ((wordStateAlphabet (triangleDataOfLift L hdiag) (.letter ()) tv).read'
        (wordStateWDiagram (triangleDataOfLift L hdiag) (.letter ()) tv)) =
      rectOf L.order (X := .letter ()) (Y := .tensor (.letter ()) (.letter ()))
        (Matrix.of (cableW (wordCable (triangleDataOfLift L hdiag)
          (codePK (codeAtomsOf (liftCodeModel L frt))) (.letter ())) t)))
  have laws := wordCable_laws (triangleDataOfLift L hdiag)
    (codePK (codeAtomsOf (liftCodeModel L frt))) (.letter ())
  let P := letterChannelPlace _ t F (conjPlace hstar F)
  obtain ⟨FK⟩ := code_pk_place L (liftCodeModel L frt)
  have fin4 := pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos
    ((ordinaryFRT_map_iff M ι).mpr frt) 4
  obtain ⟨mR, _⟩ := cableReturns_mem laws (codeAtomsOf (liftCodeModel L frt)) hstar ht P FK fin4
  have kR := kraus_mem_code_of_member L (liftCodeModel L frt) _
    (cableReturn_forward laws _ ht) (cableReturn_backward laws _ ht) mR
  refine ⟨cableBlock_unital laws ht, cableBlock_isometry laws ht,
    fun y z => ?_, cableCharge_spec L scale frt laws ht P⟩
  have e : (cableBlock (wordCable (triangleDataOfLift L hdiag)
        (codePK (codeAtomsOf (liftCodeModel L frt))) (.letter ())) t y)ᴴ *
      cableBlock (wordCable (triangleDataOfLift L hdiag)
        (codePK (codeAtomsOf (liftCodeModel L frt))) (.letter ())) t z =
      ∑ a, cableReturnKraus (codeAtomsOf (liftCodeModel L frt)) (c := wordCable
        (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) (.letter ()))
        t (y, (a, z)) := by
    simp only [cableReturnKraus]
    rw [← Matrix.mul_sum, ← Finset.sum_mul, (codeAtomsOf (liftCodeModel L frt)).total,
      Matrix.one_mul]
  rw [e]
  exact Submodule.sum_mem _ fun a _ => kR (y, (a, z))

/-- The code of an ordinary sheet is transpose-closed. -/
theorem liftAtoms_transpose (frt : OrdinaryFRT M) (a : (liftAtoms L frt).A) :
    ((liftAtoms L frt).P a)ᵀ ∈ (liftAtoms L frt).code :=
  transpose_mem_code (liftCodeModel L frt) a

/-- **A placed unit state of one strand as a letter of a block**, moving the aggregate probe by its
transport. -/
def letterProbeLetter (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {t : Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := .letter ())
        (Matrix.of fun x _ => t x : Matrix (Fin L.order) Unit ℂ)))) :
    ProbeLetter (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (liftAtoms L frt) where
  word := .letter ()
  state := t
  transport := probeTransportₗ (wordCable (triangleDataOfLift L hdiag)
    (codePK (liftAtoms L frt)) (.letter ())) t
  moves := probeMoves_of_laws (liftAtoms_transpose L frt) (.letter ()) ht
    (letterState_probeLaws L hdiag scale frt ht hT)
  mem _ hX := probeTransport_mem (letterState_probeLaws L hdiag scale frt ht hT)
    (liftAtoms_transpose L frt) hX

/-- **A placed unit state of the even pair as a letter of a block.** -/
def pairProbeLetter (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {t : Fin L.order × Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => t x : Matrix (Fin L.order × Fin L.order) Unit ℂ)))) :
    ProbeLetter (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (liftAtoms L frt) where
  word := pair
  state := t
  transport := probeTransportₗ (wordCable (triangleDataOfLift L hdiag)
    (codePK (liftAtoms L frt)) pair) t
  moves := probeMoves_of_laws (liftAtoms_transpose L frt) pair ht
    (pairState_probeLaws L hdiag scale frt ht hT)
  mem _ hX := probeTransport_mem (pairState_probeLaws L hdiag scale frt ht hT)
    (liftAtoms_transpose L frt) hX

end SymPlGH.Evaluation.Ordinary
