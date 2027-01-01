module

public import SymPlGH.Evaluation.Odd.Fine.ChargedCable
public import SymPlGH.Problem.CurrentCodeMapBankTrace

/-!
# The padded cable of the initial reader (Lemma 15.16, the padding)

The proof of Lemma 15.16 for (o), with `C := Y ⊗ Yᵛ = End(Y)`, `k := dim Y` and
`R : D ⊗ C → C ⊗ D` the cable of `c` and of its genuine mate, and `R_(p_t)` the right multiplication by
`p_t` on `C`, and its padding (the ordinary passage of `D_L` through `Z_T`, actual by Lemma 15.16).

`FineCodeData.PaddedCable d i R p`: the cable `R : D ⊗ C → C ⊗ D` of the fine strand `i` through
`C = Y ⊗ Yᵛ` and the right multiplication by a state `p` on `C`, placed in the fine palette: a word for
`C` with an isometric chart and its wire, `R` in the bank from the strand followed by `C` to `C` followed
by the strand, and `rightMul p` in the bank of `C`.

A padded cable is the charged padded cable of `ChargedCable` at zero currents (`PaddedCable.toCharged`). It gives
the two bank facts `rays` and `front` of `FineCodeData.initialReader_of_bank`, and with them the initial reader:

* `PaddedCable.densityPlus_mem`: `P⁺ = R (1 ⊗ R_p) R^*` is in the bank on `C D` (series, parallel and
  adjoint of the cable, the wire of the strand and the state);
* `PaddedCable.rays`: `a⁺ = k⁻¹ Tr_C P⁺` is the closure of the strand `C` of `P⁺` between adjacent ends
  (the leading closure `currentCodeMapBank_traceFirst`), a bank member on the site, so its serial powers
  lie on finitely many rays;
* `FineCodeData.densityChannel_mem`: for every bank member `P` on `C ⊗ D`, the channel with the Kraus
  operators the `D`-blocks of `P` is in the bank of the pair. Its Choi matrix, with the pair read in the
  opposite order, is the closure of `C` in `B B^*`, where `B = (P ⊗ 1)(1 ⊗ cup)` is `P` with its input on
  the strand bent up by the cup of the strand beside the wire of `C`; the quarter turn and the half turn of
  the pair give the channel. No Hermitian or projection property of `P` is used;
* `PaddedCable.front`: the density channel of `P⁺` is in the bank of the pair;
* `FineCodeData.initialReader_of_paddedCable`: the initial reader of Lemma 15.16, from a padded
  cable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.Evaluation.Odd.Detectors.Density SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

/-- **The padded cable of a fine strand** (the proof of Lemma 15.16 and its padding): a word for
`C = Y ⊗ Yᵛ` with an isometric chart and its wire, the cable `R : D ⊗ C → C ⊗ D` in the bank of the
fine palette, and the right multiplication by the state `p` on `C` in the bank of `C`. -/
structure PaddedCable (d : FineCodeData X CR CL) (i : Bool) {υ : Type} [Fintype υ] [DecidableEq υ]
    (R : Matrix ((υ × υ) × FineProbeLabel S T i) (FineProbeLabel S T i × (υ × υ)) ℂ)
    (p : Matrix υ υ ℂ) where
  /-- The length of the word of `C`. -/
  length : ℕ
  /-- The word of `C`. -/
  word : Fin length → Bool
  /-- The chart of `C`. -/
  chart : Matrix (Fin length → Fin q ⊕ Fin q) (υ × υ) ℂ
  isometry : chartᴴ * chart = 1
  wire : (1 : Matrix (υ × υ) (υ × υ) ℂ) ∈ X.palette.currentCodeMapBank word word 0 0 chart chart
  /-- The cable of the strand through `C`, from the strand followed by `C` to `C` followed by the
  strand. -/
  cable : R ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore i) word)
    (Fin.append word (fun _ : Fin 1 => d.F.shore i)) 0 0 (orderedProductChart (d.F.chart i) chart)
    (orderedProductChart chart (d.F.chart i))
  /-- The right multiplication by the state on `C`. -/
  state : rightMul p ∈ X.palette.currentCodeMapBank word word 0 0 chart chart

namespace PaddedCable

variable {d : FineCodeData X CR CL} {i : Bool} {υ : Type} [Fintype υ] [DecidableEq υ]
  {R : Matrix ((υ × υ) × FineProbeLabel S T i) (FineProbeLabel S T i × (υ × υ)) ℂ} {p : Matrix υ υ ℂ}

/-- **A padded cable is a charged padded cable at zero currents.** -/
def toCharged (c : d.PaddedCable i R p) : d.ChargedPaddedCable i R p where
  length := c.length
  word := c.word
  current := 0
  chart := c.chart
  isometry := c.isometry
  wire := c.wire
  cable := by rw [currents_append_zero, currents_append_zero]; exact c.cable
  state := c.state

/-- **`P⁺ = R (1 ⊗ R_p) R^*` is in the bank on `C` followed by the strand** (Lemma 15.16, Step 1): the
adjoint of the cable, the state beside the wire of the strand, and the cable, in series. -/
theorem densityPlus_mem (c : d.PaddedCable i R p) :
    densityPlus R p ∈ X.palette.currentCodeMapBank (Fin.append c.word (fun _ : Fin 1 => d.F.shore i))
      (Fin.append c.word (fun _ : Fin 1 => d.F.shore i)) 0 0
      (orderedProductChart c.chart (d.F.chart i)) (orderedProductChart c.chart (d.F.chart i)) := by
  have h := c.toCharged.densityPlus_mem
  rwa [show c.toCharged.current = 0 from rfl, currents_append_zero] at h

/-- **The powers of `a⁺` lie on finitely many rays** (the proof of Lemma 15.16, the same argument for
`P⁺`): `a⁺ = k⁻¹ Tr_C P⁺` closes the strand `C` of `P⁺` between adjacent ends, a bank member on the
site of the strand, so its serial powers are read at one fixed boundary. -/
theorem rays [Nonempty υ] (c : d.PaddedCable i R p) : FinitePowerRays (aMinus (oppositeCable R) p) :=
  c.toCharged.rays

/-- **The density channel of `P⁺` is in the bank of the pair** (Lemma 15.16, Step 1). -/
theorem front [Nonempty υ] (c : d.PaddedCable i R p) :
    normalizedGramChannel (densityKraus (densityPlus R p)) (Fintype.card υ) ∈
      X.palette.currentCodeMapBank (neutralChannelWord (d.F.shore i)) (neutralChannelWord (d.F.shore i)) 0 0
        (orderedProductChart (d.F.chart i) (d.F.chart i)) (orderedProductChart (d.F.chart i) (d.F.chart i)) :=
  c.toCharged.front

end PaddedCable

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
