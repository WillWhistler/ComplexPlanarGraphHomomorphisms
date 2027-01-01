module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreLeftActual
public import SymPlGH.Problem.Marked.MarkedSourceTurn

/-!
# The seed of the wire as an exact member (Section 44)

See Section 44.

On the fine palette of a support pair the flat right field `f` of grade `-1` is a placed field, a state on the right
letter of current `1`; its conjugate is a state on the right letter of current `-1`, and the source `H` of the core turns
it into a state on the left letter of current `1` (`fineSeed_mem`). All three are exact members: the placement scale, the
conjugate scale and the scale `1` of the source turn are elements of the field.

* `placedState_mem_pin`, `sourceTurn_mem_pin`: a placed field read as a state, and the source turn, are members at the
  pin charts;
* `fineSeed_mem`: the state `H f̄` is a member of the fine palette at the pin chart of the left letter of current `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Generic

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **A placed field read as a state is a member** at the pin charts. -/
theorem placedState_mem_pin {s : Bool} {g : ZMod (R.shoreOrder s)} {table : UnmarkedUnary.Colour q q s → P.field.K}
    (A : PlacedUnaryField R s g table) (c : R.PortCurrent) (hc : R.CurrentNeutral s (A.gadget.portCurrent 0 - c)) :
    (Matrix.of fun y (_ : Unit) => P.field.complexEmbedding (table ⟨shoreColour s y, shoreSide_shoreColour s y⟩) :
        Mat (fun _ : Letter R => q) .empty (.letter (s, c))) ∈
      R.currentCodeMapBank (shores (.empty : Word (Letter R))) (shores (.letter (s, c)))
        (currents (.empty : Word (Letter R))) (currents (.letter (s, c))) (wordPinChart .empty)
        (wordPinChart (.letter (s, c))) := by
  refine mem_bank_of_readTable_read (stateOp A.gadget c hc) A.scaleLive ?_
  funext y x
  rw [readTable_stateOp]
  have r := A.read ⟨shoreColour s y, shoreSide_shoreColour s y⟩
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  change P.field.complexEmbedding (A.gadget.tensor (fun _ => (⟨shoreColour s y, shoreSide_shoreColour s y⟩ :
    UnmarkedUnary.Colour q q s).val)) = _
  rw [r, map_mul]

/-- **The source turn** `B(y, x)` from the right letter of current `-1` to the left letter of current `1` is a member at the
pin charts, with the scale one. -/
theorem sourceTurn_mem_pin {u o : R.PortCurrent} (hu : u.2 = -1) (ho : o.1 = 1) :
    (Matrix.of fun y x => P.field.complexEmbedding (P.block y x) :
        Mat (fun _ : Letter R => q) (.letter (true, u)) (.letter (false, o))) ∈
      R.currentCodeMapBank (shores (.letter (true, u))) (shores (.letter (false, o)))
        (currents (.letter (true, u))) (currents (.letter (false, o)))
        (wordPinChart (.letter (true, u))) (wordPinChart (.letter (false, o))) := by
  have hp : ∀ i : Fin 1, R.CurrentNeutral ((fun _ : Fin 1 => true) i) ((fun _ => u) i - (fun _ => -1) i) := by
    intro _
    change (u - -1).2 = 0
    rw [Prod.snd_sub, hu]
    change (-1 : ZMod R.rightOrder) - -1 = 0
    rw [sub_self]
  have ho' : ∀ i : Fin 1, R.CurrentNeutral ((fun _ : Fin 1 => false) i) ((fun _ => 1) i - (fun _ => o) i) := by
    intro _
    change ((1 : R.PortCurrent) - o).1 = 0
    rw [Prod.fst_sub, ho]
    change (1 : ZMod R.leftOrder) - 1 = 0
    rw [sub_self]
  let G : Op (.letter (true, u)) (.letter (false, o)) := retargetCurrents (markedSourceTurn R) hp ho'
  refine mem_bank_of_readTable_read G (t := 1) one_ne_zero ?_
  rw [map_one, one_smul]
  funext y x
  change P.field.complexEmbedding ((markedSourceTurn R).table (fun _ => Sum.inl y) (fun _ => Sum.inr x)) = _
  rw [markedSourceTurn_table]
  rfl

end Generic

section Fine

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} (X : SupportFinePalette H S T)

/-- The current `(0, 1)` of the right letter carrying the flat field. -/
abbrev fieldCurrent : X.palette.PortCurrent := (0, 1)

/-- **The source of the conjugate flat field is a member of the fine palette** (Lemma 15.16): the state
`H f̄` on the left letter of current `1`. -/
theorem fineSeed_mem :
    (Matrix.of fun y x => X.presentation.field.complexEmbedding (X.presentation.block y x)) *
        (Matrix.of fun y (_ : Unit) => star (X.presentation.field.complexEmbedding (X.fieldR y))) ∈
      X.palette.currentCodeMapBank (shores (.empty : Word (Letter X.palette)))
        (shores (.letter ((false, (1, 0)) : Letter X.palette)))
        (currents (.empty : Word (Letter X.palette))) (currents (.letter ((false, (1, 0)) : Letter X.palette)))
        (wordPinChart .empty) (wordPinChart (.letter ((false, (1, 0)) : Letter X.palette))) := by
  have neutral : X.palette.CurrentNeutral true (X.placedFieldR.gadget.portCurrent 0 - fieldCurrent X) := by
    change (X.placedFieldR.gadget.portCurrent 0 - fieldCurrent X).2 = 0
    have h := X.placedFieldR.compensated
    rw [ResidueBoundaryGadget.unaryCurrent_right] at h
    rw [Prod.snd_sub]
    change (X.placedFieldR.gadget.portCurrent 0).2 - 1 = 0
    generalize ((X.placedFieldR.gadget.portCurrent 0).2 : ZMod (X.palette.shoreOrder true)) = x at h ⊢
    have hx : x = 1 := neg_injective h
    rw [hx, sub_self]
  have hf := placedState_mem_pin X.placedFieldR (fieldCurrent X) neutral
  have hfb := X.palette.currentCodeMapBank_conjugate X.mirror X.conj X.keep X.edge X.left X.right hf
  have hH := sourceTurn_mem_pin (R := X.palette) (u := (0, -1)) (o := (1, 0)) rfl rfl
  have hb : (wordPinChart (.letter ((true, fieldCurrent X) : Letter X.palette))).map (starRingEnd ℂ) =
      wordPinChart (.letter ((true, (0, -1)) : Letter X.palette)) := by
    ext z y
    simp [wordPinChart, physicalPinChart, apply_ite (starRingEnd ℂ)]
    rfl
  have he : (wordPinChart (.empty : Word (Letter X.palette))).map (starRingEnd ℂ) = wordPinChart .empty := by
    ext z y
    exact map_one (starRingEnd ℂ)
  have hcur : -(currents (.letter ((true, fieldCurrent X) : Letter X.palette))) =
      currents (.letter ((true, (0, -1)) : Letter X.palette)) := by
    funext j
    change -((0, 1) : X.palette.PortCurrent) = (0, -1)
    simp
  have hcur0 : -(currents (.empty : Word (Letter X.palette))) = currents (.empty : Word (Letter X.palette)) := by
    funext j
    exact j.elim0
  rw [hb, he, hcur, hcur0] at hfb
  have hiso : (wordPinChart (.letter ((true, (0, -1)) : Letter X.palette)))ᴴ *
      wordPinChart (.letter ((true, (0, -1)) : Letter X.palette)) = 1 := wordPinChart_iso _
  have hs := X.palette.currentCodeMapBank_series (by convert hiso; all_goals rfl) hfb hH
  convert hs using 1
  ext y u
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
  rfl

end Fine

end SymPlGH.Evaluation.Odd.Record
