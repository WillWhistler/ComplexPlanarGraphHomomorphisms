module

public import SymPlGH.Paper.Section14PlusHidTurnMapParts

/-!
# The pair indices of the coordinates of the disc of the root (Lemma 14.36, Lemma 14.55 (b))

The pair index of a coordinate of the closed text `D` of the disc of the root, at the closed text `T` of the expansion,
through a bridge `B` from `T` to `D` (`plusHidTau`): at the coordinate of a variable `v` of `D` read off the variable `v'`
of `T` (`B.κ v = some v'`) the odd index `2 v' + 1`; at a turn coordinate the even index `2 m` of the turn index `m`
of `T` given there (`turnT`); none elsewhere.

* `plusHidTau_var`, `plusHidTau_turn`, `plusHidTau_other`: the three cases;
* `plusHidTau_var_eq_coord`: at a variable, the pair index is that of the coordinate of `T` read there (`B.coord`,
  `plusPairIdx`), when the coordinates of the variables are carried (`VarCoords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

variable {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}
  {hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT)}
  {hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)}

/-- **The pair index of a coordinate of `D`**: `2 v' + 1` at the coordinate of a variable of `D` read off the variable
`v'` of `T`, `2 m` at a turn coordinate of `D` with the turn index `m` of `T` given by `turnT`, none elsewhere. -/
def plusHidTau (B : PlusTextBridge hT hD) (turnT : ℕ → Option ℕ) (j : ℕ) : Option ℕ :=
  if h : j ∈ psD then (B.κ ⟨psD.idxOf j, List.idxOf_lt_length_iff.mpr h⟩).map fun v : Fin psT.length => 2 * (v : ℕ) + 1
  else if j ∈ wordCoords wsD (plusX X R ex) (plusWp X R ex wsD) cD then (turnT j).map fun m => 2 * m else none

variable (B : PlusTextBridge hT hD) (turnT : ℕ → Option ℕ)

/-- At the coordinate of the variable `v` of `D`, the pair index is the odd index of the variable of `T` read there. -/
theorem plusHidTau_var (v : Fin psD.length) :
    plusHidTau B turnT (psD.get v) = (B.κ v).map fun v' : Fin psT.length => 2 * (v' : ℕ) + 1 := by
  have hmem : psD.get v ∈ psD := List.get_mem _ _
  have hnd : psD.Nodup := (CExpr.expandVars_spec _ _ _ hD).1.imp ne_of_lt
  have hidx : psD.idxOf (psD.get v) = v := by
    rw [List.get_eq_getElem]
    exact hnd.idxOf_getElem _ _
  have e : ∀ h, (⟨psD.idxOf (psD.get v), h⟩ : Fin psD.length) = v := fun _ => Fin.ext hidx
  unfold plusHidTau
  rw [dite_eq_left hmem, e]

/-- At a turn coordinate of `D`, the pair index is the even index of the turn index given there. -/
theorem plusHidTau_turn {j : ℕ} (hw : j ∈ wordCoords wsD (plusX X R ex) (plusWp X R ex wsD) cD) :
    plusHidTau B turnT j = (turnT j).map fun m => 2 * m := by
  have hnv : j ∉ psD := fun hp => by
    have hnw : j ∉ wordCoords wsD (plusX X R ex) (plusWp X R ex wsD) cD := fun hw' =>
      disjoint_vars_wordCoords wsD (fun J hJ _ _ h' q hq => readSlots_lt _ q (by
        have e : plusWp X R ex wsD J = readSlots _ :=
          turnCoords_eq_readSlots (fun _ => rfl) (fun a => readSlots_letterCupOf _ _ a) J hJ h'
        rwa [e] at hq)) cD hD j hp hw'
    exact hnw hw
  unfold plusHidTau
  rw [dite_eq_right hnv, ite_eq_left hw]

/-- Elsewhere there is no pair index. -/
theorem plusHidTau_other {j : ℕ} (hp : j ∉ psD) (hw : j ∉ wordCoords wsD (plusX X R ex) (plusWp X R ex wsD) cD) :
    plusHidTau B turnT j = none := by
  unfold plusHidTau
  rw [dite_eq_right hp, ite_eq_right hw]

/-- **At a variable, the pair index is that of the coordinate of `T` read there** (`B.coord`, `plusPairIdx`), when the
coordinates of the variables are carried (`VarCoords`). -/
theorem plusHidTau_var_eq_coord (hvc : B.VarCoords) (wcT : List ℕ) (v : Fin psD.length) (v' : Fin psT.length)
    (hv : B.κ v = some v') :
    plusHidTau B turnT (psD.get v) = (B.coord (psD.get v)).bind (plusPairIdx psT wcT) := by
  have hnd : psT.Nodup := (CExpr.expandVars_spec _ _ _ hT).1.imp ne_of_lt
  rw [plusHidTau_var, hv, hvc v v' hv, Option.map_some, Option.bind_some,
    plusPairIdx_var (List.get_mem _ _), List.get_eq_getElem, hnd.idxOf_getElem]

end SymPlGH.Paper.Section14Record
