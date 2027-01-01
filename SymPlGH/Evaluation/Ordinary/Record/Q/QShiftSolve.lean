module

public import SymPlGH.Evaluation.Ordinary.Record.QXPaths
public import SymPlGH.Evaluation.Ordinary.Record.Q.QShiftPrint

/-!
# The offsets of the occurrences from the printed bit data

See
Lemma 17.27. The
offsets are a potential of the fixed offsets of the sector slots along the paths, with the fixed twists of the
endpoints. In printed bit data the sector slots of the occurrences are their port variables carrying an offset
(`offF`), and an occurrence whose code fixes its twist carries it (`pinF`); a potential is a solution of one affine
equation over `ZMod 2` per slot (the variable of the slot plus the variable of the occurrence is the offset of the
slot, `slotRows`) and per fixed twist (the variable of the occurrence is the twist, `pinRows`). The solver of the bit
equations returns one (`potSolve`): a solution is a potential (`xPot_of_potSolve`) with the fixed twists
(`pin_of_potSolve`), and when the solver returns none there is no potential with the fixed twists
(`noPot_of_potSolve`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.Pfaffian
open scoped BigOperators

variable {Oc : Type} (offF : Oc → List (Option (Fin 2))) (pinF : Oc → Option (Fin 2))

/-- **The equations of the sector slots of printed bit data**: for every occurrence `j` and every port variable `v` of
it carrying an offset `f`, the variable `v` plus the variable of the occurrence is `f`. -/
def slotRows (sk : QSkel Oc) : List BoolParityRow :=
  (sk.2.mapIdx fun j oi => (oi.2.zip (offF oi.1)).filterMap fun vf => vf.2.map fun f =>
    (scatter (sk.1 + sk.2.length) [vf.1, sk.1 + j] [true, true], decide (f = 1))).flatten

/-- **The equations of the fixed endpoint twists** (Lemma 17.27, Clifford summands): for every occurrence `j` whose
code fixes the twist `f`, the variable of the occurrence is `f`. -/
def pinRows (sk : QSkel Oc) : List BoolParityRow :=
  (sk.2.mapIdx fun j oi => (pinF oi.1).map fun f => (scatter (sk.1 + sk.2.length) [sk.1 + j] [true], decide (f = 1))
    ).filterMap id

/-- **The equations of a potential of printed bit data**: those of the sector slots and of the fixed twists. -/
def potRows (sk : QSkel Oc) : List BoolParityRow := slotRows offF sk ++ pinRows pinF sk

/-- **The offsets of the occurrences of printed bit data**: from a solution of the equations of a potential, the values
of the variables of the occurrences; none when there is no solution. -/
def potSolve (sk : QSkel Oc) : Option (List (Fin 2)) :=
  (qBitSolveProgram.run (sk.1 + sk.2.length, potRows offF pinF sk)).map fun vals =>
    (vals.drop sk.1).map fun b => if b then 1 else 0

/-- The potential rows have the width of the skeleton. -/
theorem potRows_width (sk : QSkel Oc) : ∀ row ∈ potRows offF pinF sk, row.1.length = sk.1 + sk.2.length := by
  intro row hrow
  rcases List.mem_append.1 hrow with hrow | hrow
  · simp only [slotRows, List.mem_flatten, List.mem_mapIdx] at hrow
    obtain ⟨_, ⟨j, hj, rfl⟩, hm⟩ := hrow
    obtain ⟨vf, -, hvf⟩ := List.mem_filterMap.1 hm
    obtain ⟨f, -, rfl⟩ := Option.map_eq_some_iff.1 hvf
    exact length_scatter _ _
  · simp only [pinRows, List.mem_filterMap, List.mem_mapIdx, id] at hrow
    obtain ⟨_, ⟨j, hj, rfl⟩, hm⟩ := hrow
    obtain ⟨f, -, rfl⟩ := Option.map_eq_some_iff.1 hm
    exact length_scatter _ _

/-- Each flagged slot gives a potential row. -/
theorem mem_potRows (sk : QSkel Oc) (j : ℕ) (hj : j < sk.2.length) (v : ℕ) (f : Fin 2)
    (h : (v, some f) ∈ sk.2[j].2.zip (offF sk.2[j].1)) :
    (scatter (sk.1 + sk.2.length) [v, sk.1 + j] [true, true], decide (f = 1)) ∈ potRows offF pinF sk := by
  refine List.mem_append_left _ ?_
  simp only [slotRows, List.mem_flatten, List.mem_mapIdx]
  exact ⟨_, ⟨j, hj, rfl⟩, List.mem_filterMap.2 ⟨_, h, rfl⟩⟩

/-- Each pinned occurrence gives a pin row. -/
theorem mem_pinRows (sk : QSkel Oc) (j : ℕ) (hj : j < sk.2.length) (f : Fin 2) (h : pinF sk.2[j].1 = some f) :
    (scatter (sk.1 + sk.2.length) [sk.1 + j] [true], decide (f = 1)) ∈ potRows offF pinF sk := by
  refine List.mem_append_right _ ?_
  simp only [pinRows, List.mem_filterMap, List.mem_mapIdx, id]
  exact ⟨_, ⟨j, hj, rfl⟩, by rw [h]; rfl⟩

/-- A pin row holds iff the variable has the pinned value. -/
theorem rowHolds_pin {w : ℕ} (i : ℕ) (f : Fin 2) (x : Fin w → ZMod 2) :
    RowHolds w (scatter w [i] [true], decide (f = 1)) x ↔ varVal x (some i) = boolToF2 (decide (f = 1)) := by
  refine (rowHolds_scatter [i] ([true], decide (f = 1)) x).trans ?_
  simp [listDot, boolToF2]

/-- A potential row holds iff the two variables differ by the flag. -/
theorem rowHolds_pot {w : ℕ} (v i : ℕ) (f : Fin 2) (x : Fin w → ZMod 2) :
    RowHolds w (scatter w [v, i] [true, true], decide (f = 1)) x ↔
      varVal x (some v) + varVal x (some i) = boolToF2 (decide (f = 1)) := by
  refine (rowHolds_scatter [v, i] ([true, true], decide (f = 1)) x).trans ?_
  simp [listDot, boolToF2]

variable {n : ℕ} {nb : Fin n → ℕ} {A : Type} {inp out : A → List (Fin n)} {ocOf : A → Oc}
  {e : PExpr A inp out [] []} {offL : A → List (Option (Fin 2))}

/-- The skeleton entry of an occurrence is the occurrence code of its atom together with its port
    variables. -/
theorem qSkelOf_getElem (k : POcc e) :
    (qSkelOf nb ocOf e).2[(PExpr.occEquiv e k : ℕ)]'(by simp [qSkelOf]) =
      (ocOf (PExpr.atomOf e k), portIds nb e k) := by
  simp [qSkelOf]

/-- The port variables lie in range. -/
theorem portIds_lt (k : POcc e) (v : ℕ) (hv : v ∈ portIds nb e k) : v < 1 + PExpr.nOut nb e := by
  simp only [portIds, List.mem_map] at hv
  obtain ⟨l, -, rfl⟩ := hv
  exact (locI_closed_range nb e l).2

/-- A zipped port belongs to the port variables. -/
theorem mem_portIds_of_zip (k : POcc e) (v : ℕ) (f : Option (Fin 2))
    (h : (v, f) ∈ (portIds nb e k).zip (offL (PExpr.atomOf e k))) : v ∈ portIds nb e k :=
  (List.of_mem_zip h).1

/-- **A solution of the equations of a potential is a potential of the offsets.** -/
theorem xPot_of_potSolve (hoff : ∀ a, offF (ocOf a) = offL a) {cs : List (Fin 2)}
    (h : potSolve offF pinF (qSkelOf nb ocOf e) = some cs) : XPot nb e offL (occShift e cs) := by
  obtain ⟨vals, hvals, rfl⟩ := Option.map_eq_some_iff.1 h
  have hrow := qBitSolve_some _ _ (potRows_width offF pinF _) vals hvals
  set sk := qSkelOf nb ocOf e with hsk
  have hlen : sk.2.length = PExpr.occCount e := by simp [hsk, qSkelOf]
  have hsk1 : sk.1 = 1 + PExpr.nOut nb e := rfl
  have key : ∀ k v f, (v, some f) ∈ occSlots nb e offL k →
      varVal (bitVec (sk.1 + sk.2.length) vals) (some v) + boolToF2 (decide (occShift e ((vals.drop sk.1).map
        fun b => if b then (1 : Fin 2) else 0) k = 1)) = boolToF2 (decide (f = 1)) := by
    intro k v f hm
    have hj : (PExpr.occEquiv e k : ℕ) < sk.2.length := by rw [hlen]; exact (PExpr.occEquiv e k).isLt
    have hm' : (v, some f) ∈ sk.2[(PExpr.occEquiv e k : ℕ)].2.zip (offF sk.2[(PExpr.occEquiv e k : ℕ)].1) := by
      rw [show sk.2[(PExpr.occEquiv e k : ℕ)] = (ocOf (PExpr.atomOf e k), portIds nb e k) from qSkelOf_getElem k,
        hoff]
      exact hm
    have h1 := (rowHolds_pot _ _ f _).1 (hrow _ (mem_potRows offF pinF sk _ hj v f hm'))
    rw [← h1]
    congr 1
    have hlt : sk.1 + (PExpr.occEquiv e k : ℕ) < sk.1 + sk.2.length := by omega
    simp only [varVal, hlt, ↓reduceDIte, bitVec, occShift, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_drop]
    cases vals[sk.1 + (PExpr.occEquiv e k : ℕ)]? with
    | none => rfl
    | some b => cases b <;> rfl
  intro k k' v f f' hf hf'
  have e1 := key k v f hf
  have e2 := key k' v f' hf'
  have h4 : ∀ (X : ZMod 2) (a b g g' : Fin 2), X + boolToF2 (decide (a = 1)) = boolToF2 (decide (g = 1)) →
      X + boolToF2 (decide (b = 1)) = boolToF2 (decide (g' = 1)) → a + g = b + g' := by decide
  exact h4 _ _ _ _ _ e1 e2

/-- **A solution of the equations of a potential has the fixed twists** at the occurrences whose codes fix them. -/
theorem pin_of_potSolve {pinL : A → Option (Fin 2)} (hpin : ∀ a, pinF (ocOf a) = pinL a) {cs : List (Fin 2)}
    (h : potSolve offF pinF (qSkelOf nb ocOf e) = some cs) (k : POcc e) (f : Fin 2)
    (hk : pinL (PExpr.atomOf e k) = some f) : occShift e cs k = f := by
  obtain ⟨vals, hvals, rfl⟩ := Option.map_eq_some_iff.1 h
  have hrow := qBitSolve_some _ _ (potRows_width offF pinF _) vals hvals
  set sk := qSkelOf nb ocOf e with hsk
  have hlen : sk.2.length = PExpr.occCount e := by simp [hsk, qSkelOf]
  have hj : (PExpr.occEquiv e k : ℕ) < sk.2.length := by rw [hlen]; exact (PExpr.occEquiv e k).isLt
  have hp : pinF sk.2[(PExpr.occEquiv e k : ℕ)].1 = some f := by
    rw [show sk.2[(PExpr.occEquiv e k : ℕ)] = (ocOf (PExpr.atomOf e k), portIds nb e k) from qSkelOf_getElem k,
      hpin]
    exact hk
  have h1 := (rowHolds_pin _ f _).1 (hrow _ (mem_pinRows offF pinF sk _ hj f hp))
  have hlt : sk.1 + (PExpr.occEquiv e k : ℕ) < sk.1 + sk.2.length := by omega
  simp only [varVal, hlt, ↓reduceDIte, bitVec, List.getD_eq_getElem?_getD] at h1
  simp only [occShift, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop]
  have key : ∀ (o : Option Bool) (g : Fin 2), boolToF2 (o.getD false) = boolToF2 (decide (g = 1)) →
      (o.map fun b => if b = true then (1 : Fin 2) else 0).getD 0 = g := by decide
  exact key _ f h1

open Classical in
/-- **Without a solution of the equations of a potential there is no potential of the offsets.** -/
theorem noPot_of_potSolve (hoff : ∀ a, offF (ocOf a) = offL a) {pinL : A → Option (Fin 2)}
    (hpin : ∀ a, pinF (ocOf a) = pinL a) (h : potSolve offF pinF (qSkelOf nb ocOf e) = none) :
    ∀ c, XPot nb e offL c → ¬ ∀ k f, pinL (PExpr.atomOf e k) = some f → c k = f := by
  intro c hc hcp
  set sk := qSkelOf nb ocOf e with hsk
  have hlen : sk.2.length = PExpr.occCount e := by simp [hsk, qSkelOf]
  have hsk1 : sk.1 = 1 + PExpr.nOut nb e := rfl
  have hnone : qBitSolveProgram.run (sk.1 + sk.2.length, potRows offF pinF sk) = none := by
    simpa [potSolve] using h
  let σ : ℕ → ZMod 2 := fun v => if hv : ∃ k f, (v, some f) ∈ occSlots nb e offL k then
    boolToF2 (decide (c hv.choose + hv.choose_spec.choose = 1)) else 0
  let x : Fin (sk.1 + sk.2.length) → ZMod 2 := fun i => if hi : (i : ℕ) < sk.1 then σ i else
    boolToF2 (decide (c ((PExpr.occEquiv e).symm ⟨i - sk.1, by have := i.isLt; omega⟩) = 1))
  refine qBitSolve_none _ _ (potRows_width offF pinF _) hnone x fun row hrow => ?_
  rcases List.mem_append.1 hrow with hrow | hrow
  swap
  · simp only [pinRows, List.mem_filterMap, List.mem_mapIdx, id] at hrow
    obtain ⟨_, ⟨j, hj, rfl⟩, hm⟩ := hrow
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 hm
    set k := (PExpr.occEquiv e).symm ⟨j, by rw [← hlen]; exact hj⟩ with hk
    have hkj : (PExpr.occEquiv e k : ℕ) = j := by simp [hk]
    have hpk : pinL (PExpr.atomOf e k) = some f := by
      have e1 := qSkelOf_getElem (nb := nb) (ocOf := ocOf) k
      simp only [hkj] at e1
      rw [e1, hpin] at hf
      exact hf
    rw [rowHolds_pin]
    have hjlt : sk.1 + j < sk.1 + sk.2.length := by omega
    have hxj : varVal x (some (sk.1 + j)) = boolToF2 (decide (c k = 1)) := by
      simp only [varVal, hjlt, ↓reduceDIte, x, show ¬ sk.1 + j < sk.1 by omega]
      congr 3
      simp [hk]
    rw [hxj, hcp k f hpk]
  simp only [slotRows, List.mem_flatten, List.mem_mapIdx] at hrow
  obtain ⟨_, ⟨j, hj, rfl⟩, hm⟩ := hrow
  obtain ⟨vf, hvf, hrow⟩ := List.mem_filterMap.1 hm
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 hrow
  obtain ⟨v, g⟩ := vf
  simp only at hf
  subst hf
  set k := (PExpr.occEquiv e).symm ⟨j, by rw [← hlen]; exact hj⟩ with hk
  have hkj : (PExpr.occEquiv e k : ℕ) = j := by simp [hk]
  have hsl : (v, some f) ∈ occSlots nb e offL k := by
    have e1 := qSkelOf_getElem (nb := nb) (ocOf := ocOf) k
    simp only [hkj] at e1
    rw [e1, hoff] at hvf
    exact hvf
  have hvlt : v < sk.1 := portIds_lt k v (mem_portIds_of_zip k v _ hsl)
  rw [rowHolds_pot]
  have hjlt : sk.1 + j < sk.1 + sk.2.length := by omega
  have hex : ∃ k f, (v, some f) ∈ occSlots nb e offL k := ⟨k, f, hsl⟩
  have hxv : varVal x (some v) = σ v := by
    simp only [varVal, show v < sk.1 + sk.2.length by omega, ↓reduceDIte, x, hvlt]
  have hxj : varVal x (some (sk.1 + j)) = boolToF2 (decide (c k = 1)) := by
    simp only [varVal, hjlt, ↓reduceDIte, x, show ¬ sk.1 + j < sk.1 by omega]
    congr 3
    simp [hk]
  rw [hxv, hxj]
  simp only [σ, hex, ↓reduceDIte]
  have hp := hc hex.choose k v hex.choose_spec.choose f hex.choose_spec.choose_spec hsl
  rw [hp]
  have h5 : ∀ a g : Fin 2, boolToF2 (decide (a + g = 1)) + boolToF2 (decide (a = 1)) = boolToF2 (decide (g = 1)) := by
    decide
  exact h5 _ _

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
