module

public import SymPlGH.Even.Direct.Lifted.LiftedElimReads
public import SymPlGH.Even.Direct.Lifted.LiftedLiveFinal

/-!
# The readings of the variables at the lifts and their oracle readings

Lemma 14.34, read at the lifts. A reading of the
variables at the lifts (`VarReadsL`) whose reader variables read slots of their letters is in range
(`readsRange_of_varReadsL`); when its occurrence variables read one value per leaf, two readings agree there
(`varReadsL_occ`). A carried position at the lifts (`VarCarriedL`) depends only on the slot of its variable
(`varCarriedL_congr`). When every carried variable has one value read at its lift at which all positions carried at it
hold, the reading with these values at the carried variables, the others kept, is an oracle reading
(`exists_oracleReadingL`). Admissible values kept by moving one frame by a label stay so at the frames shifted by a
base (`admShift_update`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section Readings

variable {R₀ : RecordDatum L} {H : Type} [Group H] (outP : CExpr R₀.signature → H) {M : Type} {d : ℕ}
  {B : H → Option (Fin R₀.letters) → M → Fin d → Prop}
  {C : H → Option (Fin R₀.letters) → ℕ → (ℕ × ℕ × Bool) → M → Prop}

/-- Every variable has a lift. -/
theorem getElem?_varLiftsL_isSome (ρ : H) (c : CExpr R₀.signature) {i : ℕ} (hi : i < nVars c) :
    ∃ l, (varLiftsL outP ρ c)[i]? = some l :=
  ⟨_, List.getElem?_eq_getElem (by rw [length_varLiftsL]; exact hi)⟩

/-- **A reading at the lifts whose reader variables read slots of their letters is in range.** -/
theorem readsRange_of_varReadsL (hB : ∀ l a m v, B l (some a) m v → v.val < R₀.readerCount a) {ρ : H}
    {leaf : ℕ → M} {c : CExpr R₀.signature} {y : List (Fin d)} (h : VarReadsL outP B ρ leaf c y) :
    ReadsRange c y := by
  refine ⟨h.1, fun i a hk => ?_⟩
  have hi : i < nVars c := (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨l, hl⟩ := getElem?_varLiftsL_isSome outP ρ c hi
  obtain ⟨v, hy⟩ : ∃ v, y[i]? = some v := ⟨_, List.getElem?_eq_getElem (by rw [h.1]; exact hi)⟩
  rw [hy]
  exact hB l a (leaf i) _ (h.2 i (some a) l _ hk hl hy)

/-- **Two readings at the lifts agree at the occurrence variables** when these read one value per leaf. -/
theorem varReadsL_occ (hB : ∀ l m v v', B l none m v → B l none m v' → v = v') {ρ : H} {leaf : ℕ → M}
    {c : CExpr R₀.signature} {y y' : List (Fin d)} (h : VarReadsL outP B ρ leaf c y)
    (h' : VarReadsL outP B ρ leaf c y') (i : ℕ) (hk : (CExpr.varKinds c)[i]? = some none) : y[i]? = y'[i]? := by
  have hi : i < nVars c := (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨l, hl⟩ := getElem?_varLiftsL_isSome outP ρ c hi
  obtain ⟨v, hy⟩ : ∃ v, y[i]? = some v := ⟨_, List.getElem?_eq_getElem (by rw [h.1]; exact hi)⟩
  obtain ⟨v', hy'⟩ : ∃ v, y'[i]? = some v := ⟨_, List.getElem?_eq_getElem (by rw [h'.1]; exact hi)⟩
  rw [hy, hy', hB l (leaf i) _ _ (h.2 i none l _ hk hl hy) (h'.2 i none l _ hk hl hy')]

/-- **A carried position at the lifts depends only on the slot of its variable.** -/
theorem varCarriedL_congr {ρ : H} {c : CExpr R₀.signature} {y y' : List (Fin d)} {t : ℕ × ℕ × Bool} {i : ℕ} {g : M}
    (hs : slotVal y i = slotVal y' i) (h : VarCarriedL outP C ρ c y t i g) : VarCarriedL outP C ρ c y' t i g := by
  obtain ⟨k, l, hk, hl, hC⟩ := h
  exact ⟨k, l, hk, hl, hs ▸ hC⟩

/-- **The oracle reading at the lifts**: when every carried variable has one value, read at its lift, at which all the
positions carried at it hold, the reading taking these values at the carried variables and keeping the others reads
the variables and carries every position. -/
theorem exists_oracleReadingL {ρ : H} {leaf : ℕ → M} {c : CExpr R₀.signature} {y : List (Fin d)}
    (E : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) (ev : AccTerm → M) (hlt : ∀ e ∈ E, e.2.2 < nVars c)
    (hsl : ∀ e ∈ E, ∃ v : Fin d, ∀ k l, (CExpr.varKinds c)[e.2.2]? = some k → (varLiftsL outP ρ c)[e.2.2]? = some l →
      B l k (leaf e.2.2) v ∧ ∀ e' ∈ E, e'.2.2 = e.2.2 → C l k v.val e'.2.1 (ev e'.1))
    (h : VarReadsL outP B ρ leaf c y) :
    ∃ y₀ : List (Fin d), VarReadsL outP B ρ leaf c y₀ ∧ (∀ e ∈ E, VarCarriedL outP C ρ c y₀ e.2.1 e.2.2 (ev e.1)) ∧
      ∀ i, (∀ e ∈ E, e.2.2 ≠ i) → y₀[i]? = y[i]? := by
  classical
  let Good : ℕ → Fin d → Prop := fun i v => ∀ k l, (CExpr.varKinds c)[i]? = some k →
    (varLiftsL outP ρ c)[i]? = some l → B l k (leaf i) v ∧ ∀ e' ∈ E, e'.2.2 = i → C l k v.val e'.2.1 (ev e'.1)
  let val : ℕ → Fin d → Fin d := fun i v =>
    if h : (∃ e ∈ E, e.2.2 = i) ∧ ∃ v', Good i v' then Classical.choose h.2 else v
  have hgood : ∀ i, (∃ e ∈ E, e.2.2 = i) → ∃ v', Good i v' := by
    rintro _ ⟨e, he, rfl⟩
    exact hsl e he
  have hval : ∀ i v, (∃ e ∈ E, e.2.2 = i) → ∃ e ∈ E, e.2.2 = i ∧ Good i (val i v) := by
    intro i v hE
    have h : (∃ e ∈ E, e.2.2 = i) ∧ ∃ v', Good i v' := ⟨hE, hgood i hE⟩
    obtain ⟨e, he, hei⟩ := hE
    refine ⟨e, he, hei, ?_⟩
    simp only [val, h]
    exact Classical.choose_spec h.2
  have hkeep : ∀ i v, ¬ (∃ e ∈ E, e.2.2 = i) → val i v = v := fun i v hE => by
    have h : ¬ ((∃ e ∈ E, e.2.2 = i) ∧ ∃ v', Good i v') := fun h => hE h.1
    simp only [val, h, dite_false]
  refine ⟨y.mapIdx val, ⟨by rw [List.length_mapIdx, h.1], fun i k l v hk hl hv => ?_⟩, fun e he => ?_,
    fun i hi => ?_⟩
  · rw [List.getElem?_mapIdx] at hv
    obtain ⟨v₀, hv₀, rfl⟩ := Option.map_eq_some_iff.mp hv
    by_cases hE : ∃ e ∈ E, e.2.2 = i
    · obtain ⟨-, -, -, hs⟩ := hval i v₀ hE
      exact (hs k l hk hl).1
    · rw [hkeep i v₀ hE]
      exact h.2 i k l v₀ hk hl hv₀
  · have hi := hlt e he
    obtain ⟨k, hk⟩ : ∃ k, (CExpr.varKinds c)[e.2.2]? = some k :=
      ⟨_, List.getElem?_eq_getElem (by simpa [nVars] using hi)⟩
    obtain ⟨l, hl⟩ := getElem?_varLiftsL_isSome outP ρ c hi
    obtain ⟨v, hy⟩ : ∃ v, y[e.2.2]? = some v := ⟨_, List.getElem?_eq_getElem (by rw [h.1]; exact hi)⟩
    obtain ⟨-, -, -, hs⟩ := hval e.2.2 v ⟨e, he, rfl⟩
    refine ⟨k, l, hk, hl, ?_⟩
    have hsv : slotVal (y.mapIdx val) e.2.2 = (val e.2.2 v).val := by
      simp only [slotVal, List.getElem?_mapIdx, hy, Option.map_some, Option.getD_some]
    rw [hsv]
    exact (hs k l hk hl).2 e he rfl
  · rw [List.getElem?_mapIdx]
    cases hy : y[i]? with
    | none => rfl
    | some v => simp only [Option.map_some, hkeep i v fun ⟨e, he, hei⟩ => hi e he hei]

end Readings

section Shift

variable {R₀ RT : RecordDatum L} {H : Type} (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)

/-- **Admissible values kept by moving one frame by a label stay so at the frames shifted by a base.** -/
theorem admShift_update
    (hw : ∀ ρ c leaf fr J (g : RT.Perms), Adm ρ c leaf fr → Adm ρ c leaf (Function.update fr J (mr.ι g * fr J)))
    (b : ℕ) (ρ : H) (c : CExpr R₀.signature) (leaf fr : ℕ → mr.M) (J : ℕ) (g : RT.Perms)
    (h : AdmShift mr Adm b ρ c leaf fr) : AdmShift mr Adm b ρ c leaf (Function.update fr J (mr.ι g * fr J)) := by
  obtain ⟨fr₀, h0, rfl⟩ := h
  refine ⟨Function.update fr₀ (J + b) (mr.ι g * fr₀ (J + b)), hw ρ c leaf fr₀ (J + b) g h0, funext fun j => ?_⟩
  by_cases hj : j = J
  · subst hj
    simp
  · have hjb : j + b ≠ J + b := fun e => hj (by omega)
    simp [Function.update_of_ne hj, Function.update_of_ne hjb]

end Shift

end SymPlGH.Record.Direct
