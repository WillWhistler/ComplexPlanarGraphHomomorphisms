module

public import SymPlGH.Even.Direct.CircleCutsFirsts

/-!
# Identifiers of the orbits from a conjugate permutation of numbers

Lemma 14.23 (the positions are computed on numbered intervals, never
expanded).

The interval calculation numbers the states of the doubled ends off the rails of a recipe by `0, …, size − 1`
(`OrbitModel.coord`) and works on a permutation of the numbers (`OrbitModel.perm`) with marks (`OrbitModel.mark`): the
numbering conjugates the step of the doubled ends to the permutation, and a number is marked exactly when its state
has no partner of its kind. Then two states lie on one orbit exactly when their numbers lie on one orbit of the
permutation (`OrbitModel.sameOrbit_iff`), and the orbit of a state passes a missing partner exactly when the orbit of
its number meets a mark (`OrbitModel.marked_iff`). So identifiers of the orbits of the permutation of the numbers,
`0` exactly on the orbits meeting a mark, equal exactly on one orbit, numbered `1, …, count`, read through the
numbering, are identifiers of the orbits of the doubled ends (`orbitIdsOfModels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

section Conjugate

variable {α : Type} {P : Bool → α → Option α} {T : Set (α × Bool)} {coord : α × Bool → ℕ} {perm : ℕ → ℕ}

/-- Under a conjugacy between `perm` and the end step on a closed set, iterating `perm` on
coordinates follows iterating the end step. -/
theorem iterate_conj (hclosed : ∀ s ∈ T, endStep P s ∈ T) (hconj : ∀ s ∈ T, perm (coord s) = coord (endStep P s)) :
    ∀ (k : ℕ) {s : α × Bool}, s ∈ T → perm^[k] (coord s) = coord ((endStep P)^[k] s) ∧ (endStep P)^[k] s ∈ T
  | 0, _, hs => ⟨rfl, hs⟩
  | k + 1, s, hs => by
      obtain ⟨h1, h2⟩ := iterate_conj hclosed hconj k hs
      have e1 : perm^[k + 1] (coord s) = perm (perm^[k] (coord s)) := Function.iterate_succ_apply' _ _ _
      have e2 : (endStep P)^[k + 1] s = endStep P ((endStep P)^[k] s) := Function.iterate_succ_apply' _ _ _
      rw [e1, e2, h1, hconj _ h2]
      exact ⟨rfl, hclosed _ h2⟩

/-- **Two states lie on one orbit exactly when their numbers lie on one orbit of the conjugate permutation.** -/
theorem sameOrbit_conj_iff (hclosed : ∀ s ∈ T, endStep P s ∈ T)
    (hconj : ∀ s ∈ T, perm (coord s) = coord (endStep P s)) (hinj : Set.InjOn coord T) {s t : α × Bool}
    (hs : s ∈ T) (ht : t ∈ T) : (∃ k, perm^[k] (coord s) = coord t) ↔ StepOrbit P s t := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨h1, h2⟩ := iterate_conj hclosed hconj k hs
    exact ⟨k, hinj h2 ht (h1.symm.trans hk)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, (iterate_conj hclosed hconj k hs).1⟩

/-- **The orbit of a state passes a missing partner exactly when the orbit of its number meets a mark.** -/
theorem marked_conj_iff (hclosed : ∀ s ∈ T, endStep P s ∈ T)
    (hconj : ∀ s ∈ T, perm (coord s) = coord (endStep P s)) {mark : ℕ → Bool}
    (hmark : ∀ s ∈ T, mark (coord s) = true ↔ P s.2 s.1 = none) {s : α × Bool} (hs : s ∈ T) :
    (∃ k, mark (perm^[k] (coord s)) = true) ↔ OrbitMarked P s := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨h1, h2⟩ := iterate_conj hclosed hconj k hs
    rw [h1] at hk
    exact ⟨_, ⟨k, rfl⟩, (hmark _ h2).mp hk⟩
  · rintro ⟨t, ⟨k, rfl⟩, hn⟩
    obtain ⟨h1, h2⟩ := iterate_conj hclosed hconj k hs
    exact ⟨k, by rw [h1]; exact (hmark _ h2).mpr hn⟩

end Conjugate

/-- **A numbered model of the doubled ends off the rails of a recipe** (the interval calculation of Lemma 14.23):
numbers of the states, a permutation of the numbers with marks, and identifiers of its orbits. -/
structure OrbitModel where
  size : ℕ
  coord : ((ℕ × ℕ) × Bool) × Bool → ℕ
  perm : ℕ → ℕ
  mark : ℕ → Bool
  ids : ℕ → ℕ
  count : ℕ

/-- **The laws of a numbered model**: the states off the rails numbered `0, …, size − 1` one to one, the numbering
conjugating the step of the doubled ends to the permutation, marks exactly at the states without a partner of their
kind, and identifiers `0` exactly on the orbits meeting a mark, equal exactly on one orbit off the marks, numbered
`1, …, count`. -/
structure OrbitModel.Laws (M : OrbitModel) (ws : WordProgram) (listOne : ℕ → Bool)
    (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (r : SymPlGH.Record.Direct.Expr) : Prop where
  coord_lt : ∀ s, Expr.OffRailEnd ws rail r s.1 → M.coord s < M.size
  coord_inj : Set.InjOn M.coord {s | Expr.OffRailEnd ws rail r s.1}
  coord_surj : ∀ x < M.size, ∃ s, Expr.OffRailEnd ws rail r s.1 ∧ M.coord s = x
  conj : ∀ s, Expr.OffRailEnd ws rail r s.1 →
    M.perm (M.coord s) = M.coord (endStep (Expr.endPartner ws listOne tsrc r) s)
  mark_iff : ∀ s, Expr.OffRailEnd ws rail r s.1 →
    (M.mark (M.coord s) = true ↔ Expr.endPartner ws listOne tsrc r s.2 s.1 = none)
  ids_zero : ∀ x < M.size, M.ids x = 0 ↔ ∃ k, M.mark (M.perm^[k] x) = true
  ids_eq : ∀ x < M.size, ∀ y < M.size, ¬ (∃ k, M.mark (M.perm^[k] x) = true) →
    (M.ids x = M.ids y ↔ ∃ k, M.perm^[k] x = y)
  ids_le : ∀ x < M.size, M.ids x ≤ M.count
  ids_attained : ∀ i, 1 ≤ i → i ≤ M.count → ∃ x < M.size, M.ids x = i

/-- The states off the rails are closed under the step of the doubled ends. -/
theorem offRailEnd_step_closed {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {rail : Letter → Bool} {r : SymPlGH.Record.Direct.Expr} (hr : r.CircleTyped ws listOne tsrc)
    (hrail : ∀ a, rail (dualLetter a) = rail a) :
    ∀ s ∈ {s : ((ℕ × ℕ) × Bool) × Bool | Expr.OffRailEnd ws rail r s.1},
      endStep (Expr.endPartner ws listOne tsrc r) s ∈ {s : ((ℕ × ℕ) × Bool) × Bool | Expr.OffRailEnd ws rail r s.1} :=
  fun _ hs => endStep_mem (Expr.offRailEnd_partner hr.labels.choose_spec hr.typed hr.tables hrail) hs

namespace OrbitModel.Laws

variable {M : OrbitModel} {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
  {rail : Letter → Bool} {r : SymPlGH.Record.Direct.Expr}

/-- Two states lie on one orbit exactly when their numbers lie on one orbit of the permutation. -/
theorem sameOrbit_iff (L : M.Laws ws listOne tsrc rail r) (hr : r.CircleTyped ws listOne tsrc)
    (hrail : ∀ a, rail (dualLetter a) = rail a) {s t : ((ℕ × ℕ) × Bool) × Bool}
    (hs : Expr.OffRailEnd ws rail r s.1) (ht : Expr.OffRailEnd ws rail r t.1) :
    (∃ k, M.perm^[k] (M.coord s) = M.coord t) ↔ StepOrbit (Expr.endPartner ws listOne tsrc r) s t :=
  sameOrbit_conj_iff (T := {s | Expr.OffRailEnd ws rail r s.1}) (offRailEnd_step_closed hr hrail)
    (fun s hs => L.conj s hs) L.coord_inj hs ht

/-- The orbit of a state passes a missing partner exactly when the orbit of its number meets a mark. -/
theorem marked_iff (L : M.Laws ws listOne tsrc rail r) (hr : r.CircleTyped ws listOne tsrc)
    (hrail : ∀ a, rail (dualLetter a) = rail a) {s : ((ℕ × ℕ) × Bool) × Bool} (hs : Expr.OffRailEnd ws rail r s.1) :
    (∃ k, M.mark (M.perm^[k] (M.coord s)) = true) ↔ OrbitMarked (Expr.endPartner ws listOne tsrc r) s :=
  marked_conj_iff (T := {s | Expr.OffRailEnd ws rail r s.1}) (offRailEnd_step_closed hr hrail)
    (fun s hs => L.conj s hs) (fun s hs => L.mark_iff s hs) hs

end OrbitModel.Laws

/-- **Identifiers of the orbits of the doubled ends from numbered models of the recipes**: the identifier of a state is
that of its number, when the models of the recipes typed for their circles hold their laws. -/
def orbitIdsOfModels {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
    (model : WordProgram → SymPlGH.Record.Direct.Expr → OrbitModel)
    (laws : ∀ ws r, r.CircleTyped ws listOne tsrc → (∀ a, rail (dualLetter a) = rail a) →
      (model ws r).Laws ws listOne tsrc rail r) : OrbitIds listOne tsrc rail where
  idOf ws r t := (model ws r).ids ((model ws r).coord t)
  count ws r := (model ws r).count
  zero_iff ws r hr hrail t ht := by
    rw [(laws ws r hr hrail).ids_zero _ ((laws ws r hr hrail).coord_lt t ht)]
    exact (laws ws r hr hrail).marked_iff hr hrail ht
  eq_iff ws r hr hrail t t' ht ht' hm := by
    have hm' : ¬ ∃ k, (model ws r).mark ((model ws r).perm^[k] ((model ws r).coord t)) = true :=
      fun h => hm (((laws ws r hr hrail).marked_iff hr hrail ht).mp h)
    rw [(laws ws r hr hrail).ids_eq _ ((laws ws r hr hrail).coord_lt t ht) _
      ((laws ws r hr hrail).coord_lt t' ht') hm']
    exact (laws ws r hr hrail).sameOrbit_iff hr hrail ht ht'
  le_count ws r hr hrail t ht := (laws ws r hr hrail).ids_le _ ((laws ws r hr hrail).coord_lt t ht)
  attained ws r hr hrail i hi1 hi2 := by
    obtain ⟨x, hx, hxi⟩ := (laws ws r hr hrail).ids_attained i hi1 hi2
    obtain ⟨s, hs, rfl⟩ := (laws ws r hr hrail).coord_surj x hx
    exact ⟨s, hs, hxi⟩

/-! ## The first read cap letters from the numbers -/

/-- **The first read cap letters of the identifiers from the numbers**: when two lists of numbers are the numbers of
the states of kind `false` and of kind `true` at the first ends of the read cap letters, in their order, and a map
returns every read cap letter from those numbers, the first read cap letters of the identifiers are read off the first
numbers in the two lists carrying them. -/
theorem capFirsts_of_coords {ws : WordProgram} {rail : Letter → Bool} {r : SymPlGH.Record.Direct.Expr}
    (coord : ((ℕ × ℕ) × Bool) × Bool → ℕ) (ids : ℕ → ℕ) (sel : ℕ → ℕ × ℕ) (c0 c1 : List ℕ)
    (hc0 : c0 = (Expr.capLetters ws rail r).map fun x => coord ((x, false), false))
    (hc1 : c1 = (Expr.capLetters ws rail r).map fun x => coord ((x, false), true))
    (hsel0 : ∀ x ∈ Expr.capLetters ws rail r, sel (coord ((x, false), false)) = x)
    (hsel1 : ∀ x ∈ Expr.capLetters ws rail r, sel (coord ((x, false), true)) = x) (d : ℕ) :
    capFirsts (fun t => ids (coord t)) ws rail r d =
      (List.range d).map fun i =>
        ((c0.find? fun y => ids y = i + 1).map sel, (c1.find? fun y => ids y = i + 1).map sel) := by
  unfold capFirsts
  refine List.map_congr_left fun i _ => ?_
  subst hc0 hc1
  have key : ∀ (b : Bool), (∀ x ∈ Expr.capLetters ws rail r, sel (coord ((x, false), b)) = x) →
      ((Expr.capLetters ws rail r).find? fun x => ids (coord ((x, false), b)) = i + 1) =
        (((Expr.capLetters ws rail r).map fun x => coord ((x, false), b)).find? fun y => ids y = i + 1).map sel := by
    intro b hsel
    rw [List.find?_map, Option.map_map]
    cases h : (Expr.capLetters ws rail r).find? (fun x => ids (coord ((x, false), b)) = i + 1) with
    | none =>
      have h' : (Expr.capLetters ws rail r).find? ((fun y => decide (ids y = i + 1)) ∘ fun x => coord ((x, false), b))
          = none := by
        simpa [Function.comp_def] using h
      rw [h']
      rfl
    | some x =>
      have h' : (Expr.capLetters ws rail r).find? ((fun y => decide (ids y = i + 1)) ∘ fun x => coord ((x, false), b))
          = some x := by
        simpa [Function.comp_def] using h
      rw [h']
      simp only [Option.map_some, Function.comp_apply]
      rw [hsel x (List.mem_of_find?_eq_some h)]
  rw [key false hsel0, key true hsel1]

end SymPlGH.Record.Direct
