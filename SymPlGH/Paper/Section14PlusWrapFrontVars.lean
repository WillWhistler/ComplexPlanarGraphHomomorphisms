module

public import SymPlGH.Paper.Section14PlusKeyInnerCoords

/-!
# The coordinates of the fronts of a wrap and of the disc inside it (proof of Lemma 14.36, Rule 2)

The coordinates of the front of every disc of the pruned family are fixed from the outermost disc inwards
(`frontVarsOf`). At a disc of a construction (C2) of the pruned family, the wrap of a disc `d` by a string `X`, the
front is `X`, then the front of `d`, then the dual of `X`; the disc `d` stands at the position of the wrap followed by
`wrapSteps` and its coordinates are the middle part of those of the wrap: those after the first `|X|`, as many as the
front of `d` has letters (`frontVarsAt_wrap`): the coordinate at the place `m` of the front of `d` is the coordinate
at the place `|X| + m` of the front of the wrap (`frontVarsAt_wrap_getD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite

section Coords

variable {W A : Type} (leaf : Disc W A → Bool) (capV : List Step → Disc W A → List ℕ)

/-- **At a disc of a construction (C2) of the pruned family, the coordinates of the disc inside are the middle part of
those of the wrap** (the proof of Lemma 14.36, Rule 2): at the position `p ++ wrapSteps`, the coordinates of the wrap
after the first `|X|`, as many as the front of the disc inside has letters. -/
theorem frontVarsAt_wrap (Δ : Disc W A) {q : List W} {X : List W} {chi : Term W A} {d : Disc W A} {p : List Step}
    (hm : (Disc.wrap q X chi d, p) ∈ discPrunedFamily leaf Δ) :
    ((frontVarsOf List.length leaf capV [] [] Δ).lookup (p ++ wrapSteps)).getD [] =
      ((((frontVarsOf List.length leaf capV [] [] Δ).lookup p).getD []).drop X.length).take
        (dFrontLen List.length d) := by
  have hnd : ((frontVarsOf List.length leaf capV [] [] Δ).map Prod.fst).Nodup := by
    rw [map_fst_frontVarsOf_nil]
    exact nodup_discPrunedFamily leaf Δ
  obtain ⟨fr', h⟩ := frontVarsOf_sub List.length leaf capV [] [] Δ _ hm
  have hp : ((frontVarsOf List.length leaf capV [] [] Δ).lookup p).getD [] =
      fr'.take (dFrontLen List.length (Disc.wrap q X chi d)) := by
    rw [lookup_eq_of_mem (b := fr'.take (dFrontLen List.length (Disc.wrap q X chi d))) hnd
      (h _ (by simp [frontVarsOf]))]
    rfl
  obtain ⟨rest, hhd⟩ := frontVarsOf_head List.length leaf capV (p ++ wrapSteps)
    ((fr'.take (dFrontLen List.length (Disc.wrap q X chi d))).drop X.length) d
  have hmem : (p ++ wrapSteps, ((fr'.take (dFrontLen List.length (Disc.wrap q X chi d))).drop X.length).take
      (dFrontLen List.length d)) ∈ frontVarsOf List.length leaf capV [] [] Δ := by
    refine h _ ?_
    simp only [List.nil_append, frontVarsOf]
    refine List.mem_cons_of_mem _ ?_
    rw [hhd]
    exact List.mem_cons_self
  rw [lookup_eq_of_mem hnd hmem, hp]
  rfl

/-- **The coordinate at a place of the front of the disc inside a wrap is that of the wrap `|X|` places further**
(the proof of Lemma 14.36, Rule 2). -/
theorem frontVarsAt_wrap_getD (Δ : Disc W A) {q : List W} {X : List W} {chi : Term W A} {d : Disc W A}
    {p : List Step} (hm : (Disc.wrap q X chi d, p) ∈ discPrunedFamily leaf Δ) {m : ℕ}
    (hml : m < dFrontLen List.length d) :
    (((frontVarsOf List.length leaf capV [] [] Δ).lookup (p ++ wrapSteps)).getD []).getD m 0 =
      (((frontVarsOf List.length leaf capV [] [] Δ).lookup p).getD []).getD (X.length + m) 0 := by
  rw [frontVarsAt_wrap leaf capV Δ hm]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hml, ↓reduceIte]

end Coords

end SymPlGH.Paper.Section14Record
