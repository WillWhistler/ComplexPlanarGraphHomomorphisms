module

public import SymPlGH.Paper.Section14PlusDiscList
public import SymPlGH.Paper.Section14PlusFoldEnvCls
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# The keys of the discs and the index of the root in the list of the fold (proof of Lemma 14.36)

The third part of the list of the fold over the discs lists the discs of the pruned family of the root disc `Δ` with
their stations, from the innermost outwards (`plusDiscList`). The family lists `Δ` first, so the list ends with the
stations of `Δ` at the empty position (`plusDiscList_eq_root`); the set of the root at the base point `ω₀` is at the
position `plusRootPos` of the list (`plusRootPos_lt`, `plusDiscList_rootPos`).

In the layout of the list its index is `rootIdx = 1 + |labels| · r + |nodes| · M + rootPos · (r + 1)`, printed from the
lengths of the catalogue of the labels, of the codes of the nodes and of the entries of the discs
(`plusRootIdxP`, `plusRootIdxP_run`, `plusRootIdxP_layout`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)

/-! ## The root at the end of the list of the discs -/

section Root

variable {W A Ω : Type} [DecidableEq Ω]

omit [DecidableEq Ω] in
/-- **The list of the discs ends with the stations of the root disc** at the empty position. -/
theorem plusDiscList_eq_root (Δ : Disc W A) (leaf : Disc W A → Bool) (stations : Disc W A → List Step → List Ω) :
    ∃ pre : List (Disc W A × List Step × Ω),
      plusDiscList Δ leaf stations = pre ++ (stations Δ []).map fun ω => (Δ, [], ω) := by
  obtain ⟨rest, h⟩ := discPrunedFamily_head leaf Δ
  refine ⟨rest.reverse.flatMap fun e => (stations e.1 e.2).map fun ω => (e.1, e.2, ω), ?_⟩
  unfold plusDiscList
  rw [h, List.reverse_cons, List.flatMap_append, List.flatMap_singleton]

/-- **The position of the set of the root at the base point** in the list of the discs: among the stations of the
root disc at the end of the list, the position of the base point. -/
def plusRootPos (Δ : Disc W A) (leaf : Disc W A → Bool) (stations : Disc W A → List Step → List Ω) (ω₀ : Ω) : ℕ :=
  (plusDiscList Δ leaf stations).length - (stations Δ []).length + (stations Δ []).idxOf ω₀

variable (Δ : Disc W A) (leaf : Disc W A → Bool) (stations : Disc W A → List Step → List Ω) {ω₀ : Ω}

theorem plusRootPos_eq (pre : List (Disc W A × List Step × Ω))
    (h : plusDiscList Δ leaf stations = pre ++ (stations Δ []).map fun ω => (Δ, [], ω)) :
    plusRootPos Δ leaf stations ω₀ = pre.length + (stations Δ []).idxOf ω₀ := by
  unfold plusRootPos
  rw [h, List.length_append, List.length_map, Nat.add_sub_cancel]

/-- The root at the base point lies in the list when the base point is a station of the root disc. -/
theorem plusRootPos_lt (h₀ : ω₀ ∈ stations Δ []) :
    plusRootPos Δ leaf stations ω₀ < (plusDiscList Δ leaf stations).length := by
  obtain ⟨pre, h⟩ := plusDiscList_eq_root Δ leaf stations
  rw [plusRootPos_eq Δ leaf stations pre h, h, List.length_append, List.length_map]
  have := List.idxOf_lt_length_iff.mpr h₀
  omega

/-- **The member of the list at the position of the root is the root disc at the base point.** -/
theorem plusDiscList_rootPos (h₀ : ω₀ ∈ stations Δ []) :
    (plusDiscList Δ leaf stations)[plusRootPos Δ leaf stations ω₀]'(plusRootPos_lt Δ leaf stations h₀) =
      (Δ, [], ω₀) := by
  obtain ⟨pre, h⟩ := plusDiscList_eq_root Δ leaf stations
  have hi := List.idxOf_lt_length_iff.mpr h₀
  have hpos := plusRootPos_eq Δ leaf stations (ω₀ := ω₀) pre h
  have e : ∀ (l : List (Disc W A × List Step × Ω)) (hl : l = pre ++ (stations Δ []).map fun ω => (Δ, [], ω))
      (i : ℕ) (hi' : i < l.length), i = pre.length + (stations Δ []).idxOf ω₀ → l[i] = (Δ, [], ω₀) := by
    intro l hl i hi' hie
    subst hl hie
    rw [List.getElem_append_right (by omega)]
    simp only [List.getElem_map, Nat.add_sub_cancel_left, List.getElem_idxOf hi]
  exact e _ h _ _ hpos

end Root

/-! ## The index of the root as a program -/

section Program

variable {I : Type} (eI : BitEncoding I) {α β γ : Type} {eα : BitEncoding α} {eβ : BitEncoding β}
  {eγ : BitEncoding γ} (catP : Program I (List α) eI (listBitEncoding eα))
  (nodesP : Program I (List β) eI (listBitEncoding eβ)) (entsP : Program I (List γ) eI (listBitEncoding eγ))
  (r M s j : ℕ)

/-- **The index of the set of the root at the base point**, from the lengths of the catalogue of the labels, of the
nodes and of the entries of the discs: `1 + |cat| · r + |nodes| · M + (|ents| - s + j) · (r + 1)`, the root disc
having `s` stations, the base point the `j`-th. -/
def plusRootIdxP : Program I ℕ eI NB :=
  natAddP (natAddP (natAddP (constant _ NB 1) (natMulP ((lengthFramedList _).comp catP) (constant _ NB r)))
      (natMulP ((lengthFramedList _).comp nodesP) (constant _ NB M)))
    (natMulP (natAddP (subtract.comp (((lengthFramedList _).comp entsP).fanout (constant _ NB s)))
      (constant _ NB j)) (constant _ NB (r + 1)))

theorem plusRootIdxP_run (x : I) :
    (plusRootIdxP eI catP nodesP entsP r M s j).run x =
      1 + (catP.run x).length * r + (nodesP.run x).length * M + ((entsP.run x).length - s + j) * (r + 1) := by
  simp [plusRootIdxP, lengthFramedList_run, subtract_run]

/-- **The program prints the index of the root of the layout**, when the label keys are the positions of the
catalogue, the keys of the second part are `M` per node, the entries of the discs as many as the discs of the list, the directions `r`, and the root disc has the stations `st₀` with the base point among them. -/
theorem plusRootIdxP_layout {Context : Type} {W A Ω : Type} [DecidableEq Ω] (Ly : PlusFoldLayout Context)
    (inp : Context → I) (Δ : Context → Disc W A) (leaf : Disc W A → Bool) (stations : Disc W A → List Step → List Ω)
    (ω₀ : Ω) (st₀ : List Ω) (hst : ∀ x, stations (Δ x) [] = st₀) (hj : st₀.idxOf ω₀ = j) (hs : st₀.length = s)
    (hlab : ∀ x, (Ly.labKeys x).length = (catP.run (inp x)).length)
    (hcls : ∀ x, (Ly.clsKeys x).length = (nodesP.run (inp x)).length * M)
    (hents : ∀ x, (entsP.run (inp x)).length = (plusDiscList (Δ x) leaf stations).length)
    (hdir : Ly.nDir = r) (hroot : ∀ x, Ly.rootPos x = plusRootPos (Δ x) leaf stations ω₀) (x : Context) :
    (plusRootIdxP eI catP nodesP entsP r M s j).run (inp x) = Ly.rootIdx r x := by
  rw [plusRootIdxP_run]
  simp only [PlusFoldLayout.rootIdx, PlusFoldLayout.discIdx, PlusFoldLayout.discBase, PlusFoldLayout.clsBase,
    hroot x, plusRootPos, hst x, hj, hs, hlab x, hcls x, hdir, hents x]

end Program

end SymPlGH.Paper.Section14Record
