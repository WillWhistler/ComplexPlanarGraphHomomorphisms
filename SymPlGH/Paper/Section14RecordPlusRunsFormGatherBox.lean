module

public import SymPlGH.Paper.Section14RecordPlusRunsFormGather
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceNodes

/-!
# The runs of a box with a marker on each leg

The expansion of a fixed map is its coupon `k` with a marker on each leg (`PlusCatalogue.wrapOcc` with the markers of
the node, `markersOn`): the markers of the source on the leaves `0, …, |u| - 1`, the coupon at the leaf `|u| + 1`,
the markers of the target on the leaves `|u| + 2 + j`. When the empty port has no letters, every leg has one letter and
the coupon has the legs of the two words, this is a gathering map (`gatherShape_wrapOcc`): the run of the source leg `j`
is its marker and the input `j` of the coupon, that of the target leg `j` the output `j` of the coupon and its marker.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} (i : ℕ)

/-! ## The markers on a word -/

section Markers

variable (hE : portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false) = [])
include hE

theorem runSrc_markersOn : ∀ (v : Word), (∀ a ∈ v, (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1) →
    ∀ (off ob : ℕ), runSrc (Cat.plusProgram ws) (markersOn Cat ws i off v) ob =
      (List.range v.length).map (fun j => ((ob + j, 0), false))
  | [], _, off, ob => by simp [markersOn, PlusCatalogue.readsAt, runSrc, lettersAt, hE]
  | a :: v, hv, off, ob => by
      have ih := runSrc_markersOn v (fun b hb => hv b (by simp [hb])) (off + 1) (ob + 1)
      have ha := hv a (by simp)
      rw [markersOn_cons]
      simp only [runSrc] at ih ⊢
      rw [show leafCount (Cat.legTag ws i 0 off a) = 1 from rfl, ih, List.length_cons, List.range_succ_eq_map]
      simp [PlusCatalogue.legTag, runSrc, lettersAt, ha, Nat.add_assoc, Nat.add_comm 1]

theorem runTgt_markersOn : ∀ (v : Word), (∀ a ∈ v, (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1) →
    ∀ (off ob : ℕ), runTgt (Cat.plusProgram ws) (markersOn Cat ws i off v) ob =
      (List.range v.length).map (fun j => ((ob + j, 1), false))
  | [], _, off, ob => by simp [markersOn, PlusCatalogue.readsAt, runTgt, lettersAt, hE]
  | a :: v, hv, off, ob => by
      have ih := runTgt_markersOn v (fun b hb => hv b (by simp [hb])) (off + 1) (ob + 1)
      have ha := hv a (by simp)
      rw [markersOn_cons]
      simp only [runTgt] at ih ⊢
      rw [show leafCount (Cat.legTag ws i 0 off a) = 1 from rfl, ih, List.length_cons, List.range_succ_eq_map]
      simp [PlusCatalogue.legTag, runTgt, ha, Nat.add_assoc, Nat.add_comm 1]

end Markers

theorem markers_markersOn_cons (off : ℕ) (a : Letter) (v : Word) :
    markers (markersOn Cat ws i off (a :: v)) = (0, legCode i 0 off, (Cat.leafAddr ws a, true)) ::
      (markers (markersOn Cat ws i (off + 1) v)).map fun e => (e.1 + 1, e.2) := by
  rw [markersOn_cons, markers_tensor, show leafCount (Cat.legTag ws i 0 off a) = 1 from rfl]
  simp [markers, leavesFrom, PlusCatalogue.legTag]

theorem mem_markers_markersOn : ∀ (v : Word) (off : ℕ) {e : ℕ × ℕ × (ℕ × Bool)},
    e ∈ markers (markersOn Cat ws i off v) → ∃ j < v.length, e.1 = j ∧ e.2.1 = legCode i 0 (off + j)
  | [], off, e, he => by simp [markersOn, PlusCatalogue.readsAt, markers, leavesFrom] at he
  | a :: v, off, e, he => by
      rw [markers_markersOn_cons, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact ⟨0, by simp, rfl, by simp⟩
      · obtain ⟨j, hj, h1, h2⟩ := mem_markers_markersOn v (off + 1) he'
        exact ⟨j + 1, by simp; omega, by simp [h1], by rw [h2]; congr 1; omega⟩

theorem exists_markers_markersOn : ∀ (v : Word) (off : ℕ) {j : ℕ}, j < v.length →
    ∃ e ∈ markers (markersOn Cat ws i off v), e.1 = j ∧ e.2.1 = legCode i 0 (off + j)
  | [], off, j, hj => absurd hj (Nat.not_lt_zero _)
  | a :: v, off, j, hj => by
      rw [markers_markersOn_cons]
      rcases j with _ | j
      · exact ⟨_, List.mem_cons_self, rfl, by simp⟩
      · obtain ⟨e, he, h1, h2⟩ := exists_markers_markersOn v (off + 1) (j := j) (by simp at hj; omega)
        exact ⟨(e.1 + 1, e.2), List.mem_cons_of_mem _ (List.mem_map_of_mem he), by simp [h1],
          by simp only; rw [h2]; congr 1; omega⟩

theorem runJoins_markersOn : ∀ (v : Word) (off o : ℕ) {x y : ℕ × ℕ} {φ : Bool},
    RunJoins (Cat.plusProgram ws) (markersOn Cat ws i off v) o x y φ → x.1 = y.1 ∧ o ≤ x.1 ∧ x.1 < o + v.length
  | [], off, o, x, y, φ, h => by simp [markersOn, PlusCatalogue.readsAt, RunJoins] at h
  | a :: v, off, o, x, y, φ, h => by
      rw [markersOn_cons] at h
      rcases h with h | h
      · simp only [PlusCatalogue.legTag, RunJoins] at h
        obtain ⟨j, -, rfl, rfl, -⟩ := h
        simp
      · have := runJoins_markersOn v (off + 1) _ h
        simp only [show leafCount (Cat.legTag ws i 0 off a) = 1 from rfl, List.length_cons] at this ⊢
        omega

/-! ## The box -/

theorem getElem?_map_range {α : Type} {f : ℕ → α} {n kk : ℕ} {x : α} (h : ((List.range n).map f)[kk]? = some x) :
    kk < n ∧ x = f kk := by
  rw [List.getElem?_map] at h
  by_cases hk : kk < n
  · rw [List.getElem?_range hk] at h
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨hk, h.symm⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

/-- The run class of a letter of the box: the source leg, or the target leg moved past the source legs. -/
def boxClass (nu : ℕ) (x : ℕ × ℕ) : ℕ := if x.1 < nu + 1 then x.1 else if x.1 = nu + 1 then x.2 else x.1 - (nu + 2) + nu

section Box

variable (hE : portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false) = []) {u v : Word}
  (hu : ∀ a ∈ u, (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1)
  (hv : ∀ a ∈ v, (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1)
  (k : Fin P.R.signature.coupons) (hin : (P.R.signature.input k).length = u.length)
  (hout : (P.R.signature.output k).length = v.length)
include hE hu hv hin hout

/-- **A box with a marker on each leg is a gathering map** (see the head of the file). -/
theorem gatherShape_wrapOcc :
    GatherShape (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws i 0) k u v) u.length v.length
      (fun j => u.length + 2 + j) (fun j => legCode i 0 (u.length + j)) := by
  set W := Cat.plusProgram ws
  set A₀ := markersOn Cat ws i 0 u with hA₀
  set A₁ := markersOn Cat ws i u.length v with hA₁
  set nu := u.length with hnu
  have hG : Cat.wrapOcc ws (Cat.legTag ws i 0) k u v = .comp A₀ (.comp (.occ k) A₁) := rfl
  rw [hG]
  have l0 : leafCount A₀ = nu + 1 := leafCount_markersOn i 0 u
  have l1 : leafCount (CExpr.occ (S := P.R.signature) k) = 1 := rfl
  have e1 : 0 + leafCount A₀ = nu + 1 := by omega
  have e2 : 0 + leafCount A₀ + leafCount (CExpr.occ (S := P.R.signature) k) = nu + 2 := by omega
  obtain ⟨-, -, -, h4₀, h5₀⟩ := markersOn_facts i hE u hu 0 0
  obtain ⟨-, -, -, h4₁, h5₁⟩ := markersOn_facts i hE v hv nu (0 + leafCount A₀ + leafCount (CExpr.occ (S := P.R.signature) k))
  have hS0 : runSrc W A₀ 0 = (List.range nu).map (fun j => ((0 + j, 0), false)) := runSrc_markersOn i hE u hu 0 0
  have hT0 : runTgt W A₀ 0 = (List.range nu).map (fun j => ((0 + j, 1), false)) := runTgt_markersOn i hE u hu 0 0
  have hS1 : runSrc W A₁ (0 + leafCount A₀ + leafCount (CExpr.occ (S := P.R.signature) k)) =
      (List.range v.length).map (fun j => ((0 + leafCount A₀ + leafCount (CExpr.occ (S := P.R.signature) k) + j, 0), false)) :=
    runSrc_markersOn i hE v hv nu _
  have hT : runTgt W (.comp A₀ (.comp (.occ k) A₁)) 0 =
      (List.range v.length).map (fun j => ((0 + leafCount A₀ + leafCount (CExpr.occ (S := P.R.signature) k) + j, 1), false)) :=
    runTgt_markersOn i hE v hv nu _
  have hSo : runSrc W (.comp (.occ k) A₁) (0 + leafCount A₀) =
      (List.range nu).map (fun j => ((0 + leafCount A₀, j), false)) := by
    show lettersAt _ _ _ = _; rw [hin]; rfl
  have hTo : runTgt W (CExpr.occ (S := P.R.signature) k) (0 + leafCount A₀) =
      (List.range v.length).map (fun j => ((0 + leafCount A₀, nu + j), false)) := by
    show (List.range (P.R.signature.output k).length).map _ = _; rw [hout, hin]
  have htgt : ∀ j < v.length, tgtLetter W (.comp A₀ (.comp (.occ k) A₁)) j = (nu + 2 + j, 1) := by
    intro j hj
    unfold tgtLetter; rw [hT, List.getD_eq_getElem _ _ (by simpa using hj)]
    simp only [List.getElem_map, List.getElem_range]; ext <;> simp <;> omega
  -- the class of a letter is kept along the joins
  have hjoin : ∀ x y, JoinsAt W (.comp A₀ (.comp (.occ k) A₁)) 0 x y → boxClass nu x = boxClass nu y := by
    rintro x y ⟨φ, h⟩
    rcases h with h | h | ⟨kk, a, b, hx, hy, -⟩
    · obtain ⟨h1, -, h3⟩ := runJoins_markersOn i u 0 0 h
      simp only [boxClass]
      rw [if_pos (by omega : x.1 < nu + 1), if_pos (by omega : y.1 < nu + 1), h1]
    · rcases h with h | h | ⟨kk, a, b, hx, hy, -⟩
      · cases h
      · obtain ⟨h1, h2, -⟩ := runJoins_markersOn i v nu _ h
        simp only [boxClass]
        rw [if_neg (by omega : ¬ x.1 < nu + 1), if_neg (by omega : x.1 ≠ nu + 1), if_neg (by omega : ¬ y.1 < nu + 1),
          if_neg (by omega : y.1 ≠ nu + 1), h1]
      · rw [hTo] at hx
        obtain ⟨hk, hx⟩ := getElem?_map_range hx
        rw [hS1] at hy
        obtain ⟨-, hy⟩ := getElem?_map_range hy
        simp only [Prod.mk.injEq] at hx hy
        rw [hx.1, hy.1]
        simp only [boxClass]
        rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        omega
    · rw [hT0] at hx
      obtain ⟨hk, hx⟩ := getElem?_map_range hx
      rw [hSo] at hy
      obtain ⟨-, hy⟩ := getElem?_map_range hy
      simp only [Prod.mk.injEq] at hx hy
      rw [hx.1, hy.1]
      simp only [boxClass]
      rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
      omega
  have hcls : ∀ {x y}, LinkedAt W (.comp A₀ (.comp (.occ k) A₁)) 0 x y → boxClass nu x = boxClass nu y := by
    intro x y hl
    exact ((eqvGen_closed_iff (T := fun z => boxClass nu z = boxClass nu x)
      (fun a b hab => by rw [hjoin a b hab]) hl).mp rfl).symm
  have cI : ∀ j < nu, boxClass nu (j, 0) = j := fun j hj => by simp [boxClass]; omega
  have cO : ∀ j < v.length, boxClass nu (nu + 2 + j, 1) = nu + j := fun j hj => by
    simp only [boxClass]; rw [if_neg (by omega), if_neg (by omega)]; omega
  -- the markers
  have hmk : ∀ e, e ∈ markers (CExpr.comp A₀ (.comp (.occ k) A₁)) ↔ e ∈ markers A₀ ∨
      ∃ e' ∈ markers A₁, e = (e'.1 + (nu + 2), e'.2) := by
    intro e
    have h0 : markers (CExpr.occ (S := P.R.signature) k) = [] := rfl
    rw [mem_markers_comp]
    constructor
    · rintro (h | ⟨e', he', rfl⟩)
      · exact .inl h
      · rcases mem_markers_comp.mp he' with h | ⟨e'', he'', rfl⟩
        · rw [h0] at h; cases h
        · exact .inr ⟨e'', he'', by simp only [l0, l1]; ext <;> simp; omega⟩
    · rintro (h | ⟨e', he', rfl⟩)
      · exact .inl h
      · exact .inr ⟨(e'.1 + 1, e'.2), mem_markers_comp.mpr (.inr ⟨e', he', by rw [l1]⟩),
          by simp only [l0]; ext <;> simp; omega⟩
  -- the lifts of the links
  have lift₁ : ∀ {x y}, LinkedAt W A₁ (0 + leafCount A₀ + leafCount (CExpr.occ (S := P.R.signature) k)) x y →
      LinkedAt W (.comp A₀ (.comp (.occ k) A₁)) 0 x y := fun h => (h.comp_right (f := .occ k)).comp_right (f := A₀)
  have zipO : ∀ j < v.length, LinkedAt W (.comp A₀ (.comp (.occ k) A₁)) 0 (0 + leafCount A₀, nu + j)
      (0 + leafCount A₀ + leafCount (CExpr.occ (S := P.R.signature) k) + j, 0) := by
    intro j hj
    refine LinkedAt.comp_right (f := A₀) (linkedAt_zip (k := j) (a := false) (b := false) ?_ ?_)
    · rw [hTo, List.getElem?_map, List.getElem?_range hj]; rfl
    · rw [hS1, List.getElem?_map, List.getElem?_range hj]; rfl
  have zipI : ∀ j < nu, LinkedAt W (.comp A₀ (.comp (.occ k) A₁)) 0 (0 + j, 1) (0 + leafCount A₀, j) := by
    intro j hj
    refine linkedAt_zip (k := j) (a := false) (b := false) ?_ ?_
    · rw [hT0, List.getElem?_map, List.getElem?_range hj]; rfl
    · rw [hSo, List.getElem?_map, List.getElem?_range hj]; rfl
  refine ⟨by rw [show runSrc W (.comp A₀ (.comp (.occ k) A₁)) 0 = runSrc W A₀ 0 from rfl, hS0]; simp,
    fun j hj => ?_, by rw [hT]; simp, fun e he => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    fun x hx => ?_, fun j hj j' hj' hl => ?_, fun j hj j' hj' hl => ?_, fun j hj j' hj' hl => ?_⟩
  · show (runSrc W A₀ 0)[j]? = _
    rw [hS0, List.getElem?_map, List.getElem?_range hj]; simp
  · rcases (hmk e).mp he with he | ⟨e', he', rfl⟩
    · obtain ⟨j, hj, h1, -⟩ := mem_markers_markersOn i u 0 he
      exact .inl ⟨j, hj, h1⟩
    · obtain ⟨j, hj, h1, h2⟩ := mem_markers_markersOn i v nu he'
      exact .inr ⟨j, hj, by simp [h1]; omega, h2⟩
  · obtain ⟨e, he, h1, -⟩ := exists_markers_markersOn i u 0 (j := j) hj
    exact ⟨e, (hmk e).mpr (.inl he), h1⟩
  · obtain ⟨e, he, h1, h2⟩ := exists_markers_markersOn i v nu (j := j) hj
    exact ⟨(e.1 + (nu + 2), e.2), (hmk _).mpr (.inr ⟨e, he, rfl⟩), by simp [h1]; omega, h2⟩
  · rw [htgt j hj]
    have := lift₁ (h5₁ j hj)
    rw [e2] at this
    exact (this.symm').trans' (by rw [show nu + 2 + j = nu + 2 + j from rfl]; exact Relation.EqvGen.refl _) |>.trans'
      (Relation.EqvGen.refl _)
  · rcases letterAt_comp.mp hx with hx | hx
    · obtain ⟨j, hj, h | h⟩ := h4₀ x hx
      · exact .inl ⟨j, hj, by rw [h]; simp; exact Relation.EqvGen.refl _⟩
      · refine .inl ⟨j, hj, ?_⟩
        rw [h]
        have := (h5₀ j hj).comp_left (g := CExpr.comp (.occ k) A₁)
        simpa using this.symm'
    · rcases letterAt_comp.mp hx with hx | hx
      · obtain ⟨e, he, h1, h2⟩ := hx
        simp only [leavesFrom, List.mem_singleton] at he
        subst he
        simp only [runSrc, runTgt, lettersAt, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at h2
        rcases h2 with ⟨jj, hjj, rfl⟩ | ⟨jj, hjj, rfl⟩
        · rw [hin] at hjj
          refine .inl ⟨jj, hjj, ?_⟩
          have := (h5₀ jj hjj).comp_left (g := CExpr.comp (.occ k) A₁)
          exact ((zipI jj hjj).symm'.trans' this.symm').trans' (by simp; exact Relation.EqvGen.refl _)
        · rw [hout] at hjj
          refine .inr ⟨jj, hjj, ?_⟩
          rw [htgt jj hjj]
          have h1' := lift₁ (h5₁ jj hjj)
          rw [hin] at *
          have := (zipO jj hjj).trans' h1'
          rw [e2] at this
          simpa using this
      · obtain ⟨j, hj, h | h⟩ := h4₁ x hx
        · refine .inr ⟨j, hj, ?_⟩
          rw [htgt j hj, h]
          have := lift₁ (h5₁ j hj)
          rw [e2] at this ⊢
          exact this
        · refine .inr ⟨j, hj, ?_⟩
          rw [htgt j hj, h, e2]
          exact Relation.EqvGen.refl _
  · have := hcls hl; rw [cI j hj, cI j' hj'] at this; exact this
  · rw [htgt j hj, htgt j' hj'] at hl
    have := hcls hl; rw [cO j hj, cO j' hj'] at this; omega
  · rw [htgt j' hj'] at hl
    have := hcls hl; rw [cI j hj, cO j' hj'] at this; omega

end Box

end SymPlGH.Paper.Section14Record
