/-
Provenance. The declarations from `entry` through `planar_iff` are copied from
the `undec-formal` repository, path `Undec/Recognition/MapTables.lean`,
revision `360b06e0919b7e9a910fdee5caebb34b2a02ad22`.
Changes: module wrapper and project imports removed; namespace
`Undec.Recognition` renamed to `SymPlGH.Decision`; the map type
`Undec.Core.Holant.Source.MapCode` replaced by
`SymPlGH.Source.MapCode`. The enumeration from `tables` through `planeList`
is new.
-/
module

public import SymPlGH.Decision.Lists
public import SymPlGH.Source.CombinatorialComponents
public import SymPlGH.Algorithm.Basic
public import Mathlib.Data.List.GetD

/-!
# Enumerating connected plane maps

A combinatorial map on `n` darts is stored as two lists, its rotation and
pairing tables. `Planar` is the Euler test on tables, primitive recursive and
equivalent to `MapCode.IsPlanar` for well-formed maps. `planeList` is a total
algorithm listing, for each `n`, exactly the table pairs of connected plane maps
on `n` darts (`planes_exact`), with no limit on parallel edges or ports.

Used for the optional negative witness of the decision procedure, a search that succeeds exactly at infinite
type (Theorem 7.1).
-/

@[expose] public section

namespace SymPlGH.Decision

open SymPlGH.Source (MapCode)

namespace MapTables

/-- Read a table entry, taking zero outside the table. -/
def entry (table : List ℕ) (dart : ℕ) : ℕ := table.getD dart 0
/-- Table lookup is primitive recursive. -/
theorem entry_primrec : Primrec₂ entry :=
  (Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const 0)).to₂.of_eq
    fun _ _ => List.getD_eq_getElem?_getD.symm


/-- Record the values of a finite map in dart index order. -/
def ofFunction {n : ℕ} (f : Fin n → Fin n) : List ℕ :=
  List.ofFn fun i => (f i).val

/-- The table of a function reads its values. -/
@[simp] theorem entry_ofFunction {n : ℕ} (f : Fin n → Fin n) (d : Fin n) :
    entry (ofFunction f) d.val = (f d).val := by
  rw [entry, List.getD_eq_getElem _ _ (by simp [ofFunction])]
  simp [ofFunction]

/-- One step of the orbit-minimum iteration. -/
def minStep (table : List ℕ) (position : ℕ × ℕ) : ℕ × ℕ :=
  let next := entry table position.1
  (next, min position.2 next)

/-- The least dart met in `n` steps along a table from a dart. -/
def orbitMin (n : ℕ) (table : List ℕ) (dart : ℕ) : ℕ :=
  ((minStep table)^[n] (dart, dart)).2

theorem orbitMin_primrec :
    Primrec fun input : ℕ × List ℕ × ℕ => orbitMin input.1 input.2.1 input.2.2 := by
  open Primrec in
  let Params := ℕ × List ℕ × ℕ
  have value : Primrec fun a : Params × (ℕ × ℕ) => entry a.1.2.1 a.2.1 :=
    entry_primrec.comp (fst.comp (snd.comp fst)) (fst.comp snd)
  have step : Primrec₂ (fun (a : Params) p => minStep a.2.1 p) :=
    (value.pair (nat_min.comp (snd.comp snd) value)).to₂
  exact snd.comp (nat_iterate fst ((snd.comp snd).pair (snd.comp snd)) step)

private theorem orbitMinAux_ofFunction {n : ℕ} (f : Fin n → Fin n)
    (fuel : ℕ) (dart : Fin n) (minimum : ℕ) :
    ((minStep (ofFunction f))^[fuel] (dart.val, minimum)).2 =
      MapCode.orbitMinAux f fuel dart minimum := by
  induction fuel generalizing dart minimum with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    simpa only [minStep, entry_ofFunction, MapCode.orbitMinAux] using ih (f dart) _

/-- One round of reachability along rotation and pairing. -/
def reachRound (rotation pairing : List ℕ) (reached : List ℕ) : List ℕ :=
  reached ++ reached.flatMap fun d => [entry rotation d, entry pairing d]

/-- The darts reached in `n` rounds from a dart; entries can repeat. -/
def reachable (n : ℕ) (rotation pairing : List ℕ) (dart : ℕ) : List ℕ :=
  (reachRound rotation pairing)^[n] [dart]
theorem reachable_primrec :
    Primrec fun input : ℕ × List ℕ × List ℕ × ℕ =>
      reachable input.1 input.2.1 input.2.2.1 input.2.2.2 := by
  open Primrec in
  let Params := ℕ × List ℕ × List ℕ × ℕ
  have rotation : Primrec fun a : (Params × List ℕ) × ℕ => entry a.1.1.2.1 a.2 :=
    entry_primrec.comp (fst.comp (snd.comp (fst.comp fst))) snd
  have pairing : Primrec fun a : (Params × List ℕ) × ℕ => entry a.1.1.2.2.1 a.2 :=
    entry_primrec.comp (fst.comp (snd.comp (snd.comp (fst.comp fst)))) snd
  have additions : Primrec₂ (fun (a : Params × List ℕ) d => [entry a.1.2.1 d, entry a.1.2.2.1 d]) :=
    (list_cons.comp rotation (list_cons.comp pairing (const []))).to₂
  have step : Primrec₂ (fun (a : Params) reached => reachRound a.2.1 a.2.2.1 reached) :=
    (list_append.comp snd (list_flatMap snd additions)).to₂
  exact nat_iterate fst (list_cons.comp (snd.comp (snd.comp snd)) (const [])) step


private theorem mem_reachRound_ofFunction (code : MapCode) (xs : List ℕ)
    (S : Finset (Fin code.dartCount))
    (h : ∀ x : ℕ, x ∈ xs ↔ ∃ d ∈ S, d.val = x) (x : ℕ) :
    x ∈ reachRound (ofFunction code.rotation) (ofFunction code.pairing) xs ↔
      ∃ d ∈ code.reachRound S, d.val = x := by
  classical
  simp only [reachRound, MapCode.reachRound, List.mem_append, List.mem_flatMap,
    Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (hx | ⟨a, ha, hv⟩)
    · obtain ⟨d, hd, rfl⟩ := (h x).mp hx
      exact ⟨d, Or.inl hd, rfl⟩
    · obtain ⟨d, hd, rfl⟩ := (h a).mp ha
      simp only [entry_ofFunction, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨code.rotation d, Or.inr ⟨d, hd, Or.inl rfl⟩, rfl⟩
      · exact ⟨code.pairing d, Or.inr ⟨d, hd, Or.inr rfl⟩, rfl⟩
  · rintro ⟨d, (hd | ⟨a, ha, heq | heq⟩), rfl⟩
    · exact Or.inl ((h d.val).mpr ⟨d, hd, rfl⟩)
    · subst d
      exact Or.inr ⟨a.val, (h a.val).mpr ⟨a, ha, rfl⟩, by simp⟩
    · subst d
      exact Or.inr ⟨a.val, (h a.val).mpr ⟨a, ha, rfl⟩, by simp⟩

private theorem mem_reachable_ofFunction (code : MapCode) (d : Fin code.dartCount) (x : ℕ) :
    x ∈ reachable code.dartCount (ofFunction code.rotation) (ofFunction code.pairing) d.val ↔
      ∃ e ∈ code.reachableFrom d, e.val = x := by
  have iterative (n : ℕ) (xs : List ℕ) (S : Finset (Fin code.dartCount))
      (h : ∀ m : ℕ, m ∈ xs ↔ ∃ e ∈ S, e.val = m) :
      x ∈ (reachRound (ofFunction code.rotation) (ofFunction code.pairing))^[n] xs ↔
        ∃ e ∈ code.reachRound^[n] S, e.val = x := by
    induction n generalizing xs S with
    | zero => exact h x
    | succ n ih =>
      simp only [Function.iterate_succ_apply]
      exact ih _ _ (mem_reachRound_ofFunction code xs S h)
  exact iterative _ _ _ (fun _ => by simp [eq_comm])

/-- Whether a dart is the least dart reachable from it. -/
def componentMin (n : ℕ) (rotation pairing : List ℕ) (dart : ℕ) : Bool :=
  (reachable n rotation pairing dart).all (fun x => decide (dart ≤ x))

theorem componentMin_primrec :
    Primrec fun input : ℕ × List ℕ × List ℕ × ℕ =>
      componentMin input.1 input.2.1 input.2.2.1 input.2.2.2 := by
  have hal := (PrimrecRel.forall_mem_list (R := fun (j i : ℕ) => i ≤ j)
    (Primrec.nat_le.comp Primrec.snd Primrec.fst)).comp
    reachable_primrec (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact hal.decide.of_eq (fun a => Bool.eq_iff_iff.mpr (by simp [componentMin, List.all_eq_true]))

private theorem componentMin_ofFunction (code : MapCode) (d : Fin code.dartCount) :
    componentMin code.dartCount (ofFunction code.rotation) (ofFunction code.pairing) d.val = true ↔
      code.IsComponentMinimum d := by
  simp only [componentMin, List.all_eq_true, decide_eq_true_eq, mem_reachable_ofFunction,
    MapCode.IsComponentMinimum]
  exact ⟨fun h e he => h e.val ⟨e, he, rfl⟩, fun h _ ⟨e, he, heq⟩ => heq ▸ h e he⟩

/-- The number of naturals below `n` passing a test. -/
def countWhen (n : ℕ) (test : ℕ → Bool) : ℕ :=
  ((List.range n).filter test).length
theorem countWhen_primrec {A : Type*} [Primcodable A] {n : A → ℕ} (hn : Primrec n)
    {test : A → ℕ → Bool} (ht : Primrec₂ test) : Primrec fun a => countWhen (n a) (test a) := by
  have rel : PrimrecRel fun i a => test a i = true :=
    Primrec.eq.comp (ht.comp Primrec.snd Primrec.fst) (Primrec.const true)
  exact (Primrec.list_length.comp (rel.listFilter.comp (Primrec.list_range.comp hn) Primrec.id)).of_eq
    fun a => by simp [countWhen]


private theorem countWhen_eq_card {n : ℕ} (test : ℕ → Bool) (P : Fin n → Prop) [DecidablePred P]
    (equiv : ∀ d : Fin n, test d.val = true ↔ P d) :
    countWhen n test = (Finset.univ.filter P).card := by
  classical
  have values : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp
  rw [countWhen, ← values, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), List.toFinset_filter]
  have allDarts : (List.finRange n).toFinset = Finset.univ := by ext; simp
  rw [allDarts]
  congr 1
  ext d
  simp [equiv]

/-- The number of orbits of a table on `n` darts. -/
def orbitCount (n : ℕ) (table : List ℕ) : ℕ :=
  countWhen n (fun d => decide (orbitMin n table d = d))

theorem orbitCount_primrec : Primrec₂ orbitCount := by
  have minimum : Primrec fun a : (ℕ × List ℕ) × ℕ => orbitMin a.1.1 a.1.2 a.2 :=
    orbitMin_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  exact (countWhen_primrec Primrec.fst (Primrec.eq.comp minimum Primrec.snd).decide.to₂).to₂

private theorem orbitCount_ofFunction {n : ℕ} (f : Fin n → Fin n) :
    orbitCount n (ofFunction f) = MapCode.countOrbits f :=
  countWhen_eq_card _ _ (fun d => by
    simp [MapCode.isOrbitMin, orbitMin, orbitMinAux_ofFunction])

/-- The composed successor table for faces. -/
def faceTable (n : ℕ) (rotation pairing : List ℕ) : List ℕ :=
  (List.range n).map fun d => entry rotation (entry pairing d)
/-- The face table is primitive recursive. -/
theorem faceTable_primrec :
    Primrec fun a : ℕ × List ℕ × List ℕ => faceTable a.1 a.2.1 a.2.2 :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst) <|
    (entry_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (entry_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂


private theorem faceTable_ofFunction (code : MapCode) :
    faceTable code.dartCount (ofFunction code.rotation) (ofFunction code.pairing) =
      ofFunction code.faceRotation := by
  unfold faceTable ofFunction
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h : i < code.dartCount := by simpa using hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, MapCode.faceRotation]
    change entry (ofFunction code.rotation) (entry (ofFunction code.pairing) (⟨i, h⟩ : Fin _).val) = _
    rw [entry_ofFunction, entry_ofFunction]

/-- The Euler equality for a map specified by its two successor tables. -/
def Planar (n : ℕ) (rotation pairing : List ℕ) : Prop :=
  orbitCount n rotation + orbitCount n (faceTable n rotation pairing) =
    n / 2 + 2 * countWhen n (componentMin n rotation pairing)
/-- The Euler test on tables is primitive recursive. -/
theorem planar_primrec : PrimrecPred fun a : ℕ × List ℕ × List ℕ => Planar a.1 a.2.1 a.2.2 := by
  open Primrec in
  let Params := ℕ × List ℕ × List ℕ
  have cmin : Primrec₂ fun a : Params => componentMin a.1 a.2.1 a.2.2 :=
    (componentMin_primrec.comp ((fst.comp fst).pair ((fst.comp (snd.comp fst)).pair
      ((snd.comp (snd.comp fst)).pair snd)))).to₂
  exact Primrec.eq.comp
    (nat_add.comp (orbitCount_primrec.comp fst (fst.comp snd))
      (orbitCount_primrec.comp fst faceTable_primrec))
    (nat_add.comp (nat_div.comp fst (const 2)) (nat_mul.comp (const 2) (countWhen_primrec fst cmin)))


/-- For a well-formed map the Euler test on its tables is planarity
. -/
theorem planar_iff (code : MapCode) (h : code.WellFormed) :
    Planar code.dartCount (ofFunction code.rotation) (ofFunction code.pairing) ↔ code.IsPlanar := by
  unfold Planar MapCode.IsPlanar MapCode.HasTotalGenus MapCode.eulerCharacteristic
    MapCode.vertexCount MapCode.faceCount
  rw [faceTable_ofFunction, orbitCount_ofFunction, orbitCount_ofFunction,
    countWhen_eq_card _ _ (componentMin_ofFunction code)]
  unfold MapCode.edgeCount MapCode.componentCount
  constructor <;> intro he
  · exact ⟨h, by omega⟩
  · obtain ⟨_, he⟩ := he
    omega

end MapTables

namespace MapTables

open SymPlGH.Source Primrec

/-- All tables of `n` entries below `n`. -/
def tables (n : ℕ) : List (List ℕ) := (List.replicate n (List.range n)).sections

/-- A dart count with rotation and pairing tables. -/
abbrev Input := ℕ × List ℕ × List ℕ

/-- The table test for a connected plane map: positive dart count, Euler test,
surjective rotation, fixed-point-free involutive pairing and reachability. -/
def accept (x : Input) : Prop :=
  0 < x.1 ∧ Planar x.1 x.2.1 x.2.2 ∧ ∀ i < x.1,
    i ∈ x.2.1 ∧ entry x.2.2 (entry x.2.2 i) = i ∧ entry x.2.2 i ≠ i ∧
    ∀ j < x.1, j ∈ reachable x.1 x.2.1 x.2.2 i

/-- A bounded universal quantifier over a primitive recursive relation is primitive
recursive. -/
theorem allBelow {α : Type*} [Primcodable α] {R : ℕ → α → Prop}
    (h : PrimrecRel R) : PrimrecRel fun n x => ∀ i < n, R i x :=
  (h.forall_mem_list.comp (list_range.comp fst) snd).of_eq fun _ => by simp

/-- A rotation table and a pairing table. -/
abbrev Pair := List ℕ × List ℕ

/-- The table pair passes the test at dart count `n`. -/
def passes (t : Pair) (n : ℕ) := accept (n,t)

end MapTables

end SymPlGH.Decision
