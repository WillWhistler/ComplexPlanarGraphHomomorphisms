module

public import SymPlGH.Algorithm.Bands.StepIso
public import SymPlGH.Algorithm.Bands.StepSource
public import SymPlGH.Algorithm.Bands.StepTie
public import SymPlGH.Algorithm.Bands.StepImage

/-!
# The reduction of a band system

See Lemma 14.34. The reduction repeats the step of `Step.lean` until no coordinate is left, recording each
step (`reduce`, records newest first). Every step of a well-formed system is one of the four cases, with their
properties (`System.step_cases`); the steps of a run form the inductive relation `Runs`, which the reduction realizes
(`runs_reduce`). A system with band codes `B` starts the reduction with one base node of the function program per band
(`initSys`, `initFp`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

variable {B : Type}

namespace System

variable {S : System ℕ} {fp : List (FnNode B)}

/-- A well-formed system with nonempty source has nonempty image. -/
theorem img_ne_nil (hS : S.WF) (h : S.src ≠ []) : S.img ≠ [] := by
  intro he
  have := hS.perm.length_eq
  rw [he] at this
  exact h (List.eq_nil_of_length_eq_zero this.symm)

/-- **The cases of a step** of a well-formed system with a coordinate. -/
theorem step_cases (hS : S.WF) (hfn : FnOK S fp) (hne : S.src ≠ []) :
    ∃ S' fp' r, step S fp = some (S', fp', r) ∧
      ((∃ w ρ f, r = .iso w ρ f ∧ fp' = fp ∧ FnOK S' fp ∧ IsoSpec S S' w ρ f) ∨
        (∃ l s ρ f, r = .move l s ρ f ∧ StepSpec S S' fp fp' l s ρ f)) := by
  obtain ⟨a, ha⟩ : ∃ a, S.src.getLast? = some a := by
    cases h : S.src.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
    | some a => exact ⟨a, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, S.img.getLast? = some b := by
    cases h : S.img.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) (img_ne_nil hS hne)
    | some b => exact ⟨b, rfl⟩
  by_cases hab : a = b
  · subst hab
    refine ⟨_, _, _, step_iso fp ha hb, Or.inl ⟨_, _, _, rfl, rfl, fun i hi => ?_, isoSpec hS ha hb⟩⟩
    exact hfn i (List.mem_of_mem_dropLast hi)
  · rcases Nat.lt_trichotomy (S.lenOf b) (S.lenOf a) with h | h | h
    · exact ⟨_, _, _, step_source fp ha hb hab h, Or.inr ⟨_, _, _, _, rfl, sourceSpec hS hfn ha hb hab h⟩⟩
    · exact ⟨_, _, _, step_tie fp ha hb hab h.symm, Or.inr ⟨_, _, _, _, rfl, tie_spec hS hfn ha hb hab h.symm⟩⟩
    · exact ⟨_, _, _, step_image fp ha hb hab h, Or.inr ⟨_, _, _, _, rfl, image_spec hS hfn ha hb hab h⟩⟩

/-- No step on the empty system. -/
theorem step_nil (h : S.src = []) : step S fp = none := by
  unfold step
  rw [h]
  rfl

end System

/-! ## Runs -/

/-- **A run of the reduction**: from a system and a function program, the records (newest first) and the final
function program. -/
inductive Runs : System ℕ → List (FnNode B) → List Record → List (FnNode B) → Prop
  | done (S : System ℕ) (fp : List (FnNode B)) : S.src = [] → Runs S fp [] fp
  | step (S S' : System ℕ) (fp fp' : List (FnNode B)) (r : Record) (rs : List Record) (fpf : List (FnNode B)) :
      step S fp = some (S', fp', r) → Runs S' fp' rs fpf → Runs S fp (rs ++ [r]) fpf

/-- The reduction with fuel: the records, newest first, after `recs`, and the function program. -/
def reduceAux : ℕ → System ℕ → List (FnNode B) → List Record → List Record × List (FnNode B)
  | 0, _, fp, recs => (recs, fp)
  | n + 1, S, fp, recs =>
      match step S fp with
      | none => (recs, fp)
      | some (S', fp', r) => reduceAux n S' fp' (r :: recs)

/-- The reduction with fuel larger than the system size produces a run of the band algorithm and a
    final function program. -/
theorem reduceAux_runs : ∀ (n : ℕ) {S : System ℕ} {fp : List (FnNode B)}, S.WF → FnOK S fp → S.size < n →
    ∃ rs fpf, Runs S fp rs fpf ∧ ∀ recs, reduceAux n S fp recs = (rs.reverse.reverse ++ recs, fpf)
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, S, fp, hS, hfn, hn => by
      by_cases hne : S.src = []
      · refine ⟨[], fp, Runs.done S fp hne, fun recs => ?_⟩
        simp [reduceAux, System.step_nil hne]
      · obtain ⟨S', fp', r, hst, hcase⟩ := System.step_cases hS hfn hne
        have hsize : S'.size < S.size ∧ S'.WF ∧ FnOK S' fp' := by
          rcases hcase with ⟨w, ρ, f, -, rfl, hfn', hiso⟩ | ⟨l, s, ρ, f, -, hsp⟩
          · exact ⟨by have := hiso.size; have := hiso.pos; omega, hiso.wf, hfn'⟩
          · exact ⟨by have := hsp.size; have := hsp.pos; omega, hsp.wf, hsp.fnOK⟩
        obtain ⟨rs, fpf, hrun, hred⟩ := reduceAux_runs n hsize.2.1 hsize.2.2 (by omega)
        refine ⟨rs ++ [r], fpf, Runs.step S S' fp fp' r rs fpf hst hrun, fun recs => ?_⟩
        simp only [reduceAux, hst]
        rw [hred]
        simp

/-! ## The start of the reduction -/

/-- The system of band codes started with one base node per band. -/
def initSys (S : System B) : System ℕ := (S.bands.mapIdx fun i b => (b.1, b.2.1, i), S.src, S.img)

/-- The function program of the base codes. -/
def initFp (S : System B) : List (FnNode B) := S.bands.map fun b => .base b.2.2

/-- **The reduction of a system** (Lemma 14.34): the records, newest first, and the function program. -/
def reduce (S : System B) : List Record × List (FnNode B) :=
  reduceAux ((initSys S).size + 1) (initSys S) (initFp S) []

namespace System

variable (S : System B)

/-- The initial system keeps the band lengths. -/
theorem lenOf_initSys (i : ℕ) : (initSys S).lenOf i = S.lenOf i := by
  unfold lenOf
  show ((S.bands.mapIdx fun i b => (b.1, b.2.1, i))[i]?.map Prod.fst).getD 0 = _
  rw [List.getElem?_mapIdx]
  cases S.bands[i]? <;> rfl

/-- The initial system keeps the reversal flags. -/
theorem revOf_initSys (i : ℕ) : (initSys S).revOf i = S.revOf i := by
  unfold revOf
  show ((S.bands.mapIdx fun i b => (b.1, b.2.1, i))[i]?.map fun b => b.2.1).getD false = _
  rw [List.getElem?_mapIdx]
  cases S.bands[i]? <;> rfl

/-- In the initial addressed system the `i`-th band has address `i`. -/
theorem fnAt_initSys {i : ℕ} (hi : i < S.bands.length) : (initSys S).fnAt i = i := by
  unfold fnAt fnOf
  show (((S.bands.mapIdx fun i b => (b.1, b.2.1, i))[i]?.map fun b => b.2.2).getD 0) = _
  rw [List.getElem?_mapIdx, List.getElem?_eq_getElem hi]
  rfl

/-- The initial system has the size of the given system. -/
theorem size_initSys : (initSys S).size = S.size := by
  unfold size
  change ((S.src.map (initSys S).lenOf)).sum = _
  rw [show (initSys S).lenOf = S.lenOf from funext (lenOf_initSys S)]

/-- The initial system has the permutation of the given system. -/
theorem perm_initSys : (initSys S).perm = S.perm := by
  have h1 : (initSys S).lenOf = S.lenOf := funext (lenOf_initSys S)
  have h2 : (initSys S).revOf = S.revOf := funext (revOf_initSys S)
  funext x
  simp only [perm, imgStart, offsetImg, h1, h2]
  rfl

/-- The initial addressed system has the same band positions. -/
theorem bandAt_initSys : (initSys S).bandAt = S.bandAt := by
  have h1 : (initSys S).lenOf = S.lenOf := funext (lenOf_initSys S)
  funext x
  simp only [bandAt, h1]
  rfl

variable {S}

/-- The initial system of a well-formed system is well formed. -/
theorem WF.initSys (hS : S.WF) : (Bands.initSys S).WF :=
  ⟨hS.nodup, hS.perm, fun i hi => by rw [lenOf_initSys]; exact hS.pos i hi⟩

/-- The initial function program is valid for the initial system of a well-formed system. -/
theorem fnOK_initSys (hS : S.WF) : FnOK (Bands.initSys S) (initFp S) := by
  intro i hi
  rw [fnAt_initSys S (lt_length_of_lenOf_pos S (hS.pos i hi)), initFp, List.length_map]
  exact lt_length_of_lenOf_pos S (hS.pos i hi)

/-- The function of a band of the started system is its base code. -/
theorem fnEval_initFp {V : Type} (ι : B → V → V) {i : ℕ} (hi : i < S.bands.length) :
    fnEval ι (initFp S) i = ι (S.bands[i]'hi).2.2 := by
  have key : ∀ (acc : List (V → V)) (L : List (Band B)),
      fnValuesFrom ι acc (L.map fun b => FnNode.base b.2.2) = acc ++ L.map fun b => ι b.2.2 := by
    intro acc L
    induction L generalizing acc with
    | nil => simp [fnValuesFrom]
    | cons b L ih =>
        simp only [List.map_cons, fnValuesFrom, FnNode.read, ih]
        simp
  unfold fnEval initFp
  rw [key [] S.bands, List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

end System

/-- **The reduction of a well-formed system runs** to the empty system. -/
theorem runs_reduce {S : System B} (hS : S.WF) : Runs (initSys S) (initFp S) (reduce S).1 (reduce S).2 := by
  obtain ⟨rs, fpf, hrun, hred⟩ := reduceAux_runs ((initSys S).size + 1) hS.initSys (System.fnOK_initSys hS)
    (Nat.lt_succ_self _)
  have e := hred []
  unfold reduce
  rw [e]
  simpa using hrun

end SymPlGH.Algorithm.Bands
