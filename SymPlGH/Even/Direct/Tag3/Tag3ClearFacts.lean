module

public import SymPlGH.Even.Direct.Tag3.Tag3ClearStepRuns

/-!
# The facts carried along the clearing of a white bigon

Theorem 14.10 and Lemma 14.23. Along the clearing of a white bigon the data of
the drawing keep the value, the written drawing, the face assignment and the plane drawing; they name their ribbons in
the slots of the steps done; the empty word of the move stays; the word program extends that of the state before the
move; the steps done form a run with the record clauses; and they are a typed step for every typing of the route with
physical labels of list `1` (Theorem 14.1, `StepFacts`). Every step of the clearing carries these
facts to the next step: a
corner pass (`StepFacts.pass`), a reading of a COPY node from another leg (`StepFacts.rotate`), a clearing through a
COPY node (`StepFacts.clearRoot`), a strip on the empty word (`StepFacts.insertRoot`) and a bundling read from the root
or from the corner (`StepFacts.bundleRoot`, `StepFacts.bundleCorner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A run extends the word program of its first drawing. -/
theorem StepsRecord.pre {ws : WordProgram} {e₀ b k₁ k₂ : ℕ} {D D' : ClearData} {E : List WiringEvent}
    (h : T.StepsRecord ws e₀ b k₁ k₂ D D' E) (pre : ∃ more, D.m.1 = ws ++ more) : ∃ more, D'.m.1 = ws ++ more := by
  obtain ⟨more, hm⟩ := pre
  obtain ⟨more', hm', -⟩ := h.prog
  exact ⟨more ++ more', by rw [hm', hm, List.append_assoc]⟩

/-- **The facts of the steps carried along the clearing**, from the data `D₀` before the clearing to the data `D` after
the steps before `kk`, the events `E` of these steps, over the word program `ws` of the state before the move. -/
structure StepFacts (ws : WordProgram) (M : LiveMap) (D₀ D : ClearData) (b kk e₀ : ℕ) (E : List WiringEvent) :
    Prop where
  value : macroDenote T.alphabet D₀.m = macroDenote T.alphabet D.m
  written : D.Written T M
  faces : D.Faces T M
  planar : D₀.m.toMap.IsPlanar → D.m.toMap.IsPlanar
  slots : SlotsBelow b kk D.m
  empty : D.m.1.word e₀ = []
  helen : e₀ < D.m.1.length
  pre : ∃ more, D.m.1 = ws ++ more
  record : T.StepsRecord ws e₀ b 0 kk D₀ D E
  typed : ∀ R : RouteTyping, T.PhysicalOne R → TypedStep T R D₀.m D.m

/-- The facts before the first step. -/
theorem StepFacts.start {M : LiveMap} {D₀ : ClearData} (hW : D₀.Written T M) (hF : D₀.Faces T M) {ws : WordProgram}
    {b e₀ : ℕ} (slots : SlotsBelow b 0 D₀.m) (empty : D₀.m.1.word e₀ = []) (helen : e₀ < D₀.m.1.length)
    (pre : ∃ more, D₀.m.1 = ws ++ more) : T.StepFacts ws M D₀ D₀ b 0 e₀ [] :=
  ⟨rfl, hW, hF, id, slots, empty, helen, pre, StepsRecord.refl T ws e₀ b 0 D₀,
    fun R _ => typedStep_refl T R D₀.m⟩

/-- The facts after the steps before `kk` hold after the steps before any later step. -/
theorem StepFacts.mono {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b kk e₀ : ℕ} {E : List WiringEvent}
    (S : T.StepFacts ws M D₀ D b kk e₀ E) {kk' : ℕ} (le : kk ≤ kk') : T.StepFacts ws M D₀ D b kk' e₀ E :=
  ⟨S.value, S.written, S.faces, S.planar, S.slots.mono le, S.empty, S.helen, S.pre,
    StepsRecord.widen T S.record le_rfl le, S.typed⟩

/-- **A corner pass carries the facts** to the next step; the corner has no fringe leaf after it. -/
theorem StepFacts.pass {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b kk e₀ : ℕ} {E : List WiringEvent}
    (S : T.StepFacts ws M D₀ D b kk e₀ E) {i : ℕ} (hi : i ∈ M.blackDarts) :
    T.StepFacts ws M D₀ (T.clearPassD M D i b kk e₀) b (kk + 1) e₀ (E ++ passEventsD D i b kk) ∧
      (T.clearPassD M D i b kk e₀).fringe i = [] := by
  obtain ⟨v, W', F', P', S', L', Wd', fr', ty⟩ := T.clearPassD_spec M D S.written S.faces hi b kk e₀ S.slots
    S.empty S.helen
  have R := T.clearPassD_record M D S.written hi b kk e₀ S.slots S.empty S.helen ws S.pre
  exact ⟨⟨S.value.trans v, W', F', fun pl => P' (S.planar pl), S', by rw [Wd' e₀ S.helen]; exact S.empty,
    lt_of_lt_of_le S.helen L', StepsRecord.pre T R S.pre,
    StepsRecord.trans T S.record R (Nat.zero_le _) (Nat.le_succ _) S.written W' S.slots,
    fun Rt P => (S.typed Rt P).trans T (ty Rt P)⟩, fr'⟩

/-- **Reading a COPY node from another leg carries the facts.** -/
theorem StepFacts.rotate {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b kk e₀ : ℕ} {E : List WiringEvent}
    (S : T.StepFacts ws M D₀ D b kk e₀ E) {v : ℕ} (hv : v ∈ M.vertexReps) (l' : List ℕ)
    (rot : (D.legs v).IsRotated l') : T.StepFacts ws M D₀ (T.rotateD D v l') b kk e₀ E := by
  obtain ⟨val, W', F', P', S', prog, -, ty⟩ := T.rotateD_spec M D S.written S.faces hv l' rot b kk S.slots
  have R := StepsRecord.trans T S.record (T.rotateD_record M D S.written hv l' rot ws e₀ b kk) (Nat.zero_le _) le_rfl
    S.written W' S.slots
  rw [List.append_nil] at R
  exact ⟨S.value.trans val, W', F', fun pl => P' (S.planar pl), S', by rw [prog]; exact S.empty,
    by rw [prog]; exact S.helen, by rw [prog]; exact S.pre, R, fun Rt P => (S.typed Rt P).trans T (ty Rt P)⟩

/-- **A clearing through a COPY node carries the facts** to the next step; the stem cleared is bare. -/
theorem StepFacts.clearRoot {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b kk e₀ : ℕ}
    {E : List WiringEvent} (S : T.StepFacts ws M D₀ D b kk e₀ E) {i : ℕ} (hi : i ∈ M.blackDarts) (ds : List ℕ)
    (hl : D.legs (M.vertex i) = D.root i :: ds.map D.root)
    (hds : (i :: ds).Perm (M.blackDarts.filter fun k => M.vertex k = M.vertex i)) (dsne : ds ≠ [])
    (adj : ∀ (pre : List ℕ) (a c : ℕ) (post : List ℕ), i :: ds = pre ++ a :: c :: post → M.rot (M.rot a) = c)
    (last : ∀ z, ds.getLast? = some z → M.rot (M.rot z) = i) :
    T.StepFacts ws M D₀ (T.clearRootD M D i ds b kk e₀) b (kk + 1) e₀
        (E ++ clearStepEvents D.m b kk (ds.map D.root) (D.stem i)) ∧
      (T.clearRootD M D i ds b kk e₀).stem i = [] := by
  obtain ⟨v, W', F', P', S', L', Wd', bare, ty⟩ := T.clearRootD_spec M D S.written S.faces hi ds hl hds dsne adj
    last b kk e₀ S.slots S.empty S.helen
  have R := T.clearRootD_record M D S.written hi ds hl hds dsne b kk e₀ S.slots S.empty S.helen ws S.pre
  exact ⟨⟨S.value.trans v, W', F', fun pl => P' (S.planar pl), S', by rw [Wd' e₀ S.helen]; exact S.empty,
    lt_of_lt_of_le S.helen L', StepsRecord.pre T R S.pre,
    StepsRecord.trans T S.record R (Nat.zero_le _) (Nat.le_succ _) S.written W' S.slots,
    fun Rt P => (S.typed Rt P).trans T (ty Rt P)⟩, bare⟩

/-- **A strip on the empty word carries the facts** to the next step; the strip is the first of the stem. -/
theorem StepFacts.insertRoot {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b kk e₀ : ℕ}
    {E : List WiringEvent} (S : T.StepFacts ws M D₀ D b kk e₀ E) {i : ℕ} (hi : i ∈ M.blackDarts) (others : List ℕ)
    (hl : D.legs (M.vertex i) = D.root i :: others) :
    T.StepFacts ws M D₀ (T.insertRootD M D i others b kk e₀) b (kk + 1) e₀ E ∧
      (T.insertRootD M D i others b kk e₀).stem i =
        (sweepName b kk 1, sweepName b kk 2, D.root i, false) :: D.stem i := by
  obtain ⟨v, W', F', P', S', prog, stem', ty⟩ := T.insertRootD_spec M D S.written S.faces hi others hl b kk e₀
    S.slots S.empty S.helen
  have R := StepsRecord.trans T S.record (T.insertRootD_record M D S.written hi others hl b kk e₀ S.slots S.empty
    S.helen ws) (Nat.zero_le _) (Nat.le_succ _) S.written W' S.slots
  rw [List.append_nil] at R
  exact ⟨⟨S.value.trans v, W', F', fun pl => P' (S.planar pl), S', by rw [prog]; exact S.empty,
    by rw [prog]; exact S.helen, by rw [prog]; exact S.pre, R, fun Rt P => (S.typed Rt P).trans T (ty Rt P)⟩, stem'⟩

/-- **A bundling from the root carries the facts** to the next step; the stem is one strip. -/
theorem StepFacts.bundleRoot {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b kk e₀ : ℕ}
    {E : List WiringEvent} (S : T.StepFacts ws M D₀ D b kk e₀ E) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ne : D.stem i ≠ []) :
    T.StepFacts ws M D₀ (T.bundleRootD M D i b kk e₀) b (kk + 1) e₀ (E ++ bundleEventsD D.m (D.stem i) b kk) ∧
      (T.bundleRootD M D i b kk e₀).stem i = [(sweepName b kk 3, sweepName b kk 4, legName (M.name i), true)] := by
  obtain ⟨v, W', F', P', S', L', Wd', stem', ty⟩ := T.bundleRootD_spec M D S.written S.faces hi ne b kk e₀
    S.slots S.empty S.helen
  have R := T.bundleRootD_record M D S.written hi ne b kk e₀ S.slots S.empty S.helen ws S.pre
  exact ⟨⟨S.value.trans v, W', F', fun pl => P' (S.planar pl), S', by rw [Wd' e₀ S.helen]; exact S.empty,
    lt_of_lt_of_le S.helen L', StepsRecord.pre T R S.pre,
    StepsRecord.trans T S.record R (Nat.zero_le _) (Nat.le_succ _) S.written W' S.slots,
    fun Rt P => (S.typed Rt P).trans T (ty Rt P)⟩, stem'⟩

/-- **A bundling from the corner carries the facts** to the next step; the stem is one strip. -/
theorem StepFacts.bundleCorner {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b kk e₀ : ℕ}
    {E : List WiringEvent} (S : T.StepFacts ws M D₀ D b kk e₀ E) {i : ℕ} (hi : i ∈ M.blackDarts)
    (ne : D.stem i ≠ []) :
    T.StepFacts ws M D₀ (T.bundleCornerD M D i b kk e₀) b (kk + 1) e₀
        (E ++ bundleEventsD D.m (revLinks (D.root i) (D.stem i)) b kk) ∧
      (T.bundleCornerD M D i b kk e₀).stem i = [(sweepName b kk 3, sweepName b kk 4, legName (M.name i), false)] := by
  obtain ⟨v, W', F', P', S', L', Wd', stem', ty⟩ := T.bundleCornerD_spec M D S.written S.faces hi ne b kk e₀
    S.slots S.empty S.helen
  have R := T.bundleCornerD_record M D S.written hi ne b kk e₀ S.slots S.empty S.helen ws S.pre
  exact ⟨⟨S.value.trans v, W', F', fun pl => P' (S.planar pl), S', by rw [Wd' e₀ S.helen]; exact S.empty,
    lt_of_lt_of_le S.helen L', StepsRecord.pre T R S.pre,
    StepsRecord.trans T S.record R (Nat.zero_le _) (Nat.le_succ _) S.written W' S.slots,
    fun Rt P => (S.typed Rt P).trans T (ty Rt P)⟩, stem'⟩

end ReplayTable

end SymPlGH.Record.Direct
