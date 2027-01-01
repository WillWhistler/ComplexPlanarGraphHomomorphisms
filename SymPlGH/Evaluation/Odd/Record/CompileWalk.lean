module

public import SymPlGH.Evaluation.Odd.Record.CompileValue

/-!
# The walk invariant of the expanded diagram

See Section 15. Along the walk of a plane tree code the tree
state is the sum over colourings of the vertices entered so far (`WalkState.entered`) of the
product of `q^{-1/2} H` over the tree edges crossed and of the fields of the entered vertices,
restricted to the colourings reading the colours of the legs: the legs met so far, then the
current path (`WalkInv`).

The letters carry degrees. A leg has degree `-1`; the carrier of a vertex `v` on the current path
has charge `m_v - Σ r_i` (`carrierCharge`), at its canonical degree, with `m_v` the darts of `v` met so far
(`dartsMet`: its legs and the tree edges crossed at it) and `r_i` the grades of its marks. A vertex left by a
step up meets no dart afterwards (`dartsMet_stable`), so its carrier is closed at the charge
it has at the end of the walk (`walkInv_buildWalk`, hypothesis `close`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH.Geometry
open scoped BigOperators

variable {L : ExactFieldPresentation}

/-! ## The darts met by the walk -/

/-- The darts of the vertex `v` met by the walk so far: its legs and the tree edges crossed at
it. -/
def dartsMet (g : GraphCode) (st : WalkState) (v : VertexCode) : ℕ :=
  (st.legs.filter fun y => y.2 = v).length + (st.downs.filter fun e => (farEnd g e v).isSome).length

/-- If an edge goes from `v` to `w`, any vertex at which it has a far end is `v` or `w`. -/
theorem farEnd_isSome_cases {g : GraphCode} {e : ℕ} {v w u : VertexCode}
    (hf : farEnd g e v = some w) (hu : (farEnd g e u).isSome) : u = v ∨ u = w := by
  unfold farEnd at hf hu
  cases hab : g.edges[e]? with
  | none => rw [hab] at hf; cases hf
  | some ab =>
    obtain ⟨a, b⟩ := ab
    rw [hab] at hf hu
    simp only at hf hu
    by_cases h1 : v = (false, a)
    · rw [ite_of_pos h1] at hf
      cases hf
      by_cases h3 : u = (false, a)
      · exact Or.inl (h3.trans h1.symm)
      · rw [ite_of_neg h3] at hu
        by_cases h4 : u = (true, b)
        · exact Or.inr h4
        · rw [ite_of_neg h4] at hu; cases hu
    · rw [ite_of_neg h1] at hf
      by_cases h2 : v = (true, b)
      · rw [ite_of_pos h2] at hf
        cases hf
        by_cases h3 : u = (false, a)
        · exact Or.inr h3
        · rw [ite_of_neg h3] at hu
          by_cases h4 : u = (true, b)
          · exact Or.inl (h4.trans h2.symm)
          · rw [ite_of_neg h4] at hu; cases hu
      · rw [ite_of_neg h2] at hf; cases hf

/-- A vertex with a far end on an edge is an end of the edge. -/
theorem farEnd_isSome_edgeLegs {g : GraphCode} {e : ℕ} {u : VertexCode}
    (hu : (farEnd g e u).isSome) : ∃ y ∈ edgeLegs g e, y.2 = u := by
  unfold farEnd at hu
  unfold edgeLegs
  cases hab : g.edges[e]? with
  | none => rw [hab] at hu; cases hu
  | some ab =>
    obtain ⟨a, b⟩ := ab
    rw [hab] at hu
    simp only at hu ⊢
    by_cases h3 : u = (false, a)
    · exact ⟨(e, (false, a)), by simp, h3.symm⟩
    · rw [ite_of_neg h3] at hu
      by_cases h4 : u = (true, b)
      · exact ⟨(e, (true, b)), by simp, h4.symm⟩
      · rw [ite_of_neg h4] at hu; cases hu

/-- A vertex with a far end has a far end. -/
theorem farEnd_isSome_self {g : GraphCode} {e : ℕ} {v w : VertexCode}
    (hf : farEnd g e v = some w) : (farEnd g e v).isSome := by
  rw [hf]; rfl

/-- The far end of a vertex has a far end. -/
theorem farEnd_isSome_far {g : GraphCode} {e : ℕ} {v w : VertexCode}
    (hf : farEnd g e v = some w) : (farEnd g e w).isSome := by
  unfold farEnd at hf ⊢
  cases hab : g.edges[e]? with
  | none => rw [hab] at hf; cases hf
  | some ab =>
    obtain ⟨a, b⟩ := ab
    rw [hab] at hf
    simp only at hf ⊢
    by_cases h1 : v = (false, a)
    · rw [ite_of_pos h1] at hf
      cases hf
      simp
    · rw [ite_of_neg h1] at hf
      by_cases h2 : v = (true, b)
      · rw [ite_of_pos h2] at hf
        cases hf
        simp
      · rw [ite_of_neg h2] at hf; cases hf

/-- A walk step extends the entered vertices. -/
theorem walkStep_entered_prefix {g : GraphCode} {st st' : WalkState} {step : WalkStep}
    (h : walkStep g st step = some st') : st.entered <+: st'.entered := by
  obtain ⟨tag, e⟩ := step
  unfold walkStep at h
  split at h
  · obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact List.prefix_append _ _
  · cases h
    exact List.prefix_refl _
  · obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact List.prefix_refl _
  · cases h

/-- A walk run extends the entered vertices. -/
theorem walkRun_entered_prefix (g : GraphCode) : ∀ (walk : List WalkStep) (st st' : WalkState),
    walkRun g st walk = some st' → st.entered <+: st'.entered
  | [], st, st', h => by
    cases h
    exact List.prefix_refl _
  | step :: rest, st, st', h => by
    simp only [walkRun] at h
    cases hs : walkStep g st step with
    | none => rw [hs] at h; cases h
    | some st₁ =>
      rw [hs] at h
      exact (walkStep_entered_prefix hs).trans (walkRun_entered_prefix g rest st₁ st' h)

/-- A down step along `e` adds one met dart at `u` when `e` has a far end from `u`, and none
    otherwise. -/
theorem dartsMet_down (g : GraphCode) (st : WalkState) (S E : List VertexCode) (e : ℕ)
    (u : VertexCode) :
    dartsMet g ⟨S, E, st.legs, st.downs ++ [e]⟩ u =
      dartsMet g st u + if (farEnd g e u).isSome then 1 else 0 := by
  unfold dartsMet
  cases h : (farEnd g e u).isSome <;> simp [List.filter_append, h, Nat.add_assoc]

/-- **A vertex off the current path meets no further dart**: along a walk whose entered vertices
are distinct at the end, an entered vertex off the path keeps the darts it has met. -/
theorem dartsMet_stable (g : GraphCode) : ∀ (walk : List WalkStep) (st st' : WalkState),
    walkRun g st walk = some st' → st'.entered.Nodup → ∀ v ∈ st.entered, v ∉ st.stack →
      dartsMet g st' v = dartsMet g st v
  | [], st, st', h, _, _, _, _ => by cases h; rfl
  | step :: rest, st, st', h, hnd, v, hv, hvs => by
    simp only [walkRun] at h
    cases hs : walkStep g st step with
    | none => rw [hs] at h; cases h
    | some st₁ =>
      rw [hs] at h
      have hpre : st₁.entered <+: st'.entered := walkRun_entered_prefix g rest st₁ st' h
      have hnd₁ : st₁.entered.Nodup := hnd.sublist hpre.sublist
      obtain ⟨tag, e⟩ := step
      rcases hst : st.stack with _ | ⟨u, tail⟩
      · simp [walkStep, hst] at hs
      have hvu : v ≠ u := fun h => hvs (by rw [hst, h]; simp)
      rcases tag with _ | _ | _ | tag
      · simp only [walkStep, hst] at hs
        obtain ⟨w, hf, rfl⟩ := Option.map_eq_some_iff.mp hs
        have hw : w ∉ st.entered := by
          intro hw
          have := (List.nodup_append.mp hnd₁).2.2 w hw w (by simp)
          exact this rfl
        have hvw : v ≠ w := fun h => hw (h ▸ hv)
        rw [dartsMet_stable g rest _ st' h hnd v (by simp [hv]) (by
          simp only [List.mem_cons, not_or]
          refine ⟨hvw, hvu, fun ht => hvs (by rw [hst]; exact List.mem_cons_of_mem _ ht)⟩)]
        have hnot : (farEnd g e v).isSome = false := by
          cases hc : (farEnd g e v).isSome
          · rfl
          · rcases farEnd_isSome_cases hf hc with h' | h'
            · exact absurd h' hvu
            · exact absurd h' hvw
        simp [dartsMet, List.filter_append, hnot]
      · rcases tail with _ | ⟨u', rest'⟩
        · simp [walkStep, hst] at hs
        simp only [walkStep, hst, Option.some.injEq] at hs
        subst hs
        rw [dartsMet_stable g rest _ st' h hnd v hv (by
          intro ht
          exact hvs (by rw [hst]; exact List.mem_cons_of_mem _ ht))]
        rfl
      · simp only [walkStep, hst] at hs
        obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hs
        rw [dartsMet_stable g rest _ st' h hnd v hv (by rw [hst] at hvs; exact hvs)]
        simp [dartsMet, List.filter_append, Ne.symm hvu]
      · simp [walkStep, hst] at hs

/-- The sum of the grades of the marks of a vertex, as a charge modulo `N`. -/
def vertexGrade {q : ℕ} {Pr : Presentation q q} (Res : ResiduePalette Pr) (N : ℕ)
    (x : FieldedInput Pr) (v : VertexCode) : ZMod N :=
  ((ExpansionTable.marksAt x v).map (fieldCharge Res N v.1)).sum

/-- **The charge of the carrier** of a vertex: the darts met so far minus the grades of its
marks. -/
def carrierCharge {q : ℕ} {Pr : Presentation q q} (Res : ResiduePalette Pr) (N : ℕ)
    (x : FieldedInput Pr) (st : WalkState) (v : VertexCode) : ZMod N :=
  (dartsMet x.graph.val st v : ZMod N) - vertexGrade Res N x v

/-- The labels of the word of a walk state: a leg of degree `-1` for each leg met, then the
carriers of the current path at the canonical degrees of their charges. -/
def walkLabels {q : ℕ} {Pr : Presentation q q} (Res : ResiduePalette Pr) (N : ℕ) [NeZero N]
    (x : FieldedInput Pr) (st : WalkState) : List (LegLabel N) :=
  st.legs.map (fun y => legLabel N y.2.1) ++
    st.stack.map fun v => (v.1, Degree.canon (carrierCharge Res N x st v))

namespace ExpansionTable

variable {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q} {Res : ResiduePalette Pr} {N : ℕ} [NeZero N]
  {embed : Pr.field.K →+* L.K}
variable (T : ExpansionTable R Pr Res N embed) {root : L.K} (TL : T.Laws root) [NeZero q]

/-- The fields of a list of marks at one colour. -/
def marksValue (s : Bool) (js : List (Fin (shoreFields Pr s).length)) (x : Fin q) : L.K :=
  (js.map fun j => embed ((shoreFields Pr s).get j x)).prod

omit [NeZero N] [NeZero q] in
/-- In `X ++ a :: Y`, the first `|X|` entries are `X`, the entries after position `|X|` are `Y`,
    and the entry at `|X|` is `a`. -/
theorem take_append_cons {α : Type} (X Y : List α) (a : α) :
    (X ++ a :: Y).take X.length = X ∧ (X ++ a :: Y).drop (X.length + 1) = Y ∧
      (X ++ a :: Y)[X.length]? = some a := by
  refine ⟨by simp, ?_, by simp⟩
  rw [← List.drop_drop]
  simp

omit [NeZero N] [NeZero q] in
/-- The charge of `X ++ ℓ :: Y` at position `|X|` is the charge of `ℓ`. -/
theorem chargeAt_mid (X Y : List (LegLabel N)) (ℓ : LegLabel N) :
    chargeAt (X ++ ℓ :: Y) X.length = ℓ.2.charge :=
  chargeAt_of_getElem? (take_append_cons X Y ℓ).2.2

omit [NeZero q] in
/-- A node step at the middle of a leg list. -/
theorem nodeAt_mid (B : T.Build) (X Y : List (LegLabel N)) (s : Bool) (c : ZMod N)
    (hB : B.1 = X ++ (s, Degree.canon c) :: Y) :
    B.1[X.length]? = some (s, Degree.canon (chargeAt B.1 X.length)) ∧
      (T.nodeAt B X.length s).1 = X ++ (s, Degree.negOne) :: (s, Degree.canon (c + 1)) :: Y := by
  obtain ⟨t1, t2, t3⟩ := take_append_cons X Y (s, Degree.canon c)
  have hc : chargeAt B.1 X.length = c := by rw [hB, chargeAt_mid, Degree.charge_canon]
  have hp : B.1[X.length]? = some (s, Degree.canon (chargeAt B.1 X.length)) := by rw [hc, hB]; exact t3
  refine ⟨hp, ?_⟩
  rw [T.nodeAt_fst, ite_of_pos hp, hc, hB, t1, t2]
  simp

omit [NeZero q] in
/-- A field node step at the middle of a leg list. -/
theorem fieldNodeAt_mid (B : T.Build) (X Y : List (LegLabel N)) (s : Bool) (c : ZMod N)
    (j : Fin (shoreFields Pr s).length) (hB : B.1 = X ++ (s, Degree.canon c) :: Y) :
    B.1[X.length]? = some (s, Degree.canon (chargeAt B.1 X.length)) ∧
      (T.fieldNodeAt B X.length s j).1 =
        X ++ (s, Degree.canon (c - fieldCharge Res N s j)) :: (s, Degree.canon (fieldCharge Res N s j)) :: Y := by
  obtain ⟨t1, t2, t3⟩ := take_append_cons X Y (s, Degree.canon c)
  have hc : chargeAt B.1 X.length = c := by rw [hB, chargeAt_mid, Degree.charge_canon]
  have hp : B.1[X.length]? = some (s, Degree.canon (chargeAt B.1 X.length)) := by rw [hc, hB]; exact t3
  refine ⟨hp, ?_⟩
  rw [T.fieldNodeAt_fst, ite_of_pos hp, hc, hB, t1, t2]
  simp

omit [NeZero q] in
/-- An edge step at the middle of a leg list. -/
theorem edgeAt_mid (B : T.Build) (X Y : List (LegLabel N)) (s : Bool)
    (hB : B.1 = X ++ (s, Degree.negOne) :: Y) :
    B.1[X.length]? = some (s, Degree.negOne) ∧ (T.edgeAt B X.length s).1 = X ++ (!s, Degree.one) :: Y := by
  obtain ⟨t1, t2, t3⟩ := take_append_cons X Y (s, Degree.negOne)
  have hp : B.1[X.length]? = some (s, Degree.negOne) := by rw [hB]; exact t3
  refine ⟨hp, ?_⟩
  rw [T.edgeAt_fst, ite_of_pos hp, hB, t1, t2]
  simp

include TL in
/-- Field steps keep the representation of the value. -/
theorem represents_fieldsAt (s : Bool) (A Bl : List ℕ) (i : ℕ) {M : ℕ} :
    ∀ (js : List (Fin (shoreFields Pr s).length)) (B : T.Build) (W : (Fin M → Fin q) → L.K)
      (X Y : List (LegLabel N)) (c : ZMod N), X.length = A.length → Y.length = Bl.length →
      B.1 = X ++ (s, Degree.canon c) :: Y →
      Represents R.signatureMat B.2 (sumForm (A ++ [i] ++ Bl) W) →
      (T.fieldsAt A.length s B js).1 = X ++ (s, Degree.canon (c - (js.map (fieldCharge Res N s)).sum)) :: Y ∧
        Represents R.signatureMat (T.fieldsAt A.length s B js).2
          (sumForm (A ++ [i] ++ Bl) (fun c => marksValue (embed := embed) s js (extend c i) * W c))
  | [], B, W, X, Y, c, _, _, hB1, hB => by
    refine ⟨by simp only [fieldsAt]; simpa using hB1, ?_⟩
    show Represents R.signatureMat B.2 _
    simpa [marksValue] using hB
  | j :: js, B, W, X, Y, c, hX, hY, hB1, hB => by
    have hlen : B.1.length = A.length + 1 + Bl.length := by rw [hB1]; simp; omega
    obtain ⟨hp, f1⟩ := T.fieldNodeAt_mid B X Y s c j hB1
    rw [hX] at hp f1
    have h1 := T.represents_fieldNodeAt TL B A.length s j A Bl i W rfl hp hlen hB
    have hp1 : (T.fieldNodeAt B A.length s j).1[A.length + 1]? =
        some (s, Degree.canon (fieldCharge Res N s j)) := by
      rw [f1]; simp [hX]
    have hlen1 : (T.fieldNodeAt B A.length s j).1.length = (A.length + 1) + 1 + Bl.length := by
      rw [f1]; simp; omega
    have h2 := T.represents_effect (T.fieldNodeAt B A.length s j) (A.length + 1)
      (s, Degree.canon (fieldCharge Res N s j)) (T.fieldEffect s j) (T.fieldEffect_in s j)
      (T.fieldEffect_out s j) _ (T.field_coupon TL s j) (A ++ [i]) Bl i W
      (by simp) hp1 hlen1 (by rw [show A ++ [i] ++ [i] ++ Bl = A ++ [i, i] ++ Bl by simp]; exact h1)
    have f2 : (T.fieldAt (T.fieldNodeAt B A.length s j) (A.length + 1) s j).1 =
        X ++ (s, Degree.canon (c - fieldCharge Res N s j)) :: Y := by
      rw [T.fieldAt_fst, ite_of_pos hp1, f1]
      have := take_append_cons (X ++ [(s, Degree.canon (c - fieldCharge Res N s j))]) Y
        (s, Degree.canon (fieldCharge Res N s j))
      simp only [List.length_append, List.length_singleton, hX] at this
      rw [show X ++ (s, Degree.canon (c - fieldCharge Res N s j)) ::
          (s, Degree.canon (fieldCharge Res N s j)) :: Y =
        X ++ [(s, Degree.canon (c - fieldCharge Res N s j))] ++
          (s, Degree.canon (fieldCharge Res N s j)) :: Y by simp,
        this.1, this.2.1]
      simp
    obtain ⟨e1, e2⟩ := represents_fieldsAt s A Bl i js
      (T.fieldAt (T.fieldNodeAt B A.length s j) (A.length + 1) s j) _ X Y
      (c - fieldCharge Res N s j) hX hY f2 h2
    refine ⟨?_, ?_⟩
    · show (T.fieldsAt A.length s (T.fieldAt (T.fieldNodeAt B A.length s j) (A.length + 1) s j)
        js).1 = _
      rw [e1]
      simp only [List.map_cons, List.sum_cons]
      congr 4
      ring
    · show Represents R.signatureMat
        (T.fieldsAt A.length s (T.fieldAt (T.fieldNodeAt B A.length s j) (A.length + 1) s j) js).2 _
      convert e2 using 2
      funext c
      simp only [marksValue, List.map_cons, List.prod_cons]
      ring

/-! ## The walk invariant -/

variable (x : FieldedInput Pr)

/-- The colour of a vertex under a colouring of the entered vertices. -/
def kappa (E : List VertexCode) {M : ℕ} (c : Fin M → Fin q) (v : VertexCode) : Fin q :=
  extend c (E.idxOf v)

/-- The weight `q^{-1/2} H` of an edge under a colouring of the vertices. -/
def edgeVal (κ : VertexCode → Fin q) (e : ℕ) : L.K :=
  match x.graph.val.edges[e]? with
  | some (a, b) => T.invRoot * embed (Pr.block (κ (false, a)) (κ (true, b)))
  | none => 1

/-- The fields of a vertex under a colouring of the vertices. -/
def markVal (κ : VertexCode → Fin q) (v : VertexCode) : L.K :=
  marksValue (embed := embed) v.1 (marksAt x v) (κ v)

/-- The weight of a walk state: the tree edges crossed and the fields of the entered
vertices. -/
def walkWeight (st : WalkState) (c : Fin st.entered.length → Fin q) : L.K :=
  (st.downs.map (T.edgeVal x (kappa st.entered c))).prod *
    (st.entered.map (markVal (embed := embed) x (kappa st.entered c))).prod

/-- The vertices of the legs of a walk state: the legs met, then the current path. -/
def walkWord (st : WalkState) : List VertexCode := st.legs.map Prod.snd ++ st.stack

/-- **The walk invariant**: the labels of the word of legs and the sum over colourings. -/
def WalkInv (st : WalkState) (B : T.Build) : Prop :=
  B.1 = walkLabels Res N x st ∧
    Represents R.signatureMat B.2
      (sumForm ((walkWord st).map st.entered.idxOf) (T.walkWeight x st))

/-- The bookkeeping of a walk state. -/
structure WalkGood (st : WalkState) : Prop where
  stack_ne : st.stack ≠ []
  word_mem : ∀ v ∈ walkWord st, v ∈ st.entered
  downs_mem : ∀ e ∈ st.downs, ∀ y ∈ edgeLegs x.graph.val e, y.2 ∈ st.entered
  nodup : st.entered.Nodup
  downs_valid : ∀ e ∈ st.downs, e < x.graph.val.edges.length
  stack_nodup : st.stack.Nodup

omit [NeZero q] in
/-- The walk labels with a vertex on the stack. -/
theorem walkLabels_cons (st : WalkState) (v : VertexCode) (tail : List VertexCode)
    (hst : st.stack = v :: tail) :
    walkLabels Res N x st = st.legs.map (fun y => legLabel N y.2.1) ++
      (v.1, Degree.canon (carrierCharge Res N x st v)) ::
        tail.map fun u => (u.1, Degree.canon (carrierCharge Res N x st u)) := by
  simp [walkLabels, hst]

omit [NeZero N] [NeZero q] in
/-- The leg labels have the length of the legs. -/
theorem length_legLabels (st : WalkState) :
    (st.legs.map (fun y => legLabel N y.2.1)).length = st.legs.length := by simp

include TL in
/-- **A leg** splits a leg of degree `-1` off the carrier. -/
theorem walkInv_leg (st : WalkState) (B : T.Build) (v : VertexCode) (tail : List VertexCode)
    (hst : st.stack = v :: tail) (hnd : st.stack.Nodup) (e : ℕ) (hinv : T.WalkInv x st B) :
    T.WalkInv x { st with legs := st.legs ++ [(e, v)] } (T.nodeAt B st.legs.length v.1) := by
  obtain ⟨h1, h2⟩ := hinv
  set Lg := st.legs.map (fun y => legLabel N y.2.1) with hLg
  have hw : walkWord st = st.legs.map Prod.snd ++ v :: tail := by rw [walkWord, hst]
  have hX : Lg.length = st.legs.length := length_legLabels (N := N) st
  have hB1 := h1.trans (walkLabels_cons x st v tail hst)
  obtain ⟨hp, f1⟩ := T.nodeAt_mid B Lg _ v.1 _ hB1
  rw [hX] at hp f1
  have hlen : B.1.length = st.legs.length + 1 + (tail.map st.entered.idxOf).length := by
    rw [hB1]
    simp only [List.length_append, List.length_cons, List.length_map]
    omega
  have hl : (walkWord st).map st.entered.idxOf =
      (st.legs.map Prod.snd).map st.entered.idxOf ++ [st.entered.idxOf v] ++
        tail.map st.entered.idxOf := by
    rw [hw]
    simp
  rw [hl] at h2
  have h3 := T.represents_nodeAt TL B st.legs.length v.1 _ _ (st.entered.idxOf v) _
    (by simp) hp hlen h2
  have hvt : v ∉ tail := by rw [hst] at hnd; exact (List.nodup_cons.mp hnd).1
  constructor
  · set st' : WalkState := { st with legs := st.legs ++ [(e, v)] } with hst'
    have hv : carrierCharge Res N x st' v = carrierCharge Res N x st v + 1 := by
      simp [hst', carrierCharge, dartsMet, List.filter_append]
      ring
    have ht : tail.map (fun u => (u.1, Degree.canon (carrierCharge Res N x st' u))) =
        tail.map (fun u => (u.1, Degree.canon (carrierCharge Res N x st u))) := by
      refine List.map_congr_left (fun u hu => ?_)
      have : v ≠ u := fun h => hvt (h ▸ hu)
      simp [hst', carrierCharge, dartsMet, List.filter_append, this]
    rw [f1, walkLabels_cons x st' v tail hst, hv, ht]
    simp [hst', hLg, legLabel]
  · have hw' : walkWord { st with legs := st.legs ++ [(e, v)] } =
        st.legs.map Prod.snd ++ v :: v :: tail := by simp [walkWord, hst]
    have hl' : (walkWord { st with legs := st.legs ++ [(e, v)] }).map st.entered.idxOf =
        (st.legs.map Prod.snd).map st.entered.idxOf ++ [st.entered.idxOf v, st.entered.idxOf v] ++
          tail.map st.entered.idxOf := by
      rw [hw']
      simp
    rw [hl']
    exact h3

omit [NeZero q] in
/-- The value of an edge depends only on the colours of its legs. -/
theorem edgeVal_congr (κ κ' : VertexCode → Fin q) (e : ℕ)
    (h : ∀ y ∈ edgeLegs x.graph.val e, κ y.2 = κ' y.2) :
    T.edgeVal x κ e = T.edgeVal x κ' e := by
  unfold edgeVal
  unfold edgeLegs at h
  split
  · next a b hab =>
    rw [hab] at h
    rw [h (e, (false, a)) (by simp), h (e, (true, b)) (by simp)]
  · rfl

omit [NeZero q] in
/-- The value of an edge from `v` to `w` is the inverse root times the embedded block entry at the
    colours of `v` and `w`. -/
theorem edgeVal_far (κ : VertexCode → Fin q) (e : ℕ) {v w : VertexCode}
    (hf : farEnd x.graph.val e v = some w) :
    T.edgeVal x κ e = T.invRoot * embed (blockAt Pr v.1 (κ v) (κ w)) := by
  unfold farEnd at hf
  unfold edgeVal
  split at hf
  · next a b hab =>
    try rw [hab]
    split_ifs at hf with h1 h2
    · cases hf
      subst h1
      rfl
    · cases hf
      subst h2
      rfl
  · cases hf

omit [NeZero q] in
/-- The far end is on the other side. -/
theorem farEnd_side {e : ℕ} {v w : VertexCode} (hf : farEnd x.graph.val e v = some w) :
    w.1 = !v.1 := by
  unfold farEnd at hf
  split at hf
  · split_ifs at hf with h1 h2
    · cases hf; subst h1; rfl
    · cases hf; subst h2; rfl
  · cases hf

omit [NeZero q] in
/-- An edge with a far end is an edge of the graph. -/
theorem farEnd_lt {e : ℕ} {v w : VertexCode} (hf : farEnd x.graph.val e v = some w) :
    e < x.graph.val.edges.length := by
  unfold farEnd at hf
  split at hf
  · next a b hab => exact (List.getElem?_eq_some_iff.mp hab).1
  · cases hf

omit [NeZero q] in
/-- Every leg of an edge with ends `v` and `w` lies at `v` or `w`. -/
theorem farEnd_legs {e : ℕ} {v w : VertexCode} (hf : farEnd x.graph.val e v = some w) :
    ∀ y ∈ edgeLegs x.graph.val e, y.2 = v ∨ y.2 = w := by
  unfold farEnd at hf
  unfold edgeLegs
  split at hf
  · next a b hab =>
    split_ifs at hf with h1 h2
    · cases hf; subst h1; simp
    · cases hf; subst h2; simp
  · cases hf


include TL in
/-- **A step down** across the tree edge `e` to the new vertex `w`: a leg split off the carrier
is mapped to the carrier of `w` at degree `1`, the canonical degree of the charge `1`, which receives the fields
of `w`. -/
theorem walkInv_down (st : WalkState) (B : T.Build) (v : VertexCode) (tail : List VertexCode)
    (hst : st.stack = v :: tail) (e : ℕ) (w : VertexCode)
    (hf : farEnd x.graph.val e v = some w) (hgood : WalkGood x st) (hw : w ∉ st.entered)
    (hinv : T.WalkInv x st B) :
    T.WalkInv x ⟨w :: v :: tail, st.entered ++ [w], st.legs, st.downs ++ [e]⟩
      (T.fieldsAt st.legs.length w.1
        (T.edgeAt (T.nodeAt B st.legs.length v.1) st.legs.length v.1) (marksAt x w)) := by
  obtain ⟨h1, h2⟩ := hinv
  set p := st.legs.length with hpdef
  have hside : w.1 = !v.1 := farEnd_side x hf
  have hmem : ∀ u ∈ walkWord st, u ∈ st.entered := hgood.word_mem
  have hvE : v ∈ st.entered := hmem v (by simp [walkWord, hst])
  have hw0 : walkWord st = st.legs.map Prod.snd ++ v :: tail := by rw [walkWord, hst]
  set A := (st.legs.map Prod.snd).map st.entered.idxOf with hAdef
  set Bl := tail.map st.entered.idxOf with hBldef
  have hA : A.length = p := by simp [hAdef, hpdef]
  set Lg := st.legs.map (fun y => legLabel N y.2.1) with hLg
  have hX : Lg.length = p := length_legLabels (N := N) st
  set Tl := tail.map fun u => (u.1, Degree.canon (carrierCharge Res N x st u)) with hTl
  have hB1 : B.1 = Lg ++ (v.1, Degree.canon (carrierCharge Res N x st v)) :: Tl :=
    h1.trans (walkLabels_cons x st v tail hst)
  obtain ⟨hp, f3⟩ := T.nodeAt_mid B Lg Tl v.1 _ hB1
  rw [hX] at hp f3
  have hlen : B.1.length = p + 1 + Bl.length := by
    rw [hB1]
    simp only [List.length_append, List.length_cons, List.length_map, hBldef, hTl, hLg, hpdef]
    omega
  have hl : (walkWord st).map st.entered.idxOf = A ++ [st.entered.idxOf v] ++ Bl := by
    rw [hw0]
    simp [hAdef, hBldef]
  rw [hl] at h2
  -- the copy
  have h3 := T.represents_nodeAt TL B p v.1 A Bl (st.entered.idxOf v) _ hA hp hlen h2
  obtain ⟨hp3, f4⟩ := T.edgeAt_mid (T.nodeAt B p v.1) Lg
    ((v.1, Degree.canon (carrierCharge Res N x st v + 1)) :: Tl) v.1 f3
  rw [hX] at hp3 f4
  have hlen3 : (T.nodeAt B p v.1).1.length = p + 1 + (st.entered.idxOf v :: Bl).length := by
    rw [f3]
    simp only [List.length_append, List.length_cons, List.length_map, hBldef, hTl, hLg, hpdef]
    omega
  have hlt : ∀ j ∈ A ++ [st.entered.idxOf v] ++ Bl, j < st.entered.length := by
    intro j hj
    rw [← hl] at hj
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hj
    exact List.idxOf_lt_length_of_mem (hmem u hu)
  -- the edge map
  have h4 := T.represents_edgeAt TL (T.nodeAt B p v.1) p v.1 A (st.entered.idxOf v :: Bl) (st.entered.idxOf v)
    (M := st.entered.length) (fun j hj => hlt j (by simp [hj]))
    (fun j hj => hlt j (by simp at hj ⊢; tauto)) (hlt _ (by simp)) _ hA hp3 hlen3
    (by simpa using h3)
  rw [← hside, ← Degree.canon_one] at f4
  -- the fields of the new vertex
  have hA' : Lg.length = A.length := by rw [hX, hA]
  obtain ⟨f5, h5⟩ := T.represents_fieldsAt TL w.1 A (st.entered.idxOf v :: Bl)
    st.entered.length (marksAt x w) _ _ Lg ((v.1, Degree.canon (carrierCharge Res N x st v + 1)) :: Tl) 1 hA'
    (by simp [hBldef, hTl]) f4 h4
  rw [hA] at f5 h5
  constructor
  · rw [f5]
    -- the charges of the new state
    set st' : WalkState := ⟨w :: v :: tail, st.entered ++ [w], st.legs, st.downs ++ [e]⟩ with hst'
    have hdw : dartsMet x.graph.val st w = 0 := by
      have e1 : (st.legs.filter fun y => y.2 = w) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        have : y.2 ∈ st.entered := hmem y.2 (by
          rw [hw0]; exact List.mem_append_left _ (List.mem_map_of_mem hy))
        simp only [decide_eq_true_eq]
        exact fun h => hw (h ▸ this)
      have e2 : (st.downs.filter fun e' => (farEnd x.graph.val e' w).isSome) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e' he' hs
        obtain ⟨y, hy, hyw⟩ := farEnd_isSome_edgeLegs hs
        exact hw (hyw ▸ hgood.downs_mem e' he' y hy)
      simp [dartsMet, e1, e2]
    have hcw : carrierCharge Res N x st' w = 1 - vertexGrade Res N x w := by
      rw [carrierCharge, hst', dartsMet_down, hdw, ite_of_pos (farEnd_isSome_far hf)]
      simp
    have hcv : carrierCharge Res N x st' v = carrierCharge Res N x st v + 1 := by
      rw [carrierCharge, carrierCharge, hst', dartsMet_down, ite_of_pos (farEnd_isSome_self hf)]
      push_cast
      ring
    have hvt : v ∉ tail := by
      have := hgood.stack_nodup
      rw [hst] at this
      exact (List.nodup_cons.mp this).1
    have hct : tail.map (fun u => (u.1, Degree.canon (carrierCharge Res N x st' u))) =
        tail.map (fun u => (u.1, Degree.canon (carrierCharge Res N x st u))) := by
      refine List.map_congr_left (fun u hu => ?_)
      have huE : u ∈ st.entered := hmem u (by rw [hw0]; simp [hu])
      have hns : (farEnd x.graph.val e u).isSome = false := by
        cases hc : (farEnd x.graph.val e u).isSome
        · rfl
        · rcases farEnd_isSome_cases hf hc with h' | h'
          · exact absurd (h' ▸ hu) hvt
          · exact absurd (h' ▸ huE) hw
      rw [carrierCharge, carrierCharge, hst', dartsMet_down, hns]
      simp
    rw [walkLabels_cons x st' w (v :: tail) rfl, hcw, List.map_cons, hcv, hct]
    rfl
  · have hidx : ∀ u ∈ st.entered, (st.entered ++ [w]).idxOf u = st.entered.idxOf u :=
      fun u hu => List.idxOf_append_of_mem hu
    have hl' : (walkWord ⟨w :: v :: tail, st.entered ++ [w], st.legs, st.downs ++ [e]⟩).map
        (st.entered ++ [w]).idxOf = A ++ [st.entered.length] ++ (st.entered.idxOf v :: Bl) := by
      have hlegs : ∀ u ∈ st.legs.map Prod.snd, u ∈ st.entered := fun u hu => hmem u (by
        rw [hw0]; exact List.mem_append_left _ hu)
      have htail : ∀ u ∈ tail, u ∈ st.entered := fun u hu => hmem u (by
        rw [hw0]; simp [hu])
      simp only [walkWord, List.map_append, List.map_cons]
      rw [List.map_congr_left (fun u hu => hidx u (hlegs u hu)),
        List.map_congr_left (fun u hu => hidx u (htail u hu)),
        hidx v hvE, List.idxOf_append_of_notMem hw]
      simp [hAdef, hBldef]
    have hN : st.entered.length + 1 = (st.entered ++ [w]).length := by simp
    rw [hl']
    rw [sumForm_cast hN] at h5
    convert h5 using 2
    funext c
    have k1 : ∀ u ∈ st.entered, kappa st.entered (fun j : Fin st.entered.length => c (Fin.cast hN j.castSucc)) u =
        kappa (st.entered ++ [w]) c u := by
      intro u hu
      have hlt : st.entered.idxOf u < st.entered.length := List.idxOf_lt_length_of_mem hu
      have hlt' : st.entered.idxOf u < (st.entered ++ [w]).length := by
        rw [List.length_append]
        simp
        omega
      simp only [kappa, hidx u hu, extend, hlt, hlt', ↓reduceDIte]
      rfl
    have k2 : extend (fun j => c (Fin.cast hN j)) st.entered.length = kappa (st.entered ++ [w]) c w := by
      rw [extend_cast, kappa, List.idxOf_append_of_notMem hw]
      simp
    have k3 : extend (fun j => c (Fin.cast hN j)) (st.entered.idxOf v) =
        kappa (st.entered ++ [w]) c v := by
      rw [extend_cast, kappa, hidx v hvE]
    have k4 : c (Fin.cast hN (Fin.last st.entered.length)) = kappa (st.entered ++ [w]) c w := by
      rw [← k2]
      simp [extend]
      rfl
    simp only [walkWeight]
    rw [k2, k3, k4]
    have hd : (st.downs.map (T.edgeVal x (kappa st.entered (fun j : Fin st.entered.length =>
        c (Fin.cast hN j.castSucc))))) = st.downs.map (T.edgeVal x (kappa (st.entered ++ [w]) c)) :=
      List.map_congr_left fun e' he' => T.edgeVal_congr x _ _ e' fun y hy =>
        k1 y.2 (hgood.downs_mem e' he' y hy)
    have hm : (st.entered.map (markVal (embed := embed) x (kappa st.entered
        (fun j : Fin st.entered.length => c (Fin.cast hN j.castSucc))))) =
          st.entered.map (markVal (embed := embed) x (kappa (st.entered ++ [w]) c)) :=
      List.map_congr_left fun u hu => by simp only [markVal, k1 u hu]
    simp only [hd, hm, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, T.edgeVal_far x _ e hf, markVal]
    ring


include TL in
/-- **A step up** closes the carrier of the finished vertex by the counit of its charge, a
multiple of the shore order. -/
theorem walkInv_up (st : WalkState) (B : T.Build) (v : VertexCode)
    (tail : List VertexCode) (hst : st.stack = v :: tail)
    (hk : ∃ k : ZMod N, (Res.shoreOrder v.1 : ZMod N) * k = carrierCharge Res N x st v)
    (hinv : T.WalkInv x st B) :
    T.WalkInv x { st with stack := tail } (T.counitAt B st.legs.length v.1) := by
  obtain ⟨h1, h2⟩ := hinv
  set E := st.entered with hE
  set p := st.legs.length with hpdef
  have hw0 : walkWord st = st.legs.map Prod.snd ++ v :: tail := by rw [walkWord, hst]
  set Lg := st.legs.map (fun y => legLabel N y.2.1) with hLg
  have hX : Lg.length = p := length_legLabels (N := N) st
  set Tl := tail.map fun u => (u.1, Degree.canon (carrierCharge Res N x st u)) with hTl
  have hB1 : B.1 = Lg ++ (v.1, Degree.canon (carrierCharge Res N x st v)) :: Tl :=
    h1.trans (walkLabels_cons x st v tail hst)
  obtain ⟨t1, t2, t3⟩ := take_append_cons Lg Tl (v.1, Degree.canon (carrierCharge Res N x st v))
  rw [hX] at t1 t2 t3
  have hc : chargeAt B.1 p = carrierCharge Res N x st v := by
    rw [hB1, ← hX, chargeAt_mid, Degree.charge_canon]
  have hp : B.1[p]? = some (v.1, Degree.canon (chargeAt B.1 p)) := by rw [hc, hB1]; exact t3
  have hlen : B.1.length = p + 1 + (tail.map E.idxOf).length := by
    rw [hB1]
    simp only [List.length_append, List.length_cons, List.length_map, hTl, hLg, hpdef]
    omega
  have hl : (walkWord st).map E.idxOf =
      (st.legs.map Prod.snd).map E.idxOf ++ [E.idxOf v] ++ tail.map E.idxOf := by
    rw [hw0]
    simp
  rw [hl] at h2
  have hk' : (Res.shoreOrder v.1 : ZMod N) * counitIndex Res v.1 (chargeAt B.1 p) =
      chargeAt B.1 p := by
    rw [hc]
    exact counitIndex_spec Res v.1 hk
  obtain ⟨f3, h3⟩ := T.represents_counitAt TL B p v.1 _ _ (E.idxOf v) _ (by simp [hpdef]) hp hk'
    hlen h2
  constructor
  · rw [f3, hB1, t1, t2]
    simp [walkLabels, hLg, hTl, carrierCharge, dartsMet]
  · have hl' : (walkWord { st with stack := tail }).map E.idxOf =
        (st.legs.map Prod.snd).map E.idxOf ++ tail.map E.idxOf := by
      simp [walkWord]
    rw [hl']
    exact h3

/-- A walk run keeps the entered vertices. -/
theorem walkRun_entered {g : GraphCode} (walk : List WalkStep) (st st' : WalkState)
    (h : walkRun g st walk = some st') : st.entered <+: st'.entered :=
  walkRun_entered_prefix g walk st st' h

include TL in
/-- **One step of the walk** keeps the invariant; a step up needs the carrier closable. -/
theorem walkInv_walkStep (st st' : WalkState) (B : T.Build) (step : WalkStep)
    (h : walkStep x.graph.val st step = some st') (hgood : WalkGood x st)
    (hnd : st'.entered.Nodup)
    (hclose : ∀ v tail, st.stack = v :: tail → step.1 = 1 →
      ∃ k : ZMod N, (Res.shoreOrder v.1 : ZMod N) * k = carrierCharge Res N x st v)
    (hinv : T.WalkInv x st B) :
    T.WalkInv x st' (T.buildStep x st B step) ∧ WalkGood x st' := by
  obtain ⟨tag, e⟩ := step
  obtain ⟨hne, hmem, hdowns, hnd0, hval, hsnd⟩ := hgood
  rcases hs : st.stack with _ | ⟨v, tail⟩
  · exact absurd hs hne
  have hvE : v ∈ st.entered := hmem v (by simp [walkWord, hs])
  rcases tag with _ | _ | _ | tag
  · -- down
    simp only [walkStep, hs] at h
    obtain ⟨w, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    have hw : w ∉ st.entered := by
      intro hw
      have := (List.nodup_append.mp hnd).2.2 w hw w (by simp)
      exact this rfl
    have hgood : WalkGood x st := ⟨hne, hmem, hdowns, hnd0, hval, hsnd⟩
    refine ⟨?_, ?_⟩
    · rw [T.buildStep_down x hs hf]
      exact T.walkInv_down TL x st B v tail hs e w hf hgood hw hinv
    · refine ⟨by simp, ?_, ?_, hnd, ?_, ?_⟩
      · intro u hu
        simp only [walkWord, List.mem_append, List.mem_cons] at hu
        rcases hu with hu | rfl | rfl | hu
        · exact List.mem_append_left _ (hmem u (by simp [walkWord, hu]))
        · simp
        · exact List.mem_append_left _ hvE
        · exact List.mem_append_left _ (hmem u (by simp [walkWord, hs, hu]))
      · intro e' he' y hy
        rcases List.mem_append.mp he' with he' | he'
        · exact List.mem_append_left _ (hdowns e' he' y hy)
        · simp at he'
          subst he'
          rcases farEnd_legs x hf y hy with h' | h'
          · rw [h']; exact List.mem_append_left _ hvE
          · rw [h']; simp
      · intro e' he'
        rcases List.mem_append.mp he' with he' | he'
        · exact hval e' he'
        · simp at he'
          subst he'
          exact farEnd_lt x hf
      · have hsE : ∀ u ∈ v :: tail, u ∈ st.entered := fun u hu =>
          hmem u (by simp only [walkWord, hs]; exact List.mem_append_right _ hu)
        rw [hs] at hsnd
        exact List.nodup_cons.mpr ⟨fun hu => hw (hsE w hu), hsnd⟩
  · -- up
    rcases tail with _ | ⟨u, rest⟩
    · simp [walkStep, hs] at h
    simp only [walkStep, hs, Option.some.injEq] at h
    subst h
    refine ⟨?_, ?_⟩
    · rw [T.buildStep_up x hs]
      exact T.walkInv_up TL x st B v (u :: rest) hs (hclose v _ hs rfl) hinv
    · refine ⟨by simp, ?_, hdowns, hnd, hval, ?_⟩
      · intro u' hu'
        apply hmem
        simp only [walkWord, List.mem_append, List.mem_cons, hs] at hu' ⊢
        tauto
      · rw [hs] at hsnd
        exact (List.nodup_cons.mp hsnd).2
  · -- leg
    simp only [walkStep, hs] at h
    obtain ⟨w, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨?_, ?_⟩
    · rw [T.buildStep_leg x hs]
      have h' := T.walkInv_leg TL x st B v tail hs (hs ▸ hsnd) e hinv
      rw [hs] at h'
      exact h'
    · refine ⟨by simp, ?_, hdowns, hnd, hval, by simpa [hs] using hsnd⟩
      intro u hu
      apply hmem
      simp only [walkWord, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_cons, List.mem_nil_iff, or_false, hs] at hu ⊢
      tauto
  · simp [walkStep, hs] at h

include TL in
/-- **One step of a walk ending at `st'`** keeps the invariant, if every vertex closes at the end
at a multiple of its shore order (`close`). -/
theorem walkInv_step_run (st' : WalkState)
    (close : ∀ v ∈ st'.entered,
      ∃ k : ZMod N, (Res.shoreOrder v.1 : ZMod N) * k = carrierCharge Res N x st' v)
    (step : WalkStep) (rest : List WalkStep) (st st₁ : WalkState) (B : T.Build)
    (hs : walkStep x.graph.val st step = some st₁) (h : walkRun x.graph.val st₁ rest = some st')
    (hnd : st'.entered.Nodup) (hgood : WalkGood x st) (hinv : T.WalkInv x st B) :
    T.WalkInv x st₁ (T.buildStep x st B step) ∧ WalkGood x st₁ := by
  have hnd₁ : st₁.entered.Nodup :=
    hnd.sublist (walkRun_entered rest st₁ st' h).sublist
  have hclose : ∀ v tail, st.stack = v :: tail → step.1 = 1 →
      ∃ k : ZMod N, (Res.shoreOrder v.1 : ZMod N) * k = carrierCharge Res N x st v := by
    intro v tail hst htag
    obtain ⟨tag, e⟩ := step
    simp only at htag
    subst htag
    rcases tail with _ | ⟨u, rest'⟩
    · simp [walkStep, hst] at hs
    simp only [walkStep, hst, Option.some.injEq] at hs
    subst hs
    have hvE : v ∈ st.entered := hgood.word_mem v (by simp [walkWord, hst])
    have hvt : v ∉ u :: rest' := by
      have := hgood.stack_nodup
      rw [hst] at this
      exact (List.nodup_cons.mp this).1
    have hd := dartsMet_stable x.graph.val rest _ st' h hnd v hvE hvt
    have hvE' : v ∈ st'.entered := (walkRun_entered rest _ st' h).subset hvE
    obtain ⟨k, hk⟩ := close v hvE'
    refine ⟨k, hk.trans ?_⟩
    simp only [carrierCharge, hd]
    rfl
  exact T.walkInv_walkStep TL x st st₁ B step hs hgood hnd₁ hclose hinv

include TL in
/-- **The walk** keeps the invariant, if every vertex closes at the end at a multiple of its
shore order (`close`). -/
theorem walkInv_buildWalk (st' : WalkState)
    (close : ∀ v ∈ st'.entered,
      ∃ k : ZMod N, (Res.shoreOrder v.1 : ZMod N) * k = carrierCharge Res N x st' v) :
    ∀ (walk : List WalkStep) (st : WalkState) (B : T.Build),
    walkRun x.graph.val st walk = some st' → st'.entered.Nodup → WalkGood x st →
      T.WalkInv x st B → T.WalkInv x st' (T.buildWalk x st B walk) ∧ WalkGood x st'
  | [], st, B, h, _, hgood, hinv => by
    cases h
    exact ⟨hinv, hgood⟩
  | step :: rest, st, B, h, hnd, hgood, hinv => by
    simp only [walkRun] at h
    cases hs : walkStep x.graph.val st step with
    | none => rw [hs] at h; cases h
    | some st₁ =>
      rw [hs] at h
      obtain ⟨i₁, g₁⟩ := T.walkInv_step_run TL x st' close step rest st st₁ B hs h hnd hgood hinv
      simp only [buildWalk, hs]
      exact walkInv_buildWalk st' close rest st₁ _ h hnd g₁ i₁

include TL in
omit [NeZero q] in
/-- The root state represents the constant value `1`. -/
theorem represents_rootState (s : Bool) :
    Represents R.signatureMat (T.rootState s).2 (fun _ : List (Fin q) => (1 : L.K)) := by
  unfold rootState
  apply represents_recast
  refine represents_state R.signatureMat _ _ (G := gOne)
    (R.givenBy_sigCoupon _ gOne (R.coupon_colours _ (T.unitState_in s) (T.unitState_out s) gOne ?_))
  rintro _ _ ⟨x, ⟨⟩⟩ ⟨⟩
  exact TL.unitState s x

/-- The sum form of a single leg at a one-entry list is `W` at that entry. -/
theorem sumForm_single (W : (Fin 1 → Fin q) → L.K) (cs : List (Fin q)) (hcs : cs.length = 1) :
    sumForm [0] W cs = W (fun _ => cs.headD 0) := by
  obtain ⟨y, rfl⟩ : ∃ y, cs = [y] := by
    match cs, hcs with
    | [y], _ => exact ⟨y, rfl⟩
  unfold sumForm
  rw [Fintype.sum_eq_single (fun _ => y)]
  · simp [extend]
  · intro c hc
    rw [ite_of_neg]
    intro h
    apply hc
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    simp [extend] at h
    exact h.symm

include TL in
/-- **The start**: the unit state of the root with the fields of the root. -/
theorem walkInv_init (r : VertexCode) :
    T.WalkInv x (WalkState.init r) (T.fieldsAt 0 r.1 (T.rootState r.1) (marksAt x r)) ∧
      WalkGood x (WalkState.init r) := by
  have h0 : Represents R.signatureMat (T.rootState r.1).2 (sumForm (N := 1) [0]
      (fun _ : Fin 1 → Fin q => (1 : L.K))) := by
    apply represents_congr _ (T.represents_rootState TL r.1)
    intro cs hcs
    rw [sumForm_single _ cs (by simpa [rootState, legs] using hcs)]
  obtain ⟨f1, h1⟩ := T.represents_fieldsAt TL r.1 [] [] 0 (marksAt x r)
    (T.rootState r.1) _ [] [] 0 rfl rfl rfl h0
  simp only [List.length_nil] at f1 h1
  refine ⟨⟨?_, ?_⟩, ⟨by simp [WalkState.init], ?_, by simp [WalkState.init], by simp [WalkState.init],
    by simp [WalkState.init], by simp [WalkState.init]⟩⟩
  · rw [f1]
    simp [walkLabels, WalkState.init, carrierCharge, dartsMet, vertexGrade]
  · have hl : (walkWord (WalkState.init r)).map (WalkState.init r).entered.idxOf = [0] := by
      simp [walkWord, WalkState.init]
    have hW : T.walkWeight x (WalkState.init r) =
        fun c => marksValue (embed := embed) r.1 (marksAt x r) (extend c 0) * 1 := by
      funext c
      simp [walkWeight, WalkState.init, markVal, kappa]
    rw [hl, hW]
    exact h1
  · intro u hu
    simpa [walkWord, WalkState.init] using hu

end ExpansionTable

end SymPlGH.Evaluation.Odd.Record
