module

public import SymPlGH.Even.Direct.Seed.SeedTail
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryProducts
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.List.GetD

/-!
# The normalized vertex states of a framed datum

Lemma 14.13 (a field state scaled so that its nonzero values have modulus one, the
scalar being recorded), Section 14 (the residue law of a legal placement). The fields of a shore of a framed
datum are closed under products: a word of marks is one mark at its total residue (`exists_leftLabel_of_framedWord`,
`exists_rightLabel_of_framedWord`). So the normalized vertex states of a shore are the pairs of a mark whose field is
not zero and a grade `g ∈ [1, N]` with `grade(mark) ≡ 2g`; when the residue orders divide `N`, the product of the marks of
a legal placement at the half-degree `m` is the field of the normalized state of its collapsed mark at the grade of `m`,
with the scalar one (the product is not zero at some colour, so neither is the field of the collapsed mark).

* `framedFieldsOf`, `framedOrder`, `framedGrade`, `framedLegal`: the fields, orders, grades and legal placements.
* `NormalState`, `normalCount`, `normalAt`, `normalField`, `normalGrade`: the normalized vertex states.
* `exists_normalState`, `vertexStates_of_normal`: every legal placement is a normalized state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH.TwoSorted

section Collapse

variable {q : ℕ} {K : Type} [Field K]

/-- The fields of a list read as functions of a colour number, zero off the colours. -/
def colourFields (fields : List (Fin q → K)) : List (ℕ → K) :=
  fields.map fun f a => if h : a < q then f ⟨a, h⟩ else 0

/-- There is one colour field per field. -/
theorem colourFields_length (fields : List (Fin q → K)) : (colourFields fields).length = fields.length :=
  List.length_map _

/-- The colour field at an index is the field there. -/
theorem colourFields_getD (fields : List (Fin q → K)) (k : Fin fields.length) (a : ℕ) (ha : a < q) :
    ((colourFields fields).getD k.val fun _ => 0) a = fields.get k ⟨a, ha⟩ := by
  have hk : k.val < (colourFields fields).length := by rw [colourFields_length]; exact k.isLt
  rw [List.getD_eq_getElem _ _ hk]
  unfold colourFields
  rw [List.getElem_map]
  simp only [ha, dite_true, List.get_eq_getElem]

/-- **A word of marks with a nonzero product collapses to one mark** (Lemma 14.13): when the fields are closed under
products at the total residue, the product of the fields of a word of mark numbers, nonzero at some colour, is the
field of one mark whose grade is the total residue. -/
theorem exists_collapsed_mark (fields : List (Fin q → K)) (grade : Fin fields.length → ℕ) (order : ℕ)
    (closed : ∀ w : List (Fin fields.length), ∃ label, grade label = (w.map grade).sum % order ∧
      fields.get label = (w.map fields.get).prod)
    (marks : List ℕ) (a₀ : ℕ)
    (nonzero : (marks.map fun k => ((colourFields fields).getD k fun _ => 0) a₀).prod ≠ 0) :
    ∃ label : Fin fields.length,
      grade label = (marks.map fun k => if h : k < fields.length then grade ⟨k, h⟩ else 0).sum % order ∧
      ∀ a (ha : a < q), (marks.map fun k => ((colourFields fields).getD k fun _ => 0) a).prod =
        fields.get label ⟨a, ha⟩ := by
  have inRange : ∀ k ∈ marks, k < fields.length := by
    intro k hk
    by_contra h
    apply nonzero
    apply List.prod_eq_zero
    refine List.mem_map.mpr ⟨k, hk, ?_⟩
    rw [List.getD_eq_default _ _ (by rw [colourFields_length]; omega)]
  let w : List (Fin fields.length) := marks.pmap (fun k hk => ⟨k, hk⟩) inRange
  have hw : w.map Fin.val = marks := by
    simp only [w, List.map_pmap]
    exact List.pmap_eq_self.mpr fun _ _ => rfl
  obtain ⟨label, hgrade, hfield⟩ := closed w
  refine ⟨label, ?_, fun a ha => ?_⟩
  · rw [hgrade, ← hw, List.map_map]
    congr 2
    refine List.map_congr_left fun k _ => ?_
    simp [k.isLt]
  · rw [hfield, Pi.list_prod_apply, List.map_map, ← hw, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply]
    exact colourFields_getD fields k a ha

end Collapse

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀)

/-- The fields of the shore `s` of a framed datum (`true` the shore R), functions of a colour number. -/
def framedFieldsOf : Bool → List (ℕ → D.presentation.field.K)
  | false => colourFields D.presentation.leftFields
  | true => colourFields D.presentation.rightFields

/-- The residue order of the shore `s`. -/
def framedOrder : Bool → ℕ
  | false => D.residuePalette.leftOrder
  | true => D.residuePalette.rightOrder

/-- The grade of the mark `k` of the shore `s`, zero off the marks. -/
def framedGrade : Bool → ℕ → ℕ
  | false, k => if h : k < D.presentation.leftFields.length then D.residuePalette.left_grade ⟨k, h⟩ else 0
  | true, k => if h : k < D.presentation.rightFields.length then D.residuePalette.right_grade ⟨k, h⟩ else 0

/-- **A legal placement of marks at the half-degree `m`** (for Lemma 14.13): `m ≥ 1`, the total grade of the marks is
`2m` modulo the order, and the product of the marked fields is nonzero at some colour. -/
def framedLegal (s : Bool) (marks : List ℕ) (m : ℕ) : Prop :=
  1 ≤ m ∧ (marks.map (framedGrade D s)).sum ≡ 2 * m [MOD framedOrder D s] ∧
    ∃ a < q, (marks.map fun k => ((framedFieldsOf D s).getD k fun _ => 0) a).prod ≠ 0

/-- **The normalized vertex states of the shore `s`** (for Lemma 14.13): a mark of the shore whose
field is not zero and a grade
`g + 1 ∈ [1, N]` with `grade(mark) ≡ 2 (g + 1)` modulo the order. -/
def NormalState (N : ℕ) (s : Bool) : Type :=
  {p : Fin (framedFieldsOf D s).length × Fin N // framedGrade D s p.1.val ≡ 2 * (p.2.val + 1) [MOD framedOrder D s] ∧
    ∃ a < q, ((framedFieldsOf D s).getD p.1.val fun _ => 0) a ≠ 0}

noncomputable instance (N : ℕ) (s : Bool) : Fintype (NormalState D N s) := by
  unfold NormalState
  exact Fintype.ofFinite _

instance (N : ℕ) (s : Bool) : DecidableEq (NormalState D N s) := by
  unfold NormalState
  infer_instance

/-- The number of normalized vertex states of the shore `s`. -/
def normalCount (N : ℕ) (s : Bool) : ℕ := Fintype.card (NormalState D N s)

/-- The normalized vertex state of number `n`. -/
def normalAt (N : ℕ) (s : Bool) (n : ℕ) (h : n < normalCount D N s) : NormalState D N s :=
  (Fintype.equivFin (NormalState D N s)).symm ⟨n, h⟩

/-- The field of the normalized vertex state `n` at the colour `a` (zero off the states). -/
def normalField (N : ℕ) (s : Bool) (n a : ℕ) : D.presentation.field.K :=
  if h : n < normalCount D N s then ((framedFieldsOf D s).getD (normalAt D N s n h).1.1.val fun _ => 0) a else 0

/-- The grade of the normalized vertex state `n` (one off the states). -/
def normalGrade (N : ℕ) (s : Bool) (n : ℕ) : ℕ :=
  if h : n < normalCount D N s then (normalAt D N s n h).1.2.val + 1 else 1

/-- The framed fields have the number of fields of their side. -/
theorem framedFieldsOf_length (s : Bool) :
    (framedFieldsOf D s).length = (if s then D.presentation.rightFields.length else D.presentation.leftFields.length) := by
  cases s <;> exact colourFields_length _

/-- The grade of `m` is `m` modulo every divisor of `N`. -/
theorem gradeOf_modEq (N m d : ℕ) (hm : 1 ≤ m) (hd : d ∣ N) : gradeOf N m ≡ m [MOD d] := by
  have h1 : (m - 1) % N ≡ m - 1 [MOD d] := (Nat.mod_modEq (m - 1) N).of_dvd hd
  have h2 := Nat.ModEq.add_right 1 h1
  rw [Nat.sub_add_cancel hm] at h2
  exact h2

/-- **Every legal placement is a normalized state** (Lemma 14.13): when the residue order of the shore
divides `N`, the product of the marked fields of a legal placement at the half-degree `m` is the field of a normalized
state at the grade of `m`. -/
theorem exists_normalState (N : ℕ) (hN : 0 < N) (s : Bool) (hdvd : framedOrder D s ∣ N) (marks : List ℕ) (m : ℕ)
    (legal : framedLegal D s marks m) :
    ∃ n, n < normalCount D N s ∧ normalGrade D N s n = gradeOf N m ∧
      ∀ a, a < q → (marks.map fun k => ((framedFieldsOf D s).getD k fun _ => 0) a).prod = normalField D N s n a := by
  obtain ⟨hm, hres, a₀, ha₀, nonzero⟩ := legal
  -- the collapsed mark, read in the numbering of `framedFieldsOf`
  obtain ⟨label, hgrade, hfield⟩ : ∃ label : Fin (framedFieldsOf D s).length,
      framedGrade D s label.val ≡ 2 * m [MOD framedOrder D s] ∧
      ∀ a (ha : a < q), (marks.map fun k => ((framedFieldsOf D s).getD k fun _ => 0) a).prod =
        ((framedFieldsOf D s).getD label.val fun _ => 0) a := by
    cases s
    · obtain ⟨label, hg, hf⟩ := exists_collapsed_mark D.presentation.leftFields D.residuePalette.left_grade
        D.residuePalette.leftOrder (fun w => D.exists_leftLabel_of_framedWord w) marks a₀ nonzero
      have hlen : D.presentation.leftFields.length = (framedFieldsOf D false).length :=
        (colourFields_length _).symm
      refine ⟨Fin.cast hlen label, ?_, fun a ha => ?_⟩
      · have e : framedGrade D false (Fin.cast hlen label).val = D.residuePalette.left_grade label := by
          simp [framedGrade, label.isLt]
        rw [e, hg]
        exact (Nat.mod_modEq _ _).trans hres
      · exact (hf a ha).trans (colourFields_getD _ label a ha).symm
    · obtain ⟨label, hg, hf⟩ := exists_collapsed_mark D.presentation.rightFields D.residuePalette.right_grade
        D.residuePalette.rightOrder (fun w => D.exists_rightLabel_of_framedWord w) marks a₀ nonzero
      have hlen : D.presentation.rightFields.length = (framedFieldsOf D true).length :=
        (colourFields_length _).symm
      refine ⟨Fin.cast hlen label, ?_, fun a ha => ?_⟩
      · have e : framedGrade D true (Fin.cast hlen label).val = D.residuePalette.right_grade label := by
          simp [framedGrade, label.isLt]
        rw [e, hg]
        exact (Nat.mod_modEq _ _).trans hres
      · exact (hf a ha).trans (colourFields_getD _ label a ha).symm
  -- the normalized state of the collapsed mark at the grade of `m`
  have hpos := gradeOf_pos N m
  have hle := gradeOf_le N m hN
  let state : NormalState D N s := ⟨(label, ⟨gradeOf N m - 1, by omega⟩), by
    rw [show gradeOf N m - 1 + 1 = gradeOf N m by omega]
    exact hgrade.trans (Nat.ModEq.mul_left 2 (gradeOf_modEq N m _ hm hdvd)).symm,
    a₀, ha₀, by rw [← hfield a₀ ha₀]; exact nonzero⟩
  let n := Fintype.equivFin (NormalState D N s) state
  have hn : n.val < normalCount D N s := n.isLt
  have hat : normalAt D N s n.val hn = state := by
    simp only [normalAt, Fin.eta, Equiv.symm_apply_apply, n]
  refine ⟨n.val, hn, ?_, fun a ha => ?_⟩
  · simp only [normalGrade, hn, dite_true, hat, state]
    omega
  · simp only [normalField, hn, dite_true, hat, state]
    exact hfield a ha

/-- **The vertex states of entrance coupons with the normalized states** (Lemma 14.13, `EntranceCoupons.VertexStates`):
coupons whose vertex states are the normalized states of the framed datum, at `N` divisible by both residue orders,
realize every legal placement with the scalar one. -/
theorem vertexStates_of_normal (N : ℕ) {K' : Type} [Field K'] [StarRing K'] {T : ReplayTable K'}
    {ι : D.presentation.field.K →+* K'} {block : ℕ → ℕ → D.presentation.field.K}
    (ent : EntranceCoupons T ι block (fun s => normalField D N s)) (hq : T.q = q) (hN : ent.N = N)
    (hdvd : ∀ s, framedOrder D s ∣ N) (hcount : ∀ s, ent.fieldCount s = normalCount D N s)
    (hgrade : ∀ s n, n < normalCount D N s → ent.grade s n = normalGrade D N s n) :
    ent.VertexStates (framedFieldsOf D) (framedLegal D) := by
  intro s marks m legal
  have hNpos : 0 < N := hN ▸ ent.N_pos
  obtain ⟨n, hn, hg, hf⟩ := exists_normalState D N hNpos s (hdvd s) marks m legal
  refine ⟨n, (hcount s).symm ▸ hn, ?_, 1, one_ne_zero, fun a ha => ?_⟩
  · rw [hgrade s n hn, hg, hN]
  · rw [one_mul]
    exact hf a (hq ▸ ha)

end SymPlGH.Record.Direct
