module

public import SymPlGH.Decision.Loops.Cut.Letters
public import SymPlGH.Decision.Loops.LoopsBounds

/-!
# The actual loop graph and the facts of Theorem 44.3 and Section 44 at its cut paths

Theorem 44.3 and Section 44, from the letters, positions and chains
(`LetterData`) and the simple units (`UnitSplit`) with a faithful positive state on the unit.

* The corner map (Step 2): `edge c x` is the class of the simple units under `c` meeting `z_c W o` for a simple
  unit `o` of `x` (`LetterData.edge`); a nonzero cut letter of `W` from `o_b` to `o_a` gives
  `edge (pos a) (cls b) = cls a` (`edge_of_nz`), so nonzero occurrences match their labels (`ok_of_nz`).
* The relators (Step 3): the formal loops of length at most `ℓ` with a realizing path from a simple unit to itself
  that receives a nonzero map from the unit (`LetterData.rels`; after scaling, an isometric inclusion of the unit,
  Theorem 44.3). The actual graph is `LetterData.graph` and its cut setting `LetterData.setting`.
* `LetterData.cutFacts`: the facts `CutFacts` of Theorem 44.3 and Section 44 at the actual graph, for every `k` at
least the number
  of simple units: the vanishing of non-matching corners and chains (Theorem 44.3), the bridges (shortest
  paths of the graph of nonzero cut chains, with their normalized cups), the witnesses (listed relators
  by definition, free pairs by a nonzero corner and its cup), and the closure of the relators under inversion
  (the inverses are included, with witnesses given by dual paths).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace CutSetting

variable {g : LoopGraph} {S : CutSetting g d}

/-- The reversed word of duals of a fitting word fits backwards. -/
theorem fits_dualW : ∀ {a b : Fin S.m} (Z : List (Tok S.m S.Γ)), S.FitsFrom a b Z →
    S.FitsFrom b a (dualW Tok.dual Z)
  | a, b, [], h => by
    have : a = b := h
    subst this; rfl
  | a, b, t :: Z, ⟨hl, hok, hZ⟩ => by
    have e : dualW Tok.dual (t :: Z) = dualW Tok.dual Z ++ [t.dual] := by simp [dualW]
    rw [e]
    refine (S.fits_append _ _).2 ⟨t.ru, fits_dualW Z hZ, ?_, S.ok_dual hok, ?_⟩
    · rcases t with ⟨i, w, j⟩ | ⟨i, s, j⟩ <;> rfl
    · rw [← hl]; rcases t with ⟨i, w, j⟩ | ⟨i, s, j⟩ <;> rfl

/-- A map out of the unit into a nonempty cut path is supported on its left unit. -/
theorem support_path {t : Tok S.m S.Γ} {Z : List (Tok S.m S.Γ)} (f : 𝟙_ (TargetRanges d) ⟶ S.path (t :: Z)) :
    unitK d (S.o t.lu) ≫ f = f :=
  support_left (S.obj_lact t) f

end CutSetting

namespace LetterData

variable {hL hR : ℕ} (L : LetterData d hL hR) (Us : UnitSplit d)

/-! ### The corner map -/

/-- A simple unit under `c` receiving `W` from the simple unit `b`. -/
def edgeUnit (c : Fin hL × Fin hR) (b : Fin Us.m) : Fin Us.m := Classical.choose (L.exists_corner Us true c b)

/-- The edge unit at the position `c` and the unit `b` sits at `c` and gives a nonzero letter. -/
theorem edgeUnit_spec (c : Fin hL × Fin hR) (b : Fin Us.m) :
    L.pos Us (L.edgeUnit Us c b) = c ∧ (L.joinSetting Us).NZ (.ltr (L.edgeUnit Us c b) true b) :=
  Classical.choose_spec (L.exists_corner Us true c b)

/-- **The corner map of `W`** (Theorem 44.3): the vertex under `c` meeting `z_c W o` for a simple unit `o` of
`x`. -/
def edge (c : Fin hL × Fin hR) (x : Fin (L.nv Us)) : Fin (L.nv Us) := L.cls Us (L.edgeUnit Us c (L.rep Us x))

/-- The edge at position `c` sends every vertex to a vertex in part `c`. -/
theorem part_edge (c : Fin hL × Fin hR) (x : Fin (L.nv Us)) : L.part Us (L.edge Us c x) = c := by
  unfold edge
  rw [L.part_cls]
  exact (L.edgeUnit_spec Us c _).1

/-- Every unit is reachable in the chain graph from the representative of its class. -/
theorem reachable_rep (i : Fin Us.m) : (L.chainGraph Us).Reachable (L.rep Us (L.cls Us i)) i :=
  (L.cls_eq_iff Us).1 (L.cls_rep Us (L.cls Us i))

/-- **A nonzero cut letter of `W` follows the corner map** (Theorem 44.3). -/
theorem edge_of_nz (τ : d.toComplexDagger.RowState (𝟙_ C)) {a b : Fin Us.m}
    (h : (L.joinSetting Us).NZ (.ltr a true b)) : L.edge Us (L.pos Us a) (L.cls Us b) = L.cls Us a := by
  unfold edge
  obtain ⟨h1, h2⟩ := L.edgeUnit_spec Us (L.pos Us a) (L.rep Us (L.cls Us b))
  exact (L.cls_eq_iff Us).2 (L.conn_corners Us τ true h1 (L.reachable_rep Us b) h2 h)

/-- A nonzero cut letter of `Wᵛ` follows the inverse corner map. -/
theorem edge_of_nz' (τ : d.toComplexDagger.RowState (𝟙_ C)) {a b : Fin Us.m}
    (h : (L.joinSetting Us).NZ (.ltr a false b)) : L.edge Us (L.pos Us b) (L.cls Us a) = L.cls Us b :=
  L.edge_of_nz Us τ ((L.joinSetting Us).nz_dual (L.joinDuals Us) h)

/-! ### The actual graph -/

/-- Every unit lies under the corner projection of its part. -/
theorem o_le (i : Fin Us.m) : Us.o i ≫ L.z (L.part Us (L.cls Us i)) = Us.o i := by
  rw [L.part_cls]; exact L.pos_spec Us i

/-- The formal loops of the vertices and positions. -/
abbrev RelList := List (List (Fin (L.nv Us) × (Fin hL × Fin hR) × Bool))

/-- The vertices, positions and corner maps with a list of relators. -/
abbrev graphR (R : L.RelList Us) : LoopGraph := ⟨hL, hR, L.nv Us, L.part Us, L.edge Us, R⟩

/-- The cut setting over the vertices, positions and corner maps with a list of relators. -/
abbrev settingR (R : L.RelList Us) : CutSetting (L.graphR Us R) d where
  m := Us.m
  o := Us.o
  o_proj i := (Us.simple i).proj
  o_orth := Us.orth
  o_sum := Us.sum
  cls := L.cls Us
  z := L.z
  z_proj := L.z_proj
  o_le := L.o_le Us
  U := L.U
  Γ := L.Γ
  chain := L.chain

/-- The objects of the setting with relators are those of the join setting. -/
theorem obj_settingR (R : L.RelList Us) (t : Tok Us.m L.Γ) : (L.settingR Us R).obj t = (L.joinSetting Us).obj t := by
  cases t <;> rfl

/-- The paths of a relation setting are those of the join setting. -/
theorem path_settingR (R : L.RelList Us) : ∀ X : List (Tok Us.m L.Γ),
    (L.settingR Us R).path X = (L.joinSetting Us).path X
  | [] => rfl
  | t :: X => by
    show (L.settingR Us R).obj t ⊗ (L.settingR Us R).path X = (L.joinSetting Us).obj t ⊗ (L.joinSetting Us).path X
    rw [L.obj_settingR Us R t, path_settingR R X]

/-- Two relation settings have the same paths. -/
theorem path_settingR' (R R' : L.RelList Us) (X : List (Tok Us.m L.Γ)) :
    (L.settingR Us R).path X = (L.settingR Us R').path X := by
  rw [L.path_settingR Us R, L.path_settingR Us R']

/-- The nonzero tokens of a relation setting are those of the join setting. -/
theorem nz_settingR (R : L.RelList Us) (t : Tok Us.m L.Γ) : (L.settingR Us R).NZ t ↔ (L.joinSetting Us).NZ t := by
  unfold CutSetting.NZ
  rw [L.obj_settingR Us R t]

/-- Two relation settings have the same edge strings. -/
theorem edgeStr_settingR (R R' : L.RelList Us) : ∀ X : List (Tok Us.m L.Γ),
    edgeStr (L.settingR Us R).lab X = edgeStr (L.settingR Us R').lab X
  | [] => rfl
  | t :: X => by
    have ih := edgeStr_settingR R R' X
    rcases t with ⟨i, w, j⟩ | ⟨i, s, j⟩
    · cases w
      · exact congrArg (List.cons (L.cls Us i, L.part Us (L.cls Us j), true)) ih
      · exact congrArg (List.cons (L.cls Us j, L.part Us (L.cls Us i), false)) ih
    · exact ih

/-- Admissibility of a token in the setting with relators does not depend on the relator list. -/
theorem ok_settingR (R R' : L.RelList Us) (t : Tok Us.m L.Γ) : (L.settingR Us R).ok t ↔ (L.settingR Us R').ok t := by
  rcases t with ⟨i, w, j⟩ | ⟨i, s, j⟩
  · cases w <;> exact Iff.rfl
  · exact Iff.rfl

/-- Two relation settings have the same fitting words. -/
theorem fits_settingR (R R' : L.RelList Us) : ∀ {a b : Fin Us.m} (X : List (Tok Us.m L.Γ)),
    (L.settingR Us R).FitsFrom a b X ↔ (L.settingR Us R').FitsFrom a b X
  | _, _, [] => Iff.rfl
  | _, _, t :: X => by
    show (t.lu = _ ∧ (L.settingR Us R).ok t ∧ (L.settingR Us R).FitsFrom t.ru _ X) ↔
      (t.lu = _ ∧ (L.settingR Us R').ok t ∧ (L.settingR Us R').FitsFrom t.ru _ X)
    rw [L.ok_settingR Us R R' t, fits_settingR R R' X]

variable (ℓ : ℕ)

/-- **A realized loop** (Theorem 44.3): the edge string of a path of length at most `ℓ` from a simple unit to
itself that receives a nonzero map from the unit. -/
def Realized (r : List (Fin (L.nv Us) × (Fin hL × Fin hR) × Bool)) : Prop :=
  r ≠ [] ∧ ∃ (b : Fin Us.m) (Z : List (Tok Us.m L.Γ)), (L.settingR Us []).FitsFrom b b Z ∧ Z.length ≤ ℓ ∧
    edgeStr (L.settingR Us []).lab Z = r ∧ ∃ f : 𝟙_ (TargetRanges d) ⟶ (L.settingR Us []).path Z, f ≠ 0

open Classical in
/-- **The relators at the cutoff `ℓ`** (Theorem 44.3): the realized loops of length at most `ℓ`. -/
def rels : L.RelList Us := ((shortLoops hL hR (L.nv Us) ℓ).filter (L.Realized Us ℓ)).toList

/-- **The actual loop graph** at the cutoff `ℓ` Theorem 44.3. -/
abbrev graph : LoopGraph := L.graphR Us (L.rels Us ℓ)

/-- **The cut setting of the actual graph.** -/
abbrev setting : CutSetting (L.graph Us ℓ) d := L.settingR Us (L.rels Us ℓ)

/-- The dualities of the letters and chains at the actual graph. -/
def duals : LetterDuals (L.setting Us ℓ) := ⟨L.pairW, L.pairP⟩

/-- A relation is listed exactly when it has length at most `ℓ` and is realized. -/
theorem mem_rels {r : List (Fin (L.nv Us) × (Fin hL × Fin hR) × Bool)} :
    r ∈ L.rels Us ℓ ↔ r.length ≤ ℓ ∧ L.Realized Us ℓ r := by
  classical
  unfold rels
  rw [Finset.mem_toList, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    simp only [shortLoops, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
      true_and] at h1
    obtain ⟨i, hi, f, rfl⟩ := h1
    simp only [List.length_ofFn]; omega
  · rintro ⟨h1, h2⟩
    exact ⟨mem_shortLoops h1, h2⟩

/-! ### Nonzero occurrences match their labels -/

/-- **A nonzero occurrence matches its label** (Theorem 44.3). -/
theorem ok_of_nz (τ : d.toComplexDagger.RowState (𝟙_ C)) (R : L.RelList Us) {t : Tok Us.m L.Γ}
    (h : (L.joinSetting Us).NZ t) : (L.settingR Us R).ok t := by
  rcases t with ⟨a, w, b⟩ | ⟨a, s, b⟩
  · cases w
    · show L.cls Us b = L.edge Us (L.part Us (L.cls Us b)) (L.cls Us a)
      rw [L.part_cls]
      exact (L.edge_of_nz' Us τ h).symm
    · show L.cls Us a = L.edge Us (L.part Us (L.cls Us a)) (L.cls Us b)
      rw [L.part_cls]
      exact (L.edge_of_nz Us τ h).symm
  · show L.cls Us a = L.cls Us b
    refine (L.cls_eq_iff Us).2 ?_
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (show (L.chainGraph Us).Adj a b from ⟨hab, s, h⟩)

/-- A word of nonzero occurrences fits in the actual setting exactly when consecutive units match. -/
theorem fits_of_join (τ : d.toComplexDagger.RowState (𝟙_ C)) (R : L.RelList Us) :
    ∀ {a b : Fin Us.m} (X : List (Tok Us.m L.Γ)), (L.joinSetting Us).FitsFrom a b X →
      (∀ t ∈ X, (L.joinSetting Us).NZ t) → (L.settingR Us R).FitsFrom a b X
  | _, _, [], h, _ => h
  | _, _, t :: X, ⟨hl, _, hX⟩, hn =>
    ⟨hl, L.ok_of_nz Us τ R (hn t List.mem_cons_self), fits_of_join τ R X hX fun x hx => hn x (List.mem_cons_of_mem _ hx)⟩

/-! ### Witnesses -/

/-- **A nonzero corner for every letter of the graph** (Theorem 44.3: the corners of `W` have full support). -/
theorem exists_letter_corner (R : L.RelList Us) (x : Fin (L.nv Us) × (Fin hL × Fin hR) × Bool) :
    ∃ t : Tok Us.m L.Γ, (L.settingR Us R).lab t = some x ∧ (L.joinSetting Us).NZ t := by
  obtain ⟨v, c, σ⟩ := x
  cases σ
  · obtain ⟨h1, h2⟩ := L.edgeUnit_spec Us c (L.rep Us v)
    refine ⟨.ltr (L.edgeUnit Us c (L.rep Us v)) true (L.rep Us v), ?_, h2⟩
    show some (L.cls Us (L.rep Us v), L.part Us (L.cls Us (L.edgeUnit Us c (L.rep Us v))), false) = some (v, c, false)
    rw [L.cls_rep, L.part_cls, h1]
  · obtain ⟨b, hb, hn⟩ := L.exists_corner_left Us false (L.rep Us v) c
    refine ⟨.ltr (L.rep Us v) false b, ?_, hn⟩
    show some (L.cls Us (L.rep Us v), L.part Us (L.cls Us b), true) = some (v, c, true)
    rw [L.cls_rep, L.part_cls, hb]

/-- **A nonzero map out of the unit into a fitting path from `b` gives the isometric inclusion of the range of
`o_b`** (Theorem 44.3). -/
theorem iso_of_realized (τ : d.toComplexDagger.RowState (𝟙_ C)) (R : L.RelList Us) {b : Fin Us.m}
    {Z : List (Tok Us.m L.Γ)} (hZ : Z ≠ []) (hfit : (L.settingR Us R).FitsFrom b b Z)
    {f : 𝟙_ (TargetRanges d) ⟶ (L.settingR Us R).path Z} (hf : f ≠ 0) :
    ∃ i : unitObj ((L.settingR Us R).o_proj b) ⟶ (L.settingR Us R).path Z,
      IsIsometry (DaggerKaroubi.monoidalDagger d) i := by
  cases Z with
  | nil => exact absurd rfl hZ
  | cons t Z' =>
    have hs : unitK d ((L.settingR Us R).o b) ≫ f = f := by
      rw [← hfit.1]
      exact CutSetting.support_path (S := L.settingR Us R) f
    exact (L.settingR Us R).exists_iso_of_ne_zero Us.o_min Us.o_ne τ hs hf

/-- **The witness of a free pair** (Section 44: for a free cancellation any corner realizing the edge and its
dual with the appropriate cup serves). -/
theorem free_wit (τ : d.toComplexDagger.RowState (𝟙_ C)) (R : L.RelList Us)
    (x : Fin (L.nv Us) × (Fin hL × Fin hR) × Bool) :
    ∃ (b : Fin Us.m) (Z : List (Tok Us.m L.Γ)), (L.settingR Us R).FitsFrom b b Z ∧ Z.length = 2 ∧
      edgeStr (L.settingR Us R).lab Z = [x, (L.graphR Us R).inv1 x] ∧
      ∃ f : 𝟙_ (TargetRanges d) ⟶ (L.settingR Us R).path Z, f ≠ 0 := by
  set S := L.settingR Us R
  obtain ⟨t, ht, hn⟩ := L.exists_letter_corner Us R x
  have hok := L.ok_of_nz Us τ R hn
  have hn' : S.NZ t := (L.nz_settingR Us R t).2 hn
  have hdl : t.dual.lu = t.ru := by rcases t with ⟨i, w, j⟩ | ⟨i, s, j⟩ <;> rfl
  have hdr : t.dual.ru = t.lu := by rcases t with ⟨i, w, j⟩ | ⟨i, s, j⟩ <;> rfl
  refine ⟨t.lu, [t, t.dual], ⟨rfl, hok, hdl, S.ok_dual hok, hdr⟩, rfl, S.edgeStr_pair ht, ?_⟩
  let D : LetterDuals S := ⟨L.pairW, L.pairP⟩
  let _ : ExactPairing (S.obj t) (S.obj t.dual) := CutSetting.tokPairing D t
  have hη := (CutSetting.pairing_ne_zero (A := S.obj t) (B := S.obj t.dual) hn').1
  exact ⟨η_ (S.obj t) (S.obj t.dual) ≫ S.obj t ◁ (ρ_ _).inv,
    comp_iso_ne_zero (dD := DaggerKaroubi.monoidalDagger d) (by isom) hη⟩

/-- **The relators are closed under inversion** (Theorem 44.3: the inverses are included, with witnesses given by
dual paths). -/
theorem rels_inv (w : List (Fin (L.nv Us) × (Fin hL × Fin hR) × Bool)) (hw : w ∈ L.rels Us ℓ) :
    (L.graph Us ℓ).inv w ∈ L.rels Us ℓ := by
  obtain ⟨hlen, hw0, b, Z, hfit, hZl, hZe, hnz⟩ := (L.mem_rels Us ℓ).1 hw
  set S := L.settingR Us []
  refine (L.mem_rels Us ℓ).2 ⟨(LoopGraph.length_inv (g := L.graph Us ℓ) w).trans_le hlen, ?_, b,
    dualW Tok.dual Z, CutSetting.fits_dualW (S := L.settingR Us []) Z hfit, by rw [length_dualW]; exact hZl, ?_, ?_⟩
  · intro h0
    apply hw0
    exact (LoopGraph.inv_inv (g := L.graph Us ℓ) w).symm.trans (congrArg (L.graph Us ℓ).inv h0)
  · exact ((L.settingR Us []).edgeStr_dualW Z).trans (congrArg (L.graphR Us []).inv hZe)
  · obtain ⟨f, hf⟩ := hnz
    let D : LetterDuals S := ⟨L.pairW, L.pairP⟩
    let _ := CutSetting.pathPairing D Z
    exact exists_ne_zero_dual (DaggerKaroubi.monoidalDagger d) (A := S.path Z) (B := S.path (dualW Tok.dual Z)) hf

/-! ### Bridges -/

/-- **The bridge between two units of a class** (Section 44): a nonzero cut chain path through at most `m - 1`
chains, with the normalized cup. -/
theorem bridge (τ : d.toComplexDagger.RowState (𝟙_ C)) (R : L.RelList Us) {k : ℕ} (hk : Us.m ≤ k) (a b : Fin Us.m)
    (h : L.cls Us a = L.cls Us b) :
    ∃ B : List (Tok Us.m L.Γ), (∀ t ∈ B, (L.settingR Us R).lab t = none) ∧ B.length ≤ k - 1 ∧
      ∃ c : unitObj ((L.settingR Us R).o_proj a) ⟶ (L.settingR Us R).path B ⊗
          (unitObj ((L.settingR Us R).o_proj b) ⊗ (L.settingR Us R).path (dualW Tok.dual B)),
        IsIsometry (DaggerKaroubi.monoidalDagger d) c := by
  set S := L.settingR Us R
  obtain ⟨B, hBc, hBf, hBn, hBl⟩ := L.exists_path Us ((L.cls_eq_iff Us).1 h)
  have hBc' : ∀ t ∈ B, S.lab t = none := fun t ht => by
    obtain ⟨i, s, j, rfl⟩ := (L.joinSetting Us).lab_eq_none (hBc t ht)
    rfl
  refine ⟨B, hBc', by omega, ?_⟩
  cases B with
  | nil =>
    have hab : a = b := hBf
    subst hab
    exact ⟨(ρ_ _).inv ≫ (λ_ _).inv, by isom⟩
  | cons t B' =>
    have hfit := L.fits_of_join Us τ R _ hBf hBn
    have hn : ∀ x ∈ t :: B', S.NZ x := fun x hx => (L.nz_settingR Us R x).2 (hBn x hx)
    let D : LetterDuals S := ⟨L.pairW, L.pairP⟩
    have hne := S.path_ne_zero D Us.o_min Us.o_ne τ _ hfit hn
    let _ := CutSetting.pathPairing D (t :: B')
    have hη := (CutSetting.pairing_ne_zero (A := S.path (t :: B')) (B := S.path (dualW Tok.dual (t :: B'))) hne).1
    have hr : ract (unitK d (S.o b)) (S.path (t :: B')) = 𝟙 _ := S.path_ract _ hfit (List.cons_ne_nil _ _)
    have hj := joinIso (S.o_proj b) (A := S.path (t :: B')) (Q := S.path (dualW Tok.dual (t :: B')))
      (Or.inl hr) (j := 𝟙 _) (isIso_id _)
    set J := S.path (t :: B') ◁ ((λ_ (S.path (dualW Tok.dual (t :: B')))).inv ≫
      (unitIn (S.o_proj b) ≫ 𝟙 _) ▷ S.path (dualW Tok.dual (t :: B')))
    have hf : η_ (S.path (t :: B')) (S.path (dualW Tok.dual (t :: B'))) ≫ J ≠ 0 :=
      comp_iso_ne_zero (dD := DaggerKaroubi.monoidalDagger d) hj hη
    have hl : t.lu = a := hBf.1
    have hs : unitK d (S.o a) ≫ (η_ (S.path (t :: B')) (S.path (dualW Tok.dual (t :: B'))) ≫ J) =
        η_ (S.path (t :: B')) (S.path (dualW Tok.dual (t :: B'))) ≫ J := by
      rw [← hl]
      exact CutSetting.support_left (S.path_cons_lact t B') _
    exact S.exists_iso_of_ne_zero Us.o_min Us.o_ne τ hs hf

/-! ### The facts of Theorem 44.3 and Section 44 -/

/-- **The facts of Theorem 44.3 and Section 44 at the actual graph**, for `k` at least the number
of simple units and the cutoff `ℓ ≥ 2`. -/
theorem cutFacts (τ : d.toComplexDagger.RowState (𝟙_ C)) {k : ℕ} (hk : Us.m ≤ k) (hℓ : 2 ≤ ℓ) :
    CutFacts (L.setting Us ℓ) k ℓ where
  diag := L.diag
  pass := L.pass
  pair := L.pair
  vanW i w j h := by
    by_contra hne
    exact h (L.ok_of_nz Us τ (L.rels Us ℓ) (t := .ltr i w j) ((L.nz_ltr Us).2 hne))
  vanC i s j h := by
    by_contra hne
    exact h (L.ok_of_nz Us τ (L.rels Us ℓ) (t := .chn i s j) (((L.joinSetting Us).nz_iff _).2 hne))
  bridge := L.bridge Us τ (L.rels Us ℓ) hk
  wit r hr hr0 := by
    rcases hr with hr | ⟨x, rfl⟩
    · obtain ⟨-, -, b, Z, hfit, hZl, hZe, hnz⟩ := (L.mem_rels Us ℓ).1 hr
      have hZ0 : Z ≠ [] := by
        rintro rfl
        exact hr0 hZe.symm
      rw [L.path_settingR' Us [] (L.rels Us ℓ)] at hnz
      obtain ⟨f, hf⟩ := hnz
      have hfit' := (L.fits_settingR Us [] (L.rels Us ℓ) Z).1 hfit
      refine ⟨b, Z, hfit', hZl, ?_, L.iso_of_realized Us τ _ hZ0 hfit' hf⟩
      rw [← L.edgeStr_settingR Us [] (L.rels Us ℓ)]
      exact hZe
    · obtain ⟨b, Z, hfit, hZl, hZe, f, hf⟩ := L.free_wit Us τ (L.rels Us ℓ) x
      have hZ0 : Z ≠ [] := by
        rintro rfl
        simp at hZl
      exact ⟨b, Z, hfit, (le_of_eq hZl).trans hℓ, hZe, L.iso_of_realized Us τ _ hZ0 hfit hf⟩
  rels_inv := L.rels_inv Us ℓ

end LetterData

end SymPlGH.Decision.Loops.Cut
