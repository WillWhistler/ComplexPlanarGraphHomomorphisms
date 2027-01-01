module

public import SymPlGH.Decision.Loops.Cut.Actual
public import SymPlGH.Decision.Loops.Code

/-!
# The corner maps are bisections, the diagonal relators and the relators as loops (Theorem 44.3)

Theorem 44.3 at the actual graph (`LetterData.graph`).

* Step 2 (`z_c W z_d` induces `D_d → D_c`, inverted by the map the dual induces): the corner maps are
  bijections between the parts, and every position carries a vertex (`LetterData.structural`; full support of the
  letters at both ends, and `conn_corners` for the dual letter).
* The diagonal relators: the seed is an isometry, `v^* v = I_K` (Section 15), so for every simple unit `o`
  under `c`, `v o` includes `o` into `o W o`; thus `w_(c,c) = 1` at every vertex under `c` by a length-one
  relator (`LetterData.diag_check`).
* The relators are loops (`LetterData.rels_loop`).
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

/-- The preimage under a corner map of a bisection graph is the unique vertex with the given image. -/
theorem LoopGraph.pre_eq {g : LoopGraph} (hs : g.Structural) {c e : g.Pos} {y x : Fin g.nv} (hx : g.part x = e)
    (hxy : g.edge c x = y) : g.pre c e y = some x := by
  have hy : g.part y = c := by rw [← hxy]; exact hs.2.1 c x
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (LoopGraph.pre_isSome hs (d := e) hy)
  obtain ⟨hz1, hz2⟩ := LoopGraph.pre_spec hz
  obtain ⟨w, -, hw⟩ := hs.2.2 c e y hy
  rw [hz, hw z ⟨hz1, hz2⟩, hw x ⟨hx, hxy⟩]

namespace LetterData

variable {hL hR : ℕ} (L : LetterData d hL hR) (Us : UnitSplit d)

/-- Paths do not depend on the relators. -/
theorem path_graphR (R R' : L.RelList Us) : ∀ {x y : Fin (L.nv Us)}
    (w : List (Fin (L.nv Us) × (Fin hL × Fin hR) × Bool)), (L.graphR Us R).Path x y w → (L.graphR Us R').Path x y w
  | _, _, [], h => h
  | _, _, _ :: w, ⟨h1, h2⟩ => ⟨h1, path_graphR R R' w h2⟩

/-! ### The corner maps are bisections -/

/-- **The corner maps are bijections between the parts, and every position carries a vertex** (Theorem 44.3). -/
theorem structural (τ : d.toComplexDagger.RowState (𝟙_ C)) (hm : 0 < Us.m) (R : L.RelList Us) :
    (L.graphR Us R).Structural := by
  refine ⟨fun c => ?_, fun c x => L.part_edge Us c x, fun c e y hy => ?_⟩
  · obtain ⟨a, ha, -⟩ := L.exists_corner Us true c ⟨0, hm⟩
    refine ⟨L.cls Us a, ?_⟩
    show L.part Us (L.cls Us a) = c
    rw [L.part_cls, ha]
  · have hc : c = L.pos Us (L.rep Us y) := hy.symm
    subst hc
    obtain ⟨b, hb, hn⟩ := L.exists_corner_left Us true (L.rep Us y) e
    refine ⟨L.cls Us b, ⟨?_, ?_⟩, ?_⟩
    · show L.part Us (L.cls Us b) = e
      rw [L.part_cls, hb]
    · exact (L.edge_of_nz Us τ hn).trans (L.cls_rep Us y)
    · rintro x' ⟨hx'e, hx'y⟩
      have hx'e' : L.pos Us (L.rep Us x') = e := hx'e
      have hx'y' : L.cls Us (L.edgeUnit Us (L.pos Us (L.rep Us y)) (L.rep Us x')) = y := hx'y
      obtain ⟨h1, h2⟩ := L.edgeUnit_spec Us (L.pos Us (L.rep Us y)) (L.rep Us x')
      have hr : (L.chainGraph Us).Reachable (L.edgeUnit Us (L.pos Us (L.rep Us y)) (L.rep Us x')) (L.rep Us y) :=
        (L.cls_eq_iff Us).1 (hx'y'.trans (L.cls_rep Us y).symm)
      have hd1 := (L.joinSetting Us).nz_dual (L.joinDuals Us) h2
      have hd2 := (L.joinSetting Us).nz_dual (L.joinDuals Us) hn
      have key := L.conn_corners Us τ false (hx'e'.trans hb.symm) hr hd1 hd2
      rw [← L.cls_rep Us x']
      exact (L.cls_eq_iff Us).2 key

/-! ### The diagonal relators (Step 4) -/

/-- The seed meets every simple unit: `o W o ≠ 0` Theorem 44.3. -/
theorem seed_ne (b : Fin Us.m) : Us.o b ≫ L.seed ≠ 0 := by
  intro h0
  apply (Us.simple b).ne_zero
  have h1 := L.seed_iso
  unfold IsIsometry at h1
  calc Us.o b = Us.o b ≫ L.seed ≫ d.adjoint L.seed := by rw [h1, Category.comp_id]
    _ = 0 := by rw [← Category.assoc, h0, Limits.zero_comp]

/-- The seed through the cut `o_b W o_b`. -/
theorem seed_cut (b : Fin Us.m) : L.seed ≫ cutP (Us.o b) (Us.o b) (L.U true) = Us.o b ≫ L.seed := by
  unfold cutP
  rw [← Category.assoc, ← lact_natural, lact_unit, Category.assoc, ← ract_natural, ract_unit, ← Category.assoc,
    (Us.simple b).proj.idem]

/-- The seed token at every unit is nonzero. -/
theorem seed_nz (b : Fin Us.m) : (L.joinSetting Us).NZ (.ltr b true b) := by
  refine (L.nz_ltr Us).2 fun h0 => L.seed_ne Us b ?_
  rw [← L.seed_cut Us b]
  change L.seed ≫ (lact (Us.o b) (L.U true) ≫ ract (Us.o b) (L.U true)) = 0
  rw [h0, Limits.comp_zero]

/-- **The seed gives a nonzero map of the unit into the cut letter `o_b W o_b`** (Theorem 44.3). -/
theorem seed_map (R : L.RelList Us) (b : Fin Us.m) :
    ∃ f : 𝟙_ (TargetRanges d) ⟶ (L.settingR Us R).path [.ltr b true b], f ≠ 0 := by
  have h : (𝟙_ (TargetRanges d)).obj.p ≫ (L.seed ≫ cutP (Us.o b) (Us.o b) (L.U true) ≫ (ρ_ _).inv) =
      (L.seed ≫ cutP (Us.o b) (Us.o b) (L.U true) ≫ (ρ_ _).inv) ≫
        ((L.settingR Us R).path [.ltr b true b]).obj.p := by
    change 𝟙 _ ≫ _ = _ ≫ (cutP (Us.o b) (Us.o b) (L.U true) ⊗ₘ 𝟙 (𝟙_ C))
    rw [Category.id_comp, tensorHom_id, Category.assoc, Category.assoc, ← rightUnitor_inv_naturality,
      ← Category.assoc (cutP _ _ _), cutP_idem (Us.simple b).proj (Us.simple b).proj]
  refine ⟨ofUnder _ _ _ h, fun h0 => L.seed_ne Us b ?_⟩
  have e : 𝟙 (𝟙_ C) ≫ (L.seed ≫ cutP (Us.o b) (Us.o b) (L.U true) ≫ (ρ_ _).inv) = 0 := congrArg und h0
  rw [Category.id_comp, ← Category.assoc, L.seed_cut] at e
  have := congrArg (· ≫ (ρ_ (L.U true)).hom) e
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Limits.zero_comp] using this

variable (ℓ : ℕ)

/-- **The diagonal bisections** (Theorem 44.3): every vertex is fixed by the corner map of its position, and its
diagonal edge is a relator. -/
theorem diag_check (τ : d.toComplexDagger.RowState (𝟙_ C)) (hℓ : 1 ≤ ℓ) (x : Fin (L.nv Us)) :
    L.edge Us (L.part Us x) x = x ∧ [(x, L.part Us x, true)] ∈ L.rels Us ℓ := by
  set b := L.rep Us x
  have hn := L.seed_nz Us b
  have he : L.edge Us (L.pos Us b) (L.cls Us b) = L.cls Us b := L.edge_of_nz Us τ hn
  rw [L.cls_rep] at he
  refine ⟨he, ?_⟩
  have hok : (L.settingR Us []).ok (.ltr b true b) := L.ok_of_nz Us τ [] hn
  have hr : [(x, L.part Us x, false)] ∈ L.rels Us ℓ := by
    refine (L.mem_rels Us ℓ).2 ⟨by simpa using hℓ, List.cons_ne_nil _ _, b, [.ltr b true b], ⟨rfl, hok, rfl⟩,
      by simpa using hℓ, ?_, L.seed_map Us [] b⟩
    show [(L.cls Us b, L.part Us (L.cls Us b), false)] = [(x, L.part Us x, false)]
    rw [L.cls_rep]
  exact L.rels_inv Us ℓ _ hr

/-- **The relators are loops** (Theorem 44.3). -/
theorem rels_loop (w : List (Fin (L.nv Us) × (Fin hL × Fin hR) × Bool)) (hw : w ∈ L.rels Us ℓ) :
    ∃ x, (L.graph Us ℓ).Path x x w := by
  obtain ⟨-, -, b, Z, hfit, -, hZe, -⟩ := (L.mem_rels Us ℓ).1 hw
  have hv := (L.settingR Us []).vertex Z hfit
  rw [hZe] at hv
  exact ⟨L.cls Us b, L.path_graphR Us [] (L.rels Us ℓ) w hv⟩

end LetterData

end SymPlGH.Decision.Loops.Cut
