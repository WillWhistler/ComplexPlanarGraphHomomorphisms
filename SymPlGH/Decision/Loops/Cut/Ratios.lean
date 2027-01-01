module

public import SymPlGH.Decision.Loops.Cut.Charts

/-!
# The checks of the loop graph at the actual graph (Theorem 44.3)

Theorem 44.3 and Section 44. A ratio of the independence identities at a source vertex `x` is a path of two
letters from `x` through a middle position `m` to a target position `t` (`LoopGraph.ratio`; the horizontal and the
vertical ratios of the checks are ratios, `hRatio_eq`, `vRatio_eq`). A nonzero cut path `o_e U o_y Uᵛ o_b` of
length two realizes the inverse of the ratio of sign `U` at the vertex of `o_b` through the position of `o_y` to the
position of `o_e`, ending at the vertex of `o_e` (`ratio_of_path`); a nonzero map between two such paths with the
same outer units bends to a realized loop of length four, so the two ratios have the same target and their
difference is a relator (`agree_of_block`, Step 3: two paths `X`, `Y` with a nonzero map `X → Y` have matching simple
ends, and bending gives a nonzero map `a → Y Xᵛ` at their left unit `a`). With the blocks of the
line maps of Theorem 44.3 along the
horizontal and vertical lines (`line_same`, `line_cross`) this gives the independence identities and the comparison
of the two signs, and with the vanishing, bridge and witness facts all checks of the loop graph (`LetterData.checks`).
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

/-- **A ratio of the independence identities**: the path of two letters from `x` through the middle position `m` to
the target position `t`; for `W` (`true`) `w_(t,m) w_(s,m)⁻¹`, for `Wᵛ` (`false`) `w_(m,t)⁻¹ w_(m,s)`, `s` the
position of `x`. -/
def LoopGraph.ratio (g : LoopGraph) (u : Bool) (t m : g.Pos) (x : Fin g.nv) : Option (List g.Letter) :=
  if u then (g.pre (g.part x) m x).map fun y => [(y, g.part x, false), (y, t, true)]
  else (g.pre m t (g.edge m x)).map fun z => [(x, m, true), (z, m, false)]

/-- The horizontal ratio is the ratio at the row of the part of the vertex. -/
theorem LoopGraph.hRatio_eq (g : LoopGraph) (σ : Bool) (r : Fin g.hR) (i : Fin g.hL) (j : Fin g.hR) (x : Fin g.nv) :
    g.hRatio σ r i j x = LoopGraph.ratio g σ ((g.part x).1, r) (i, j) x := by
  cases σ <;> rfl

/-- The vertical ratio is the ratio at the column of the part of the vertex. -/
theorem LoopGraph.vRatio_eq (g : LoopGraph) (σ : Bool) (l : Fin g.hL) (i : Fin g.hL) (j : Fin g.hR) (x : Fin g.nv) :
    g.vRatio σ l i j x = LoopGraph.ratio g σ (l, (g.part x).2) (i, j) x := by
  cases σ <;> rfl

namespace LetterData

variable {hL hR : ℕ} (L : LetterData d hL hR) (Us : UnitSplit d) (ℓ : ℕ)

/-- **A nonzero cut path of length two realizes the inverse of a ratio** (Theorem 44.3). -/
theorem ratio_of_path (τ : d.toComplexDagger.RowState (𝟙_ C)) (hm : 0 < Us.m) (u : Bool) {e y b0 : Fin Us.m}
    (hne : (L.joinSetting Us).NZ (.ltr e u y) ∧ (L.joinSetting Us).NZ (.ltr y (!u) b0)) :
    ∃ a, LoopGraph.ratio (L.graph Us ℓ) u (L.pos Us e) (L.pos Us y) (L.cls Us b0) = some a ∧
      edgeStr (L.settingR Us []).lab [.ltr e u y, .ltr y (!u) b0] = (L.graph Us ℓ).inv a ∧
      (L.graph Us ℓ).follow (L.cls Us b0) a = some (L.cls Us e) ∧ a.length = 2 := by
  have hs := L.structural Us τ hm (L.rels Us ℓ)
  obtain ⟨h1, h2⟩ := hne
  cases u
  · -- `Wᵛ`: `o_e Wᵛ o_y W o_b`
    have ey : L.edge Us (L.pos Us y) (L.cls Us e) = L.cls Us y := L.edge_of_nz' Us τ h1
    have yb : L.edge Us (L.pos Us y) (L.cls Us b0) = L.cls Us y := L.edge_of_nz Us τ h2
    have hpre : (L.graph Us ℓ).pre (L.pos Us y) (L.pos Us e) (L.cls Us y) = some (L.cls Us e) :=
      LoopGraph.pre_eq hs (L.part_cls Us e) ey
    refine ⟨[(L.cls Us b0, L.pos Us y, true), (L.cls Us e, L.pos Us y, false)], ?_, ?_, ?_, rfl⟩
    · show ((L.graph Us ℓ).pre (L.pos Us y) (L.pos Us e) (L.edge Us (L.pos Us y) (L.cls Us b0))).map _ = _
      rw [yb, hpre]
      rfl
    · show [(L.cls Us e, L.part Us (L.cls Us y), true), (L.cls Us b0, L.part Us (L.cls Us y), false)] = _
      rw [L.part_cls]
      rfl
    · refine LoopGraph.follow_iff_path.2 ⟨rfl, ?_, ?_⟩
      · show L.edge Us (L.pos Us y) (L.cls Us e) = L.edge Us (L.pos Us y) (L.cls Us b0)
        rw [ey, yb]
      · show L.cls Us e = L.cls Us e
        rfl
  · -- `W`: `o_e W o_y Wᵛ o_b`
    have ye : L.edge Us (L.pos Us e) (L.cls Us y) = L.cls Us e := L.edge_of_nz Us τ h1
    have yb : L.edge Us (L.pos Us b0) (L.cls Us y) = L.cls Us b0 := L.edge_of_nz' Us τ h2
    have hpre : (L.graph Us ℓ).pre (L.pos Us b0) (L.pos Us y) (L.cls Us b0) = some (L.cls Us y) :=
      LoopGraph.pre_eq hs (L.part_cls Us y) yb
    refine ⟨[(L.cls Us y, L.pos Us b0, false), (L.cls Us y, L.pos Us e, true)], ?_, ?_, ?_, rfl⟩
    · show ((L.graph Us ℓ).pre (L.part Us (L.cls Us b0)) (L.pos Us y) (L.cls Us b0)).map
          (fun y' => [(y', L.part Us (L.cls Us b0), false), (y', L.pos Us e, true)]) = _
      rw [L.part_cls, hpre]
      rfl
    · show [(L.cls Us y, L.part Us (L.cls Us e), false), (L.cls Us y, L.part Us (L.cls Us b0), true)] = _
      rw [L.part_cls, L.part_cls]
      rfl
    · refine LoopGraph.follow_iff_path.2 ⟨yb, rfl, ye⟩

/-- **A nonzero block between two cut paths of length two with the same outer units gives agreeing ratios**
(Theorem 44.3): same target, and the difference is a relator of length four. -/
theorem agree_of_block (τ : d.toComplexDagger.RowState (𝟙_ C)) (hm : 0 < Us.m) (hℓ : 4 ≤ ℓ) (u u' : Bool)
    {e y y' b0 : Fin Us.m}
    (φ : (L.settingR Us []).obj (.ltr e u y) ⊗ (L.settingR Us []).obj (.ltr y (!u) b0) ⟶
      (L.settingR Us []).obj (.ltr e u' y') ⊗ (L.settingR Us []).obj (.ltr y' (!u') b0)) (hφ : φ ≠ 0) :
    (L.graph Us ℓ).Agree (LoopGraph.ratio (L.graph Us ℓ) u (L.pos Us e) (L.pos Us y) (L.cls Us b0))
      (LoopGraph.ratio (L.graph Us ℓ) u' (L.pos Us e) (L.pos Us y') (L.cls Us b0)) (L.cls Us b0) := by
  set S := L.settingR Us []
  let D := DaggerKaroubi.monoidalDagger d
  set X : List (Tok Us.m L.Γ) := [.ltr e u y, .ltr y (!u) b0] with hX
  set X' : List (Tok Us.m L.Γ) := [.ltr e u' y', .ltr y' (!u') b0] with hX'
  -- the occurrences are nonzero
  have hsrc : 𝟙 (S.obj (.ltr e u y) ⊗ S.obj (.ltr y (!u) b0)) ≠ 0 := fun h0 =>
    hφ (by rw [← Category.id_comp φ, h0, Limits.zero_comp])
  have htgt : 𝟙 (S.obj (.ltr e u' y') ⊗ S.obj (.ltr y' (!u') b0)) ≠ 0 := fun h0 =>
    hφ (by rw [← Category.comp_id φ, h0, Limits.comp_zero])
  have nz1 : S.NZ (.ltr e u y) := fun h0 => hsrc (tensor_id_zero_left h0)
  have nz2 : S.NZ (.ltr y (!u) b0) := fun h0 => hsrc (tensor_id_zero_right h0)
  have nz1' : S.NZ (.ltr e u' y') := fun h0 => htgt (tensor_id_zero_left h0)
  have nz2' : S.NZ (.ltr y' (!u') b0) := fun h0 => htgt (tensor_id_zero_right h0)
  have j1 := (L.nz_settingR Us [] _).1 nz1
  have j2 := (L.nz_settingR Us [] _).1 nz2
  have j1' := (L.nz_settingR Us [] _).1 nz1'
  have j2' := (L.nz_settingR Us [] _).1 nz2'
  obtain ⟨a, ha, hXa, hfa, hla⟩ := L.ratio_of_path Us ℓ τ hm u ⟨j1, j2⟩
  obtain ⟨b, hb, hXb, hfb, hlb⟩ := L.ratio_of_path Us ℓ τ hm u' ⟨j1', j2'⟩
  refine ⟨a, b, ha, hb, hfa.trans hfb.symm, by rw [hfa]; rfl, ?_⟩
  -- the bent block is a realized loop of length four
  have hψ : (S.obj (.ltr e u y) ◁ (ρ_ _).hom) ≫ φ ≫ (S.obj (.ltr e u' y') ◁ (ρ_ _).inv) ≠ 0 := by
    intro h0
    apply hφ
    calc φ = (S.obj (.ltr e u y) ◁ (ρ_ (S.obj (.ltr y (!u) b0))).inv ≫ S.obj (.ltr e u y) ◁ (ρ_ _).hom) ≫ φ ≫
          (S.obj (.ltr e u' y') ◁ (ρ_ (S.obj (.ltr y' (!u') b0))).inv ≫ S.obj (.ltr e u' y') ◁ (ρ_ _).hom) := by
          rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
            ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
            Category.id_comp, Category.comp_id]
      _ = S.obj (.ltr e u y) ◁ (ρ_ _).inv ≫ ((S.obj (.ltr e u y) ◁ (ρ_ _).hom) ≫ φ ≫
          (S.obj (.ltr e u' y') ◁ (ρ_ _).inv)) ≫ S.obj (.ltr e u' y') ◁ (ρ_ _).hom := by
          simp only [Category.assoc]
          rfl
      _ = 0 := by rw [h0, Limits.zero_comp, Limits.comp_zero]
  let Dl : LetterDuals S := ⟨L.pairW, L.pairP⟩
  let _ := CutSetting.pathPairing Dl X
  obtain ⟨g0, hg0⟩ := exists_ne_zero_bend (A := S.path X) (A' := S.path (dualW Tok.dual X)) (B := S.path X') hψ
  have hZ : ∃ f : 𝟙_ (TargetRanges d) ⟶ S.path (X' ++ dualW Tok.dual X), f ≠ 0 :=
    ⟨g0 ≫ D.adjoint (listObjAppend S.obj X' (dualW Tok.dual X)),
      comp_iso_ne_zero (dD := D) (listObjAppend_adj_iso _ _ _) hg0⟩
  -- the loop fits from `o_e` to itself
  have fX : (L.joinSetting Us).FitsFrom e b0 X :=
    ⟨rfl, L.join_ok Us _, rfl, L.join_ok Us _, rfl⟩
  have fX' : (L.joinSetting Us).FitsFrom e b0 X' :=
    ⟨rfl, L.join_ok Us _, rfl, L.join_ok Us _, rfl⟩
  have nX : ∀ t ∈ X, (L.joinSetting Us).NZ t := by
    intro t ht
    simp only [hX, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact j1
    · exact j2
  have nX' : ∀ t ∈ X', (L.joinSetting Us).NZ t := by
    intro t ht
    simp only [hX', List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact j1'
    · exact j2'
  have hfit : S.FitsFrom e e (X' ++ dualW Tok.dual X) :=
    (S.fits_append _ _).2 ⟨b0, L.fits_of_join Us τ [] X' fX' nX',
      CutSetting.fits_dualW (S := S) X (L.fits_of_join Us τ [] X fX nX)⟩
  have hstr : edgeStr S.lab (X' ++ dualW Tok.dual X) = (L.graph Us ℓ).inv b ++ a := by
    rw [ChainLengths.edgeStr_append, S.edgeStr_dualW, hXa, hXb]
    exact congrArg _ (LoopGraph.inv_inv (g := L.graph Us ℓ) a)
  have hlen : ((L.graph Us ℓ).inv b ++ a).length = 4 := by
    rw [List.length_append, LoopGraph.length_inv, hla, hlb]
  refine (L.mem_rels Us ℓ).2 ⟨by omega, ?_, e, X' ++ dualW Tok.dual X, hfit, ?_, hstr, hZ⟩
  · intro h0
    rw [h0] at hlen
    simp at hlen
  · simp [hX, hX', length_dualW]; omega

/-- **The horizontal independence identity** at every source (Theorem 44.3). -/
theorem hIndep (τ : d.toComplexDagger.RowState (𝟙_ C)) (hm : 0 < Us.m) (hℓ : 4 ≤ ℓ) (σ : Bool) (r : Fin hR)
    (i : Fin hL) (j j' : Fin hR) (x : Fin (L.nv Us)) :
    (L.graph Us ℓ).Agree ((L.graph Us ℓ).hRatio σ r i j x) ((L.graph Us ℓ).hRatio σ r i j' x) x := by
  obtain ⟨e, y, y', he, hy, hy', φ, hφ⟩ :=
    L.line_same Us L.hline σ ((L.part Us x).1, r, (L.part Us x).2) i j j' (L.rep Us x) rfl
  have h := L.agree_of_block Us ℓ τ hm hℓ σ σ φ hφ
  rw [LoopGraph.hRatio_eq, LoopGraph.hRatio_eq]
  rw [he, hy, hy', L.cls_rep] at h
  exact h

/-- **The vertical independence identity** at every source (Theorem 44.3). -/
theorem vIndep (τ : d.toComplexDagger.RowState (𝟙_ C)) (hm : 0 < Us.m) (hℓ : 4 ≤ ℓ) (σ : Bool) (l : Fin hL)
    (i i' : Fin hL) (j : Fin hR) (x : Fin (L.nv Us)) :
    (L.graph Us ℓ).Agree ((L.graph Us ℓ).vRatio σ l i j x) ((L.graph Us ℓ).vRatio σ l i' j x) x := by
  obtain ⟨e, y, y', he, hy, hy', φ, hφ⟩ :=
    L.line_same Us L.vline σ (l, (L.part Us x).1, (L.part Us x).2) j i i' (L.rep Us x) rfl
  have h := L.agree_of_block Us ℓ τ hm hℓ σ σ φ hφ
  rw [LoopGraph.vRatio_eq, LoopGraph.vRatio_eq]
  rw [he, hy, hy', L.cls_rep] at h
  exact h

/-- **A horizontal ratio of one sign occurs for the other sign** (Theorem 44.3). -/
theorem hEx (τ : d.toComplexDagger.RowState (𝟙_ C)) (hm : 0 < Us.m) (hℓ : 4 ≤ ℓ) (σ : Bool) (r : Fin hR)
    (i : Fin hL) (j : Fin hR) (x : Fin (L.nv Us)) :
    ∃ i' j', (L.graph Us ℓ).Agree ((L.graph Us ℓ).hRatio σ r i j x) ((L.graph Us ℓ).hRatio (!σ) r i' j' x) x := by
  obtain ⟨a', e, y, y', he, hy, hy', φ, hφ⟩ :=
    L.line_cross Us L.hline σ ((L.part Us x).1, r, (L.part Us x).2) i j j (L.rep Us x) rfl
  have h := L.agree_of_block Us ℓ τ hm hℓ σ (!σ) φ hφ
  refine ⟨a', j, ?_⟩
  rw [LoopGraph.hRatio_eq, LoopGraph.hRatio_eq]
  rw [he, hy, hy', L.cls_rep] at h
  exact h

/-- **A vertical ratio of one sign occurs for the other sign** (Theorem 44.3). -/
theorem vEx (τ : d.toComplexDagger.RowState (𝟙_ C)) (hm : 0 < Us.m) (hℓ : 4 ≤ ℓ) (σ : Bool) (l : Fin hL)
    (i : Fin hL) (j : Fin hR) (x : Fin (L.nv Us)) :
    ∃ i' j', (L.graph Us ℓ).Agree ((L.graph Us ℓ).vRatio σ l i j x) ((L.graph Us ℓ).vRatio (!σ) l i' j' x) x := by
  obtain ⟨a', e, y, y', he, hy, hy', φ, hφ⟩ :=
    L.line_cross Us L.vline σ (l, (L.part Us x).1, (L.part Us x).2) j i i (L.rep Us x) rfl
  have h := L.agree_of_block Us ℓ τ hm hℓ σ (!σ) φ hφ
  refine ⟨i, a', ?_⟩
  rw [LoopGraph.vRatio_eq, LoopGraph.vRatio_eq]
  rw [he, hy, hy', L.cls_rep] at h
  exact h

/-- **The actual graph passes the checks of the loop graph** (Theorem 44.3) at every cutoff `ℓ ≥ 4`, when the unit is
nonzero. -/
theorem checks (τ : d.toComplexDagger.RowState (𝟙_ C)) (hm : 0 < Us.m) (hℓ : 4 ≤ ℓ) : (L.graph Us ℓ).Checks :=
  ⟨L.structural Us τ hm _, fun x => L.diag_check Us ℓ τ (by omega) x, L.hIndep Us ℓ τ hm hℓ,
    L.vIndep Us ℓ τ hm hℓ, L.hEx Us ℓ τ hm hℓ, L.vEx Us ℓ τ hm hℓ, L.rels_loop Us ℓ, L.rels_inv Us ℓ⟩

/-- **The actual graph is among the retained graphs** (Section 44), up to duplicate relators. -/
theorem graph_retained (τ : d.toComplexDagger.RowState (𝟙_ C)) (hm : 0 < Us.m) (hℓ : 4 ≤ ℓ) {k : ℕ}
    (hk : Us.m ≤ k) : ∃ g' ∈ retainedGraphs k ℓ, g'.Equiv (L.graph Us ℓ) :=
  loopsBounds.1 k ℓ (L.graph Us ℓ) ((L.nv_le Us).trans hk) (L.nv_pos Us hm)
    (fun _ hr => ((L.mem_rels Us ℓ).1 hr).1) (L.checks Us ℓ τ hm hℓ)

end LetterData

end SymPlGH.Decision.Loops.Cut
