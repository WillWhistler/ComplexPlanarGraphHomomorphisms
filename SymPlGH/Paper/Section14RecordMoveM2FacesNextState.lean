module

public import SymPlGH.Paper.Section14RecordMoveM2FacesCupState
public import SymPlGH.Paper.Section14RecordMoveM2FacesEnds

/-!
# The entries of the state after the contraction, dart by dart (Lemma 14.8)

The state after the contraction (`M2Run.next`) reads at a surviving dart, with the dart before it, the fringe legs
of the edge of the dart and the contents of the white corner where the walk turned, both after M2 at the original
addresses (`M2Run.next_entry`). After M2 the edge `a` of `ra` carries the renamed legs `yf` after its old fringe legs
(`M2Run.next_fringeLegs_a`), the first white corner `h` of the merged vertex reads the strip legs reversed before its
contents (`M2Run.next_seg_h`), and the merged white corner `rg` reads the corner at `b`, the fringe legs of `b`, the
corner of `z`, the fringe legs of `c` and its own contents (`M2Run.next_seg_rg`); everything else is kept
(`M2Run.next_fringeLegs_other`, `M2Run.next_seg_other`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The entry of the state after the contraction**, read through the decorations after M2. -/
theorem M2Run.next_entry (R : M2Run Kt K letters decs PM r nm d st)
    (y y' : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart) :
    itemLegs (R.next.deco.entry y y') =
      (((st.liftAt R.c).m2Norm R.x₀).m2Deco R.x₀ R.yf R.ys).fringeLegs
          (st.S.right ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)) ++
        itemLegs ((((st.liftAt R.c).m2Norm R.x₀).m2Deco R.x₀ R.yf R.ys).seg
          (st.S.right ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y'))) := by
  unfold M2Run.next
  rw [m2Strip_entry, itemLegs_filter_notMark]
  simp only [Deco.entry, SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl]
  rfl

/-- The facts of the normal form for M2 of the lift that the change of the decorations needs. -/
theorem M2Run.next_change (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    ∃ hren : (intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)).map
        (renameTo (intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)) R.yf) = R.yf,
      (((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀ = ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀ ↔
        st.S.left (st.S.right R.x₀) = st.S.left⁻¹ (st.S.right R.x₀)) ∧
      (((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀ ≠ ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀ →
        ((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀ = st.S.left⁻¹ (st.S.left⁻¹ (st.S.right R.x₀))) := by
  have hst := OState.openInv_liftAt hu R.pieces R.spot
  have mv := R.spot.m2At hu R.move R.away
  have hd' : (st.liftAt R.c).black R.x₀ = true := R.black
  have inv₁ := hst.inv.m2Norm mv hd'
  have normal₁ := M2Normal.of_m2Norm hst.inv mv hd'
  have hd₁ : ((st.liftAt R.c).m2Norm R.x₀).black R.x₀ = true := R.black
  refine ⟨m2_rename inv₁ R.move₁ hd₁ normal₁ R.yf R.ys R.fresh, m2_h_eq_rg_iff inv₁ normal₁, fun hne => ?_⟩
  change ((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀ ≠ ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀ at hne
  unfold OState.m2h at hne ⊢
  by_cases hl : (((st.liftAt R.c).m2Norm R.x₀).m2PX R.x₀).ds.length = 1
  · rw [ite_eq_left hl] at hne; exact absurd rfl hne
  · rw [ite_eq_right hl]; rfl

/-- The edge `a` of `ra` after M2 carries the renamed legs after its old fringe legs. -/
theorem M2Run.next_fringeLegs_a (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    (((st.liftAt R.c).m2Norm R.x₀).m2Deco R.x₀ R.yf R.ys).fringeLegs
        (st.S.right (st.S.left⁻¹ (st.S.right R.x₀))) =
      st.deco.fringeLegs (st.S.right (st.S.left⁻¹ (st.S.right R.x₀))) ++ R.yf := by
  obtain ⟨hren, -, -⟩ := R.next_change hu
  exact (((st.liftAt R.c).m2Norm R.x₀).m2Change R.x₀ R.yf R.ys hren).fringes_a

/-- Every other edge keeps its fringe legs. -/
theorem M2Run.next_fringeLegs_other (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st)
    {e : Dt} (he : e ≠ st.S.right (st.S.left⁻¹ (st.S.right R.x₀))) :
    (((st.liftAt R.c).m2Norm R.x₀).m2Deco R.x₀ R.yf R.ys).fringeLegs e = st.deco.fringeLegs e := by
  obtain ⟨hren, -, -⟩ := R.next_change hu
  exact (((st.liftAt R.c).m2Norm R.x₀).m2Change R.x₀ R.yf R.ys hren).fringes_other e he

/-- A white corner other than `h` and `rg` keeps its legs. -/
theorem M2Run.next_seg_other (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) {e : Dt}
    (h₁ : e ≠ ((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀) (h₂ : e ≠ ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀) :
    itemLegs ((((st.liftAt R.c).m2Norm R.x₀).m2Deco R.x₀ R.yf R.ys).seg e) = itemLegs (st.seg e) := by
  obtain ⟨hren, -, -⟩ := R.next_change hu
  rw [(((st.liftAt R.c).m2Norm R.x₀).m2Change R.x₀ R.yf R.ys hren).seg_other e h₁ h₂]
  show itemLegs (st.liftSeg R.c e) = _
  rw [← itemLegs_filter_notMark, liftSeg_filter, itemLegs_filter_notMark]

/-- The first white corner `h` of the merged vertex, when it is not `rg`, reads the strip legs reversed first. -/
theorem M2Run.next_seg_h (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st)
    (hne : ((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀ ≠ ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀) :
    itemLegs ((((st.liftAt R.c).m2Norm R.x₀).m2Deco R.x₀ R.yf R.ys).seg (((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀)) =
      R.ys.reverse ++ itemLegs (st.seg (((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀)) := by
  obtain ⟨hren, -, -⟩ := R.next_change hu
  have e : (((st.liftAt R.c).m2Norm R.x₀).m2Deco R.x₀ R.yf R.ys).seg (((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀) =
      R.ys.reverse.map Sum.inl ++ ((st.liftAt R.c).m2Norm R.x₀).deco.seg (((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀) := (((st.liftAt R.c).m2Norm R.x₀).m2Change R.x₀ R.yf R.ys hren).seg_h hne
  rw [e, SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl]
  show _ ++ itemLegs (st.liftSeg R.c _) = _
  rw [← itemLegs_filter_notMark (st.liftSeg R.c _), liftSeg_filter, itemLegs_filter_notMark]

/-- The legs of the merged white corner: the corner at `b`, the fringe legs of `b`, the corner of `z`, the fringe
legs of `c` and the corner `rg`. -/
def M2Run.smLegs (R : M2Run Kt K letters decs PM r nm d st) : List ℕ :=
  itemLegs (st.seg (st.S.right R.x₀)) ++ st.deco.fringeLegs (st.S.right R.x₀) ++ itemLegs (st.seg (st.S.left R.x₀)) ++
    st.deco.fringeLegs (st.S.left R.x₀) ++ itemLegs (st.seg (((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀))

/-- **The merged white corner `rg`** reads the strip legs reversed first exactly when `h = rg`, then the merged legs. -/
theorem M2Run.next_seg_rg (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    itemLegs ((((st.liftAt R.c).m2Norm R.x₀).m2Deco R.x₀ R.yf R.ys).seg (((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀)) =
      (if ((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀ = ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀ then R.ys.reverse else []) ++
        R.smLegs := by
  obtain ⟨hren, -, -⟩ := R.next_change hu
  have hSm : itemLegs (((st.liftAt R.c).m2Norm R.x₀).m2Sm R.x₀) = R.smLegs := by
    rw [← itemLegs_filter_notMark, m2Sm_liftAt_filter]
    simp only [M2Run.smLegs, SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl, itemLegs_filter_notMark]
  by_cases hh : ((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀ = ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀
  · have e : (((st.liftAt R.c).m2Norm R.x₀).m2Deco R.x₀ R.yf R.ys).seg (((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀) = R.ys.reverse.map Sum.inl ++ ((st.liftAt R.c).m2Norm R.x₀).m2Sm R.x₀ :=
      (((st.liftAt R.c).m2Norm R.x₀).m2Change R.x₀ R.yf R.ys hren).seg_hrg hh
    rw [e, if_pos hh,
      SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl]
    exact congrArg _ hSm
  · have e : (((st.liftAt R.c).m2Norm R.x₀).m2Deco R.x₀ R.yf R.ys).seg (((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀) = ((st.liftAt R.c).m2Norm R.x₀).m2Sm R.x₀ :=
      (((st.liftAt R.c).m2Norm R.x₀).m2Change R.x₀ R.yf R.ys hren).seg_rg hh
    rw [e, if_neg hh, List.nil_append]
    exact hSm

end SymPlGH.Paper.Section14Record
