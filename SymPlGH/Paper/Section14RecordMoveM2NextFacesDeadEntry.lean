module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesDeadDrop
public import SymPlGH.Paper.Section14RecordMoveM2NextFacesDart

/-!
# The entry of `ra` after the contraction at a leg that ends nowhere (Lemma 14.8)

When the tree of `x` is a leg that ends nowhere and the moved interval has a piece, the vertex `x` has degree two,
`ra = L b`, and the steps of the normal form remove the new crossing (`M2Run.dead_stub`). The entry of the state after
the contraction at `ra` reads the old legs of the stretch of `a`, the moved legs `yf`, the strip legs reversed, the
rest of the entry of `ra`, the old legs of the interval and the rest of the entry of `R (L z)`; the entry of the
record after the move reads the same without the strip legs and the old legs of the interval (`M2Run.dead_ra_legs`).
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

/-- **At a leg that ends nowhere, the steps remove the new crossing.** -/
theorem M2Run.dead_stub (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) (hps : intervalPieces (r.m2Fz d) ≠ []) (htx : r.m2Tx d = .equality .nil) :
    ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] := by
  rcases R.m2St_cases hu hI with ⟨hp, -⟩ | ⟨-, -, h⟩ | ⟨-, hn, -⟩
  · exact absurd hp hps
  · exact ⟨_, h⟩
  · rw [htx] at hn; revert hn; simp [RTree.Normal, RForest.length]

open Classical in
/-- **The entries at `ra` after the contraction at a leg that ends nowhere**, of the state and of the record. -/
theorem M2Run.dead_ra_legs (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (hps : intervalPieces (r.m2Fz d) ≠ []) (htx : r.m2Tx d = .equality .nil)
    (hmov : readingLegs (r.m2Nf d).2.1.1 (m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) R.yf R.ys)
      (intervalItems (r.m2Fz d)) = R.yf)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hra : r.m2Ra d ∈ f.1)
    (y : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart)
    (hw : st.C.faceColour ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y) = false)
    (hy : (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).val = r.m2Ra d) :
    itemLegs (R.next.deco.entry y ((facePerm R.next.S)⁻¹ y)) =
      readingLegs r.program nm ((faceItems f (r.m2Ra d)).take (r.stretchItems (r.graph.R (r.m2Ra d))).length) ++
        R.yf ++ R.ys.reverse ++
        (readingLegs r.program nm ((faceItems f (r.m2Ra d)).drop (r.stretchItems (r.graph.R (r.m2Ra d))).length) ++
          r.m2OldLegs nm d ++ readingLegs r.program nm ((faceItems f (r.graph.R (r.graph.L (r.m2z d)))).drop
            (r.stretchItems (r.graph.L (r.m2z d))).length)) ∧
    readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d R.yf R.ys) (r.m2FaceE d f (r.m2Ra d)) =
      readingLegs r.program nm ((faceItems f (r.m2Ra d)).take (r.stretchItems (r.graph.R (r.m2Ra d))).length) ++
        R.yf ++
        (readingLegs r.program nm ((faceItems f (r.m2Ra d)).drop (r.stretchItems (r.graph.R (r.m2Ra d))).length) ++
          readingLegs r.program nm ((faceItems f (r.graph.R (r.graph.L (r.m2z d)))).drop
            (r.stretchItems (r.graph.L (r.m2z d))).length)) := by
  set w := (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y with hwdef
  obtain ⟨hdx, heq⟩ := R.x_deg2 hu (by rw [htx]; rfl)
  have hstub := R.dead_stub hu hI hps htx
  have hra_e := R.ra_enum
  have hLb_e := R.Lb_enum
  have hrc_e := R.rc_enum
  have hinj : ∀ a b : Dt, (R.e a).val = (R.e b).val → a = b := fun a b h => R.e.injective (Fin.ext h)
  have hR : w = st.S.left⁻¹ (st.S.right R.x₀) := hinj _ _ (by rw [hy, hra_e])
  have hdeg2 : st.S.left (st.S.right R.x₀) = st.S.left⁻¹ (st.S.right R.x₀) := by
    have := congrArg st.S.left hdx
    simp at this
    exact this.symm
  have hL : w = st.S.left (st.S.right R.x₀) := hR.trans hdeg2.symm
  refine ⟨?_, ?_⟩
  · obtain ⟨-, hdeg, -⟩ := R.next_change hu
    have hold := R.oldLegs_eq hu hI
    rw [R.next_entry, R.next_pred y hw, ← hwdef]
    rw [if_pos hL, right_inv_facePerm]
    have hLbf : r.graph.L (r.graph.R (r.m2z d)) ∈ f.1 := by rw [← heq]; exact hra
    have hrcmem : (R.e (st.S.right (st.S.left R.x₀))).val ∈ f.1 := by rw [hrc_e]; exact (R.zFace_Lb hu hI hf hLbf).2
    have hrg : st.S.left⁻¹ (st.S.right (st.S.left R.x₀)) = ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀ := rfl
    rw [hrg, R.next_seg_rg hu]
    have hdrc := R.drop_legs hu hI hf hrcmem
    rw [hrc_e, R.R_rc] at hdrc
    have hheq := hdeg.mpr hdeg2
    rw [if_pos hheq]
    have hta := R.take_legs hI hf (w := st.S.left⁻¹ (st.S.right R.x₀)) (by rw [hra_e]; exact hra)
    have hdr := R.drop_legs hu hI hf (w := st.S.left⁻¹ (st.S.right R.x₀)) (by rw [hra_e]; exact hra)
    rw [hra_e] at hta hdr
    have hb : st.S.left⁻¹ (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right R.x₀ := hdx
    rw [hb] at hdr
    rw [show st.S.right w = st.S.right (st.S.left⁻¹ (st.S.right R.x₀)) by rw [hR]]
    rw [hta, hdr, hdrc, R.next_fringeLegs_a hu, hold]
    simp only [M2Run.smLegs, List.append_assoc]
    rfl
  · have hYs' : (¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false]) →
        ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = R.ys.length := fun hn => absurd hstub hn
    have hYo' : (¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false]) →
        ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length := fun hn => absurd hstub hn
    rw [R.dart_raLb hu hI hD R.yf R.ys hf hra heq hYs' hYo', if_pos hstub, if_pos hstub, hmov]
    simp only [List.append_nil, List.append_assoc]

end SymPlGH.Paper.Section14Record
