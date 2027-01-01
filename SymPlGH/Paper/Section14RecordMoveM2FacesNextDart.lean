module

public import SymPlGH.Paper.Section14RecordMoveM2FacesNextPred

/-!
# The entries after the contraction: state against record (Lemma 14.8)

At every surviving dart of a white face, the entry of the state after the contraction, read with the dart before it
in the new walk, has the legs of the entry of the record after the move (`M2Run.next_dart_legs`): away from `ra` and
`L b` both keep the old entry; at `ra` both read the renamed legs and the strip legs reversed after the stretch of
`a`; at `L b` both read the corner at `b`, the old legs of the moved interval and the corner `rg`.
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

/-- With a first neighbour that is not a leg ending nowhere, the steps remove the new crossing exactly for an
interval without a piece. -/
theorem M2Run.stub_iff (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) (hlive : r.m2Tx d ≠ .equality .nil) :
    (∃ p, r.m2St d = [.stub (2 * r.keyBound) p false]) ↔ intervalPieces (r.m2Fz d) = [] := by
  rcases R.m2St_cases hu hI with ⟨hp, h⟩ | ⟨-, he, -⟩ | ⟨hp, -, h | ⟨_, _, _, _, -, h⟩ | ⟨_, _, _, _, -, h⟩⟩
  · exact ⟨fun _ => hp, fun _ => ⟨0, h⟩⟩
  · exact absurd he hlive
  all_goals exact ⟨fun ⟨p, hq⟩ => by rw [h] at hq; simp at hq, fun e => absurd e hp⟩

/-- The record dart of the pair `R (L z)`, read back. -/
theorem M2Run.rc_enum (R : M2Run Kt K letters decs PM r nm d st) :
    (R.e (st.S.right (st.S.left R.x₀))).val = r.graph.R (r.graph.L (r.m2z d)) := by
  rw [R.hR, R.hL, R.hx]; rfl

theorem M2Run.Lb_enum (R : M2Run Kt K letters decs PM r nm d st) :
    (R.e (st.S.left (st.S.right R.x₀))).val = r.graph.L (r.graph.R (r.m2z d)) := by
  rw [R.hL, R.hR, R.hx]; rfl

/-- The stretch read at `rc` is that of `c = L z`. -/
theorem M2Run.R_rc (R : M2Run Kt K letters decs PM r nm d st) :
    r.graph.R (r.graph.R (r.graph.L (r.m2z d))) = r.graph.L (r.m2z d) := by
  have e₁ : r.graph.L (r.m2z d) = (R.e (st.S.left R.x₀)).val := by rw [R.hL, R.hx]; rfl
  have e₂ : ∀ y, r.graph.R (R.e y).val = (R.e (st.S.right y)).val := fun y => (R.hR y).symm
  rw [e₁, e₂, e₂, st.C.pairInvolutive]

open Classical in
/-- **At every surviving dart of a white face the state after the contraction reads the legs of the record after the
move.** -/
theorem M2Run.next_dart_legs (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (hlive : r.m2Tx d ≠ .equality .nil)
    (hYs : intervalPieces (r.m2Fz d) ≠ [] → ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = R.ys.length)
    (hYo : intervalPieces (r.m2Fz d) ≠ [] →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length)
    (hmov : readingLegs (r.m2Nf d).2.1.1 (m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) R.yf R.ys)
      (intervalItems (r.m2Fz d)) = R.yf)
    (hps0 : intervalPieces (r.m2Fz d) = [] → R.ys = [] ∧ r.m2OldLegs nm d = [])
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (y : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart)
    (hw : st.C.faceColour ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y) = false)
    (hi : (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).val ∈ f.1) :
    itemLegs (R.next.deco.entry y ((facePerm R.next.S)⁻¹ y)) =
      readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d R.yf R.ys)
        (r.m2FaceE d f (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)).val) := by
  set w := (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y with hwdef
  have hsurv := (R.move₁.cut_flag_iff ((st.liftAt R.c).m2Norm R.x₀).C w).1 ⟨y, rfl⟩
  have hstub := R.stub_iff hu hI hlive
  -- the strip legs and the old legs stand in both cases
  have hif1 : (if ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] then [] else R.ys.reverse) = R.ys.reverse := by
    split_ifs with hs
    · rw [(hps0 (hstub.mp hs)).1]; rfl
    · rfl
  have hif2 : (if ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] then [] else r.m2OldLegs nm d) =
      r.m2OldLegs nm d := by
    split_ifs with hs
    · rw [(hps0 (hstub.mp hs)).2]
    · rfl
  have hYs' : (¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false]) →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = R.ys.length := fun hn => hYs fun e => hn (hstub.mpr e)
  have hYo' : (¬ ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false]) →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length :=
    fun hn => hYo fun e => hn (hstub.mpr e)
  obtain ⟨-, hdeg, hhne⟩ := R.next_change hu
  have hold := R.oldLegs_eq hu hI
  rw [R.next_entry, R.next_pred y hw, ← hwdef]
  have hra_e := R.ra_enum
  have hLb_e := R.Lb_enum
  have hrc_e := R.rc_enum
  have hinj : ∀ a b : Dt, (R.e a).val = (R.e b).val → a = b := fun a b h => R.e.injective (Fin.ext h)
  have hrcf : (R.e (st.S.right (st.S.left R.x₀))).val ∈ f.1 → True := fun _ => trivial
  by_cases hL : w = st.S.left (st.S.right R.x₀)
  · rw [if_pos hL, right_inv_facePerm]
    have hLbf : r.graph.L (r.graph.R (r.m2z d)) ∈ f.1 := by rw [← hLb_e, ← hL]; exact hi
    have hrcmem : (R.e (st.S.right (st.S.left R.x₀))).val ∈ f.1 := by rw [hrc_e]; exact (R.zFace_Lb hu hI hf hLbf).2
    have hrg : st.S.left⁻¹ (st.S.right (st.S.left R.x₀)) = ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀ := rfl
    rw [hrg, R.next_seg_rg hu]
    have hdrc := R.drop_legs hu hI hf hrcmem
    rw [hrc_e, R.R_rc] at hdrc
    by_cases hR : w = st.S.left⁻¹ (st.S.right R.x₀)
    · -- `ra = L b`: the vertex `x` has degree two
      have hdeg2 : st.S.left (st.S.right R.x₀) = st.S.left⁻¹ (st.S.right R.x₀) := hL.symm.trans hR
      have hheq := hdeg.mpr hdeg2
      have hieq : (R.e w).val = r.m2Ra d := by rw [hR, hra_e]
      have heq : r.m2Ra d = r.graph.L (r.graph.R (r.m2z d)) := by rw [← hra_e, ← hR, hL, hLb_e]
      rw [if_pos hheq, hieq]
      rw [R.dart_raLb hu hI hD R.yf R.ys hf (hieq ▸ hi) heq hYs' hYo', hif1, hif2, hmov]
      rw [hR] at hL
      have hr : st.S.right (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right (st.S.left⁻¹ (st.S.right R.x₀)) := rfl
      have hta := R.take_legs hI hf (w := st.S.left⁻¹ (st.S.right R.x₀)) (by rw [hra_e]; exact hieq ▸ hi)
      have hdr := R.drop_legs hu hI hf (w := st.S.left⁻¹ (st.S.right R.x₀)) (by rw [hra_e]; exact hieq ▸ hi)
      rw [hra_e] at hta hdr
      have hb : st.S.left⁻¹ (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right R.x₀ := by
        rw [← hdeg2]; simp
      rw [hb] at hdr
      rw [show st.S.right w = st.S.right (st.S.left⁻¹ (st.S.right R.x₀)) by rw [hR]]
      rw [hta, hdr, hdrc, R.next_fringeLegs_a hu, hold]
      simp only [M2Run.smLegs, List.append_assoc]
      rfl
    · have hieq : (R.e w).val = r.graph.L (r.graph.R (r.m2z d)) := by rw [hL, hLb_e]
      have hne : r.graph.L (r.graph.R (r.m2z d)) ≠ r.m2Ra d := by
        rw [← hLb_e, ← hra_e]; exact fun e => hR (hL.trans (hinj _ _ e))
      have hnot : ¬ (((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀ = ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀) :=
        fun e => hR (hL.trans (hdeg.mp e))
      rw [if_neg hnot, List.nil_append, hieq, R.dart_Lb hu hI hD R.yf R.ys hf hLbf hne hYo', hif2]
      have hel := R.entry_legs hu hI hf (w := st.S.left (st.S.right R.x₀)) (by rw [hLb_e]; exact hLbf)
      rw [hLb_e] at hel
      have hb : st.S.left⁻¹ (st.S.left (st.S.right R.x₀)) = st.S.right R.x₀ := by simp
      rw [hb] at hel
      have hfa : st.S.right (st.S.left (st.S.right R.x₀)) ≠ st.S.right (st.S.left⁻¹ (st.S.right R.x₀)) :=
        fun e => hR (hL.trans (st.S.right.injective e))
      rw [hel, hdrc, ← hL, R.next_fringeLegs_other hu (hL ▸ hfa), hold]
      simp only [M2Run.smLegs, List.append_assoc]
      rfl
  · rw [if_neg hL, right_inv_facePerm]
    by_cases hR : w = st.S.left⁻¹ (st.S.right R.x₀)
    · have hieq : (R.e w).val = r.m2Ra d := by rw [hR, hra_e]
      have hne : r.m2Ra d ≠ r.graph.L (r.graph.R (r.m2z d)) := by
        rw [← hLb_e, ← hra_e]; exact fun e => hL (hR.trans (hinj _ _ e))
      have hnot : ((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀ ≠ ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀ :=
        fun e => hL (hR.trans (hdeg.mp e).symm)
      have hh := hhne hnot
      rw [hieq, R.dart_ra hu hI hD R.yf R.ys hf (hieq ▸ hi) hne hYs', hif1, hmov]
      have hta := R.take_legs hI hf (w := st.S.left⁻¹ (st.S.right R.x₀)) (by rw [hra_e]; exact hieq ▸ hi)
      have hdr := R.drop_legs hu hI hf (w := st.S.left⁻¹ (st.S.right R.x₀)) (by rw [hra_e]; exact hieq ▸ hi)
      rw [hra_e] at hta hdr
      rw [hta, hdr, hR, R.next_fringeLegs_a hu, ← hh, R.next_seg_h hu hnot, hh]
      simp only [List.append_assoc]
    · have hira : (R.e w).val ≠ r.m2Ra d := by rw [← hra_e]; exact fun e => hR (hinj _ _ e)
      have hiLb : (R.e w).val ≠ r.graph.L (r.graph.R (r.m2z d)) := by rw [← hLb_e]; exact fun e => hL (hinj _ _ e)
      have hk : r.graph.m2Keep (r.m2z d) (R.e w).val = true := by
        have hflag := m2Keep_flag ((st.liftAt R.c).m2Norm R.x₀).C R.move₁ r.graph R.e R.hL R.hR
        have := (hflag w).1 ⟨y, rfl⟩
        rw [← R.hx]; exact this
      rw [R.dart_other hu hI hD R.yf R.ys hf hi hk hira hiLb, R.entry_legs hu hI hf hi]
      have hfa : st.S.right w ≠ st.S.right (st.S.left⁻¹ (st.S.right R.x₀)) := fun e => hR (st.S.right.injective e)
      rw [R.next_fringeLegs_other hu hfa]
      congr 1
      refine R.next_seg_other hu (fun e => ?_) (fun e => ?_)
      · have hrg : ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀ = st.S.left⁻¹ (st.S.right (st.S.left R.x₀)) := rfl
        by_cases hh : ((st.liftAt R.c).m2Norm R.x₀).m2h R.x₀ = ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀
        · rw [hh, hrg] at e
          have h' : w = st.S.right (st.S.left R.x₀) := by have := congrArg st.S.left e; simpa using this
          exact hsurv.2.2.2 h'
        · rw [hhne hh] at e
          exact hR (by have := congrArg st.S.left e; simpa using this)
      · have hrg : ((st.liftAt R.c).m2Norm R.x₀).m2rg R.x₀ = st.S.left⁻¹ (st.S.right (st.S.left R.x₀)) := rfl
        rw [hrg] at e
        have h' : w = st.S.right (st.S.left R.x₀) := by have := congrArg st.S.left e; simpa using this
        exact hsurv.2.2.2 h'

end SymPlGH.Paper.Section14Record
