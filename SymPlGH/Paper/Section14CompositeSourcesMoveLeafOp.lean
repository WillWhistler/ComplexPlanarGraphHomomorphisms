module

public import SymPlGH.Paper.Section14CompositeSourcesMoveLeaf
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesFaces

/-!
# The sources at the shaded doubled leaf, the move (Lemma 14.9(b) with Lemma 14.22; Section 14.10, Lemma 14.43)

Where the shaded doubled leaf applies at `d` on a record of the run, it applies at `slDart d`, the face `W` across the
leaf is a face of the record (`slFace_mem`), and its content has a stored form. The move writes its nodes by steps that
grow the content of `W` with that form (`pGrow_slRetire` and the rotations and closings), so it checks the sources
(`shadedLeaf_moveSpecSrc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit OState facePerm)
open SymPlGH.Paper.Section14OpenUnmarked (UInv)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The face across a shaded doubled leaf is a face of the record**: the dart `L d` is unshaded. -/
theorem slFace_mem {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count}
    {st : OState Dt} (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {d : ℕ}
    (ha : Applies r .shadedLeaf d) :
    r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0) ∈ r.faces := by
  obtain ⟨y, -, hcol, hyd⟩ := leafAt_of_applies hd ha
  have hd' := hd
  obtain ⟨-, ⟨hL, -⟩, -⟩ := hd'
  have eL : ∀ z, (e (st.S.left z)).val = r.graph.L (e z) := hL
  have hpair : ∀ z, st.S.right (st.S.right z) = z := st.C.pairInvolutive
  have hwR : st.C.faceColour (st.S.right y) = false := by rw [st.C.colourAcrossEdge, hcol]; rfl
  have hfz : facePerm st.S (st.S.right y) = st.S.left y := by
    show st.S.left (st.S.right (st.S.right y)) = st.S.left y
    rw [hpair]
  have hwL : st.C.faceColour (st.S.left y) = false := by
    rw [← hfz, show facePerm st.S (st.S.right y) = (st.S.left * st.S.right) (st.S.right y) from rfl,
      st.C.colourAtFace]
    exact hwR
  have mL := white_mem_face hd hu hwL
  rw [eL, hyd] at mL
  exact (faceOf_mem mL).1

/-- **The end of a move written by steps on a node with its form**: the move extends the record and checks the
sources of its critical nodes. -/
theorem finish_pGrow {r r' : Record} {rf₀ rfE : Record × BVForm} (h0 : r.Extends rf₀.1)
    (hex : rf₀.1.exprs = r.exprs) (hP : PGrow K rf₀ rfE) (he : r'.exprs = rfE.1.exprs)
    (hp : r'.program = rfE.1.program) (hF : ∀ Rf, r.Extends Rf → FormW K Rf rf₀.2) (hrs' : r'.RotSides) :
    r.Extends r' ∧ ∀ Rf, r'.Extends Rf → ∀ j, r.exprs.length ≤ j → j < r'.exprs.length →
      (∀ i, i < j → Record.SrcOK K Rf i) → ∀ e, Rf.exprs[j]? = some e → ENode.Critical e →
        Record.SrcOK K Rf j := by
  have hE : rfE.1.Extends r' := ⟨⟨[], by simp [hp]⟩, ⟨[], by simp [he]⟩⟩
  have hext : r.Extends r' := extends_trans (extends_trans h0 hP.ext) hE
  refine ⟨hext, fun Rf hR j hj1 hj2 _ e hej hce => ?_⟩
  have hR' : rfE.1.Extends Rf := extends_trans hE hR
  have hrot : ∀ i, i < rfE.1.exprs.length → RotAt Rf i := by
    intro i hi; rw [← he] at hi; exact rotAt_of_rotSides hrs' hR i hi
  exact (hP.step Rf hR' hrot (hF Rf (extends_trans hext hR))).2 j (by rw [hex]; exact hj1)
    (by rw [← he]; exact hj2) e hej hce

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The shaded doubled leaf checks the sources** (Lemma 14.9(b) with Lemma 14.22). -/
theorem shadedLeaf_moveSpecSrc (ops : KitFormOps K Kt letters bank Gen)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) (hK : K.DetachedLocal)
    (hbase : ∀ b, (K.base b).tgt = [K.wire b]) (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q)
    (hdet : ∀ t ws w, (K.detached t ws w).src = [K.wire w]) :
    MoveSpecSrc D K Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale) := by
  intro x r r' d hH hA _ _ hop hrs'
  have hH' := hH
  obtain ⟨hI, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, hFS, -⟩ := hH'
  obtain ⟨e, hde⟩ := hden.exists_e
  have hA' := (sl_applies_slDart hde hu hA).1
  set d' := r.graph.slDart d
  have hf := slFace_mem hde hu hA'
  set f := r.faces.getD (Section14Record.faceOf r (r.graph.L d')) ([], [], 0)
  obtain ⟨hfm, -⟩ := Record.slFormOf_mem (hFS.2 f hf)
  obtain ⟨more, hmore⟩ := Record.slProgram_extends hI d'
  have h0 : r.Extends ({ r with program := r.slProgram d' } : Record) := ⟨⟨more, hmore⟩, ⟨[], by simp⟩⟩
  have hF : ∀ Rf, r.Extends Rf → FormW K Rf (r.slFormOf f.2.2) :=
    fun Rf h => formW_of_holds hK hbase hI hFS h hfm
  unfold shadedLeafOp shadedLeafOpAt at hop
  simp only at hop
  split at hop
  · cases hop
  by_cases hfin : r.graph.slFinal d' = true
  · rw [if_pos hfin] at hop
    rcases htest : test (!r.graph.slSide d', r.slHubTree d', r.slProgram d') with _ | N'
    · rw [htest] at hop; cases hop
    rw [htest, Option.some.injEq] at hop
    subst hop
    exact finish_pGrow (rf₀ := (({ r with program := r.slProgram d' } : Record), r.slFormOf f.2.2)) h0 rfl
      (((pGrow_slRotItems ops hrot _ _).trans (pGrow_slRotItems ops hrot _ _)).trans
        ((pGrow_slRetire ops hrot hdet scale _ _ _ _ _ _ _ _ _).trans
          (pGrow_slRetire ops hrot hdet scale _ _ _ _ _ _ _ _ _))) rfl rfl hF hrs'
  · rw [if_neg hfin, Option.some.injEq] at hop
    subst hop
    exact finish_pGrow (rf₀ := (({ r with program := r.slProgram d' } : Record), r.slFormOf f.2.2)) h0 rfl
      ((((pGrow_slRotItems ops hrot _ _).trans (pGrow_slRotItems ops hrot _ _)).trans
        ((pGrow_slRetire ops hrot hdet scale _ _ _ _ _ _ _ _ _).trans (pGrow_slRotItems ops hrot _ _))).trans
          (pGrow_slStubCloses _ _ _)) rfl rfl hF hrs'

end Move

end SymPlGH.Paper.Section14Composite
