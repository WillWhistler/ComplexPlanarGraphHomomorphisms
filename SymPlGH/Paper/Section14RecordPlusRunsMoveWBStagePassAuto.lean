module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassWrapPass
public import SymPlGH.Paper.Section14RecordMoveWBClearPassAuto
public import SymPlGH.Paper.Section14RecordFormCodesTargetsWB

/-!
# The pass at the face of `i`, either listing, keeps the invariant of the expansion (Theorem 14.10, `Clearing`;
Lemma 14.23)

At the place of a pass read off the canonical state that the record describes (the hypotheses of `passAuto_next`),
the corner leaf of `k` occurs once (`spot_corner_once`), the face of `k` is not that of `a`, `b`, and the content of
the face of `k` has a stored form. So the plain pass (`plusInvCover_passRec_spot`) and the wrapped pass
(`plusInvCover_wrapPassRec`) keep the invariant of the expansion and the cover of the faces
(`plusInvCover_passAuto`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {s : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ}

/-- The content of a face of a stage lies below the length of its expressions. -/
theorem content_lt_of_stage {letters' : List ℕ} {t : Record} (hS : StageInv K letters' t)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ t.faces) : f.2.2 < t.exprs.length := by
  obtain ⟨its, hl, -⟩ := hS.contentItems f hf
  exact lt_of_exprLegs_some hl

/-- **The pass at the face of `i`, either listing, keeps the invariant of the expansion and the cover of the faces.** -/
theorem plusInvCover_passAuto
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hD : DenotesE Kt K r nm e (s.canon Kt)) (hS : StageInv K letters r) (hFs : r.FormsSound K Kt)
    (hK : K.DetachedLocal) (inv : StateInv Kt letters decs PM s)
    (hsup : Supply s.ltr) {ds₀ : List Dt} (hp : s.pieces = [.face ds₀])
    (hb : (s.canon Kt).black k = true) (hne : (s.canon Kt).S.right k ≠ (s.canon Kt).S.left k)
    (hfrc : ∀ f ∈ (s.canon Kt).fringes ((s.canon Kt).S.left k), f.2.WF (Kt.strand f.1) letters ∧
      f.2.word (Kt.strand f.1) = (s.canon Kt).legWord f.2.legs)
    (hwc : intervalWord Kt ((s.canon Kt).fringes ((s.canon Kt).S.left k)) ≠ []) {v : VRec Dt}
    (hv : v ∈ (s.canon Kt).verts) (hl : (s.canon Kt).cname k ∈ v.tree.leaves)
    (i : ℕ) (hfi : r.diskIdx i < r.faces.length)
    (hdisk : (r.faceGet (r.diskIdx i)).1 = [r.passA (e k).val, r.passB (e k).val] ∨
      (r.faceGet (r.diskIdx i)).1 = [r.passB (e k).val, r.passA (e k).val])
    (hk : (e k).val ∉ (r.faceGet (r.diskIdx i)).1) (hts : ExprsTgtShape r.exprs) (hrs : r.RotSides)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    PlusInv Cat K (r.passAuto ops (e k).val i) ∧ FaceCover Cat K (r.passAuto ops (e k).val i) := by
  have hu := uinv_canon_of_stateInv inv hsup hp
  have hcn := spot_corner_once hD hu.leaves_nodup hb hv hl
  have hab : r.passA (e k).val ≠ r.passB (e k).val := by
    intro h
    have hnd := face_nodup hS (faceGet_mem hfi)
    rcases hdisk with h' | h' <;> rw [h', h] at hnd <;> simp at hnd
  by_cases hlin : (r.faceGet (r.diskIdx i)).1.head? = some (r.passA (e k).val)
  · -- the plain pass
    have hdl : (r.faceGet (r.diskIdx i)).1 = [r.passA (e k).val, r.passB (e k).val] := by
      rcases hdisk with h' | h'
      · exact h'
      · rw [h'] at hlin; simp at hlin; exact absurd hlin.symm hab
    have hspot := passSpot_of_state hD hu hS hb hne hfrc hwc hv hl
      ⟨_, faceGet_mem hfi, [], [], by rw [hdl]; rfl⟩
    have he : r.passAuto ops (e k).val i = r.passRec (e k).val := by
      simp only [Record.passAuto, hlin, ite_true]
    rw [he]
    obtain ⟨hcf, hkc⟩ := passCupFace_mem hspot.face_k
    have hc : (r.passCupFace (e k).val).2.2 ≠ r.exprs.length := Nat.ne_of_lt (content_lt_of_stage hS hcf)
    have hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace (e k).val).2.2 := hFs.2 _ hcf
    have hkW : ∀ f ∈ r.faces, r.passA (e k).val ∈ f.1 → (e k).val ∉ f.1 := by
      intro f hf ha
      have e' := face_unique hS hf (faceGet_mem hfi) ha (by rw [hdl]; simp)
      rw [e']; exact hk
    exact (plusInvCover_passRec_spot hF htr hCat hNew hK hdim PL M hWL hOW hS hspot hcn (hFs.off _) hc hform hkW
      hP).1
  · -- the wrapped pass
    have hdw : (r.faceGet (r.diskIdx i)).1 = r.passB (e k).val :: [] ++ [r.passA (e k).val] := by
      rcases hdisk with h' | h'
      · rw [h'] at hlin; simp at hlin
      · rw [h']; rfl
    obtain ⟨hf1, -, hj⟩ := wrap_front hS hfi hdw r.exprs.length
    have hD₁ := relistPlain_denotesE hS hK hfi hj hD
    have hS₁ := relistPlain_stageInv hS hK hfi hj
    have hspot := passSpot_of_state hD₁ hu hS₁ hb hne hfrc hwc hv hl (wrap_face_a hS hfi hdw)
    have he : r.passAuto ops (e k).val i = r.wrapPassRec (e k).val (r.diskIdx i) ops := by
      simp only [Record.passAuto, hlin, ite_false]
    have hrsR : (r.wrapPassRec (e k).val (r.diskIdx i) ops).RotSides := by
      rw [← he]; exact (Record.passAuto_rotGrow ops hrot r _ i).2 hrs
    rw [he]
    have hk₁ : (e k).val ∉ (r.relistFace (r.diskIdx i) (r.wrapJ (r.diskIdx i)) r.exprs.length).1 := by
      intro h; exact hk ((List.mem_rotate).mp h)
    have hmem₁ : r.relistFace (r.diskIdx i) (r.wrapJ (r.diskIdx i)) r.exprs.length ∈
        (r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))).faces := by
      rw [relistPlain_faces]
      exact List.mem_iff_getElem.mpr ⟨r.diskIdx i, by simpa using hfi, by simp⟩
    obtain ⟨hcf, hkc⟩ := passCupFace_mem hspot.face_k
    have hc : ((r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))).passCupFace (e k).val).2.2 ≠ r.exprs.length := by
      rcases mem_relistPlain_faces hcf with h | ⟨j', hj', -, h⟩
      · rw [h] at hkc; exact absurd hkc hk₁
      · have := content_lt_of_stage hS (List.getElem_mem hj'); rw [h] at this; exact Nat.ne_of_lt this
    have hkW : ∀ f ∈ (r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))).faces,
        r.passA (e k).val ∈ f.1 → (e k).val ∉ f.1 := by
      intro f hf ha
      have e' := face_unique hS₁ hf hmem₁ ha (by rw [hf1]; simp)
      rw [e']; exact hk₁
    exact plusInvCover_wrapPassRec ops hrot hdim PL M hbank hF htr hCat hNew hK hWL hOW hrc hSp hnil happ hS hFs
      hfi hdw hspot hc hcn hkW hk hts hrsR hP

end SymPlGH.Paper.Section14Record
