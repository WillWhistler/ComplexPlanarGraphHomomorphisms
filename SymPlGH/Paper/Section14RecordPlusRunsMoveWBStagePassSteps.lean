module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassAuto
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageRelist
public import SymPlGH.Paper.Section14RecordMoveWBClearPassStep

/-!
# The two passes of the clearing keep the invariant of the expansion (Theorem 14.10, `Clearing`; Lemma 14.23)

At the hypotheses of `wbPassFirst_next` and `wbPassLast_next`: an empty stretch is not passed, or the face of `i`
is listed from `a` (`plusInvCover_relistKeep`, `plusInvCover_relistFix`); otherwise the pass at the face of `i`
keeps the invariant of the expansion and the cover of the faces (`plusInvCover_passAuto`). So do the first and the
last pass (`plusInvCover_wbPassFirst`, `plusInvCover_wbPassLast`).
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

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {s : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ} {pre post : List (VRec Dt)} {ds₀ : List Dt}

/-- **The first pass at the face of `i` keeps the invariant of the expansion and the cover of the faces.** -/
theorem plusInvCover_wbPassFirst (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hD : DenotesE Kt K r nm e (s.canon Kt)) (hS : StageInv K letters r) (hFs : r.FormsSound K Kt)
    (hSP : r.StretchPieces) (hK : K.DetachedLocal) (laws : KitLaws Kt letters decs)
    (inv : StateInv Kt letters decs PM s) (hsup : Supply s.ltr) (hp : s.pieces = [.face ds₀])
    (dat : PassData Kt (s.passNorm k) pre post r₀ ds T k yf ys)
    (hfr : ∀ x ∈ s.blacks.flatten, (s.fringes x).any fringeHasGhost = false)
    (i : ℕ) (hfi : r.diskIdx i < r.faces.length)
    (hdisk : (r.faceGet (r.diskIdx i)).1 = [r.passA (e k).val, r.passB (e k).val] ∨
      (r.faceGet (r.diskIdx i)).1 = [r.passB (e k).val, r.passA (e k).val])
    (hk : (e k).val ∉ (r.faceGet (r.diskIdx i)).1) (hts : ExprsTgtShape r.exprs) (hrs : r.RotSides)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    PlusInv Cat K (r.wbPassFirst ops (e k).val i) ∧ FaceCover Cat K (r.wbPassFirst ops (e k).val i) := by
  have hu := uinv_canon_of_stateInv inv hsup hp
  have hcf := canon_fringes_pass (Kt := Kt) hfr
  by_cases hz : r.passFz (e k).val = []
  · have he : r.wbPassFirst ops (e k).val i = r := if_pos hz
    rw [he]; exact hP
  · have he : r.wbPassFirst ops (e k).val i = r.passAuto ops (e k).val i := if_neg hz
    rw [he]
    have hwc := intervalWord_ne_of_passFz hD hu hS hSP hz
    have hkm := inv.cname_mark k dat.black
    have hv : (⟨r₀, ds, T.stripMarks.gclean⟩ : VRec Dt) ∈ (s.canon Kt).verts := by
      rw [canon_verts_pass (Kt := Kt) dat]; exact List.mem_append_right _ List.mem_cons_self
    have hl : (s.canon Kt).cname k ∈ (T.stripMarks.gclean).leaves := by
      have hl := dat.leaf_k (inv.passNorm k)
      change s.cname k ∈ T.leaves at hl
      show s.cname k ∈ _
      rw [CTree.leaves_gclean]
      exact CTree.mem_leaves_stripMarks_of_ne hkm.1 hkm.2 hl
    have hfrc : ∀ f ∈ (s.canon Kt).fringes ((s.canon Kt).S.left k), f.2.WF (Kt.strand f.1) letters ∧
        f.2.word (Kt.strand f.1) = (s.canon Kt).legWord f.2.legs := fun f hf => by
      obtain ⟨-, h₁, h₂, -⟩ := hu.fringe_ok _ f hf
      exact ⟨h₁, h₂⟩
    exact plusInvCover_passAuto ops hrot hdim PL M hbank hF htr hCat hNew hWL hOW hrc hSp hnil happ hD hS hFs hK
      inv hsup hp dat.black (dat.a_ne_b (inv.passNorm k)) hfrc hwc hv hl i hfi hdisk hk hts hrs hP

/-- **The last pass at the face of `i` keeps the invariant of the expansion and the cover of the faces.** -/
theorem plusInvCover_wbPassLast (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hD : DenotesE Kt K r nm e (s.canon Kt)) (hS : StageInv K letters r) (hFs : r.FormsSound K Kt)
    (hSP : r.StretchPieces) (hK : K.DetachedLocal) (laws : KitLaws Kt letters decs)
    (inv : StateInv Kt letters decs PM s) (hsup : Supply s.ltr) (hp : s.pieces = [.face ds₀])
    (dat : PassData Kt (s.passNorm k) pre post r₀ ds T k yf ys)
    (hfr : ∀ x ∈ s.blacks.flatten, (s.fringes x).any fringeHasGhost = false)
    (i : ℕ) (hfi : r.diskIdx i < r.faces.length)
    (hdisk : (r.faceGet (r.diskIdx i)).1 = [r.passA (e k).val, r.passB (e k).val] ∨
      (r.faceGet (r.diskIdx i)).1 = [r.passB (e k).val, r.passA (e k).val])
    (hk : (e k).val ∉ (r.faceGet (r.diskIdx i)).1) (hts : ExprsTgtShape r.exprs) (hrs : r.RotSides)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    PlusInv Cat K (r.wbPassLast ops (e k).val i) ∧ FaceCover Cat K (r.wbPassLast ops (e k).val i) := by
  by_cases hz : r.passFz (e k).val = []
  · by_cases hlin : (r.faceGet (r.diskIdx i)).1.head? = some (r.passA (e k).val)
    · have he : r.wbPassLast ops (e k).val i = r := by
        simp only [Record.wbPassLast, hz, hlin, if_true]
      rw [he]; exact hP
    · have he : r.wbPassLast ops (e k).val i =
          r.relistAuto ops (r.diskIdx i) (r.wrapJ (r.diskIdx i)) := by
        simp only [Record.wbPassLast, hz, hlin, if_true, if_false]
      rw [he]
      have hdw : (r.faceGet (r.diskIdx i)).1 = r.passB (e k).val :: [] ++ [r.passA (e k).val] := by
        rcases hdisk with h' | h'
        · rw [h'] at hlin; simp at hlin
        · rw [h']; rfl
      obtain ⟨-, -, hj⟩ := wrap_front hS hfi hdw r.exprs.length
      unfold Record.relistAuto
      split
      · next hA => exact plusInvCover_relistKeep hfi hj hA hP
      · next hA =>
        exact plusInvCover_relistFix ops hrot hdim PL M hbank htr hCat hNew hK hWL hOW hrc hSp hnil happ
          hS hFs hfi hj hA hts hrs hP
  · have he : r.wbPassLast ops (e k).val i = r.wbPassFirst ops (e k).val i := by
      simp only [Record.wbPassLast, Record.wbPassFirst, hz, if_false]
    rw [he]
    exact plusInvCover_wbPassFirst ops hrot hdim PL M hbank hF htr hCat hNew hWL hOW hrc hSp hnil happ hD hS hFs hSP
      hK laws inv hsup hp dat hfr i hfi hdisk hk hts hrs hP

end SymPlGH.Paper.Section14Record
