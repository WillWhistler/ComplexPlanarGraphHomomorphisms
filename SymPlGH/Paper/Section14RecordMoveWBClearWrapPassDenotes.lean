module

public import SymPlGH.Paper.Section14RecordMoveWBClearWrapPass
public import SymPlGH.Paper.Section14RecordMoveWBClearCanonPassDenotes
public import SymPlGH.Paper.Section14RecordMoveWBClearCanonPassAt

/-!
# The wrapped pass describes the canonical cleaned state after the pass (proof of Theorem 14.10, `Clearing`)

Let the record `r` describe the canonical cleaned state of a marked state `s` with the data of the pass of the corner
`k`, the face of `a` and `b` listed `b, …, a`. The relisted record describes the same state and lists that face from
`a` (`wrap_face_a`), the face of `k` is another one (`wrap_cup_ne`), and the wrapped pass describes the canonical
cleaned state after the pass of `k` with the naming after the pass and the same enumeration of the darts
(`wrapPass_next`), keeping the invariants between the stages and the sound forms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Facts

variable {r : Record} {k fi : ℕ} {mid : List ℕ}

/-- **The relisted face lists `a` and then `b`.** -/
theorem wrap_face_a (hS : StageInv K letters r) (hfi : fi < r.faces.length)
    (hwrap : (r.faceGet fi).1 = r.passB k :: mid ++ [r.passA k]) :
    ∃ f ∈ (r.relistPlain fi (r.wrapJ fi)).faces, ∃ pre post : List ℕ,
      f.1 = pre ++ (r.relistPlain fi (r.wrapJ fi)).passA k :: (r.relistPlain fi (r.wrapJ fi)).passB k :: post := by
  obtain ⟨hf1, -, -⟩ := wrap_front hS hfi hwrap r.exprs.length
  refine ⟨r.relistFace fi (r.wrapJ fi) r.exprs.length, ?_, [], mid, by rw [hf1]; rfl⟩
  rw [relistPlain_faces]
  exact List.mem_iff_getElem.mpr ⟨fi, by simpa using hfi, by simp⟩

/-- **The face of `k` is not the relisted face**, when `k` is not among its darts. -/
theorem wrap_cup_ne (hS : StageInv K letters r)
    (hk : k ∉ (r.faceGet fi).1) (hface : ∃ f ∈ (r.relistPlain fi (r.wrapJ fi)).faces, k ∈ f.1) :
    ((r.relistPlain fi (r.wrapJ fi)).passCupFace k).2.2 ≠ r.exprs.length := by
  obtain ⟨hm, hkm⟩ := passCupFace_mem hface
  rcases mem_relistPlain_faces hm with h | ⟨i, hi, -, h⟩
  · exfalso
    apply hk
    rw [h] at hkm
    simp only [Record.relistFace] at hkm
    exact List.mem_rotate.mp hkm
  · rw [← h]
    have := relist_contents_lt hS _ (List.getElem_mem hi)
    omega

end Facts

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {s : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ}

/-- **The wrapped pass describes the canonical cleaned state after the pass**, with the same enumeration of the
darts, and keeps the invariants between the stages and the sound forms. -/
theorem wrapPass_next
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hD : DenotesE Kt K r nm e (s.canon Kt)) (hS : StageInv K letters r) (hF : r.FormsSound K Kt)
    (hK : K.DetachedLocal) (laws : KitLaws Kt letters decs) (inv : StateInv Kt letters decs PM s)
    (hsup : Supply s.ltr) {ds₀ : List Dt} (hp : s.pieces = [.face ds₀]) {pre post : List (VRec Dt)}
    (dat : PassData Kt (s.passNorm k) pre post r₀ ds T k yf ys)
    (hfr : ∀ x ∈ s.blacks.flatten, (s.fringes x).any fringeHasGhost = false)
    (hw : intervalWord Kt (s.fringes (s.S.left k)) ≠ []) (hbk : s.S.left (s.S.left k) ≠ k)
    {fi : ℕ} (hfi : fi < r.faces.length) {mid : List ℕ}
    (hwrap : (r.faceGet fi).1 = r.passB (e k).val :: mid ++ [r.passA (e k).val])
    (hk : (e k).val ∉ (r.faceGet fi).1)
    (hs₁ : PassSpot (r.relistPlain fi (r.wrapJ fi)) (e k).val) :
    ∃ (nm' : Naming) (e' : Dt ≃ Fin (r.wrapPassRec (e k).val fi ops).graph.count), (∀ x, (e' x).val = (e x).val) ∧
      DenotesE Kt K (r.wrapPassRec (e k).val fi ops) nm' e'
        (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).canon Kt) ∧
      StageInv K letters (r.wrapPassRec (e k).val fi ops) ∧ (r.wrapPassRec (e k).val fi ops).FormsSound K Kt := by
  obtain ⟨-, -, hj⟩ := wrap_front hS hfi hwrap r.exprs.length
  have hD₁ := relistPlain_denotesE hS hK hfi hj hD
  have hS₁ := relistPlain_stageInv hS hK hfi hj
  have hc := wrap_cup_ne hS hk hs₁.face_k
  have P := PassAt.of_canon hD₁ hS₁ inv hsup hp dat hfr hw hs₁
  have hD₂ := P.canon_next hK laws inv hsup hp dat hfr hbk
  have hF₁ := relistPlain_formsSoundOff (j := r.wrapJ fi) hS hK hfi hF
  obtain ⟨hS₂, -⟩ := passRec_stageInv_off hS₁ hF₁ hs₁ hc hK hdim PL M
  have hD₃ := pushWords_denotesE hS₂ hK
    ((r.wrapFd (e k).val fi).1.drop (r.wrapMid (e k).val fi).program.length) hD₂
  obtain ⟨hSp, hSf, hFf⟩ := wrapPassRec_spec ops hrot hdim PL M hbank hS hF hK hfi hwrap hs₁ hc
  exact ⟨P.nm', P.e', fun x => rfl, wrapFix_denotesE ops hSp hK _ _ _ hD₃, hSf, hFf⟩

end SymPlGH.Paper.Section14Record
