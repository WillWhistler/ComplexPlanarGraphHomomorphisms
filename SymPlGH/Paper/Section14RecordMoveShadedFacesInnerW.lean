module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesMatch
public import SymPlGH.Paper.Section14RecordMoveShadedFacesRotate
public import SymPlGH.Paper.Section14RecordMoveM2FacesRead
public import SymPlGH.Paper.Section14RecordMoveShadedFacesEntry

/-!
# An opposite face listed to end at its corner (proof of Lemma 14.23)

A white face of the state matched with a face of the record, listed to end at a dart, is the record's face listed to
end at the number of that dart (`endAt`): the same darts in the same order (`dartsOf_endAt`), with the entries of the
record matching those of the state, so that the state reads the legs of the record's reading of the face so listed
(`reading_endAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- The last element of a rotated list. -/
theorem getLast?_rotate {α : Type} (L : List α) (hL : L ≠ []) (a : ℕ) :
    (L.rotate a).getLast? = L[(L.length - 1 + a) % L.length]? := by
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
  rw [List.getLast?_eq_getElem?, List.length_rotate, List.getElem?_rotate (by omega)]

/-- **Two rotations of a list without repetition that end at the same element are equal.** -/
theorem rotate_eq_of_getLast? {α : Type} {L : List α} (hnd : L.Nodup) (a b : ℕ)
    (h : (L.rotate a).getLast? = (L.rotate b).getLast?) : L.rotate a = L.rotate b := by
  by_cases hL0 : L = []
  · subst hL0; simp
  have hL : L ≠ [] := hL0
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
  rw [getLast?_rotate L hL, getLast?_rotate L hL] at h
  have ha : (L.length - 1 + a) % L.length < L.length := Nat.mod_lt _ hpos
  have hb : (L.length - 1 + b) % L.length < L.length := Nat.mod_lt _ hpos
  rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.some.injEq] at h
  have hidx := (List.Nodup.getElem_inj_iff hnd).mp h
  rw [← List.rotate_mod L a, ← List.rotate_mod L b]
  congr 1
  have : (L.length - 1 + a) ≡ (L.length - 1 + b) [MOD L.length] := hidx
  exact Nat.ModEq.add_left_cancel' (L.length - 1) this

theorem nodup_dartsOf {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) {l : List ℕ} (hl : ∀ i ∈ l, i < m) (hnd : l.Nodup) :
    (dartsOf e l).Nodup := by
  have h := dartsOf_val_norm e l hl
  rw [← h] at hnd
  exact hnd.of_map _

/-- **A face listed to end at a dart, through the record**: a list of the state's darts of the face that is a rotation
of the matched listing and ends at the dart `x` of number `i` is the record's face listed to end at `i`, and the
entries match. -/
theorem dartsOf_endAt {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} {m : ℕ} {e : Dt ≃ Fin m}
    {entry : Dt → Dt → List SymPlGH.Decision.Even.Open.Item} {ltr : ℕ → Letter}
    {f : List ℕ × List (List RItem) × ℕ} {ds : List Dt} {R : List ℕ → ℂ}
    {reading : List SymPlGH.Decision.Even.Open.Item} (hm : FaceMatch K r nm e entry ltr f ds R reading)
    (hlt : ∀ i ∈ f.1, i < m) (hnd : f.1.Nodup) (hlen : f.2.1.length = f.1.length) (ws : WordProgram)
    {Wds : List Dt} (hW : ∃ j, Wds = ds.rotate j) {x : Dt} (hx : Wds.getLast? = some x) :
    dartsOf e (endAt ws f (e x).val).1 = Wds ∧
      List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
        entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
        (Wds.zip (Wds.rotate (Wds.length - 1))) (endAt ws f (e x).val).2.1 := by
  obtain ⟨hent, j', t, hds, -, -⟩ := hm
  obtain ⟨j, rfl⟩ := hW
  set D := dartsOf e f.1 with hD
  have hval := dartsOf_val_norm e f.1 hlt
  have hDl : D.length = f.1.length := by rw [← hval, List.length_map]
  have hDl' : (dartsOf e f.1).length = f.1.length := hDl
  have hDnd : D.Nodup := nodup_dartsOf e hlt hnd
  have hxD : x ∈ D := by
    have : x ∈ ds.rotate j := List.mem_of_getLast? hx
    rw [hds, List.mem_rotate, List.mem_rotate] at this; exact this
  have hi : (e x).val ∈ f.1 := mem_face_of_dartsOf e hxD
  set k := f.1.idxOf (e x).val + 1
  have hidx : f.1.idxOf (e x).val < f.1.length := List.idxOf_lt_length_of_mem hi
  have hk : k ≤ D.length := by omega
  have hrot : dartsOf e (endAt ws f (e x).val).1 = D.rotate k := by
    show dartsOf e (f.1.rotate k) = _
    exact dartsOf_rotate e f.1 hlt k
  -- the last dart of the listing ending at `x`
  have hDx : D[f.1.idxOf (e x).val]'(by omega) = x := by
    apply e.injective
    apply Fin.ext
    have := congrArg (·[f.1.idxOf (e x).val]?) hval
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hidx] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [this, List.getElem_idxOf]
  have hlast : (D.rotate k).getLast? = some x := by
    have hne : D ≠ [] := List.ne_nil_of_mem hxD
    rw [getLast?_rotate D hne, show (D.length - 1 + k) % D.length = f.1.idxOf (e x).val by
      rw [show D.length - 1 + k = f.1.idxOf (e x).val + D.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)], List.getElem?_eq_getElem (by omega), hDx]
  have heq : D.rotate k = (ds.rotate j) := by
    rw [hds, List.rotate_rotate]
    exact rotate_eq_of_getLast? hDnd _ _ (by rw [hlast, ← hx, hds, List.rotate_rotate])
  refine ⟨by rw [hrot, heq], ?_⟩
  rw [← heq]
  have h₁ := forall₂_rotate hent k
  rw [← zip_rotate (by simp) k] at h₁
  have h₂ : (D.rotate (D.length - 1)).rotate k = (D.rotate k).rotate ((D.rotate k).length - 1) := by
    rw [List.length_rotate, List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
  rw [h₂] at h₁
  exact h₁

section White

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **A white face of the state listed to end at a dart**: the record's face of the number of that dart, listed to end
there, reads the state's reading of the face so listed, and the state's map is the record's content at every valid
labelling. -/
theorem white_endAt (hd : DenotesE Kt K r nm e st) (hI : RunInv K r) {w : WRec Dt} (hw : w ∈ st.whites)
    {Wds : List Dt} (hW : ∃ j, Wds = w.ds.rotate j) {x : Dt} (hx : Wds.getLast? = some x) :
    r.faces.getD (faceOf r (e x).val) ([], [], 0) ∈ r.faces ∧
      readingLegs r.program nm (Record.faceReading ((endAt r.program (r.faces.getD (faceOf r (e x).val) ([], [], 0))
        (e x).val).1, (endAt r.program (r.faces.getD (faceOf r (e x).val) ([], [], 0)) (e x).val).2.1, 0)) =
          itemLegs (st.deco.reading Wds) ∧
      ∀ ℓ : ℕ → ℕ, Valid K.A.dim ((readingLegs r.program nm
          (Record.faceReading (r.faces.getD (faceOf r (e x).val) ([], [], 0)))).map st.ltr)
          ((readingLegs r.program nm (Record.faceReading (r.faces.getD (faceOf r (e x).val) ([], [], 0)))).map ℓ) →
        w.R ((itemLegs (st.deco.reading w.ds)).map ℓ) = contentMap K r (r.faces.getD (faceOf r (e x).val) ([], [], 0)).2.2
          ((readingLegs r.program nm (Record.faceReading (r.faces.getD (faceOf r (e x).val) ([], [], 0)))).map ℓ) := by
  obtain ⟨f, hf, hm⟩ := face_of_white hd hw
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hndf : f.1.Nodup := by
    have := hI.facesNodup.1
    exact (List.nodup_flatMap.mp this).1 f hf
  have hlen : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hf
  have hxw : x ∈ w.ds := by
    obtain ⟨j, rfl⟩ := hW
    exact List.mem_rotate.mp (List.mem_of_getLast? hx)
  have hxi : (e x).val ∈ f.1 := by
    obtain ⟨-, j', t, hds, -, -⟩ := hm
    rw [hds, List.mem_rotate] at hxw
    exact mem_face_of_dartsOf e hxw
  obtain ⟨hget, -⟩ := faceOf_getD hI.facesNodup.1 hf hxi
  rw [hget]
  refine ⟨hf, ?_, fun ℓ hv => labelled_of_faceMatch hm ℓ hv⟩
  obtain ⟨hD, hent⟩ := dartsOf_endAt hm hlt hndf hlen r.program (by
    obtain ⟨j, rfl⟩ := hW; exact ⟨j, rfl⟩) hx
  have hr := reading_of_entries st.frame.dc r.program nm hent
  have e₁ : st.frame.dc.reading Wds = st.deco.reading Wds := rfl
  rw [← e₁, hr, itemLegs_map_inl]
  rfl

end White

end SymPlGH.Paper.Section14Record
