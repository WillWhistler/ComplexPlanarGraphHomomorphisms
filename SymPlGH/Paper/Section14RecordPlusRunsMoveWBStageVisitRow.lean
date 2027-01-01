module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitInit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitPipe
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitFinal

/-!
# The row of the runs of the visit (Lemma 14.40)

The whole row of the visit of the unshaded bigon (Theorem 14.10, `The diagram`): from the record `r` before the visit,
through the records following the visit face by face (`VisitTrack.start`, `VisitTrack.fold`), to the record `R`
after the visit by the renaming of the keys and the exchange of the sides of the crossings on the legs
(`visit_end`). So `R` keeps the runs of the diagram and the cover of the faces (`visitRecord_runsCover`), from the
facts of the faces of the visit (`VisitGeom`), of the record before it (`VisitBaseFacts`) and of the crossings of `R`
read on the readings with all the cups placed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open WBVisitKeys

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The runs of the diagram and the cover of the faces after the visit** (see the head of the file). The facts of
`R` are stated on the readings with all the cups placed: the transposition `π` of keys and the exchange of the sides
of the keys `S` take them to the readings, crossings, readout leaves, passages and nodes of `R`. -/
theorem visitRecord_runsCover {r : Record} {V : WBVisitKeys} {cf : ℕ → ℕ}
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (G : V.VisitGeom r cf) (B : VisitBaseFacts r V) (hS : StageInv K letters r)
    (hSR : StageInv K letters (V.visitRecord r ops)) (hcovR : Record.Covered Cat K (V.visitRecord r ops))
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour) (hF : Cat.FlatCat)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) (hne : r.faces ≠ [])
    (hFd : ∀ k < r.faces.length, (V.visitPipe r ops k).Found k)
    (hpn : ∀ k ≤ r.faces.length, ∀ h ∈ (V.visitPipe r ops k).forms, h.node < (V.visitPipe r ops k).exprs.length)
    (hlen : ∀ k ≤ r.faces.length, (V.visitPipe r ops k).faces.length = r.faces.length)
    (hpP : ∀ k ≤ r.faces.length, ∃ more, (V.visitPipe r ops k).program = r.program ++ more)
    (hRx : ∀ k ≤ r.faces.length, (V.visitPipe r ops k).Extends (V.visitRecord r ops))
    {π : ℕ → ℕ} {S : List ℕ} (hπ : ∀ κ, π (π κ) = κ)
    (hslots : ∀ f, Record.readingSlots Cat ((V.visitRecord r ops).unflipAll S V.PQ) f =
      (Record.itemSlots Cat (V.visitRecord r ops)
        (V.trackRd r (V.cupsBefore r cf r.faces.length) r.faces.length f)).map fun x => (π x.1, x.2.1, x.2.2))
    (hcross : ∀ κ p, (π κ, p) ∈ Record.crossingItems (V.visitRecord r ops) ↔
      (κ, p) ∈ Record.crossingItems r ∨ ∃ j ∈ V.cupsBefore r cf r.faces.length, (κ, p) = (V.tokKey r (j + 1), V.PQ))
    (hread : ∀ κ p d, (π κ, p, d) ∈ Record.readoutItems (V.visitRecord r ops) ↔ (κ, p, d) ∈ Record.readoutItems r)
    (hlook : ∀ κ, (if π κ ∈ S then ((Record.crossingInvs (V.visitRecord r ops)).lookup (π κ)).map (fun _ => false)
      else (Record.crossingInvs (V.visitRecord r ops)).lookup (π κ)) =
      if ∃ j ∈ V.cupsBefore r cf r.faces.length, κ = V.tokKey r (j + 1) then some false
      else (Record.crossingInvs r).lookup κ)
    (hnodes : ∀ s : Record, (∀ g < r.faces.length, Record.faceReading (s.faces.getD g ([], [], 0)) =
        V.trackRd r (V.cupsBefore r cf r.faces.length) r.faces.length g) → s.faces.length = r.faces.length →
      (∀ x, x ∈ Record.crossingItems s ↔ x ∈ Record.crossingItems r ∨
        ∃ j ∈ V.cupsBefore r cf r.faces.length, x = (V.tokKey r (j + 1), V.PQ)) →
      Record.readoutItems s = Record.readoutItems r →
      ∀ q, q ∈ Record.itemNodes (V.visitRecord r ops) ↔ q ∈ Record.itemNodes s)
    (hnode : ∀ κ p, (κ, p) ∈ Record.crossingItems (V.visitRecord r ops) → κ ∈ S → p = V.PQ)
    (hinv : ∀ κ ∈ S, (Record.crossingInvs (V.visitRecord r ops)).lookup κ = some true) :
    PlusRunInvW Cat K (V.visitRecord r ops) ∧ FaceCover Cat K (V.visitRecord r ops) := by
  set R := V.visitRecord r ops with hR
  have hRp : ∃ more, R.program = r.program ++ more := hRx 0 (Nat.zero_le _) |>.program |> fun ⟨m, e⟩ => by
    obtain ⟨m₀, e₀⟩ := hpP 0 (Nat.zero_le _)
    exact ⟨m₀ ++ m, by rw [e, e₀, List.append_assoc]⟩
  have hE : r.Extends R := by
    obtain ⟨more, hm⟩ := hRp
    have hx := (hRx 0 (Nat.zero_le _)).exprs
    obtain ⟨new, hn⟩ := hx
    exact ⟨⟨more, hm⟩, ⟨new, by rw [hn]; rfl⟩⟩
  have T₀ := VisitTrack.start (Cat := Cat) (K := K) (V := V) (R := R) B hS hE hSR hcovR hCat hNew hK htr hP hFC hne
  obtain ⟨s, T⟩ := VisitTrack.fold ops G B hK hF (hWL _) (hOW _) hRp hFd hpn hlen hpP hRx T₀ r.faces.length le_rfl
  have hRlen : R.faces.length = r.faces.length := visitRecord_faces_length (r := r) (V := V) ops
  refine visit_end hπ T.runs T.facts.cover T.prog T.exprs (by rw [T.len, hRlen]) (fun f => T.content f)
    (fun f => ?_) (fun κ p => by rw [hcross, T.cross]) (fun κ p d => by rw [hread, T.reads])
    (fun κ => by rw [hlook, T.lookup]) (hnodes s T.read T.len T.cross T.reads) hnode hinv
  rw [hslots f]
  by_cases hf : f < r.faces.length
  · rw [readingSlots_eq_itemSlots, T.read f hf]
    congr 1
    exact itemSlots_congr Cat (fun it _ => by unfold Record.itemLen; rw [T.prog])
  · have hfs : s.faces.length ≤ f := by rw [T.len]; omega
    rw [readingSlots_eq_itemSlots, List.getD_eq_default _ _ hfs]
    unfold trackRd
    rw [if_neg (by omega)]
    have : faceO r f = [] := by
      unfold faceO faceAt; rw [List.getD_eq_default _ _ (by omega)]; rfl
    rw [this]; rfl

end SymPlGH.Paper.Section14Record
