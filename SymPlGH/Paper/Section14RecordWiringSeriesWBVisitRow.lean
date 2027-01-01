module

public import SymPlGH.Paper.Section14RecordWiringSeriesWBVisitFace
public import SymPlGH.Paper.Section14RecordWiringSeriesWBHead
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitRow

/-!
# The row of the visit sends the old occurrences back (Lemma 14.39 (b))

The start of the visit (its head, `VisitTrack.startO`), all its faces (`VisitTrack.foldO`) and its end (a renaming
of the keys and an exchange of the sides of the crossings on the legs, `visit_endOcc`) send every occurrence of a node
of the program before the visit back to one of the same letter; so does the visit (`visitRecord_occBack`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

open WBVisitKeys

namespace VisitTrack

variable {r R : Record} {V : WBVisitKeys}

/-- **The start of the visit, followed with the old occurrences.** -/
theorem startO {letters : List ℕ} (B : VisitBaseFacts r V) (hS : StageInv K letters r) (hE : r.Extends R)
    (hSR : StageInv K letters R) (hcovR : Record.Covered Cat K R) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (htr : Cat.TransColour) (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r)
    (hne : r.faces ≠ []) :
    VisitTrackO Cat K r R V (r.withPEOf R) ∅ (fun g => faceO r g) (fun g => (V.visitBase r).contentOf g) :=
  ⟨start B hS hE hSR hcovR hCat hNew hK htr hP hFC hne,
    Record.stageHead_occBack hS hE hSR hcovR hCat hNew hK htr hP hFC hne⟩

end VisitTrack

namespace VisitTrack

variable {r R : Record} {V : WBVisitKeys} {cf : ℕ → ℕ}


/-- **All the faces of the visit, followed** (see the head of the file). -/
theorem foldO {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (G : V.VisitGeom r cf) (B : VisitBaseFacts r V)
    (hK : K.DetachedLocal) (hF : Cat.FlatCat) (hWL : Cat.WordsListed R.program) (hOW : Cat.OldWords R.program)
    (hRp : ∃ more, R.program = r.program ++ more)
    (hFd : ∀ k < r.faces.length, (V.visitPipe r ops k).Found k)
    (hpn : ∀ k ≤ r.faces.length, ∀ h ∈ (V.visitPipe r ops k).forms, h.node < (V.visitPipe r ops k).exprs.length)
    (hlen : ∀ k ≤ r.faces.length, (V.visitPipe r ops k).faces.length = r.faces.length)
    (hpP : ∀ k ≤ r.faces.length, ∃ more, (V.visitPipe r ops k).program = r.program ++ more)
    (hR : ∀ k ≤ r.faces.length, (V.visitPipe r ops k).Extends R) {s₀ : Record}
    (T₀ : VisitTrackO Cat K r R V s₀ ∅ (fun g => faceO r g) (fun g => (V.visitBase r).contentOf g)) :
    ∀ k ≤ r.faces.length, ∃ s, VisitTrackO Cat K r R V s (V.cupsBefore r cf k) (V.trackRd r (V.cupsBefore r cf k) k)
      (fun g => (V.visitPipe r ops k).contentOf g) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨s₀, ?_⟩
    rw [cupsBefore_zero]
    exact VisitTrack.congrO T₀ (fun g _ => (trackRd_zero r V g).symm) (fun g => rfl)
  | succ k ih =>
    intro hk
    obtain ⟨s, T⟩ := ih (by omega)
    have hk' : k < r.faces.length := by omega
    obtain ⟨s', T'⟩ := faceOcc ops G B hK hF hWL hOW hRp hk' T (hpn k (by omega)) (hFd k hk')
      (by rw [hlen k (by omega)]; exact hk') (hpP k (by omega)) (by rw [← visitPipe_succ]; exact hR (k + 1) hk)
    refine ⟨s', ?_⟩
    rw [visitPipe_succ]
    exact T'

end VisitTrack

section End

variable {R s : Record} {S : List ℕ} {Q : ℕ} {π : ℕ → ℕ}

/-- **The end of the visit sends the old occurrences back.** -/
theorem visit_endOcc (hπ : ∀ κ, π (π κ) = κ) (hr : PlusRunInvW Cat K s) (hc : FaceCover Cat K s)
    (hp : s.program = R.program) (he : s.exprs = R.exprs) (hlen : s.faces.length = R.faces.length)
    (hct : ∀ f, Record.faceContent s f = Record.faceContent R f)
    (hslots : ∀ f, Record.readingSlots Cat (R.unflipAll S Q) f =
      (Record.readingSlots Cat s f).map fun x => (π x.1, x.2.1, x.2.2))
    (hcross : ∀ κ p, (π κ, p) ∈ Record.crossingItems R ↔ (κ, p) ∈ Record.crossingItems s)
    (hread : ∀ κ p d, (π κ, p, d) ∈ Record.readoutItems R ↔ (κ, p, d) ∈ Record.readoutItems s)
    (hlook : ∀ κ, (if π κ ∈ S then ((Record.crossingInvs R).lookup (π κ)).map (fun _ => false)
      else (Record.crossingInvs R).lookup (π κ)) = (Record.crossingInvs s).lookup κ)
    (hnodes : ∀ q, q ∈ Record.itemNodes R ↔ q ∈ Record.itemNodes s)
    (hnode : ∀ κ p, (κ, p) ∈ Record.crossingItems R → κ ∈ S → p = Q)
    (hinv : ∀ κ ∈ S, (Record.crossingInvs R).lookup κ = some true) :
    ∀ N ≤ s.program.length, Record.OccBack Cat K N s R := by
  set s₁ : Record := { s with forms := R.forms } with hs₁
  have hSD : Record.SameDiagram Cat K s s₁ :=
    ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl, fun _ h => h⟩
  have hr₁ := (Record.RunLink.same hSD).plusRunInvW hr
  have hc₁ : FaceCover Cat K s₁ := hSD.face_cover (fun _ => rfl) hc
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := unflipTrees_facts Q S R
  set s₂ := R.unflipAll S Q with hs₂
  have hp₂ : s₂.program = R.program := u1
  have he₂ : s₂.exprs = R.exprs := u2
  have hcr₂ : Record.crossingItems s₂ = (Record.crossingItems R).map (flipKNs S Q) := u4
  have hinv₂ : Record.crossingInvs s₂ = (Record.crossingInvs R).map (flipKIs S) := u5
  have hrd₂ : Record.readoutItems s₂ = Record.readoutItems R := u6
  have hmem₂ : ∀ x, x ∈ Record.crossingItems s₂ ↔ x ∈ Record.crossingItems R :=
    fun x => ((unflipAll_flip hnode hinv).crossings x).symm
  have hKS : Record.VisitKeySwap Cat K π s₁ s₂ := by
    refine ⟨hπ, ⟨hp₂.trans hp.symm, he₂.trans he.symm, ?_, fun f => ?_, u3⟩, hslots, fun κ p => ?_,
      fun κ p d => ?_, fun κ c => ?_, fun q => ?_⟩
    · show (R.faces.map _).length = s.faces.length; rw [List.length_map, hlen]
    · show ((R.faces.map _).getD f ([], [], 0)).2.2 = Record.faceContent s f
      rw [hct f, List.getD_eq_getElem?_getD, List.getElem?_map]
      unfold Record.faceContent; rw [List.getD_eq_getElem?_getD]
      cases R.faces[f]? <;> rfl
    · rw [hmem₂]; exact hcross κ p
    · rw [hrd₂]; exact hread κ p d
    · unfold Record.sideDual
      rw [hinv₂, lookup_map_flipKIs, show Record.crossingInvs s₁ = Record.crossingInvs s from rfl, ← hlook κ]
    · refine sharedLeaf_congr (hp₂.trans hp.symm) (he₂.trans he.symm) (fun q' => ?_) q
      have hall : s₂.allItems.map RItem.node = R.allItems.map RItem.node := by
        unfold Record.allItems
        show ((R.faces.map _).flatMap _).map _ = _
        simp only [List.flatMap_map, List.map_flatMap, List.map_flatten, List.map_map]
        congr 1; funext F; congr 1
        apply List.map_congr_left; intro its _
        rw [Function.comp_apply, List.map_map]
        apply List.map_congr_left; intro it _
        simp only [Function.comp, flipItem_node]
      have hR : q' ∈ Record.itemNodes s₂ ↔ q' ∈ Record.itemNodes R := by
        rw [mem_itemNodes, mem_itemNodes, hall, hrd₂]
        refine or_congr Iff.rfl (or_congr ?_ Iff.rfl)
        exact ⟨fun ⟨κ, hκ⟩ => ⟨κ, (hmem₂ _).mp hκ⟩, fun ⟨κ, hκ⟩ => ⟨κ, (hmem₂ _).mpr hκ⟩⟩
      rw [hR, hnodes]
  have hr₂ := hKS.runLink.plusRunInvW hr₁
  have hc₂ := hKS.face_cover hc₁
  have hFI := unflipAll_flip (Q := Q) hnode hinv
  intro N hN
  have o₁ : Record.OccBack Cat K N s₁ s₂ := ((runIso_keySwap (Cat := Cat) (K := K) hKS).oldOccBack fun _ _ => trivial).1
  have o₂ : Record.OccBack Cat K N s₂ R := ((runIso_flip (Cat := Cat) (K := K) hFI).oldOccBack fun _ _ => trivial).1
  have hl₂ : N ≤ s₂.program.length := by rw [hp₂, ← hp]; exact hN
  exact ((hSD.occBack N).trans o₁ hr₁ hN).trans o₂ hr₂ hl₂

end End

section Row

variable {Kt : OpenKit} {letters : List ℕ}

theorem visitRecord_occBack {r : Record} {V : WBVisitKeys} {cf : ℕ → ℕ}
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
    Record.OccBack Cat K r.program.length r (V.visitRecord r ops) := by
  set R := V.visitRecord r ops with hR
  have hRp : ∃ more, R.program = r.program ++ more := hRx 0 (Nat.zero_le _) |>.program |> fun ⟨m, e⟩ => by
    obtain ⟨m₀, e₀⟩ := hpP 0 (Nat.zero_le _)
    exact ⟨m₀ ++ m, by rw [e, e₀, List.append_assoc]⟩
  have hE : r.Extends R := by
    obtain ⟨more, hm⟩ := hRp
    have hx := (hRx 0 (Nat.zero_le _)).exprs
    obtain ⟨new, hn⟩ := hx
    exact ⟨⟨more, hm⟩, ⟨new, by rw [hn]; rfl⟩⟩
  have T₀ := VisitTrack.startO (Cat := Cat) (K := K) (V := V) (R := R) B hS hE hSR hcovR hCat hNew hK htr hP hFC hne
  obtain ⟨s, T⟩ := VisitTrack.foldO ops G B hK hF (hWL _) (hOW _) hRp hFd hpn hlen hpP hRx T₀ r.faces.length le_rfl
  have hRlen : R.faces.length = r.faces.length := visitRecord_faces_length (r := r) (V := V) ops
  have hlr : r.program.length ≤ s.program.length := by
    obtain ⟨more, hm⟩ := hRp
    rw [T.1.prog, hm, List.length_append]; omega
  refine T.2.trans (visit_endOcc hπ T.1.runs T.1.facts.cover T.1.prog T.1.exprs (by rw [T.1.len, hRlen]) (fun f => T.1.content f)
    (fun f => ?_) (fun κ p => by rw [hcross, T.1.cross]) (fun κ p d => by rw [hread, T.1.reads])
    (fun κ => by rw [hlook, T.1.lookup]) (hnodes s T.1.read T.1.len T.1.cross T.1.reads) hnode hinv _ hlr) T.1.runs hlr
  rw [hslots f]
  by_cases hf : f < r.faces.length
  · rw [readingSlots_eq_itemSlots, T.1.read f hf]
    congr 1
    exact itemSlots_congr Cat (fun it _ => by unfold Record.itemLen; rw [T.1.prog])
  · have hfs : s.faces.length ≤ f := by rw [T.1.len]; omega
    rw [readingSlots_eq_itemSlots, List.getD_eq_default _ _ hfs]
    unfold trackRd
    rw [if_neg (by omega)]
    have : faceO r f = [] := by
      unfold faceO faceAt; rw [List.getD_eq_default _ _ (by omega)]; rfl
    rw [this]; rfl

end Row

end SymPlGH.Paper.Section14Record
