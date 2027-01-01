module

public import SymPlGH.Paper.Section14RecordMoveWLPFaces

/-!
# The faces that a move carries over (Lemma 14.23)

A face of a record whose darts all survive a move, whose entries are carried by the move to entries that read under
the naming after the move the legs they read before, whose content reads as before, and whose face of the state after
the move reads the entries as before with a map that agrees with the old map, is matched by that face of the state
on the surviving darts (`faceMatch_carried`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **A face that a move carries over** is matched after the move on the surviving darts, numbered by rank, its
entries carried by `g`. -/
theorem faceMatch_carried {K : RecordKit} {r r' : Record} {nm nm' : Naming} {Dt E : Type} {m m' : ℕ}
    (e : Dt ≃ Fin m) (e' : E ≃ Fin m') (flag : E ↪ Dt) (rank : ℕ → ℕ)
    (hrank : ∀ y, (e' y).val = rank (e (flag y))) (keep : ℕ → Bool)
    (hkeep : ∀ x, (∃ y, flag y = x) ↔ keep (e x) = true)
    {entry : Dt → Dt → List SymPlGH.Decision.Even.Open.Item}
    {entry' : E → E → List SymPlGH.Decision.Even.Open.Item} {f : List ℕ × List (List RItem) × ℕ} {ds : List Dt}
    {R R' : List ℕ → ℂ} {reading : List SymPlGH.Decision.Even.Open.Item}
    {ltr : ℕ → Letter} (hf : FaceMatch K r nm e entry ltr f ds R reading) (hdarts : ∀ i ∈ f.1, i < m ∧ keep i = true)
    (hentry : ∀ p ∈ (dartsOf e' (f.1.map rank)).zip ((dartsOf e' (f.1.map rank)).rotate
      ((dartsOf e' (f.1.map rank)).length - 1)), entry' p.1 p.2 = entry (flag p.1) (flag p.2))
    (g : List RItem → List RItem)
    (hlegs : ∀ its ∈ f.2.1, readingLegs r'.program nm' (g its) = readingLegs r.program nm its)
    (hcont : contentMap K r' f.2.2 = contentMap K r f.2.2)
    (hR : ∀ l : List ℕ, l.length = (readingLegs r.program nm (Record.faceReading f)).length → R' l = R l) :
    FaceMatch K r' nm' e' entry' ltr (f.1.map rank, f.2.1.map g, f.2.2) (pullList flag ds) R' reading := by
  obtain ⟨hent, j, t, hds, hrd, hRf⟩ := hf
  set L := dartsOf e' (f.1.map rank) with hLdef
  have hLD : L.map flag = dartsOf e f.1 := dartsOf_rank e e' flag rank hrank keep hkeep f.1 hdarts
  have hmemL : ∀ y ∈ L, flag y ∈ ds := fun y hy => by
    rw [hds, List.mem_rotate, ← hLD]
    exact List.mem_map_of_mem hy
  have hread : readingLegs r'.program nm' (Record.faceReading (f.1.map rank, f.2.1.map g, f.2.2)) =
      readingLegs r.program nm (Record.faceReading f) := by
    simp only [Record.faceReading, readingLegs_flatten, List.map_reverse, List.map_map]
    congr 2
    exact List.map_congr_left fun its hits => hlegs its hits
  refine ⟨?_, j, t, ?_, ?_, ?_⟩
  · show List.Forall₂ _ (L.zip (L.rotate (L.length - 1))) (f.2.1.map g)
    rw [← hLD, ← List.map_rotate, List.length_map, List.zip_map, List.forall₂_map_left_iff] at hent
    rw [List.forall₂_map_right_iff]
    refine forall₂_imp_mem₂ hent fun ww its hww hits h => ?_
    have hw := List.of_mem_zip hww
    simp only [Prod.map_fst, Prod.map_snd] at h
    rw [hentry ww hww, h, hlegs its hits]
  · rw [hds, ← hLD, ← List.map_rotate, pullList_map]
  · rw [hrd, hread]
  · intro l hl
    rw [hread] at hl
    have hlen : l.length = (readingLegs r.program nm (Record.faceReading f)).length := by
      have := hl.length_eq; simpa using this.symm
    rw [hR _ (by simpa using hlen), hRf l hl, hcont]

end SymPlGH.Paper.Section14Record
