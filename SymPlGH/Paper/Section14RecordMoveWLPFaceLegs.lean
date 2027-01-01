module

public import SymPlGH.Paper.Section14RecordMoveWLPFacesAll

/-!
# The legs read by a face matched before the move (Lemma 14.11)

A face of the record matched by a face `L` of the stripped state reads, up to rotation, the legs that `L` reads
(`faceMatch_reading_rot`); so every leg of its items is read by `L` (`faceMatch_legs_read`), a face other than the
petal reads no leg of the interval, and the legs of the face beyond with the new names are distinct
(`wlp_beyond_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Source.Permutation

section Legs

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}

/-- **A matched face reads the legs of the state's face**, up to rotation. -/
theorem faceMatch_reading_rot {K : RecordKit} {r : Record} {nm : Naming} {m : ℕ} {e : Dt ≃ Fin m}
    {ltr : ℕ → Letter} {F : List ℕ × List (List RItem) × ℕ} {L : List Dt} {R : List ℕ → ℂ}
    {rd : List SymPlGH.Decision.Even.Open.Item}
    (hf : FaceMatch K r nm e c.strip.frame.dc.entry ltr F L R rd) :
    ∃ t, itemLegs (c.deco.reading L) = (readingLegs r.program nm (Record.faceReading F)).rotate t := by
  obtain ⟨hent, j, t, hds, -⟩ := hf
  have hmap := forall₂_map_eq hent
  obtain ⟨t', ht'⟩ := Deco.reading_rotate_entries c.strip.frame.dc (dartsOf e F.1) _ hmap j
  refine ⟨t', ?_⟩
  have h₀ := congrArg itemLegs ht'
  rw [← hds, show c.strip.frame.dc.reading L = (c.deco.reading L).filter notMark from
    Deco.stripSeg_reading c.deco L, itemLegs_filter_notMark] at h₀
  rw [h₀, Record.faceReading, readingLegs_flatten]
  have e₁ : (List.map (fun b => (readingLegs r.program nm b).map
      (Sum.inl : ℕ → SymPlGH.Decision.Even.Open.Item)) F.2.1).reverse.flatten =
      ((List.map (readingLegs r.program nm) F.2.1.reverse).flatten).map Sum.inl := by
    simp [List.map_flatten, List.map_reverse, Function.comp_def]
  rw [e₁, ← List.map_rotate, itemLegs_map_inl]

/-- **Every leg of the items of a matched face is read by the state's face.** -/
theorem faceMatch_legs_read {K : RecordKit} {r : Record} {nm : Naming} {m : ℕ} {e : Dt ≃ Fin m}
    {ltr : ℕ → Letter} {F : List ℕ × List (List RItem) × ℕ} {L : List Dt} {R : List ℕ → ℂ}
    {rd : List SymPlGH.Decision.Even.Open.Item}
    (hf : FaceMatch K r nm e c.strip.frame.dc.entry ltr F L R rd) :
    ∀ its ∈ F.2.1, ∀ x ∈ readingLegs r.program nm its, x ∈ itemLegs (c.deco.reading L) := by
  intro its hits x hx
  obtain ⟨t, ht⟩ := faceMatch_reading_rot hf
  rw [ht, List.mem_rotate, Record.faceReading, readingLegs_flatten]
  exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.mem_reverse.mpr hits), hx⟩

variable (inv : StateInv Kt letters decs PM c) {pl : LeafPlan Dt} (dat : LeafData Kt decs c pl)

include inv dat in
/-- **A face other than the petal reads no leg of the interval nor of the first sides of the stack.** -/
theorem faceMatch_not_petal {K : RecordKit} {r : Record} {nm : Naming} {m : ℕ} {e : Dt ≃ Fin m}
    {ltr : ℕ → Letter} {F : List ℕ × List (List RItem) × ℕ} {L : List Dt} {R : List ℕ → ℂ}
    {rd : List SymPlGH.Decision.Even.Open.Item}
    (hf : FaceMatch K r nm e c.strip.frame.dc.entry ltr F L R rd)
    (hL : L ∈ pl.restW.map (·.ds) ++ facePieces c.pieces) :
    ∀ its ∈ F.2.1, ∀ x ∈ readingLegs r.program nm its, x ∉ stackFirst pl.ps ++ intervalLegs (c.lpInterval pl) :=
  fun its hits x hx => dat.reading_off_petal inv hL (faceMatch_legs_read hf its hits x hx)

include inv dat in
/-- **The legs of a matched face with the new names are distinct.** -/
theorem wlp_beyond_nodup {K : RecordKit} {r : Record} {nm : Naming} {m : ℕ} {e : Dt ≃ Fin m}
    {ltr : ℕ → Letter} {F : List ℕ × List (List RItem) × ℕ} {L : List Dt} {R : List ℕ → ℂ}
    {rd : List SymPlGH.Decision.Even.Open.Item}
    (hf : FaceMatch K r nm e c.strip.frame.dc.entry ltr F L R rd)
    (hL : L ∈ pl.restW.map (·.ds) ++ facePieces c.pieces) (Pre ss Suf : List ℕ)
    (h : readingLegs r.program nm (Record.faceReading F) = Pre ++ ss ++ Suf) :
    (Pre ++ ss ++ Suf ++ pl.y' ++ pl.n).Nodup := by
  obtain ⟨t, ht⟩ := faceMatch_reading_rot hf
  have hL' : L ∈ c.whites.map (·.ds) ++ facePieces c.pieces := by
    rcases List.mem_append.mp hL with h' | h'
    · refine List.mem_append_left _ ?_
      rw [dat.whites]
      exact List.mem_cons_of_mem _ h'
    · exact List.mem_append_right _ h'
  have nd := inv.reading_legs_nodup hL'
  rw [ht, h, List.nodup_rotate] at nd
  have legsL := inv.reading_legs hL'
  rw [ht, h] at legsL
  rw [List.append_assoc]
  refine List.nodup_append.mpr ⟨nd, dat.nodup, fun x hx y hy hxy => ?_⟩
  exact dat.fresh y hy (hxy ▸ legsL x (List.mem_rotate.mpr hx))

end Legs

end SymPlGH.Paper.Section14Record
