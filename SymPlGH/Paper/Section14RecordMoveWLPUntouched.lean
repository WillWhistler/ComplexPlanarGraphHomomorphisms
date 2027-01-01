module

public import SymPlGH.Paper.Section14RecordMoveWLPEntries
public import SymPlGH.Paper.Section14RecordMoveWLPFaces

/-!
# The inner faces that the move at an unshaded doubled leaf does not touch (Lemma 14.11)

An inner white face of the state other than the petal and without `P_i` keeps its darts, entries, reading and map
through the move; the face of the record that matches it, its darts numbered by rank, matches it after the move
(`wlp_untouched_face`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Source.Permutation

section Untouched

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}
  (inv : StateInv Kt letters decs PM c) {pl : LeafPlan Dt}
  (move : LeafAt c.S c.OuterP c.markedP pl.d)

include inv in
/-- **An untouched inner face after the move.** -/
theorem wlp_untouched_face {K : RecordKit} {r r' : Record} {nm nm' : Naming} {m m' : ℕ} (e : Dt ≃ Fin m)
    (e' : (move.cut c.C).Dart ≃ Fin m') (rank : ℕ → ℕ)
    (hrank : ∀ y, (e' y).val = rank (e ((move.cut c.C).flag y))) (keep : ℕ → Bool)
    (hkeep : ∀ x, (∃ y, (move.cut c.C).flag y = x) ↔ keep (e x) = true)
    {L : List Dt} (hL : L ∈ c.whites.map (·.ds) ++ facePieces c.pieces) (hk : c.lpKi pl ∉ L)
    {f : List ℕ × List (List RItem) × ℕ} {R : List ℕ → ℂ}
    (hf : FaceMatch K r nm e c.strip.frame.dc.entry c.ltr f L R (c.strip.frame.dc.reading L))
    (hdarts : ∀ i ∈ f.1, i < m ∧ keep i = true)
    (hlegs : ∀ its ∈ f.2.1, readingLegs r'.program nm' its = readingLegs r.program nm its)
    (hcont : contentMap K r' f.2.2 = contentMap K r f.2.2) :
    FaceMatch K r' nm' e' (c.lpNext Kt move).strip.frame.dc.entry (c.lpNext Kt move).strip.ltr
      (f.1.map rank, f.2.1, f.2.2) (pullList (move.cut c.C).flag L) R
      ((c.lpNext Kt move).strip.frame.dc.reading (pullList (move.cut c.C).flag L)) := by
  obtain ⟨cyc, -⟩ := inv.white_face hL
  have hsurv : ∀ x ∈ L, ∃ y, (move.cut c.C).flag y = x := fun x hx => by
    obtain ⟨-, j, t, hds, -⟩ := hf
    have : x ∈ dartsOf e f.1 := by rw [hds, List.mem_rotate] at hx; exact hx
    rw [dartsOf_mem_iff] at this
    exact (hkeep x).2 (hdarts _ this).2
  have hrd : (c.lpNext Kt move).strip.frame.dc.reading (pullList (move.cut c.C).flag L) =
      c.strip.frame.dc.reading L := by
    show (((c.lpNext Kt move).deco).stripSeg).reading _ = (c.deco.stripSeg).reading L
    rw [Deco.stripSeg_reading, Deco.stripSeg_reading]
    congr 1
    refine (c.onCut_reading (move.cut c.C) (c.lpData Kt move) rfl _).trans ?_
    show (c.lpDeco pl).reading ((pullList (move.cut c.C).flag L).map (move.cut c.C).flag) = _
    rw [pullList_map_of_surv _ hsurv]
    exact inv.lpReading_same hL hk
  rw [hrd]
  refine faceMatch_untouched e e' (move.cut c.C).flag rank hrank keep hkeep hf hdarts (fun y y' hy hy' => ?_) hlegs
    hcont
  rw [lp_strip_entry move, Deco.stripSeg_entry, strip_entry, Deco.stripSeg_entry,
    lp_entry_off' (fun h => hk (h ▸ hy)) (fun h => lp_kb_not_mem cyc hk (h ▸ hy'))]

end Untouched

end SymPlGH.Paper.Section14Record
