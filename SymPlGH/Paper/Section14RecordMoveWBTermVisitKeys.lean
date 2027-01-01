module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitNames
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeCode

/-!
# The unshaded bigon on records: the visit on the dart code is the visit of the state (Theorem 14.10)

Read through the enumeration of the darts, the face `F₁` of the record is the host of the visit of the state, dart by
dart (`host_eq_map`); the deleted corner of the record is the corner `q` of the stack (`kb_eq`); and a corner of the
record is visited exactly when the state visits it (`visited_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt] {r : Record} {e : Dt ≃ Fin r.graph.count} {t : OState Dt}
  (hL : ∀ x, (e (t.S.left x)).val = r.graph.left.getD (e x) 0)
  (hR : ∀ x, (e (t.S.right x)).val = r.graph.right.getD (e x) 0)

include hL hR in
/-- **The face `F₁` of the record is the host of the state**, dart by dart, when the host is a cycle of the face walk
ending with the edge of the corner `q = left⁻¹ (right d)`. -/
theorem host_eq_map {L : List Dt} (hc : IsCycleList (facePerm t.S) L) {q d : Dt}
    (hlast : L.getLast? = some (t.S.right q)) (hq : q = t.S.left⁻¹ (t.S.right d)) (V : WBVisitKeys)
    (hi : V.i = (e d).val) : V.host r = L.map fun x => (e x).val := by
  have hlen := hc.length_pos
  have h0 : L[0]'hlen = t.S.right d := by
    have hg : L[L.length - 1]'(by omega) = t.S.right q := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
      exact Option.some.inj hlast
    have := hc.getElem_add (L.length - 1) (by omega) 1
    rw [pow_one, hg] at this
    simp only [show L.length - 1 + 1 = L.length by omega, Nat.mod_self] at this
    rw [← this, hq]
    show t.S.left (t.S.right (t.S.right (t.S.left⁻¹ (t.S.right d)))) = _
    rw [t.C.pairInvolutive]
    simp
  have hcard : L.length ≤ r.graph.count := by
    have := hc.nodup.length_le_card
    simpa using this.trans (le_of_eq (Fintype.card_fin r.graph.count ▸ Fintype.card_congr e))
  unfold WBVisitKeys.host
  have hRi : r.graph.R V.i = (e (L[0]'hlen)).val := by
    rw [h0, hR, hi]; rfl
  rw [hRi]
  exact cycleFrom_eq_map e (facePerm t.S) r.graph.F (fun x => (DartCode.F_enum e hL hR x).symm) hc hcard

include hL hR in
/-- The deleted corner of the record is the corner `q` of the stack. -/
theorem kb_eq {q d : Dt} (hq : q = t.S.left⁻¹ (t.S.right d)) (V : WBVisitKeys) (hi : V.i = (e d).val) :
    V.kb r = (e q).val := by
  unfold WBVisitKeys.kb
  rw [hi, show r.graph.R (e d).val = (e (t.S.right d)).val from (hR d).symm, DartCode.Linv_enum e hL, hq]

include hL hR in
/-- **A corner of the record is visited exactly when the state visits it**, the ghost roots of the record being
those of the state. -/
theorem visited_iff {L : List Dt} (hc : IsCycleList (facePerm t.S) L) {q d : Dt}
    (hlast : L.getLast? = some (t.S.right q)) (hq : q = t.S.left⁻¹ (t.S.right d)) (V : WBVisitKeys)
    (hi : V.i = (e d).val) {csd : Dt → Option (List ℕ × List ℕ)}
    (hcsd : ∀ x, (csd x).isSome = true ↔
      t.S.left x ∈ L ∧ x ≠ q ∧ ¬ ∃ v ∈ t.verts, v.root = x ∧ v.tree = .copy .nil)
    (hg : ∀ x, WBVisitKeys.ghostRoot r (e x).val = true ↔ ∃ v ∈ t.verts, v.root = x ∧ v.tree = .copy .nil)
    (x : Dt) : V.visited r (e x).val = true ↔ (csd x).isSome = true := by
  rw [hcsd x, ← hg x]
  unfold WBVisitKeys.visited
  rw [host_eq_map hL hR hc hlast hq V hi, kb_eq hL hR hq V hi]
  have hLx : r.graph.L (e x).val = (e (t.S.left x)).val := (hL x).symm
  rw [hLx]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_map, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨y, hy, hye⟩, hne⟩, hgh⟩
    refine ⟨by rw [← e.injective (Fin.ext hye)]; exact hy, fun h => hne (by rw [h]), by simp [hgh]⟩
  · rintro ⟨hy, hne, hgh⟩
    exact ⟨⟨⟨_, hy, rfl⟩, fun h => hne (e.injective (Fin.ext h))⟩, by simpa using hgh⟩

end SymPlGH.Paper.Section14Record
