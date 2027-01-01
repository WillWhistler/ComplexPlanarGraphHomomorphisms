module

public import SymPlGH.Paper.Section14RecordPlusRunsChainWhole

/-!
# The runs of the diagram of a record: the invariant

`PlusRunInvW Cat K r`: no leg carries two markers; every letter lies on a run with exactly two ends (an arc); a run
with an auxiliary leg starts at exactly one leg (`Record.runStarts`); a shared leaf does not occur; any two occurrences of a node are
joined by a chain of steps (`Record.WRibbonsChain`, (R3) as printed) and the occurrences of the letter `p` of a node
`q` of the program lie on one run; and two letters of leaves of the program whose occurrences lie on one run are the
same letter of the same leaf. At a closed record the diagram is the expansion `D⁺` of its content, and `PlusRunInvW`
gives `Record.RunsArcs ∧ Record.Ribbons ∧ Record.LeafWires` (`plusRunInvW_closed`), `Record.LegWiresC`
(`legWiresC_closed`) and `Record.RibbonsChain` (`ribbonsChain_closed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-! ## The invariant -/

/-- **The runs of the diagram of a record** (Lemma 14.40, for the diagram after every operation, with
Lemma 14.39(a)): no leg carries two markers; every letter lies on a run with exactly two ends; the occurrences of
the letter `p` of a node `q` of the program lie on one run; and two letters of leaves of the program whose
occurrences lie on one run are the same letter of the same leaf. -/
structure PlusRunInvW (r : Record) : Prop where
  codes : ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)) →
    e' ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f')) → f < r.faces.length →
    f' < r.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e'
  arcs : ∀ x, Record.WLetter Cat K r x → ∃ a b, a ≠ b ∧ Record.WEnd Cat K r a ∧ Record.WEnd Cat K r b ∧
    Record.WLinked Cat K r x a ∧ Record.WLinked Cat K r x b ∧
    ∀ c, Record.WEnd Cat K r c → Record.WLinked Cat K r x c → c = a ∨ c = b
  starts : ∀ x, Record.WLetter Cat K r x →
    ((∃ f y, f < r.faces.length ∧ Record.WAuxEnd Cat K r f y ∧ Record.WLinked Cat K r x (.content f y)) ∨
     (∃ κ k, Record.WSideAux Cat r κ k ∧ Record.WLinked Cat K r x (.side κ 2 k))) →
    ∃! a, ((∃ f y, a = .content f y ∧ f < r.faces.length ∧ Record.WStart Cat K r f y) ∨
           (∃ κ k, a = .side κ 2 k ∧ Record.WSideStart Cat r κ k)) ∧ Record.WLinked Cat K r x a
  sharedNoOcc : ∀ q < r.program.length, Record.SharedLeaf K r q → ∀ p x, ¬ Record.WOcc Cat K r q p x
  chains : Record.WRibbonsChain Cat K r
  ribbons : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q → ∀ p x y, Record.WOcc Cat K r q p x →
    Record.WOcc Cat K r q p y → Record.WLinked Cat K r x y
  leafWires : ∀ q < r.program.length, ∀ q' < r.program.length,
    (∃ c o, r.program.getD q .empty = .letter c o) → (∃ c o, r.program.getD q' .empty = .letter c o) →
    ¬ Record.SharedLeaf K r q → ¬ Record.SharedLeaf K r q' →
    ∀ p p' x y, Record.WOcc Cat K r q p x → Record.WOcc Cat K r q' p' y → Record.WLinked Cat K r x y →
      q = q' ∧ p = p'


section Closed

variable {Cat K} {r : Record} {root : ℕ} (hc : r.IsClosed root)
include hc

/-- **At a closed record, the runs of the diagram give (R1) and (R3) on `D⁺`.** -/
theorem plusRunInvW_closed (h : PlusRunInvW Cat K r) :
    Record.RunsArcs Cat K r ∧ Record.Ribbons Cat K r ∧ Record.LeafWires Cat K r := by
  have h0 : 0 < r.faces.length := by rw [closed_faces_length hc]; omega
  have hcont := closed_content (Cat := Cat) (K := K) hc 0 h0
  refine ⟨⟨fun e he e' he' hcode => ?_, fun x hx => ?_, fun x hx haux => ?_⟩, ?_, ?_⟩
  · rw [← hcont] at he he'
    exact (h.codes 0 0 e e' he he' h0 h0 hcode).2
  · have hxl : Record.WLetter Cat K r (.content 0 x) := ⟨h0, by rw [hcont]; exact hx⟩
    obtain ⟨a, b, hab, ha, hb, hla, hlb, honly⟩ := h.arcs _ hxl
    obtain ⟨ya, hya, rfl⟩ := wEnd_closed hc ha
    obtain ⟨yb, hyb, rfl⟩ := wEnd_closed hc hb
    refine ⟨ya, yb, fun h12 => hab (by rw [h12]), hya, hyb, (wLinked_closed hc).mp hla, (wLinked_closed hc).mp hlb,
      fun c hcE hcl => ?_⟩
    rcases honly _ (wEnd_of_runEnd hc hcE) ((wLinked_closed hc).mpr hcl) with h1 | h1
    · left; simpa using h1
    · right; simpa using h1
  · have hxl : Record.WLetter Cat K r (.content 0 x) := ⟨h0, by rw [hcont]; exact hx⟩
    obtain ⟨y, hy, hyl⟩ := haux
    obtain ⟨a, ⟨ha, hl⟩, hu⟩ :=
      h.starts _ hxl (Or.inl ⟨0, y, h0, by unfold Record.WAuxEnd; rw [hcont]; exact hy, (wLinked_closed hc).mpr hyl⟩)
    obtain ⟨f, y', rfl, hf, hs⟩ := ha.resolve_right (by
      rintro ⟨κ, k, -, p, d, hp, -⟩
      rw [closed_readoutItems hc] at hp; simp at hp)
    have hf0 : f = 0 := by rw [closed_faces_length hc] at hf; omega
    subst hf0
    unfold Record.WStart at hs
    rw [hcont] at hs
    refine ⟨y', ⟨hs, (wLinked_closed hc).mp hl⟩, fun y'' ⟨hs'', hl''⟩ => ?_⟩
    have := hu (.content 0 y'') ⟨Or.inl ⟨0, y'', rfl, h0, by unfold Record.WStart; rw [hcont]; exact hs''⟩,
      (wLinked_closed hc).mpr hl''⟩
    simpa using this
  · intro q hq hsh p x y hx hy
    exact (wLinked_closed hc).mp (h.ribbons q hq hsh p _ _ (wOcc_closed hc hx) (wOcc_closed hc hy))
  · intro q hq q' hq' hl hl' hs hs' p p' x y hx hy hxy
    exact h.leafWires q hq q' hq' hl hl' hs hs' p p' _ _ (wOcc_closed hc hx) (wOcc_closed hc hy)
      ((wLinked_closed hc).mpr hxy)

/-- **At a closed record, a shared leaf does not occur on `D⁺`.** -/
theorem legWiresC_closed (h : PlusRunInvW Cat K r) : Record.LegWiresC Cat K r :=
  fun q hq hsh p _ hx => h.sharedNoOcc q hq hsh p _ (wOcc_closed hc hx)

/-- **At a closed record, the chains of the diagram are the chains of `D⁺`** ((R3) as printed). -/
theorem ribbonsChain_closed (h : PlusRunInvW Cat K r) : Record.RibbonsChain Cat K r :=
  wRibbonsChain_closed hc h.chains

end Closed

end SymPlGH.Paper.Section14Record
