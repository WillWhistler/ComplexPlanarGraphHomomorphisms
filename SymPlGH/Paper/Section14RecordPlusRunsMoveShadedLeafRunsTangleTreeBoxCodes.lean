module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxTransfer
public import SymPlGH.Paper.Section14RecordPlusRunsFormRunsOfAt

/-!
# The codes of the markers of a tree put into a box (Lemma 14.39(d), Lemma 14.22)

The markers of the old faces of a tree put into a box are those of the old record, whose codes are apart
(`PlusRunInvW.codes`); the markers of the box have distinct codes, apart from those of the old faces. So no leg of the
new record carries two markers (`Record.TreeBox.codes_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {r r' : Record} {t : RTree} {kf : ℕ → ℕ} {π : TPt → TPt}

namespace Record.TreeBox

variable (H : Record.TreeBox Cat K r r' t kf π)
include H

/-- **No leg of the new record carries two markers**, when the codes of the markers of the box are distinct and apart
from those of the old faces. -/
theorem codes_of (hr : PlusRunInvW Cat K r)
    (hnd : (codesAt (Record.nodeTagged Cat K r' (Record.faceContent r' r.faces.length)) 0).Nodup)
    (hdisj : ∀ f, f < r.faces.length → ∀ e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' r.faces.length)), e.2.1 ≠ e'.2.1) :
    ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)) →
      e' ∈ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f')) → f < r'.faces.length →
      f' < r'.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e' := by
  intro f f' e e' he he' hf hf' hc
  rw [H.flen] at hf hf'
  have hm : ∀ g, g < r.faces.length → markers (Record.nodeTagged Cat K r' (Record.faceContent r' g)) =
      markers (Record.nodeTagged Cat K r (Record.faceContent r g)) := fun g hg => by
    rw [H.nodeTagged_eq, H.content g hg]
  by_cases h1 : f < r.faces.length <;> by_cases h2 : f' < r.faces.length
  · rw [hm f h1] at he; rw [hm f' h2] at he'
    exact hr.codes f f' e e' he he' h1 h2 hc
  · have hfe : f' = r.faces.length := by omega
    subst hfe
    rw [hm f h1] at he
    exact (hdisj f h1 e he e' he' hc).elim
  · have hfe : f = r.faces.length := by omega
    subst hfe
    rw [hm f' h2] at he'
    exact (hdisj f' h2 e' he' e he hc.symm).elim
  · have hfe : f = r.faces.length := by omega
    have hfe' : f' = r.faces.length := by omega
    subst hfe hfe'
    exact ⟨rfl, markers_inj_of_codes_nodup hnd e he e' he' hc⟩

end Record.TreeBox

end SymPlGH.Paper.Section14Record
