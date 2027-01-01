module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitFace
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitForms

/-!
# All the faces of the visit, followed (Lemma 14.40)

The record after the visit of the unshaded bigon (Theorem 14.10, `The diagram`) processes the faces one after the
other from `WBVisitKeys.visitBase` (`WBVisitKeys.visitRecord_eq`). Followed on records with the final program
(`VisitTrack`) from a record reading the old readings with the old contents and no cup placed, the faces one after
the other give a record reading the new readings with every cup placed and holding the contents of the record after
the visit (`VisitTrack.fold`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open WBVisitKeys

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace WBVisitKeys

theorem cupsBefore_zero (r : Record) (V : WBVisitKeys) (cf : ℕ → ℕ) : V.cupsBefore r cf 0 = ∅ := by
  ext j; simp [mem_cupsBefore]

theorem tokOld_empty (r : Record) (V : WBVisitKeys) (x : RItem) : V.tokOld r ∅ x = x := by
  unfold tokOld
  split_ifs with h
  · rw [h]
    have : blockStart ∅ (V.nVisits r - 1) = 0 := by simp [blockStart]
    rw [this]; unfold tokKey; simp
  · rfl

theorem trackRd_zero (r : Record) (V : WBVisitKeys) (g : ℕ) : V.trackRd r ∅ 0 g = faceO r g := by
  unfold trackRd
  rw [if_neg (Nat.not_lt_zero g), show V.tokOld r ∅ = id from funext (tokOld_empty r V), List.map_id]

end WBVisitKeys

namespace VisitTrack

variable {r R : Record} {V : WBVisitKeys} {cf : ℕ → ℕ}

/-- **All the faces of the visit, followed** (see the head of the file). -/
theorem fold {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (G : V.VisitGeom r cf) (B : VisitBaseFacts r V)
    (hK : K.DetachedLocal) (hF : Cat.FlatCat) (hWL : Cat.WordsListed R.program) (hOW : Cat.OldWords R.program)
    (hRp : ∃ more, R.program = r.program ++ more)
    (hFd : ∀ k < r.faces.length, (V.visitPipe r ops k).Found k)
    (hpn : ∀ k ≤ r.faces.length, ∀ h ∈ (V.visitPipe r ops k).forms, h.node < (V.visitPipe r ops k).exprs.length)
    (hlen : ∀ k ≤ r.faces.length, (V.visitPipe r ops k).faces.length = r.faces.length)
    (hpP : ∀ k ≤ r.faces.length, ∃ more, (V.visitPipe r ops k).program = r.program ++ more)
    (hR : ∀ k ≤ r.faces.length, (V.visitPipe r ops k).Extends R) {s₀ : Record}
    (T₀ : VisitTrack Cat K r R V s₀ ∅ (fun g => faceO r g) (fun g => (V.visitBase r).contentOf g)) :
    ∀ k ≤ r.faces.length, ∃ s, VisitTrack Cat K r R V s (V.cupsBefore r cf k) (V.trackRd r (V.cupsBefore r cf k) k)
      (fun g => (V.visitPipe r ops k).contentOf g) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨s₀, ?_⟩
    rw [cupsBefore_zero]
    exact T₀.congr (fun g _ => (trackRd_zero r V g).symm) (fun g => rfl)
  | succ k ih =>
    intro hk
    obtain ⟨s, T⟩ := ih (by omega)
    have hk' : k < r.faces.length := by omega
    obtain ⟨s', T'⟩ := face ops G B hK hF hWL hOW hRp hk' T (hpn k (by omega)) (hFd k hk')
      (by rw [hlen k (by omega)]; exact hk') (hpP k (by omega)) (by rw [← visitPipe_succ]; exact hR (k + 1) hk)
    refine ⟨s', ?_⟩
    rw [visitPipe_succ]
    exact T'

end VisitTrack

end SymPlGH.Paper.Section14Record
