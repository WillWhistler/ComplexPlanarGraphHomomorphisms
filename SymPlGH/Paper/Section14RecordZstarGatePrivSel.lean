module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootOccs
public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterChains


/-!
# The free selections of the evaluation expression read at most one letter (Section 14.10)

A selection of the evaluation expression of `D⁺` that is not the reader layer of a local tensor reads at most one
letter (`privFreeSelects_kit`): the legs select one letter (`stdLegS`), a fixed tensor is read at all its outputs by
the reader layer of a local tensor (`evalFixed`), and inside an island core the only selections are those of the
decoders, which read from the empty word and are read at their outputs (`decoderExpr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n}

/-- **The free selections of an expression read at most one letter**, recursively: a composite asks it of its second
arm only when that arm is not the reader layer of a local tensor. -/
def FreeSelSmall : CExpr S → Prop
  | .comp f g => FreeSelSmall f ∧ (selAfterOcc f g = false → FreeSelSmall g)
  | .tensor f g => FreeSelSmall f ∧ FreeSelSmall g
  | .select ls => ls.length ≤ 1
  | _ => True

theorem freeSelects_small : ∀ (c : CExpr S), FreeSelSmall c → ∀ (o : ℕ) (p : ℕ) (ls : List (Fin n)),
    (p, CExpr.select ls) ∈ freeSelects c o → ls.length ≤ 1
  | .comp f g, h, o, p, ls, hm => by
      simp only [freeSelects, List.mem_append] at hm
      rcases hm with hm | hm
      · exact freeSelects_small f h.1 o p ls hm
      · cases hx : selAfterOcc f g
        · rw [hx] at hm
          exact freeSelects_small g (h.2 hx) _ p ls hm
        · rw [hx] at hm
          exact absurd hm List.not_mem_nil
  | .tensor f g, h, o, p, ls, hm => by
      simp only [freeSelects, List.mem_append] at hm
      rcases hm with hm | hm
      · exact freeSelects_small f h.1 o p ls hm
      · exact freeSelects_small g h.2 _ p ls hm
  | .select ls', h, o, p, ls, hm => by
      simp only [freeSelects, List.mem_singleton, Prod.mk.injEq, CExpr.select.injEq] at hm
      obtain ⟨-, rfl⟩ := hm
      exact h
  | .occ _, _, _, _, _, hm => by simp [freeSelects] at hm
  | .read _, _, _, _, _, hm => by simp [freeSelects] at hm
  | .identity _, _, _, _, _, hm => by simp [freeSelects] at hm
  | .cup _, _, _, _, _, hm => by simp [freeSelects] at hm
  | .cap _, _, _, _, _, hm => by simp [freeSelects] at hm
  | .table _ _ _, _, _, _, _, hm => by simp [freeSelects] at hm

theorem freeSelSmall_of_leavesOut : ∀ {c : CExpr S},
    LeavesOut (fun _ => true) FreeSelSmall FreeSelSmall c → FreeSelSmall c
  | .comp f g, h => by
      rcases h with ⟨-, hc⟩ | ⟨hf, hg⟩
      · exact hc
      · exact ⟨freeSelSmall_of_leavesOut hf, fun _ => freeSelSmall_of_leavesOut hg⟩
  | .tensor _ _, h => ⟨freeSelSmall_of_leavesOut h.1, freeSelSmall_of_leavesOut h.2⟩
  | .occ _, h => h
  | .read _, h => h
  | .select _, h => h
  | .identity _, h => h
  | .cup _, h => h
  | .cap _, h => h
  | .table _ _ _, h => h

variable (I : IslandPorts S)

/-- **The free selections of the enlarged recursion of a tree read at most one letter**, its decoders reading from the
empty word. -/
theorem freeSelSmall_islandBody (hdec : ∀ l d, I.dec l = some d → S.input d = []) :
    ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e → FreeSelSmall e
  | .unit, _, _, h => by simp [islandBody] at h
  | .prod a b, k, e, h => by
      unfold islandBody at h
      cases ha : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => rw [ha, hb] at h; simp at h
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact freeSelSmall_islandBody hdec b _ _ hb
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha, hb] at h
              cases h
              exact freeSelSmall_islandBody hdec a _ _ ha
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact ⟨trivial, fun _ => ⟨freeSelSmall_islandBody hdec a _ _ ha, freeSelSmall_islandBody hdec b _ _ hb⟩⟩
  | .strip Y c, k, e, h => by
      unfold islandBody at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨trivial, fun _ => ⟨trivial, freeSelSmall_islandBody hdec c _ _ he', trivial⟩⟩
  | .dec l Z, k, e, h => by
      unfold islandBody at h
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
      have hi := hdec l d hd
      refine ⟨⟨trivial, ⟨⟨⟨?_, trivial⟩, fun _ => ⟨trivial, trivial, trivial⟩⟩, trivial⟩⟩, fun _ => trivial⟩
      refine ⟨by simp [FreeSelSmall, hi], fun _ => ⟨trivial, fun hx => ?_⟩⟩
      simp [selAfterOcc] at hx

theorem freeSelSmall_islandCore (hdec : ∀ l d, I.dec l = some d → S.input d = []) {pN : ℕ × Bool} {g : GTree}
    {c : CExpr S} (h : islandCore I pN g = some c) : FreeSelSmall c := by
  obtain ⟨e, he, rfl⟩ := islandCore_eq I h
  exact ⟨trivial, fun _ => ⟨trivial, fun _ => freeSelSmall_islandBody I hdec g 0 e he⟩⟩

end Generic

section Eval

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)

/-- **The free selections of the evaluation expression of a covered record read at most one letter**, when its
decoders read from the empty word. -/
theorem privFreeSelSmall (r : Record) (hcov : r.Covered Cat K) (sel starts : ℕ → ℕ → ℕ → Bool)
    (hdec : ∀ s l d, Ev.decs s l = some d → P.R.signature.input d = []) :
    FreeSelSmall (Record.evalWithG Cat Ev K (Cat.stdLegS r.program sel starts) r).2 := by
  refine freeSelSmall_of_leavesOut ?_
  have hid : ∀ p, FreeSelSmall (.identity p : CExpr P.R.signature) := fun _ => trivial
  have hleg : ∀ i j o a, LeavesOut (fun _ => true) FreeSelSmall FreeSelSmall
      (Cat.stdLegS r.program sel starts i j o a) := by
    intro i j o a
    unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
    split_ifs
    · show FreeSelSmall (.select [P.X.letterOf a])
      simp [FreeSelSmall]
    · exact trivial
    · exact trivial
  refine evalWithG_all Cat Ev K _ _ r (hid _) ?_
  intro env i e c he henv hc
  refine evalNode_ofMem Cat Ev K _ _ r (r.exprLegs K) env i e he ?_ ?_ ?_ c hc
  · intro t w c hmem h
    unfold evalIsland at h
    obtain ⟨sg, hsg, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨core, hco, rfl⟩ := Option.map_eq_some_iff.mp h
    refine LeavesOut.tensor (hid _) (LeavesOut.comp (leavesOut_readsAt Cat _ hid hleg r.program i 0 0 _) ?_)
    have hcs := freeSelSmall_islandCore _ (fun l d hd => hdec sg.1 l d hd) hco
    cases core with
    | comp f g => exact LeavesOut.core rfl hcs
    | tensor f g => exact absurd (islandCore_eq _ hco) (by rintro ⟨_, _, h⟩; cases h)
    | _ => exact absurd (islandCore_eq _ hco) (by rintro ⟨_, _, h⟩; cases h)
  · intro t s g c h
    unfold evalFixed at h
    obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.mp h
    refine LeavesOut.comp (leavesOut_readsAt Cat _ hid hleg r.program i 0 0 _) (LeavesOut.core rfl ?_)
    exact ⟨trivial, fun hx => by simp [selAfterOcc] at hx⟩
  · intro c hdet hfx hfm h
    exact PlusCatalogue.leavesOut_nodePlus r.program (fun _ => True) hid (fun _ => trivial) (fun _ => trivial)
      (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) _ K (r.exprLegs K)
      env henv (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ => trivial) i e (hcov e he) hdet hfx hfm c h

end Eval

end SymPlGH.Paper.Section14Record
