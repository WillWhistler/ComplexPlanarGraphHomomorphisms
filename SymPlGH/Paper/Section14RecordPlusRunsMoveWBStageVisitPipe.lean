module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitFold
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvStage

/-!
# The records of the visit after each face (Lemma 14.40)

The record of the visit of the unshaded bigon (Theorem 14.10, `The diagram`) after the first `k` faces
(`WBVisitKeys.visitPipe`) keeps the invariants of the expressions and reads every later content along its old
reading (`WBVisitKeys.visitPipe_faceAt`), as in the proof that the visit keeps the invariants between the stages
(`WBVisitKeys.visitRecord_contents`). So the content of the face `k` has its stored form there, the nodes of the forms
lie below the expressions, the program extends the program before the visit, and the record after the visit extends
it (`WBVisitKeys.visitPipe_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys}

/-- **The record of the visit after the first `k` faces reads every later content along its old reading.** -/
theorem visitPipe_faceAt (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hs : VisitSpot r V)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) :
    ∀ k ≤ r.faces.length,
      (V.visitPipe r ops k).GState K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f) ∧
      (V.visitPipe r ops k).faces.length = r.faces.length ∧
      (∀ fj, k ≤ fj → fj < r.faces.length →
        (V.visitPipe r ops k).FaceAt K fj (Record.faceReading (faceAt r fj)) (V.visitBase r).itemWord) ∧
      ∃ more : WordProgram, (V.visitPipe r ops k).program = r.program ++ more := by
  have hP := hs.PQ_lt
  have hlen : ∀ a, ((V.visitBase r).itemWord a).length = (r.program.word a.node).length :=
    fun a => Record.FaceW.itemWord_length' _ a
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨visitBase_gstate hS hF hK, by simp [visitPipe, visitBase], fun fj _ h => visitBase_faceAt hs hS hF h,
      ⟨[], by simp [visitPipe, visitBase]⟩⟩
  | succ i ih =>
    intro hi
    obtain ⟨g, hl, htodo, ⟨more, hprog⟩⟩ := ih (by omega)
    set s := V.visitPipe r ops i with hs'
    rw [visitPipe_succ]
    have hfi : i < s.faces.length := by rw [hl]; omega
    have Fi := faceFacts hs hS (show i < r.faces.length by omega)
    have hPs : V.PQ < s.program.length := by rw [hprog, List.length_append]; omega
    have hwP : s.program.word V.PQ = r.program.word V.PQ := by rw [hprog]; exact WordProgram.word_append _ _ hP
    obtain ⟨g', -, st, -, ⟨more', -, hprog'⟩⟩ := contentStep_faceAt r V hK hdim PL ops hrot M hbl g hfi
      (htodo i le_rfl (by omega)) Fi.reading
      (fun x hx => by
        obtain ⟨a, b⟩ := Fi.items x hx
        rw [hprog]; exact ⟨a.append more, by rw [Item.word_append _ _ _ a]; exact b⟩)
      Fi.unrename hlen Fi.cupSides hPs (fun c hc a ha e => by rw [hwP]; exact Fi.leave c hc a ha e)
      (fun c hc a ha e => by rw [hwP]; exact Fi.enter c hc a ha e)
    refine ⟨g', by rw [st.faces]; simpa using hl, fun fj h₁ h₂ => ?_, ⟨more ++ more', by rw [hprog', hprog,
      List.append_assoc]⟩⟩
    exact Record.FaceAt.frame g g' st.ext hfi st.faces st.forms (by omega) (by rw [hl]; omega) (htodo fj (by omega) h₂)

/-- **The facts of the records of the visit after each face** that the row rests on. -/
theorem visitPipe_facts (Cat : PlusCatalogue P) (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hs : VisitSpot r V)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) :
    (∀ k < r.faces.length, (V.visitPipe r ops k).Found k) ∧
    (∀ k ≤ r.faces.length, ∀ h ∈ (V.visitPipe r ops k).forms, h.node < (V.visitPipe r ops k).exprs.length) ∧
    (∀ k ≤ r.faces.length, (V.visitPipe r ops k).faces.length = r.faces.length) ∧
    (∀ k ≤ r.faces.length, ∃ more, (V.visitPipe r ops k).program = r.program ++ more) ∧
    (∀ k ≤ r.faces.length, (V.visitPipe r ops k).Extends (V.visitRecord r ops)) := by
  have H := visitPipe_faceAt (letters := letters) hS hF hs hK hdim PL M hbl ops hrot
  have hn : ∀ k ≤ r.faces.length, ∀ h ∈ (V.visitPipe r ops k).forms, h.node < (V.visitPipe r ops k).exprs.length :=
    fun k hk h hh => ((H k hk).1.below.forms h hh).1
  refine ⟨fun k hk => ?_, hn, fun k hk => (H k hk).2.1, fun k hk => (H k hk).2.2.2, fun k hk => ?_⟩
  · obtain ⟨fm, hfo, -⟩ := (H k hk.le).2.2.1 k le_rfl hk
    unfold Record.Found; rw [hfo]; rfl
  · have hR : V.visitRecord r ops = V.visitPipe r ops r.faces.length := rfl
    rw [hR]
    have key : ∀ d, k + d ≤ r.faces.length → (V.visitPipe r ops k).Extends (V.visitPipe r ops (k + d)) := by
      intro d
      induction d with
      | zero => intro _; exact Record.extends_refl_mg _
      | succ d ih =>
        intro hd
        refine (ih (by omega)).trans_mg ?_
        rw [show k + (d + 1) = (k + d) + 1 by omega, visitPipe_succ]
        exact (Record.FaceStepE.contentStep (Cat := Cat) (K := K) ops r V (k + d) (hn (k + d) (by omega))).ext
    have := key (r.faces.length - k) (by omega)
    rwa [show k + (r.faces.length - k) = r.faces.length by omega] at this

end WBVisitKeys

end SymPlGH.Paper.Section14Record
