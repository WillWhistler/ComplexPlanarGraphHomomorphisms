module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvContentStep

/-!
# The unshaded bigon on records: the contents of all faces after the visit (proof of Theorem 14.10)

The record after the visit (`WBVisitKeys.visitRecord`) processes the faces one after the other. When the record before
the contents (`WBVisitKeys.visitBase`) keeps the invariants of the expressions and reads every content along its old
reading, the record after the visit keeps them and reads every content along its new reading
(`visitRecord_contents`), with five expression nodes for each rotation and two for each cup, and at most one program
node for each rotation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

/-- The expression nodes the content of the face `fi` takes. -/
def faceExprs (fi : ℕ) : ℕ :=
  5 * (V.stepItems r fi).length + 2 * (V.stepCups r fi).length + (if V.stepWraps r fi then 5 else 0)

/-- The program nodes the content of the face `fi` takes, at most. -/
def faceProg (fi : ℕ) : ℕ := (V.stepItems r fi).length + (if V.stepWraps r fi then 1 else 0)

/-- **The facts of one face that its content step rests on**, on the program of the record before the visit. -/
structure FaceFacts (W : RItem → Word) (fi : ℕ) : Prop where
  reading : V.ReadingSpot r fi
  items : ∀ x ∈ (Record.faceReading (faceAt r fi)).take (V.shift r (V.faceCups r (faceAt r fi))
      (Record.faceReading (faceAt r fi)) (Record.faceReading (V.faceAfter r (faceAt r fi)))),
    (r.itemOf x).InProgram r.program ∧ (r.itemOf x).word r.program = W x
  cupSides : ∀ c ∈ V.faceCups r (faceAt r fi), ∀ c' ∈ V.faceCups r (faceAt r fi), c.2.ks ≠ c'.1.ks
  leave : ∀ c ∈ V.faceCups r (faceAt r fi), ∀ a ∈ Record.faceReading (V.faceAfter r (faceAt r fi)),
    a.ks = c.1.ks → W a = r.program.word V.PQ
  enter : ∀ c ∈ V.faceCups r (faceAt r fi), ∀ a ∈ Record.faceReading (V.faceAfter r (faceAt r fi)),
    a.ks = c.2.ks → W a = WordNode.dualWord (r.program.word V.PQ)
  unrename : ∀ x ∈ Record.faceReading (V.faceAfter r (faceAt r fi)),
    V.unrename r x ∈ Record.faceReading (faceAt r fi) → W (V.unrename r x) = W x

/-- **The contents of all faces after the visit.** -/
theorem visitRecord_contents (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {W : RItem → Word}
    (hlen : ∀ a, (W a).length = (r.program.word a.node).length)
    (hP : V.PQ < r.program.length) (hF : ∀ fi < r.faces.length, V.FaceFacts r W fi)
    (h₀ : (V.visitBase r).GState K Kt letters bank Gen)
    (hO : ∀ fi < r.faces.length, (V.visitBase r).FaceAt K fi (Record.faceReading (faceAt r fi)) W) :
    (V.visitRecord r ops).GState K Kt letters bank Gen ∧
      (∀ fi < r.faces.length, (V.visitRecord r ops).FaceAt K fi (Record.faceReading (V.faceAfter r (faceAt r fi))) W) ∧
      (V.visitRecord r ops).exprs.length = r.exprs.length + ((List.range r.faces.length).map (V.faceExprs r)).sum ∧
      (∃ more : WordProgram, more.length ≤ ((List.range r.faces.length).map (V.faceProg r)).sum ∧
        (V.visitRecord r ops).program = r.program ++ more) := by
  set n := r.faces.length with hn
  set step := fun s fi => V.contentStep (K := K) r ops fi s with hstep
  have key : ∀ i ≤ n, ((List.range i).foldl step (V.visitBase r)).GState K Kt letters bank Gen ∧
      ((List.range i).foldl step (V.visitBase r)).faces.length = n ∧
      (∀ fj < i, ((List.range i).foldl step (V.visitBase r)).FaceAt K fj
        (Record.faceReading (V.faceAfter r (faceAt r fj))) W) ∧
      (∀ fj, i ≤ fj → fj < n → ((List.range i).foldl step (V.visitBase r)).FaceAt K fj
        (Record.faceReading (faceAt r fj)) W) ∧
      ((List.range i).foldl step (V.visitBase r)).exprs.length =
        r.exprs.length + ((List.range i).map (V.faceExprs r)).sum ∧
      (∃ more : WordProgram, more.length ≤ ((List.range i).map (V.faceProg r)).sum ∧
        ((List.range i).foldl step (V.visitBase r)).program = r.program ++ more) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨h₀, by simp [hn], fun fj h => by omega, fun fj _ h => hO fj h, by simp, ⟨[], by simp, by simp⟩⟩
    | succ i ih =>
      intro hi
      obtain ⟨g, hl, hdone, htodo, hex, ⟨more, hmore, hprog⟩⟩ := ih (by omega)
      set s := (List.range i).foldl step (V.visitBase r) with hs
      have hfold : (List.range (i + 1)).foldl step (V.visitBase r) = V.contentStep (K := K) r ops i s := by
        rw [List.range_succ, List.foldl_append]; rfl
      rw [hfold]
      have hfi : i < s.faces.length := by rw [hl]; omega
      have Fi := hF i (by omega)
      have hPs : V.PQ < s.program.length := by rw [hprog, List.length_append]; omega
      have hwP : s.program.word V.PQ = r.program.word V.PQ := by rw [hprog]; exact WordProgram.word_append _ _ hP
      obtain ⟨g', f', st, hex', ⟨more', hmore', hprog'⟩⟩ := contentStep_faceAt r V hK hdim PL ops hrot M hbl g hfi
        (htodo i le_rfl (by omega)) Fi.reading
        (fun x hx => by
          obtain ⟨a, b⟩ := Fi.items x hx
          rw [hprog]; exact ⟨a.append more, by rw [Item.word_append _ _ _ a]; exact b⟩)
        Fi.unrename hlen Fi.cupSides hPs (fun c hc a ha e => by rw [hwP]; exact Fi.leave c hc a ha e)
        (fun c hc a ha e => by rw [hwP]; exact Fi.enter c hc a ha e)
      have hl' : (V.contentStep (K := K) r ops i s).faces.length = n := by rw [st.faces]; simpa using hl
      refine ⟨g', hl', fun fj hfj => ?_, fun fj h₁ h₂ => ?_, ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hfj with hfj | rfl
        · exact Record.FaceAt.frame g g' st.ext hfi st.faces st.forms (by omega) (by rw [hl]; omega)
            (hdone fj hfj)
        · exact f'
      · exact Record.FaceAt.frame g g' st.ext hfi st.faces st.forms (by omega) (by rw [hl]; omega)
          (htodo fj (by omega) h₂)
      · rw [hex', hex, List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, faceExprs]
        omega
      · refine ⟨more ++ more', ?_, by rw [hprog', hprog, List.append_assoc]⟩
        rw [List.length_append, List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, faceProg]
        omega
  obtain ⟨g, -, hdone, -, hex, hprog⟩ := key n le_rfl
  exact ⟨g, hdone, hex, hprog⟩

end WBVisitKeys

end SymPlGH.Paper.Section14Record
