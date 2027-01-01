module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvCups

/-!
# The unshaded bigon on records: the content of one face after the visit (proof of Theorem 14.10, `The diagram`)

The content of a face read along its old reading `O` becomes, after its step of the visit (`WBVisitKeys.contentStep`),
the content read along its new reading `N` (`contentStep_faceAt`): the rotations by the items before the shift read it
along `O` rotated, which is the new reading without the cups once the two sides of `κQ` are named back; the cups
placed at their positions read it along the new reading started at its last item when a cup wraps; and the rotation
back by the leaving side of the wrapping cup reads it along `N`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

namespace Record.FaceAt

variable {W : RItem → Word}

/-- **A reading with the same words reads the same items.** -/
theorem congr_reading {s : Record} {fi : ℕ} {L L' : List RItem} (h : s.FaceAt K fi L W)
    (hL : List.Forall₂ (fun a b => W a = W b) L L') : s.FaceAt K fi L' W := by
  obtain ⟨fm, hfo, S, G, hc, hm, hF, hG⟩ := h
  refine ⟨fm, hfo, S, G, hc, hm, ?_, hG⟩
  clear hc hm hG hfo
  induction hL generalizing G with
  | nil => cases hF; exact .nil
  | cons hab _ ih =>
    cases hF with
    | cons h₁ h₂ => exact .cons (h₁.trans hab) (ih _ h₂)

end Record.FaceAt

theorem forall₂_words_map {W : RItem → Word} (f : RItem → RItem) :
    ∀ (L : List RItem), (∀ a ∈ L, W (f a) = W a) → List.Forall₂ (fun a b => W a = W b) (L.map f) L
  | [], _ => .nil
  | a :: L, hf => .cons (hf a List.mem_cons_self) (forall₂_words_map f L fun b hb => hf b (List.mem_cons_of_mem _ hb))

theorem forall₂_refl_words {W : RItem → Word} : ∀ (L : List RItem), List.Forall₂ (fun a b => W a = W b) L L
  | [] => .nil
  | a :: L => .cons rfl (forall₂_refl_words L)

theorem forall₂_symm_words {W : RItem → Word} : ∀ {L L' : List RItem},
    List.Forall₂ (fun a b => W a = W b) L L' → List.Forall₂ (fun a b => W a = W b) L' L
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hr => .cons h.symm (forall₂_symm_words hr)

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

/-- **The content of one face after the visit is read along the new reading.** -/
theorem contentStep_faceAt (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {W : RItem → Word} {fi : ℕ} {s : Record}
    (hg : s.GState K Kt letters bank Gen) (hfi : fi < s.faces.length)
    (h : s.FaceAt K fi (Record.faceReading (faceAt r fi)) W) (hread : V.ReadingSpot r fi)
    (hitems : ∀ x ∈ (Record.faceReading (faceAt r fi)).take (V.shift r (V.faceCups r (faceAt r fi))
        (Record.faceReading (faceAt r fi)) (Record.faceReading (V.faceAfter r (faceAt r fi)))),
      (r.itemOf x).InProgram s.program ∧ (r.itemOf x).word s.program = W x)
    (hun : ∀ x ∈ Record.faceReading (V.faceAfter r (faceAt r fi)),
      V.unrename r x ∈ Record.faceReading (faceAt r fi) → W (V.unrename r x) = W x)
    (hlen : ∀ a, (W a).length = (r.program.word a.node).length)
    (hnc : ∀ c ∈ V.faceCups r (faceAt r fi), ∀ c' ∈ V.faceCups r (faceAt r fi), c.2.ks ≠ c'.1.ks)
    (hP : V.PQ < s.program.length)
    (hw₁ : ∀ c ∈ V.faceCups r (faceAt r fi), ∀ a ∈ Record.faceReading (V.faceAfter r (faceAt r fi)),
      a.ks = c.1.ks → W a = s.program.word V.PQ)
    (hw₂ : ∀ c ∈ V.faceCups r (faceAt r fi), ∀ a ∈ Record.faceReading (V.faceAfter r (faceAt r fi)),
      a.ks = c.2.ks → W a = WordNode.dualWord (s.program.word V.PQ)) :
    (V.contentStep (K := K) r ops fi s).GState K Kt letters bank Gen ∧
      (V.contentStep (K := K) r ops fi s).FaceAt K fi (Record.faceReading (V.faceAfter r (faceAt r fi))) W ∧
      s.FaceStep (V.contentStep (K := K) r ops fi s) fi ∧
      (V.contentStep (K := K) r ops fi s).exprs.length = s.exprs.length + 5 * (V.stepItems r fi).length +
        2 * (V.stepCups r fi).length + (if V.stepWraps r fi then 5 else 0) ∧
      (∃ more : WordProgram, more.length ≤ (V.stepItems r fi).length + (if V.stepWraps r fi then 1 else 0) ∧
        (V.contentStep (K := K) r ops fi s).program = s.program ++ more) := by
  set O := Record.faceReading (faceAt r fi) with hO
  set N := Record.faceReading (V.faceAfter r (faceAt r fi)) with hN
  set C := V.faceCups r (faceAt r fi) with hC
  set k := V.shift r C O N with hk
  have hkO : k ≤ O.length := by
    rw [hk]; unfold shift
    split
    · exact Nat.zero_le _
    · exact List.findIdx_le_length
  -- the rotations
  have hits : List.Forall₂ (fun x it => it.InProgram s.program ∧ (∀ a, it = .wire a → a.1 ∈ letters) ∧
      it.word s.program = W x) (O.take k) ((O.take k).map r.itemOf) := by
    have : ∀ (l : List RItem), (∀ x ∈ l, (r.itemOf x).InProgram s.program ∧ (r.itemOf x).word s.program = W x) →
        List.Forall₂ (fun x it => it.InProgram s.program ∧ (∀ a, it = .wire a → a.1 ∈ letters) ∧
          it.word s.program = W x) l (l.map r.itemOf) := by
      intro l hl
      induction l with
      | nil => exact .nil
      | cons x l ih =>
        obtain ⟨h₁, h₂⟩ := hl x List.mem_cons_self
        exact .cons ⟨h₁, fun a e => by revert e; unfold Record.itemOf; split <;> simp, h₂⟩ (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
    exact this _ hitems
  have h₀ : s.FaceAt K fi (O.take k ++ O.drop k) W := by rw [List.take_append_drop]; exact h
  obtain ⟨g₁, f₁, l₁, ⟨more₁, hm₁, hp₁⟩, st₁⟩ := Record.FaceAt.rotItems hK hdim PL ops hrot M hbl (O.take k)
    ((O.take k).map r.itemOf) s (O.drop k) hg hfi h₀ hits
  set s₁ := Record.rotItems ops fi ((O.take k).map r.itemOf) s with hs₁
  have hfi₁ : fi < s₁.faces.length := by rw [st₁.faces]; simpa using hfi
  -- the reading without the cups
  set N' := startReading C N with hN'
  have hrot' : O.drop k ++ O.take k = (N'.filter fun it => !inCups C it).map (V.unrename r) := by
    rw [hread.1, List.rotate_eq_drop_append_take hkO]
  have f₁' : s₁.FaceAt K fi ([] ++ N'.filter fun it => !inCups C it) W := by
    rw [List.nil_append]
    refine Record.FaceAt.congr_reading f₁ ?_
    rw [hrot']
    have hmemN : ∀ a ∈ N', a ∈ N := by
      intro a ha; rw [hN'] at ha; unfold startReading at ha
      split at ha
      · exact (List.mem_rotate).mp ha
      · exact ha
    refine forall₂_words_map _ _ fun a ha => hun a (hmemN a (List.mem_of_mem_filter ha)) ?_
    have : V.unrename r a ∈ (N'.filter fun it => !inCups C it).map (V.unrename r) := List.mem_map_of_mem ha
    rw [← hrot'] at this
    rcases List.mem_append.mp this with h' | h'
    · exact List.mem_of_mem_drop h'
    · exact List.mem_of_mem_take h'
  -- the cups
  have hmemN' : ∀ a ∈ N', a ∈ N := by
    intro a ha; rw [hN'] at ha; unfold startReading at ha
    split at ha
    · exact (List.mem_rotate).mp ha
    · exact ha
  have hP₁ : V.PQ < s₁.program.length := by rw [hp₁, List.length_append]; omega
  have hwP : s₁.program.word V.PQ = s.program.word V.PQ := by rw [hp₁]; exact WordProgram.word_append _ _ hP
  obtain ⟨g₂, f₂, l₂, p₂, st₂⟩ := Record.FaceAt.cupsAt (len := fun it => (r.program.word it.node).length) hdim PL M
    hlen hnc N' hread.2 [] s₁ g₁ hfi₁ hP₁ (fun c hc a ha e => by rw [hwP]; exact hw₁ c hc a (hmemN' a ha) e)
    (fun c hc a ha e => by rw [hwP]; exact hw₂ c hc a (hmemN' a ha) e) f₁'
  simp only [List.map_nil, List.sum_nil, List.nil_append] at g₂ f₂ l₂ p₂ st₂
  rw [← cupPositions_eq] at g₂ f₂ l₂ p₂ st₂
  set s₂ := Record.cupsAt V.PQ fi (cupPositions r C N') s₁ with hs₂
  have hfi₂ : fi < s₂.faces.length := by rw [st₂.faces]; simpa using hfi₁
  have hlt₁ : ∀ h ∈ s₁.forms, h.node < s₁.exprs.length := fun h hh => (g₁.below.forms h hh).1
  have hlt : ∀ h ∈ s.forms, h.node < s.exprs.length := fun h hh => (hg.below.forms h hh).1
  have st₁₂ := st₁.trans hfi hlt st₂
  rw [contentStep_eq]
  have hstep : stepItems r V fi = (O.take k).map r.itemOf := rfl
  have hcups : stepCups r V fi = cupPositions r C N' := rfl
  have hwr : stepWraps r V fi = wraps C N := rfl
  rw [hstep, hcups, hwr]
  by_cases hw : wraps C N = true
  · rw [if_pos hw]
    simp only [hw, ↓reduceIte]
    have hN'e : N' = N.rotate (N.length - 1) := by rw [hN']; unfold startReading; rw [if_pos hw]
    -- the new reading has a last item, the leaving side of a cup
    obtain ⟨c, hc, hcw⟩ := List.any_eq_true.mp hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hcw
    obtain ⟨hl, -⟩ := hcw
    obtain ⟨last, hlast⟩ : ∃ last, N.getLast? = some last := by
      cases h' : N.getLast? with
      | none => rw [h'] at hl; simp at hl
      | some x => exact ⟨x, rfl⟩
    rw [hlast] at hl
    simp only [Option.map_some, Option.some.injEq] at hl
    obtain ⟨init, hNe⟩ : ∃ init, N = init ++ [last] := List.getLast?_eq_some_iff.mp hlast
    rw [hNe]
    rw [hNe] at hN'e
    have hrr : (init ++ [last]).rotate ((init ++ [last]).length - 1) = last :: init := by
      rw [List.rotate_eq_drop_append_take (by simp)]
      simp
    rw [hN'e, hrr] at f₂
    have hwl : (Item.node V.PQ false).word s₂.program = W last := by
      have hw' := hw₁ c hc last (by rw [hNe]; simp) hl
      show s₂.program.word V.PQ = W last
      rw [hw', p₂, hwP]
    obtain ⟨g₃, f₃, l₃, ⟨more₃, hm₃, hp₃⟩, st₃⟩ := Record.FaceAt.rotItems hK hdim PL ops hrot M hbl [last] [.node V.PQ false] s₂ init
      g₂ hfi₂ (by simpa using f₂) (.cons ⟨(by show V.PQ < s₂.program.length; rw [p₂]; exact hP₁),
        (fun a e => by cases e), hwl⟩ .nil)
    refine ⟨g₃, f₃, st₁₂.trans hfi hlt st₃, by rw [l₃, l₂, l₁, List.length_singleton],
      ⟨more₁ ++ more₃, by rw [List.length_append]; rw [List.length_singleton] at hm₃; omega,
        by rw [hp₃, p₂, hp₁, List.append_assoc]⟩⟩
  · rw [if_neg hw]
    have hN'e : N' = N := by rw [hN']; unfold startReading; rw [if_neg hw]
    rw [hN'e] at f₂
    simp only [hw, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ⟨g₂, f₂, st₁₂, by rw [l₂, l₁], ⟨more₁, hm₁, by rw [p₂, hp₁]⟩⟩

end WBVisitKeys

end SymPlGH.Paper.Section14Record
