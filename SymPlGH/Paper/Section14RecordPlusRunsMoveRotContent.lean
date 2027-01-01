module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupSub
public import SymPlGH.Paper.Section14RecordPlusRunsTgtCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTargets
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlots
public import SymPlGH.Paper.Section14RecordPlusDecoRunOccurs

/-!
# A content rotated in its face (Lemma 14.39(d): a rotation)

A rotation of the content of the face `fi` writes the expansion of the new content as the rotation `rotE` of the old
one by the ports `Y` of its first items, the rest `C`, and reads the face from the first item after `Y`
(`Record.RotContent`): the program, the trees and the other faces stay, the reading of the face is rotated by the
letters of `Y`, and the legs of the local tensors stay. The letters of the new content go back to the old content
(`PlusCatalogue.rotBack`), those of the old content forward to their place in the rotation (`shiftL`); every other
letter stays (`Record.rotBackW`, `Record.rotFwdW`). Under these maps the joins of either diagram go into runs of the
other (`Record.RotContent.join_back`, `Record.RotContent.join_fwd`), every letter lies on the run of the image of its
image (`Record.RotContent.linked_fwd_back`), the ends correspond (`Record.RotContent.wend_fwd`,
`Record.RotContent.wend_back`), and so do the auxiliary ends and the starts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **A content rotated in its face**, from `s` to `V` (see the head of the file). -/
structure Record.RotContent (s V : Record) (fi : ℕ) (Y C : List (ℕ × Bool)) : Prop where
  prog : V.program = s.program
  crossings : Record.crossingItems V = Record.crossingItems s
  readouts : Record.readoutItems V = Record.readoutItems s
  invs : Record.crossingInvs V = Record.crossingInvs s
  len : V.faces.length = s.faces.length
  hfi : fi < s.faces.length
  tagO : ∀ f, f ≠ fi → Record.nodeTagged Cat K V (Record.faceContent V f) = Record.nodeTagged Cat K s (Record.faceContent s f)
  slotsO : ∀ f, f ≠ fi → Record.readingSlots Cat V f = Record.readingSlots Cat s f
  tagW : Record.nodeTagged Cat K V (Record.faceContent V fi) = Cat.rotE s.program (Record.nodeTagged Cat K s (Record.faceContent s fi)) Y C
  slotsW : Record.readingSlots Cat V fi = (Record.readingSlots Cat s fi).rotate (Cat.pLen s.program Y)
  src : runSrc (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s fi)) 0 = []
  tgtLen : (tgtL (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s fi)) 0).length =
    Cat.pLen s.program Y + Cat.pLen s.program C
  leaf : Record.markerLeaf Cat V = Record.markerLeaf Cat s
  starts : Record.runStarts Cat K V = Record.runStarts Cat K s
  aux : Record.markerAux Cat K V = Record.markerAux Cat K s
  shared : ∀ q < s.program.length, Record.SharedLeaf K V q ↔ Record.SharedLeaf K s q
  cover : Record.SlotOcc Cat K s (Y ++ C) (Record.readingSlots Cat s fi)
    ((tgtL (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s fi)) 0).map (WPos.content fi))
  tgtCov : ∀ q < s.program.length,
    TgtCover Cat s.program (Record.nodeTagged Cat K s (Record.faceContent s fi)) (Y ++ C) (Cat.flatAddr s.program q)
  keyed : ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ, (Record.readingSlots Cat s fi)[j]? = some (κ, c, k) → j = b + k

/-- **The letters of the rotated diagram, back**: a letter of the rotated content to the letter of the old content
that it goes back to, every other letter to itself. -/
def Record.rotBackW (s : Record) (fi : ℕ) (Y C : List (ℕ × Bool)) : WPos → WPos
  | .content f u => if f = fi then .content fi (Cat.rotBack s.program (Record.nodeTagged Cat K s (Record.faceContent s fi)) Y C u)
      else .content f u
  | .side κ c k => .side κ c k

/-- **The letters of the old diagram, forward**: a letter of the old content to its place in the rotation, every
other letter to itself. -/
def Record.rotFwdW (s : Record) (fi : ℕ) (Y : List (ℕ × Bool)) : WPos → WPos
  | .content f w => if f = fi then .content fi (shiftL (Cat.rotD s.program Y) w) else .content f w
  | .side κ c k => .side κ c k

@[simp] theorem Record.rotBackW_self (s : Record) (fi : ℕ) (Y C : List (ℕ × Bool)) (u : ℕ × ℕ) :
    Record.rotBackW Cat K s fi Y C (.content fi u) =
      .content fi (Cat.rotBack s.program (Record.nodeTagged Cat K s (Record.faceContent s fi)) Y C u) := by
  simp [Record.rotBackW]

@[simp] theorem Record.rotFwdW_self (s : Record) (fi : ℕ) (Y : List (ℕ × Bool)) (w : ℕ × ℕ) :
    Record.rotFwdW Cat s fi Y (.content fi w) = .content fi (shiftL (Cat.rotD s.program Y) w) := by
  simp [Record.rotFwdW]

theorem rotate_back_idx_lt {n : ℕ} (k m : ℕ) (hm : m < n) : ((m + (n - k % n)) % n + k) % n = m := by
  have hpos : 0 < n := by omega
  rw [Nat.mod_add_mod]
  have ha : k % n < n := Nat.mod_lt _ hpos
  have hk := Nat.mod_add_div k n
  have e : m + (n - k % n) + k = m + n * (k / n + 1) := by
    rw [Nat.mul_succ]; omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

/-- A run of the content of a face is a run of the diagram. -/
theorem linkedAt_wLinked {r : Record} {f : ℕ} (hf : f < r.faces.length) {u v : ℕ × ℕ}
    (h : LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0 u v) :
    Record.WLinked Cat K r (.content f u) (.content f v) := by
  induction h with
  | rel a b hab => exact Relation.EqvGen.rel _ _ ⟨rfl, hf, hab⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

section Rot

variable {Cat K} {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)} (h : Record.RotContent Cat K s V fi Y C)
include h

theorem Record.RotContent.itemLen : Record.itemLen Cat V = Record.itemLen Cat s := by
  funext q; unfold Record.itemLen; rw [h.prog]

theorem Record.RotContent.readoutPairs : Record.readoutPairs Cat V = Record.readoutPairs Cat s := by
  funext p d off
  induction d generalizing p off with
  | zero => rfl
  | succ d ih =>
    simp only [Record.readoutPairs, h.prog, h.itemLen, ih]

theorem Record.RotContent.sideDual : Record.sideDual V = Record.sideDual s := by
  funext κ c; unfold Record.sideDual; rw [h.invs]

theorem Record.RotContent.slotLen : (Record.readingSlots Cat s fi).length = Cat.pLen s.program Y + Cat.pLen s.program C := by
  rw [h.cover.1, pLen_append]

theorem Record.RotContent.face_lt {f : ℕ} : f < V.faces.length ↔ f < s.faces.length := by rw [h.len]

/-- The place in the rotated target of a place of the old one. -/
theorem Record.RotContent.tgt_back {j : ℕ} {x : ℕ × ℕ} {b : Bool}
    (hj : (runTgt (Cat.plusProgram s.program) (Cat.rotE s.program (Record.nodeTagged Cat K s (Record.faceContent s fi)) Y C) 0)[j]? = some (x, b)) :
    j < Cat.pLen s.program Y + Cat.pLen s.program C ∧ ∃ b',
      (runTgt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s fi)) 0)[(j + Cat.pLen s.program Y) %
          (Cat.pLen s.program Y + Cat.pLen s.program C)]? =
        some (Cat.rotBack s.program (Record.nodeTagged Cat K s (Record.faceContent s fi)) Y C x, b') := by
  set m := Cat.pLen s.program Y + Cat.pLen s.program C
  have hjt : (tgtL (Cat.plusProgram s.program) (Cat.rotE s.program (Record.nodeTagged Cat K s (Record.faceContent s fi)) Y C) 0)[j]? = some x := by
    simp only [tgtL, List.getElem?_map, hj, Option.map_some]
  have hlen : (tgtL (Cat.plusProgram s.program) (Cat.rotE s.program (Record.nodeTagged Cat K s (Record.faceContent s fi)) Y C) 0).length = m := by
    rw [tgtL_rotE, length_tgtL_idPorts', pLen_append]; omega
  have hjm : j < m := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hjt).1
  refine ⟨hjm, ?_⟩
  have hb := rotBack_tgt Cat s.program j x hjt
  have hlt : (j + Cat.pLen s.program Y) % m < (runTgt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s fi)) 0).length := by
    rw [← length_tgtL, h.tgtLen]; exact Nat.mod_lt _ (by omega)
  obtain ⟨⟨y, b'⟩, hy⟩ : ∃ yb, (runTgt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s fi)) 0)[(j + Cat.pLen s.program Y) % m]? = some yb :=
    ⟨_, List.getElem?_eq_getElem hlt⟩
  refine ⟨b', ?_⟩
  rw [hy, hb]
  have : (tgtL (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s fi)) 0)[(j + Cat.pLen s.program Y) % m]? = some y := by
    simp only [tgtL, List.getElem?_map, hy, Option.map_some]
  rw [List.getD_eq_getElem?_getD, this]
  rfl

/-- **A join of the rotated diagram goes back into a run of the old one.** -/
theorem Record.RotContent.join_back (a b : WPos) (hj : Record.WJoin Cat K V a b) :
    Record.WLinked Cat K s (Record.rotBackW Cat K s fi Y C a) (Record.rotBackW Cat K s fi Y C b) := by
  cases a with
  | content f x =>
    cases b with
    | content f' y =>
      obtain ⟨rfl, hf, φ, hφ⟩ := hj
      rw [h.face_lt] at hf
      by_cases hfi : f = fi
      · subst hfi
        simp only [Record.rotBackW_self]
        have hφ' : RunJoins (Cat.plusProgram s.program) (Cat.rotE s.program (Record.nodeTagged Cat K s (Record.faceContent s f)) Y C) 0 x y φ := by
          rw [← h.tagW, ← h.prog]; exact hφ
        exact linkedAt_wLinked Cat K hf (rotBack_join Cat s.program h.src h.tgtLen x y ⟨φ, hφ'⟩)
      · simp only [Record.rotBackW, if_neg hfi]
        refine Relation.EqvGen.rel _ _ ⟨rfl, hf, φ, ?_⟩
        rw [← h.tagO f hfi, ← h.prog]; exact hφ
    | side κ c k =>
      obtain ⟨hf, j, b, ht, hs⟩ := hj
      rw [h.face_lt] at hf
      by_cases hfi : f = fi
      · subst hfi
        simp only [Record.rotBackW_self]
        rw [h.tagW, h.prog] at ht
        rw [h.slotsW] at hs
        obtain ⟨hjm, b', hb'⟩ := h.tgt_back ht
        rw [List.getElem?_rotate (by rw [h.slotLen]; exact hjm), h.slotLen] at hs
        exact Relation.EqvGen.rel _ _ ⟨hf, _, b', hb', hs⟩
      · simp only [Record.rotBackW, if_neg hfi]
        refine Relation.EqvGen.rel _ _ ⟨hf, j, b, ?_, ?_⟩
        · rw [← h.tagO f hfi, ← h.prog]; exact ht
        · rw [← h.slotsO f hfi]; exact hs
  | side κ c k =>
    cases b with
    | content f y => exact absurd hj id
    | side κ' c' k' =>
      simp only [Record.rotBackW]
      refine Relation.EqvGen.rel _ _ ?_
      simp only [Record.WJoin, h.crossings, h.readouts, h.itemLen, h.readoutPairs] at hj ⊢
      exact hj

/-- **A join of the old diagram goes forward into a run of the rotated one.** -/
theorem Record.RotContent.join_fwd (a b : WPos) (hj : Record.WJoin Cat K s a b) :
    Record.WLinked Cat K V (Record.rotFwdW Cat s fi Y a) (Record.rotFwdW Cat s fi Y b) := by
  have hfV : fi < V.faces.length := by rw [h.len]; exact h.hfi
  cases a with
  | content f x =>
    cases b with
    | content f' y =>
      obtain ⟨rfl, hf, φ, hφ⟩ := hj
      by_cases hfi : f = fi
      · subst hfi
        simp only [Record.rotFwdW_self]
        have := rotE_join_of Cat s.program (Y := Y) (C := C) x y ⟨φ, hφ⟩
        refine linkedAt_wLinked Cat K hfV (Relation.EqvGen.rel _ _ ?_)
        rw [h.tagW, h.prog]; exact this
      · simp only [Record.rotFwdW, if_neg hfi]
        refine Relation.EqvGen.rel _ _ ⟨rfl, by rw [h.len]; exact hf, φ, ?_⟩
        rw [h.tagO f hfi, h.prog]; exact hφ
    | side κ c k =>
      obtain ⟨hf, j, b, ht, hs⟩ := hj
      by_cases hfi : f = fi
      · subst hfi
        simp only [Record.rotFwdW_self]
        set m := Cat.pLen s.program Y + Cat.pLen s.program C
        have hjm : j < m := by
          have e := h.slotLen; have := (List.getElem?_eq_some_iff.mp hs).1; omega
        set j' := (j + (m - Cat.pLen s.program Y % m)) % m
        have hj'm : j' < m := Nat.mod_lt _ (by omega)
        have hidx : (j' + Cat.pLen s.program Y) % m = j := rotate_back_idx_lt _ _ hjm
        have hlen : (runTgt (Cat.plusProgram s.program) (Cat.rotE s.program (Record.nodeTagged Cat K s (Record.faceContent s f)) Y C) 0).length = m := by
          rw [← length_tgtL, tgtL_rotE, length_tgtL_idPorts', pLen_append]; omega
        obtain ⟨⟨u, bu⟩, hu⟩ : ∃ ub, (runTgt (Cat.plusProgram s.program) (Cat.rotE s.program (Record.nodeTagged Cat K s (Record.faceContent s f)) Y C) 0)[j']? = some ub :=
          ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact hj'm)⟩
        obtain ⟨-, b', hb'⟩ := h.tgt_back hu
        rw [hidx, ht, Option.some.injEq, Prod.mk.injEq] at hb'
        have hjoin : Record.WJoin Cat K V (.content f u) (.side κ c k) := by
          refine ⟨hfV, j', bu, ?_, ?_⟩
          · rw [h.tagW, h.prog]; exact hu
          · rw [h.slotsW, List.getElem?_rotate (by rw [h.slotLen]; exact hj'm), h.slotLen, hidx]; exact hs
        have hlet : LetterAt (Cat.plusProgram s.program) (Cat.rotE s.program (Record.nodeTagged Cat K s (Record.faceContent s f)) Y C) 0 u :=
          runTgt_letter _ 0 _ (List.mem_of_getElem? hu)
        have hl := rotBack_linked Cat s.program h.src h.tgtLen u hlet
        rw [← hb'.1] at hl
        have hl' : LinkedAt (Cat.plusProgram V.program) (Record.nodeTagged Cat K V (Record.faceContent V f)) 0 u (shiftL (Cat.rotD s.program Y) x) := by
          rw [h.tagW, h.prog]; exact hl
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (linkedAt_wLinked Cat K hfV hl'))
          (Relation.EqvGen.rel _ _ hjoin)
      · simp only [Record.rotFwdW, if_neg hfi]
        refine Relation.EqvGen.rel _ _ ⟨by rw [h.len]; exact hf, j, b, ?_, ?_⟩
        · rw [h.tagO f hfi, h.prog]; exact ht
        · rw [h.slotsO f hfi]; exact hs
  | side κ c k =>
    cases b with
    | content f y => exact absurd hj id
    | side κ' c' k' =>
      simp only [Record.rotFwdW]
      refine Relation.EqvGen.rel _ _ ?_
      simp only [Record.WJoin, h.crossings, h.readouts, h.itemLen, h.readoutPairs]
      exact hj

/-- **Every letter of the rotated diagram lies on the run of the image of its image.** -/
theorem Record.RotContent.linked_fwd_back (x : WPos)
    (hx : ∀ f u, x = .content f u → Record.WLetter Cat K V x) :
    Record.WLinked Cat K V x (Record.rotFwdW Cat s fi Y (Record.rotBackW Cat K s fi Y C x)) := by
  cases x with
  | content f u =>
    by_cases hfi : f = fi
    · subst hfi
      simp only [Record.rotBackW_self, Record.rotFwdW_self]
      obtain ⟨hf, hu⟩ := hx f u rfl
      have hu' : LetterAt (Cat.plusProgram s.program) (Cat.rotE s.program (Record.nodeTagged Cat K s (Record.faceContent s f)) Y C) 0 u := by
        rw [← h.tagW, ← h.prog]; exact hu
      have hl := rotBack_linked Cat s.program h.src h.tgtLen u hu'
      refine linkedAt_wLinked Cat K hf ?_
      rw [h.tagW, h.prog]; exact hl
    · simp only [Record.rotBackW, Record.rotFwdW, if_neg hfi]; exact Relation.EqvGen.refl _
  | side κ c k => exact Relation.EqvGen.refl _

theorem Record.RotContent.linked_back {x y : WPos} (hxy : Record.WLinked Cat K V x y) :
    Record.WLinked Cat K s (Record.rotBackW Cat K s fi Y C x) (Record.rotBackW Cat K s fi Y C y) := by
  induction hxy with
  | rel a b hab => exact h.join_back a b hab
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem Record.RotContent.linked_fwd {x y : WPos} (hxy : Record.WLinked Cat K s x y) :
    Record.WLinked Cat K V (Record.rotFwdW Cat s fi Y x) (Record.rotFwdW Cat s fi Y y) := by
  induction hxy with
  | rel a b hab => exact h.join_fwd a b hab
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-! ## The markers and the ends -/

theorem Record.RotContent.markersW :
    markers (Record.nodeTagged Cat K V (Record.faceContent V fi)) = (markers (Record.nodeTagged Cat K s (Record.faceContent s fi))).map fun e => (e.1 + Cat.rotD s.program Y, e.2) := by
  rw [h.tagW]; exact markers_rotE Cat s.program _ Y C

theorem Record.RotContent.back_marker {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s fi))) :
    Cat.rotBack s.program (Record.nodeTagged Cat K s (Record.faceContent s fi)) Y C (e.1 + Cat.rotD s.program Y, 0) = (e.1, 0) := by
  have hl := markers_leaf_lt he
  have := rotBack_shift Cat s.program (x := Record.nodeTagged Cat K s (Record.faceContent s fi)) (Y := Y) (C := C) (w := (e.1, 0)) hl
  simpa [shiftL, Nat.add_comm] using this

/-- **The ends of the old diagram go forward to ends of the rotated one.** -/
theorem Record.RotContent.wend_fwd {a : WPos} (ha : Record.WEnd Cat K s a) :
    Record.WEnd Cat K V (Record.rotFwdW Cat s fi Y a) ∧
      Record.rotBackW Cat K s fi Y C (Record.rotFwdW Cat s fi Y a) = a := by
  cases a with
  | content f x =>
    obtain ⟨hf, e, he, rfl⟩ := ha
    by_cases hfi : f = fi
    · subst hfi
      simp only [Record.rotFwdW_self, Record.rotBackW_self]
      refine ⟨⟨by rw [h.len]; exact hf, (e.1 + Cat.rotD s.program Y, e.2), ?_, by simp [shiftL]⟩, ?_⟩
      · rw [h.markersW]; exact List.mem_map.mpr ⟨e, he, rfl⟩
      · rw [show shiftL (Cat.rotD s.program Y) (e.1, 0) = (e.1 + Cat.rotD s.program Y, 0) from rfl, h.back_marker he]
    · simp only [Record.rotFwdW, Record.rotBackW, if_neg hfi]
      refine ⟨⟨by rw [h.len]; exact hf, e, ?_, rfl⟩, trivial⟩
      have e1 : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagO f hfi
      rw [e1]; exact he
  | side κ c k =>
    refine ⟨?_, rfl⟩
    simp only [Record.rotFwdW, Record.WEnd, h.readouts, h.itemLen, h.readoutPairs]
    exact ha

/-- **The ends of the rotated diagram go back to ends of the old one.** -/
theorem Record.RotContent.wend_back {a : WPos} (ha : Record.WEnd Cat K V a) :
    Record.WEnd Cat K s (Record.rotBackW Cat K s fi Y C a) ∧
      Record.rotFwdW Cat s fi Y (Record.rotBackW Cat K s fi Y C a) = a := by
  cases a with
  | content f x =>
    obtain ⟨hf, e', he', rfl⟩ := ha
    rw [h.face_lt] at hf
    by_cases hfi : f = fi
    · subst hfi
      rw [h.markersW] at he'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      simp only [Record.rotFwdW_self, Record.rotBackW_self, h.back_marker he]
      exact ⟨⟨hf, e, he, rfl⟩, by simp [shiftL]⟩
    · simp only [Record.rotFwdW, Record.rotBackW, if_neg hfi]
      refine ⟨⟨hf, e', ?_, rfl⟩, trivial⟩
      have e1 : Record.nodeTagged Cat K V (Record.faceContent V f) = _ := h.tagO f hfi
      rw [← e1]; exact he'
  | side κ c k =>
    refine ⟨?_, rfl⟩
    simp only [Record.rotBackW, Record.WEnd, h.readouts, h.itemLen, h.readoutPairs] at ha ⊢
    exact ha

/-- Two letters, one of them an end, lie on one run of the rotated diagram exactly when their images do. -/
theorem Record.RotContent.linked_iff {x a : WPos} (hx : ∀ f u, x = .content f u → Record.WLetter Cat K V x)
    (ha : Record.WEnd Cat K V a) :
    Record.WLinked Cat K V x a ↔
      Record.WLinked Cat K s (Record.rotBackW Cat K s fi Y C x) (Record.rotBackW Cat K s fi Y C a) := by
  refine ⟨h.linked_back, fun hl => ?_⟩
  have h1 := h.linked_fwd hl
  rw [(h.wend_back ha).2] at h1
  exact Relation.EqvGen.trans _ _ _ (h.linked_fwd_back x hx) h1

end Rot

end SymPlGH.Paper.Section14Record
