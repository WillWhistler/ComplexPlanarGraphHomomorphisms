module

public import SymPlGH.Even.Direct.Cut.CutGraphCombined

/-!
# The oracle of the elimination reads the values of the cut graph

Lemmas 14.23, 14.34 and 14.37 (the position of a letter is the slot image of its
start variable under the product of the decorations on its path; at a given assignment every group word
is evaluated once, Lemma 14.37).

A node of the three runs **reads** values `v` on the ends at a frame assignment `Z` and an offset `o` of its
variables (`SimAt`) when the member of every run of every port of its row, at `Z` and the variables placed after `o`,
is the tracked prefix of the port times the member of `v` at the exposed end of the run; when every oracle value
selects, at every reading, the letters its origin reads off `v`; when the inputs do the same with the letters of the
source of their transport; when every carried position has the member its member read takes off `v`; and when at
every ribbon cap of the tracked origins the two ends of every unread ribbon letter carry, under the prefixes of the
cap, one member.

The reading is kept by the rotations (`simAt_rotNodeW`), the caps (`simAt_capNodeW`, with the frames pulled back
through the substitutions of the cap; the paired runs agree there, which gives the members of the new ribbon cap) and
the tensor products (`simAt_tensorW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-! ## The exposed end of a port position and the letters of the ports -/

section Ports

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The exposed end of a position of a port** of the state. -/
def portEnd (p : MacroState) (q : ℕ × Bool) (j : ℕ) : CEnd :=
  match portVertex p q with
  | some vk => exposedEnd p vk.1 vk.2 j
  | none => .term 0 0 0

/-- The variables of a node placed after `o` variables. -/
abbrev lo {G : Type} (leaf : ℕ → G) (o : ℕ) : ℕ → G := fun i => leaf (i + o)

variable (Dd : ReplayDeco) (p : MacroState)

/-- **The letters of the ports are those of the values** (Lemma 14.23: the two ends of each ribbon are oppositely
oriented): at every port of the state every segment is one letter, the decorated letter of the port word there, which
is the letter and the start of the value at its exposed end, read in the orientation of the port. -/
def PortLetters {G : Type} (v : CEnd → CutValG G) : Prop :=
  ∀ q vk, portVertex p q = some vk → (Dd.portSegs p q).length = portLen p q ∧
    ∀ j < portLen p q, decoWordAt (Dd.prog p) ((Dd.portSegs p q).getD j (0, false, false, 0)).1
        ((Dd.portSegs p q).getD j (0, false, false, 0)).2.1 =
      [(if endBit (portEnd p q j) then (v (portEnd p q j)).1 else dualLetter (v (portEnd p q j)).1,
        (v (portEnd p q j)).2.1, [])]

/-- The port segments of a flipped port are the dual segments. -/
theorem portSegs_flip (q : ℕ × Bool) : Dd.portSegs p (q.1, !q.2) = dualSegs (Dd.portSegs p q) := by
  obtain ⟨e, b⟩ := q
  cases b
  · rfl
  · show portSegsAt _ _ (e, false) = dualSegs (portSegsAt _ _ (e, true))
    simp only [portSegsAt, Bool.false_eq_true, ↓reduceIte, dualSegs_dualSegs]

variable {Dd p}

/-- A concatenation of a zipped list, read pointwise by an index. -/
theorem flatten_zipWith_eq {α β γ : Type} (g : α → β → List γ) :
    ∀ (f : ℕ → List γ) (l : List α) (ms : List β), l.length = ms.length →
      (∀ j (h1 : j < l.length) (h2 : j < ms.length), g l[j] ms[j] = f j) →
      (List.zipWith g l ms).flatten = ((List.range l.length).map f).flatten
  | _, [], _, _, _ => rfl
  | _, _ :: _, [], h, _ => by simp at h
  | f, a :: l, b :: ms, h, hf => by
      simp only [List.zipWith_cons_cons, List.flatten_cons, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.map_map]
      have h0 := hf 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      rw [h0]
      congr 1
      exact flatten_zipWith_eq g (f ∘ Nat.succ) l ms (by simpa using h) fun j h1 h2 => by
        have := hf (j + 1) (by simp; omega) (by simp; omega)
        simpa using this

/-- A reversed concatenation of words of one letter each is the reversed concatenation. -/
theorem flatten_reverse_singletons {γ : Type} : ∀ (Y : List (List γ)), (∀ x ∈ Y, x.length = 1) →
    Y.reverse.flatten = Y.flatten.reverse
  | [], _ => rfl
  | a :: Y, h => by
      have ha : a.reverse = a := by
        obtain ⟨c, rfl⟩ : ∃ c, a = [c] := List.length_eq_one_iff.mp (h a List.mem_cons_self)
        rfl
      have ih := flatten_reverse_singletons Y fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [List.reverse_cons, List.flatten_append, ih, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.reverse_append, ha]

/-- **The slot of a decorated letter of a node under a member** `g`: its letter, its start, and `g` times the values
of its decorations. -/
abbrev decoSlot {G : Type} [Group G] (dv : ℕ → G) (g : G) (t : DecoLetter) : SlotItem R G :=
  .inr (t.1, t.2.1, g * (t.2.2.map dv).prod)

/-- The slots of concatenated selections are the concatenated slots. -/
theorem slots_catSels {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G) : ∀ xs : List (DecoSel R G),
    DecoSel.slots P dv (catSels xs) = (xs.map (DecoSel.slots P dv)).flatten
  | [] => rfl
  | x :: xs => by simp only [catSels, DecoSel.slots, List.map_cons, List.flatten_cons, slots_catSels P dv xs]

/-- **The slots of a segment list**: the decorated words of its segments, each under its member. -/
theorem slots_segSel {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G) (l : List (ℕ × Bool × Bool × ℕ))
    (ms : List AccTerm) (ev : AccTerm → G) :
    DecoSel.slots P dv ((segSel (R := R) l ms).map ev) =
      (List.zipWith (fun s m => (decoWordAt P s.1 s.2.1).map (decoSlot (R := R) dv (ev m))) l ms).flatten := by
  rw [segSel, map_catSels, slots_catSels, List.map_zipWith, List.map_zipWith]
  rfl

/-- The slots of a selection of concatenated segments split accordingly. -/
theorem slots_segSel_append {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G) (l l' : List (ℕ × Bool × Bool × ℕ))
    (ms ms' : List AccTerm) (ev : AccTerm → G) (h : l.length = ms.length) :
    DecoSel.slots P dv ((segSel (R := R) (l ++ l') (ms ++ ms')).map ev) =
      DecoSel.slots P dv ((segSel (R := R) l ms).map ev) ++ DecoSel.slots P dv ((segSel (R := R) l' ms').map ev) := by
  rw [slots_segSel, slots_segSel, slots_segSel, List.zipWith_append h, List.flatten_append]

/-- **The dual of a segment list under the reversed members** has the slots of the words of the segments reversed,
letter by letter dual. -/
theorem slots_segSel_dualSegs {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G) (l : List (ℕ × Bool × Bool × ℕ))
    (ms : List AccTerm) (ev : AccTerm → G) (hl : l.length = ms.length) :
    DecoSel.slots P dv ((segSel (R := R) (dualSegs l) ms.reverse).map ev) =
      ((List.zipWith (fun s m => (decoWordAt P s.1 s.2.1).map fun t => decoSlot (R := R) dv (ev m)
        (DecoLetter.dual t)) l ms).flatten).reverse := by
  rw [slots_segSel, dualSegs, ← List.map_reverse, List.zipWith_map_left, zipWith_reverse _ _ _ hl,
    List.reverse_flatten]
  congr 2
  rw [List.map_zipWith]
  congr 1
  funext s m
  rw [decoWordAt_not]
  simp only [List.map_reverse, List.map_map, Function.comp_def]

/-- **The words of a port under members read the exposed ends of the port in order**, each member the prefix times the
member of the value at the exposed end. -/
theorem slots_runSel_portItems {G : Type} [Group G] (dv : ℕ → G) (leaf : ℕ → G) (v : CEnd → CutValG G)
    (hPL : PortLetters Dd p v) {q : ℕ × Bool} {vk : ℕ × ℕ} (hq : portVertex p q = some vk)
    (ev : AccTerm → G) (ms : List AccTerm) (P : AccTerm) (hl : ms.length = portLen p q)
    (hm : ∀ j < ms.length, ev (ms.getD j .one) = P.eval leaf (fun _ => 1) * (v (portEnd p q j)).2.2) :
    DecoSel.slots (Dd.prog p) dv ((runSel (R := R) (Dd.segsOf p) q ms).map ev) =
      (portItems (R := R) p q false P).flatMap (readSlot leaf v) := by
  obtain ⟨hlen, hlet⟩ := hPL q vk hq
  rw [show Dd.segsOf p = fun e => segPairs (Dd.segsAt p (Dd.addrOf p e)) from rfl, runSel_eq_segSel, slots_segSel]
  unfold portItems
  rw [hq, List.flatMap_map, List.flatMap_def]
  have hpe : ∀ j, portEnd p q j = exposedEnd p vk.1 vk.2 j := fun j => by simp only [portEnd, hq]
  rw [flatten_zipWith_eq _ (fun j => readSlot leaf v (.letter (exposedEnd p vk.1 vk.2 j)
    (false == endBit (exposedEnd p vk.1 vk.2 j)) P)) _ _ (by rw [hlen, hl]) ?_, hlen]
  intro j h1 h2
  have hj : j < portLen p q := by rw [← hlen]; exact h1
  have h3 := hlet j hj
  rw [List.getD_eq_getElem _ _ h1] at h3
  rw [h3, ← hpe]
  have h4 := hm j h2
  rw [List.getD_eq_getElem _ _ h2] at h4
  simp only [List.map_cons, List.map_nil, readSlot, decoSlot, h4, List.prod_nil, mul_one]
  cases endBit (portEnd p q j) <;> rfl

/-- **The dual words of a port under the reversed members read the exposed ends of the port reversed and dualized.** -/
theorem slots_runSel_portItems_dual {G : Type} [Group G] (dv : ℕ → G) (leaf : ℕ → G) (v : CEnd → CutValG G)
    (hPL : PortLetters Dd p v) {q : ℕ × Bool} {vk : ℕ × ℕ} (hq : portVertex p q = some vk)
    (ev : AccTerm → G) (ms : List AccTerm) (P : AccTerm) (hl : ms.length = portLen p q)
    (hm : ∀ j < ms.length, ev (ms.getD j .one) = P.eval leaf (fun _ => 1) * (v (portEnd p q j)).2.2) :
    DecoSel.slots (Dd.prog p) dv ((runSel (R := R) (Dd.segsOf p) (q.1, !q.2) ms.reverse).map ev) =
      (portItems (R := R) p q true P).reverse.flatMap (readSlot leaf v) := by
  obtain ⟨hlen, hlet⟩ := hPL q vk hq
  rw [show Dd.segsOf p = fun e => segPairs (Dd.segsAt p (Dd.addrOf p e)) from rfl, runSel_eq_segSel,
    show portSegsAt (Dd.segsAt p) (Dd.addrOf p) (q.1, !q.2) = Dd.portSegs p (q.1, !q.2) from rfl, portSegs_flip,
    slots_segSel_dualSegs _ _ _ _ _ (by rw [hlen, hl])]
  unfold portItems
  rw [hq, ← List.map_reverse, List.flatMap_map, List.flatMap_def, List.map_reverse,
    flatten_reverse_singletons _ (fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      rfl)]
  have hpe : ∀ j, portEnd p q j = exposedEnd p vk.1 vk.2 j := fun j => by simp only [portEnd, hq]
  congr 1
  · rw [flatten_zipWith_eq _ (fun j => readSlot leaf v (.letter (exposedEnd p vk.1 vk.2 j)
      (true == endBit (exposedEnd p vk.1 vk.2 j)) P)) _ _ (by rw [hlen, hl]) ?_, hlen]
    intro j h1 h2
    have hj : j < portLen p q := by rw [← hlen]; exact h1
    have h3 := hlet j hj
    rw [List.getD_eq_getElem _ _ h1] at h3
    rw [h3, ← hpe]
    have h4 := hm j h2
    rw [List.getD_eq_getElem _ _ h2] at h4
    simp only [List.map_cons, List.map_nil, readSlot, decoSlot, h4, DecoLetter.dual, List.prod_nil, mul_one]
    cases endBit (portEnd p q j) <;> simp [dualLetter]

end Ports

/-! ## The reading of a node -/

section Sim

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G) (v : CEnd → CutValG G)

/-- The letters read at the input of the word node `k` of the vertex `u`. -/
def inputItems (u k : ℕ) : List (ReadItem R) :=
  match (vertexAt p u).1 with
  | .inr r => ((passInputReads NT Dd transportLabel p r 0).lookup k).getD []
  | .inl _ => []

/-- **The two ends of every unread letter of a ribbon carry one member under the prefixes of its cap.** -/
def RibbonEq (q0 : ℕ × Bool) (P0 : AccTerm) (q1 : ℕ × Bool) (P1 : AccTerm) : Prop :=
  ∀ i < portLen p q0, readAt NT Dd p q0 i = false →
    P0.eval leaf (fun _ => 1) * (v (portEnd p q0 i)).2.2 =
      P1.eval leaf (fun _ => 1) * (v (portEnd p q1 (portLen p q0 - 1 - i))).2.2

/-- **A node of the three runs reads the values `v`** at the frames `Z` and the variables placed after `o`. -/
structure SimAt (row : List (ℕ × Bool)) (xW xI : NodeW R) (xK : NodeKt R) (o : ℕ) (Z : ℕ → G) : Prop where
  expr : xW.1 = xK.1
  exprI : xI.1 = xW.1
  portsI : xI.2.1 = xW.2.1
  carriedI : xI.2.2.2 = xW.2.2.2
  lenW : xW.2.1.length = row.length
  lenK : xK.2.1.length = row.length
  pfree : ∀ P ∈ xK.2.1, AccTerm.frames P = []
  runs : ∀ m < row.length, (xW.2.1.getD m []).length = portLen p (row.getD m (0, false))
  ports : ∀ m < row.length, ∀ j < (xW.2.1.getD m []).length,
    ((xW.2.1.getD m []).getD j .one).eval (lo leaf o) Z =
      (xK.2.1.getD m .one).eval (lo leaf o) Z * (v (portEnd p (row.getD m (0, false)) j)).2.2
  reads : ∀ m < row.length, ∀ j < (xW.2.1.getD m []).length,
    (Dd.entOf p (row.getD m (0, false))).getD j false = true → readAt NT Dd p (row.getD m (0, false)) j = true →
      frameOf ((xW.2.1.getD m []).getD j .one) = none
  keysI : ∀ t ∈ xI.2.2.1, t.1 < wordCount xW.1
  keysK : ∀ t ∈ xK.2.2.1, t.1 < wordCount xK.1
  turns : List.Forall₂ (fun (tW : ℕ × DecoSel R AccTerm) (tK : ℕ × KeyOrigin) => tW.1 = tK.1 ∧
      ∀ dv : ℕ → G, DecoSel.slots (Dd.prog p) dv (tW.2.map (AccTerm.eval (lo leaf o) Z)) =
        (originRead X NT Dd hpos transportLabel coreOf rail p (tK.2.shift o)).flatMap (readSlot leaf v))
    xW.2.2.1 xK.2.2.1
  inputs : ∀ tI ∈ xI.2.2.1, ∀ tK ∈ xK.2.2.1, tI.1 = tK.1 → ∀ u k, tK.2 = .word u k →
    inputOrigin NT Dd transportLabel p (.word u k) = true → ∀ dv : ℕ → G,
      DecoSel.slots (Dd.prog p) dv (tI.2.map (AccTerm.eval (lo leaf o) Z)) =
        (inputItems NT Dd transportLabel p u k).flatMap (readSlot leaf v)
  carried : List.Forall₂ (fun (cW : AccTerm × (ℕ × ℕ × Bool) × ℕ) (cK : MemberRead × (ℕ × ℕ × Bool) × ℕ) =>
      cW.2 = cK.2 ∧ cW.1.eval (lo leaf o) Z = memberEval leaf v (cK.1.shift o)) xW.2.2.2 xK.2.2.2.1
  ribs : ∀ tK ∈ xK.2.2.1, ∀ q0 P0 q1 P1, tK.2 = .ribCap q0 P0 q1 P1 →
    RibbonEq NT Dd p leaf v q0 (AccTerm.shift o P0) q1 (AccTerm.shift o P1)

/-- A prefix without frames read at the variables placed after `o` is the shifted prefix read at no frame. -/
theorem eval_lo_of_frames {G : Type} [Group G] (lf : ℕ → G) (o : ℕ) {P : AccTerm} (hP : AccTerm.frames P = [])
    (Z : ℕ → G) : P.eval (lo lf o) Z = (AccTerm.shift o P).eval lf (fun _ => 1) := by
  rw [AccTerm.eval_shift]
  exact AccTerm.eval_congr_frames _ P fun j hj => by simp [hP] at hj

/-- Mapping a selection by the identity leaves it unchanged. -/
theorem decoSel_map_id' {G : Type} : ∀ σ : DecoSel R G, σ.map id = σ
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .cat x y => by simp only [DecoSel.map, decoSel_map_id' x, decoSel_map_id' y]
  | .dupRef _ _ _ _ => rfl

/-- The slots of a concatenation of two terms read at an assignment. -/
theorem slots_map_cat (dv : ℕ → G) (P : DecoProgram) (ev : AccTerm → G) (x y : DecoSel R AccTerm) :
    DecoSel.slots P dv ((DecoSel.cat x y).map ev) = DecoSel.slots P dv (x.map ev) ++ DecoSel.slots P dv (y.map ev) :=
  rfl

/-- **The rotation of a node keeps its reading** (Lemma 14.23: the snake moves the slots of its cup by the top label):
the moved port takes the inverse of the top label on the left of its members and of its prefix, and the cup and the
cap of the rotation read the exposed ends of the port under the new and the old prefix. -/
theorem simAt_rotNodeW (e0 : ℕ) (addr : ℕ → ℕ) (hPL : PortLetters Dd p v) {q : ℕ × Bool} {vk : ℕ × ℕ}
    (hq : portVertex p q = some vk) {row : List (ℕ × Bool)} {xW xI : NodeW R} {xK : NodeKt R} {o : ℕ}
    {Z : ℕ → G} (h : SimAt X NT Dd hpos transportLabel coreOf rail p leaf v (q :: row) xW xI xK o Z) :
    SimAt X NT Dd hpos transportLabel coreOf rail p leaf v (row ++ [q])
      (rotNodeW (Dd.segsOf p) e0 addr q row xW) (rotNodeW (Dd.segsOf p) e0 addr q row xI)
      (rotNodeKt e0 addr q row xK) o Z := by
  obtain ⟨cW, ⟨mssW, tW, crW⟩⟩ := xW
  obtain ⟨cI, ⟨mssI, tI, crI⟩⟩ := xI
  obtain ⟨cK, ⟨PsK, tK, crK, offK⟩⟩ := xK
  obtain ⟨hexpr, hexprI, hportsI, hcarI, hlenW, hlenK, hpf, hruns, hports, hreads, hkI, hkK, hturns, hinp, hcar,
    hribs⟩ := h
  dsimp only at hexpr hexprI hportsI hcarI hlenW hlenK hpf hruns hports hreads hkI hkK hturns hinp hcar hribs
  subst cK cI mssI crI
  obtain ⟨ms, rest, rfl⟩ : ∃ ms rest, mssW = ms :: rest := by
    cases mssW with
    | nil => simp at hlenW
    | cons ms rest => exact ⟨ms, rest, rfl⟩
  obtain ⟨P, PsR, rfl⟩ : ∃ P PsR, PsK = P :: PsR := by
    cases PsK with
    | nil => simp at hlenK
    | cons P PsR => exact ⟨P, PsR, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hlenW hlenK
  have hPfree : AccTerm.frames P = [] := hpf P List.mem_cons_self
  have hR : AccTerm.frames (rootTerm cW 0) = [] := frames_rootTerm cW 0
  have hms : ms.length = portLen p q := by simpa using hruns 0 (by simp)
  have hm0 : ∀ j < ms.length, (ms.getD j .one).eval (lo leaf o) Z = P.eval (lo leaf o) Z * (v (portEnd p q j)).2.2 :=
    fun j hj => by simpa using hports 0 (by simp) j (by simpa using hj)
  -- the members of the moved port and its prefix
  set P' := AccTerm.mul (.inv (rootTerm cW 0)) P with hP'
  set Ws := ms.map fun a => AccTerm.mul (.inv (rootTerm cW 0)) a with hWs
  have hWs0 : ∀ j < Ws.length, (Ws.getD j .one).eval (lo leaf o) Z =
      P'.eval (lo leaf o) Z * (v (portEnd p q j)).2.2 := by
    intro j hj
    rw [hWs, List.length_map] at hj
    rw [hWs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
    have := hm0 j hj
    rw [List.getD_eq_getElem _ _ hj] at this
    simp only [Option.map_some, Option.getD_some, AccTerm.eval, this, hP', mul_assoc]
  have hP'free : AccTerm.frames P' = [] := by simp [hP', AccTerm.frames, hR, hPfree]
  have hWlen : Ws.length = portLen p q := by rw [hWs, List.length_map, hms]
  -- the reading of an old port moved down by one place
  have hold : ∀ m < row.length, (rest.getD m []).length = portLen p (row.getD m (0, false)) ∧
      ∀ j < (rest.getD m []).length, ((rest.getD m []).getD j .one).eval (lo leaf o) Z =
        (PsR.getD m .one).eval (lo leaf o) Z * (v (portEnd p (row.getD m (0, false)) j)).2.2 := by
    intro m hm
    refine ⟨by simpa using hruns (m + 1) (by simp; omega), fun j hj => ?_⟩
    simpa using hports (m + 1) (by simp; omega) j (by simpa using hj)
  -- the cup and the cap of the rotation
  have hcup : ∀ dv : ℕ → G, DecoSel.slots (Dd.prog p) dv
      ((DecoSel.cat (runSel (Dd.segsOf p) (q.1, !q.2) Ws.reverse) (runSel (Dd.segsOf p) q Ws)).map
        (AccTerm.eval (lo leaf o) Z)) =
      (originRead X NT Dd hpos transportLabel coreOf rail p ((KeyOrigin.rotCup q P').shift o)).flatMap
        (readSlot leaf v) := by
    intro dv
    have hm : ∀ j < Ws.length, (Ws.getD j .one).eval (lo leaf o) Z =
        (AccTerm.shift o P').eval leaf (fun _ => 1) * (v (portEnd p q j)).2.2 := fun j hj => by
      rw [hWs0 j hj, eval_lo_of_frames leaf o hP'free]
    rw [slots_map_cat, slots_runSel_portItems_dual dv leaf v hPL hq _ Ws _ hWlen hm,
      slots_runSel_portItems dv leaf v hPL hq _ Ws _ hWlen hm]
    simp only [KeyOrigin.shift, originRead, List.flatMap_append]
  have hcap : ∀ dv : ℕ → G, DecoSel.slots (Dd.prog p) dv
      ((DecoSel.cat (runSel (Dd.segsOf p) (q.1, !q.2) ms.reverse) (runSel (Dd.segsOf p) q ms)).map
        (AccTerm.eval (lo leaf o) Z)) =
      (originRead X NT Dd hpos transportLabel coreOf rail p ((KeyOrigin.rotCap q P).shift o)).flatMap
        (readSlot leaf v) := by
    intro dv
    have hm : ∀ j < ms.length, (ms.getD j .one).eval (lo leaf o) Z =
        (AccTerm.shift o P).eval leaf (fun _ => 1) * (v (portEnd p q j)).2.2 := fun j hj => by
      rw [hm0 j hj, eval_lo_of_frames leaf o hPfree]
    rw [slots_map_cat, slots_runSel_portItems_dual dv leaf v hPL hq _ ms _ hms hm,
      slots_runSel_portItems dv leaf v hPL hq _ ms _ hms hm]
    simp only [KeyOrigin.shift, originRead, List.flatMap_append]
  have hwc : ∀ k < wordCount cW, k + 2 < wordCount (rotNode e0 addr q row cW) ∧
      wordCount (CExpr.comp (.cup ((portAt addr q).1, !(portAt addr q).2))
        (.tensor (.tensor (.identity ((portAt addr q).1, !(portAt addr q).2)) cW) (.identity (portAt addr q)))) ≠
        k + 2 := by
    intro k hk
    simp only [rotNode, rotateExpr, wordCount, wordCount_idRow]
    omega
  have hwc0 : 0 < wordCount (rotNode e0 addr q row cW) ∧
      wordCount (CExpr.comp (.cup ((portAt addr q).1, !(portAt addr q).2))
        (.tensor (.tensor (.identity ((portAt addr q).1, !(portAt addr q).2)) cW) (.identity (portAt addr q)))) <
        wordCount (rotNode e0 addr q row cW) ∧
      wordCount (CExpr.comp (.cup ((portAt addr q).1, !(portAt addr q).2))
        (.tensor (.tensor (.identity ((portAt addr q).1, !(portAt addr q).2)) cW) (.identity (portAt addr q)))) ≠
        0 := by
    simp only [rotNode, rotateExpr, wordCount, wordCount_idRow]
    omega
  refine
    { expr := rfl
      exprI := rfl
      portsI := rfl
      carriedI := rfl
      lenW := by simp [rotNodeW, hlenW]
      lenK := by simp [rotNodeKt, hlenK]
      pfree := by
        intro P'' hP''
        simp only [rotNodeKt, List.tail_cons, List.headD_cons, List.mem_append, List.mem_singleton] at hP''
        rcases hP'' with h | rfl
        · exact hpf P'' (List.mem_cons_of_mem _ h)
        · exact hP'free
      runs := by
        intro m hm
        simp only [rotNodeW, List.tail_cons, List.headD_cons]
        simp only [List.length_append, List.length_singleton] at hm
        rcases Nat.lt_or_ge m row.length with h | h
        · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ h]
          exact (hold m h).1
        · have e : m = row.length := by omega
          subst e
          rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ le_rfl, hlenW]
          simpa using hms
      ports := by
        intro m hm j hj
        simp only [rotNodeW, rotNodeKt, List.tail_cons, List.headD_cons] at hj ⊢
        simp only [List.length_append, List.length_singleton] at hm
        rcases Nat.lt_or_ge m row.length with h | h
        · rw [List.getD_append _ _ _ _ (by omega)] at hj ⊢
          rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ h]
          exact (hold m h).2 j hj
        · have e : m = row.length := by omega
          subst e
          rw [List.getD_append_right _ _ _ _ (by omega), hlenW] at hj ⊢
          rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ le_rfl, hlenK]
          simp only [Nat.sub_self, List.getD_cons_zero] at hj ⊢
          exact hWs0 j hj
      reads := by
        intro m hm j hj he hr
        simp only [rotNodeW, List.tail_cons, List.headD_cons] at hj ⊢
        simp only [List.length_append, List.length_singleton] at hm
        rcases Nat.lt_or_ge m row.length with h | h
        · rw [List.getD_append _ _ _ _ (by omega)] at hj ⊢
          rw [List.getD_append _ _ _ _ h] at he hr
          simpa using hreads (m + 1) (by simp; omega) j (by simpa using hj) (by simpa using he) (by simpa using hr)
        · have e : m = row.length := by omega
          subst e
          rw [List.getD_append_right _ _ _ _ (by omega), hlenW] at hj ⊢
          rw [List.getD_append_right _ _ _ _ le_rfl] at he hr
          simp only [Nat.sub_self, List.getD_cons_zero] at hj he hr ⊢
          have hj' : j < ms.length := by simpa only [List.length_map] using hj
          have h0 := hreads 0 (by simp) j (by simpa using hj') (by simpa using he) (by simpa using hr)
          simp only [List.getD_cons_zero] at h0
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some,
            Option.getD_some, frameOf]
          rw [List.getD_eq_getElem _ _ hj'] at h0
          rw [h0]
          rfl
      keysI := by
        intro t ht
        simp only [rotNodeW, List.mem_append, List.mem_singleton] at ht
        rcases ht with (rfl | ht) | rfl
        · exact hwc0.1
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
          exact (hwc t'.1 (hkI t' ht')).1
        · exact hwc0.2.1
      keysK := by
        intro t ht
        simp only [rotNodeKt, List.mem_append, List.mem_singleton] at ht
        rcases ht with (rfl | ht) | rfl
        · exact hwc0.1
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
          exact (hwc t'.1 (hkK t' ht')).1
        · exact hwc0.2.1
      turns := by
        simp only [rotNodeW, rotNodeKt, List.headD_cons]
        refine List.rel_append (List.rel_append (List.Forall₂.cons ⟨rfl, hcup⟩ List.Forall₂.nil) ?_)
          (List.Forall₂.cons ⟨rfl, hcap⟩ List.Forall₂.nil)
        rw [shiftTurns, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine hturns.imp fun a b hab => ⟨by simp [hab.1], fun dv => ?_⟩
        have e : a.2.map (AccTerm.shift 0) = a.2 := by
          rw [show (AccTerm.shift 0) = id from funext AccTerm.shift_zero]
          exact decoSel_map_id' a.2
        simp only [e]
        exact hab.2 dv
      inputs := by
        intro tI' htI tK' htK hkey u k horig hin dv
        simp only [rotNodeW, List.mem_append, List.mem_singleton] at htI
        simp only [rotNodeKt, List.mem_append, List.mem_singleton] at htK
        rcases htK with (rfl | htK) | rfl
        · simp at horig
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp htK
          rcases htI with (rfl | htI) | rfl
          · simp at hkey
          · obtain ⟨tI0, htI0, rfl⟩ := List.mem_map.mp htI
            have e : tI0.2.map (AccTerm.shift 0) = tI0.2 := by
              rw [show (AccTerm.shift 0) = id from funext AccTerm.shift_zero]
              exact decoSel_map_id' tI0.2
            simp only [e]
            exact hinp tI0 htI0 t' ht' (by simpa using hkey) u k horig hin dv
          · exact absurd (by simpa using hkey) (hwc t'.1 (hkK t' ht')).2
        · simp at horig
      carried := hcar
      ribs := by
        intro t ht q0 P0 q1 P1 heq
        simp only [rotNodeKt, List.mem_append, List.mem_singleton] at ht
        rcases ht with (rfl | ht) | rfl
        · simp at heq
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
          exact hribs t' ht' q0 P0 q1 P1 heq
        · simp at heq }

/-- **The rotations of a node keep its reading.** -/
theorem simAt_rotKW (e0 : ℕ) (addr : ℕ → ℕ) (hPL : PortLetters Dd p v) {o : ℕ} {Z : ℕ → G} :
    ∀ (k : ℕ) (row : List (ℕ × Bool)) (xW xI : NodeW R) (xK : NodeKt R),
      (∀ q ∈ row, ∃ vk, portVertex p q = some vk) →
      SimAt X NT Dd hpos transportLabel coreOf rail p leaf v row xW xI xK o Z →
      SimAt X NT Dd hpos transportLabel coreOf rail p leaf v (rotKW (Dd.segsOf p) e0 addr k (row, xW)).1
        (rotKW (Dd.segsOf p) e0 addr k (row, xW)).2 (rotKW (Dd.segsOf p) e0 addr k (row, xI)).2
        (rotKKt e0 addr k (row, xK)).2 o Z
  | 0, _, _, _, _, _, h => h
  | _ + 1, [], _, _, _, _, h => h
  | k + 1, q :: row, xW, xI, xK, hrow, h => by
      obtain ⟨vk, hq⟩ := hrow q List.mem_cons_self
      simp only [rotKW, rotKKt]
      exact simAt_rotKW e0 addr hPL k (row ++ [q]) _ _ _
        (fun q' hq' => by
          rcases List.mem_append.mp hq' with h' | h'
          · exact hrow q' (List.mem_cons_of_mem _ h')
          · rw [List.mem_singleton.mp h']; exact ⟨vk, hq⟩)
        (simAt_rotNodeW X NT Dd hpos transportLabel coreOf rail p leaf v e0 addr hPL hq h)

end Sim

/-! ## Shifts -/

/-- Shifting a term twice shifts it by the sum. -/
theorem AccTerm.shift_shift (a b : ℕ) : ∀ P : AccTerm, AccTerm.shift a (AccTerm.shift b P) = AccTerm.shift (b + a) P
  | .var i => by simp only [AccTerm.shift]; congr 1; omega
  | .frame _ => rfl
  | .one => rfl
  | .mul P Q => by simp only [AccTerm.shift, AccTerm.shift_shift a b P, AccTerm.shift_shift a b Q]
  | .inv P => by simp only [AccTerm.shift, AccTerm.shift_shift a b P]

/-- Shifting a key origin twice shifts it by the sum. -/
theorem KeyOrigin.shift_shift (a b : ℕ) (o : KeyOrigin) : (o.shift b).shift a = o.shift (b + a) := by
  cases o <;> simp [KeyOrigin.shift, AccTerm.shift_shift]

/-- Shifting a member read twice shifts it by the sum. -/
theorem MemberRead.shift_shift (a b : ℕ) : ∀ m : MemberRead, (m.shift b).shift a = m.shift (b + a)
  | .at e g => by simp [MemberRead.shift, AccTerm.shift_shift]
  | .ratio t x y => by
      simp only [MemberRead.shift, MemberRead.shift_shift a b t, MemberRead.shift_shift a b x,
        MemberRead.shift_shift a b y]

/-- Shifting a term does not change its frames. -/
theorem AccTerm.frames_shift' (n : ℕ) (P : AccTerm) : AccTerm.frames (AccTerm.shift n P) = AccTerm.frames P :=
  frames_shift n P

/-! ## The tensor product -/

section Tensor

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G) (v : CEnd → CutValG G)

/-- Evaluating a shifted term at a leaf function is evaluating at the shifted leaf function. -/
theorem eval_lo_shift {G : Type} [Group G] (lf : ℕ → G) (o n : ℕ) (a : AccTerm) (Z : ℕ → G) :
    (AccTerm.shift n a).eval (lo lf o) Z = a.eval (lo lf (o + n)) Z := by
  rw [AccTerm.eval_shift]
  congr 1
  funext i
  simp only [lo]
  congr 1
  omega

/-- **The tensor product of two nodes keeps their reading**, the second placed after the variables of the first. -/
theorem simAt_tensorW {rowx rowy : List (ℕ × Bool)} {xW xI yW yI : NodeW R} {xK yK : NodeKt R} {o : ℕ}
    {Z : ℕ → G}
    (hx : SimAt X NT Dd hpos transportLabel coreOf rail p leaf v rowx xW xI xK o Z)
    (hy : SimAt X NT Dd hpos transportLabel coreOf rail p leaf v rowy yW yI yK (o + (CExpr.varKinds xW.1).length) Z) :
    SimAt X NT Dd hpos transportLabel coreOf rail p leaf v (rowx ++ rowy) (tensorW xW yW) (tensorW xI yI)
      (tensorKt xK yK) o Z := by
  obtain ⟨cx, ⟨mx, tx, crx⟩⟩ := xW
  obtain ⟨cxI, ⟨mxI, txI, crxI⟩⟩ := xI
  obtain ⟨cxK, ⟨Px, tKx, crKx, offx⟩⟩ := xK
  obtain ⟨cy, ⟨my, ty, cry⟩⟩ := yW
  obtain ⟨cyI, ⟨myI, tyI, cryI⟩⟩ := yI
  obtain ⟨cyK, ⟨Py, tKy, crKy, offy⟩⟩ := yK
  obtain ⟨hxe, hxeI, hxpI, hxcI, hxlW, hxlK, hxpf, hxruns, hxports, hxreads, hxkI, hxkK, hxturns, hxinp, hxcar,
    hxribs⟩ := hx
  obtain ⟨hye, hyeI, hypI, hycI, hylW, hylK, hypf, hyruns, hyports, hyreads, hykI, hykK, hyturns, hyinp, hycar,
    hyribs⟩ := hy
  dsimp only at *
  subst cxK cxI mxI crxI cyK cyI myI cryI
  set n := (CExpr.varKinds cx).length with hn
  have hgetW : ∀ m, m ≥ rowx.length → ((mx ++ my.map (List.map (AccTerm.shift n))).getD m []) =
      (my.getD (m - rowx.length) []).map (AccTerm.shift n) := by
    intro m hm
    rw [List.getD_append_right _ _ _ _ (by omega), hxlW, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h : my[m - rowx.length]? with
    | none => simp [List.getD_eq_getElem?_getD, h]
    | some l => simp [List.getD_eq_getElem?_getD, h]
  have hgetK : ∀ m, m ≥ rowx.length → ((Px ++ Py.map (AccTerm.shift n)).getD m .one) =
      AccTerm.shift n (Py.getD (m - rowx.length) .one) := by
    intro m hm
    rw [List.getD_append_right _ _ _ _ (by omega), hxlK, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h : Py[m - rowx.length]? with
    | none => simp [List.getD_eq_getElem?_getD, h, AccTerm.shift]
    | some l => simp [List.getD_eq_getElem?_getD, h]
  refine
    { expr := rfl
      exprI := rfl
      portsI := rfl
      carriedI := rfl
      lenW := by simp [tensorW, hxlW, hylW]
      lenK := by simp [tensorKt, hxlK, hylK]
      pfree := by
        intro P hP
        simp only [tensorKt, List.mem_append, List.mem_map] at hP
        rcases hP with hP | ⟨P', hP', rfl⟩
        · exact hxpf P hP
        · rw [AccTerm.frames_shift']; exact hypf P' hP'
      runs := by
        intro m hm
        simp only [tensorW]
        rcases Nat.lt_or_ge m rowx.length with h | h
        · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ h]
          exact hxruns m h
        · rw [hgetW m h, List.length_map, List.getD_append_right _ _ _ _ h]
          exact hyruns (m - rowx.length) (by simp at hm; omega)
      ports := by
        intro m hm j hj
        simp only [tensorW, tensorKt] at hj ⊢
        rcases Nat.lt_or_ge m rowx.length with h | h
        · rw [List.getD_append _ _ _ _ (by omega)] at hj ⊢
          rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ h]
          exact hxports m h j hj
        · rw [hgetW m h] at hj ⊢
          rw [List.length_map] at hj
          rw [hgetK m h, List.getD_append_right _ _ _ _ h, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, eval_lo_shift, eval_lo_shift,
            ← List.getD_eq_getElem _ AccTerm.one hj]
          exact hyports (m - rowx.length) (by simp at hm; omega) j hj
      reads := by
        intro m hm j hj he hr
        simp only [tensorW] at hj ⊢
        rcases Nat.lt_or_ge m rowx.length with h | h
        · rw [List.getD_append _ _ _ _ (by omega)] at hj ⊢
          rw [List.getD_append _ _ _ _ h] at he hr
          exact hxreads m h j hj he hr
        · rw [hgetW m h] at hj ⊢
          rw [List.length_map] at hj
          rw [List.getD_append_right _ _ _ _ h] at he hr
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
            Option.getD_some, frameOf_shift, ← List.getD_eq_getElem _ AccTerm.one hj,
            hyreads (m - rowx.length) (by simp at hm; omega) j hj he hr]
          rfl
      keysI := by
        intro t ht
        simp only [tensorW, List.mem_append, wordCount] at ht ⊢
        rcases ht with ht | ht
        · have := hxkI t ht; omega
        · obtain ⟨t', ht', e⟩ := mem_shiftTurns ht
          have := hykI t' ht'; omega
      keysK := by
        intro t ht
        simp only [tensorKt, List.mem_append, List.mem_map, wordCount] at ht ⊢
        rcases ht with ht | ⟨t', ht', rfl⟩
        · have := hxkK t ht; omega
        · have := hykK t' ht'; simp only; omega
      turns := by
        simp only [tensorW, tensorKt]
        refine List.rel_append hxturns ?_
        rw [shiftTurns, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine hyturns.imp fun a b hab => ⟨by simp [hab.1], fun dv => ?_⟩
        rw [decoSel_map_map, KeyOrigin.shift_shift, show n + o = o + n by omega, ← hab.2 dv]
        congr 2
        funext c
        exact eval_lo_shift leaf o n c Z
      inputs := by
        intro tI' htI tK' htK hkey u k horig hin dv
        simp only [tensorW, List.mem_append] at htI
        simp only [tensorKt, List.mem_append, List.mem_map] at htK
        rcases htK with htK | ⟨t', ht', rfl⟩
        · rcases htI with htI | htI
          · exact hxinp tI' htI tK' htK hkey u k horig hin dv
          · obtain ⟨t0, ht0, e⟩ := mem_shiftTurns htI
            have h1 := hxkK tK' htK
            have h2 : tI'.1 ≥ wordCount cx := by omega
            omega
        · rcases htI with htI | htI
          · have h1 := hxkI tI' htI
            simp only at hkey
            omega
          · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp htI
            simp only [Nat.add_right_cancel_iff] at hkey
            cases ht2 : t'.2 with
            | word u' k' =>
                simp only [ht2, KeyOrigin.shift, KeyOrigin.word.injEq] at horig
                obtain ⟨rfl, rfl⟩ := horig
                rw [decoSel_map_map]
                have := hyinp t0 ht0 t' ht' hkey _ _ ht2 hin dv
                rw [← this]
                congr 2
                funext c
                exact eval_lo_shift leaf o n c Z
            | rotCup _ _ => simp [ht2, KeyOrigin.shift] at horig
            | rotCap _ _ => simp [ht2, KeyOrigin.shift] at horig
            | ribCap _ _ _ _ => simp [ht2, KeyOrigin.shift] at horig
      carried := by
        simp only [tensorW, tensorKt]
        refine List.rel_append hxcar ?_
        rw [shiftCarried, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine hycar.imp fun a b hab => ⟨by simp [hab.1], ?_⟩
        simp only
        rw [eval_lo_shift, hab.2, MemberRead.shift_shift, show n + o = o + n by omega]
      ribs := by
        intro t ht q0 P0 q1 P1 heq
        simp only [tensorKt, List.mem_append, List.mem_map] at ht
        rcases ht with ht | ⟨t', ht', rfl⟩
        · exact hxribs t ht q0 P0 q1 P1 heq
        · simp only at heq
          cases ht2 : t'.2 with
          | ribCap q0' P0' q1' P1' =>
              rw [ht2] at heq
              simp only [KeyOrigin.shift, KeyOrigin.ribCap.injEq] at heq
              obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
              rw [AccTerm.shift_shift, AccTerm.shift_shift, show n + o = o + n by omega]
              exact hyribs t' ht' q0' P0' q1' P1' ht2
          | word _ _ => rw [ht2] at heq; simp [KeyOrigin.shift] at heq
          | rotCup _ _ => rw [ht2] at heq; simp [KeyOrigin.shift] at heq
          | rotCap _ _ => rw [ht2] at heq; simp [KeyOrigin.shift] at heq }

end Tensor

end CutGraph

end SymPlGH.Record.Direct
